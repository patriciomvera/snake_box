import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1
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
private def s27881 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3293515) (lf 90117) (lf 90117)) (node (lf 128104447385737) (lf 8855274911780210950174) (lf 128104447385737) (lf 128104447385737)) (node (lf 128106595131529) (lf 1157560353694859278) (lf 128106595131529) (lf 128106595131529)) (node (lf 136905372803273) (lf 107761669537806) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 1155085) (lf 3383707) (lf 1155085) (lf 1155085)) (node (lf 16241868980) (lf 9150485875051465343020) (lf 16241868980) (lf 16241868980)) (node (lf 185823505580115) (lf 945864784204152902) (lf 185823505580115) (lf 185823505580115)) (node (lf 66528440148023) (lf 7748524308352129875994) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 116560313417880) (lf 7895891089861657165840) (lf 116560313417880) (lf 116560313417880)) (node (lf 1532059) (lf 9150666026733141884986) (lf 1532059) (lf 1532059)) (node (lf 14564368537) (lf 7748326140072920563720) (lf 14564368537) (lf 14564368537)) (node (lf 114852675792889672658288700) (lf 9224416979728653418564) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1318945) (lf 8855148809891132719132) (lf 1318945) (lf 1318945)) (node (lf 1515681) (lf 2105377) (lf 1515681) (lf 1515681)) (node (lf 17114587295) (lf 90169349013516) (lf 17114587295) (lf 17114587295)) (lf 3490073))) (node (node (node (lf 1122437) (lf 3440993) (lf 1122437) (lf 1122437)) (node (lf 1351112876781576204) (lf 9371927861033094037534) (lf 1351112876781576204) (lf 1351112876781576204)) (node (lf 7181393931) (lf 747686059164614682) (lf 7181393931) (lf 7181393931)) (node (lf 16980418765) (lf 891797393312530454) (lf 16980418765) (lf 16980418765))) (node (node (lf 918828892453707908) (lf 981863889644052496) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 134702591025317) (lf 9371873826633658515502) (lf 134702591025317) (lf 134702591025317)) (node (lf 12544308438262711230532) (lf 1108000967859552338) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 135805189939383) (lf 135250265948186) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 972878685320454280) (lf 7896107262643771342864) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 12685107373) (lf 9150566955237920948296) (lf 12685107373) (lf 12685107373)) (node (lf 138003676356819) (lf 7748515291257270468616) (lf 138003676356819) (lf 138003676356819)) (lf 1153061708849987774)) (node (node (lf 10773132750418740527108) (lf 9371765730346996776988) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1459212463588810756) (lf 891801246032773128) (lf 1459212463588810756) (lf 1459212463588810756)) (node (lf 1810641) (lf 9076680866765797359628) (lf 1810641) (lf 1810641)) (lf 3260711))) (node (node (node (lf 13745036271621) (lf 3375473) (lf 13745036271621) (lf 13745036271621)) (node (lf 11879702671) (lf 7379535391378320605224) (lf 11879702671) (lf 11879702671)) (node (lf 6375989319) (lf 891802896977936420) (lf 6375989319) (lf 6375989319)) (node (lf 16577896691) (lf 1126007667169984534) (lf 16577896691) (lf 16577896691))) (node (node (lf 927828394321764486) (lf 918828887084204067) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 1515577) (lf 8855337975369133785142) (lf 1515577) (lf 1515577)) (node (lf 52232641470487) (lf 630578716099051528) (lf 52232641470487) (lf 52232641470487)) (node (lf 136905775456473) (lf 9076680879959936892964) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 120407194837147) (lf 6198817661073102192664) (lf 120407194837147) (lf 120407194837147)) (node (lf 8523341871) (lf 9371909873022863589454) (lf 8523341871) (lf 8523341871)) (node (lf 8389369933) (lf 6051171644292049518604) (lf 8389369933) (lf 8389369933)) (lf 3260675)) (node (node (lf 1324087980348203042) (lf 8043744272225569259548) (lf 1324087980348203042) (lf 1324087980348203042)) (node (lf 179226167328839) (lf 1157515273583230988) (lf 179226167328839) (lf 179226167328839)) (node (lf 1990851) (lf 134149814779916) (lf 1990851) (lf 1990851)) (lf 3391797))) (node (node (node (lf 110512261111941) (lf 3449251) (lf 110512261111941) (lf 110512261111941)) (node (lf 11879702701) (lf 8043744278822639026216) (lf 11879702701) (lf 11879702701)) (node (lf 7583965257) (lf 17248337958) (lf 7583965257) (lf 7583965257)) (node (lf 1675407239156768820) (lf 9076536759274302636058) (lf 1675407239156768820) (lf 1675407239156768820))) (node (node (lf 6493974569610265067656) (lf 981896874993221667) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 12416622745) (lf 8855337977568157040698) (lf 12416622745) (lf 12416622745)) (node (lf 1108007568621101254) (lf 9076437670186895654920) (lf 1108007568621101254) (lf 1108007568621101254)) (node (lf 13946297033705294348346) (lf 9076680881059448520742) (lf 13946297033705294348346) (lf 13946297033705294348346))) (node (node (lf 8117414157133615939724) (lf 9371900836136794882072) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 499761) (lf 9150666042126304673878) (lf 499761) (lf 499761)) (node (lf 8523604059) (lf 1107962482066112524) (lf 8523604059) (lf 8523604059)) (lf 3244301)) (node (node (lf 57727112224777) (lf 7527046288075924013086) (lf 57727112224777) (lf 57727112224777)) (node (lf 57729259986953) (lf 1157560353560641548) (lf 57729259986953) (lf 57729259986953)) (node (lf 16577781927) (lf 7305604285601620901902) (lf 16577781927) (lf 16577781927)) (lf 3195205)))) (node (node (node (node (lf 1106053) (lf 3490127) (lf 1106053) (lf 1106053)) (node (lf 8560118005452542083208) (lf 7600959365160463040542) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 8560262138234951729288) (lf 90168610816022) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 9150666052579048063176) (lf 108861181181966) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 42334217707533) (lf 107212047671312) (lf 42334217707533) (lf 42334217707533)) (node (lf 11363716799950966136868) (lf 7600869301964008489006) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 133605361361107) (lf 13288874054) (lf 133605361361107) (lf 133605361361107)) (node (lf 1684412239320891446) (lf 9076689881661633511450) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 30238650343447) (lf 8043483056850111528976) (lf 30238650343447) (lf 30238650343447)) (node (lf 1548349) (lf 9372062984415078187066) (lf 1548349) (lf 1548349)) (node (lf 1794139) (lf 9076491713382424199176) (lf 1794139) (lf 1794139)) (node (lf 16980549853) (lf 9224317901636362715206) (lf 16980549853) (lf 16980549853))) (node (node (lf 270353) (lf 6862945485923151052828) (lf 270353) (lf 270353)) (node (lf 2105505) (lf 630578716837249032) (lf 2105505) (lf 2105505)) (node (lf 761937) (lf 7305658327697637818380) (lf 761937) (lf 761937)) (lf 3293467))) (node (node (node (lf 11074117765) (lf 3539297) (lf 11074117765) (lf 11074117765)) (node (lf 12684992677) (lf 6641611585233067819048) (lf 12684992677) (lf 12684992677)) (node (lf 1486246157188972554) (lf 1157540563290570778) (lf 1486246157188972554) (lf 1486246157188972554)) (node (lf 138554573095116) (lf 1098962979258581014) (lf 138554573095116) (lf 138554573095116))) (node (node (lf 43432789811215) (lf 878304192388087836) (lf 43432789811215) (lf 43432789811215)) (node (lf 65425170161703) (lf 9371927869829187059758) (lf 65425170161703) (lf 65425170161703)) (node (lf 14832804051) (lf 17248878696) (lf 14832804051) (lf 14832804051)) (node (lf 9150697582724241866934) (lf 9224480007033692536858) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 50029859676187) (lf 9150512881256066826256) (lf 50029859676187) (lf 50029859676187)) (node (lf 12685058205) (lf 9372026963314640552008) (lf 12685058205) (lf 12685058205)) (node (lf 999920078253867162) (lf 9224254817156718952456) (lf 999920078253867162) (lf 999920078253867162)) (lf 1056889)) (node (node (lf 125906229469349) (lf 7822257242551085383708) (lf 125906229469349) (lf 125906229469349)) (node (lf 125908377215173) (lf 1044923633363648520) (lf 125908377215173) (lf 125908377215173)) (node (lf 2105561) (lf 108861046964236) (lf 2105561) (lf 2105561)) (lf 3424553))) (node (node (node (lf 40134926082057) (lf 3482023) (lf 40134926082057) (lf 40134926082057)) (node (lf 855780697969049742) (lf 9297996775047603634216) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 114912858267791) (lf 17248321572) (lf 114912858267791) (lf 114912858267791)) (node (lf 16846348531) (lf 15570108438) (lf 16846348531) (lf 16846348531))) (node (node (lf 1187857) (lf 963865983540641827) (lf 1187857) (lf 1187857)) (node (lf 8120639543) (lf 9371900852629469298742) (lf 8120639543) (lf 8120639543)) (node (lf 65427317907527) (lf 7231754255613330292744) (lf 65427317907527) (lf 65427317907527)) (node (lf 9445854497302812229816) (lf 9224263839749136498724) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 119857371906203) (lf 6715371531134182948888) (lf 119857371906203) (lf 119857371906203)) (node (lf 12819325087) (lf 9372026966613175435342) (lf 12819325087) (lf 12819325087)) (node (lf 14832853197) (lf 8559928838321111941132) (lf 14832853197) (lf 14832853197)) (lf 3326211)) (node (node (lf 127004935774343) (lf 9371927859933582409756) (lf 127004935774343) (lf 127004935774343)) (node (lf 127008023060679) (lf 891789696731193356) (lf 127008023060679) (lf 127008023060679)) (node (lf 15638241477) (lf 9224470992137856385036) (lf 15638241477) (lf 15638241477)) (lf 3424567))) (node (node (node (lf 110512261243017) (lf 3187075) (lf 110512261243017) (lf 110512261243017)) (node (lf 11879686313) (lf 8855419032465845207080) (lf 11879686313) (lf 11879686313)) (node (lf 14027448521) (lf 891820487016497220) (lf 14027448521) (lf 14027448521)) (node (lf 139104933028021) (lf 7748380193164053757978) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 10537345157) (lf 981897981551394894) (lf 10537345157) (lf 10537345157)) (node (lf 16711622809) (lf 8043699252721969889338) (lf 16711622809) (lf 16711622809)) (node (lf 5973401625) (lf 747672307484508168) (lf 5973401625) (lf 5973401625)) (node (lf 140204578660539) (lf 9224317884044176670758) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 52228882915351) (lf 9372080980121890029592) (lf 52228882915351) (lf 52228882915351)) (node (lf 1056817) (lf 9372081014206750490710) (lf 1056817) (lf 1056817)) (node (lf 8523604047) (lf 7231817308207136849932) (lf 8523604047) (lf 8523604047)) (lf 3408145)) (node (node (lf 89464347826477860678565896) (lf 8043564129339985739806) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 99135754527527676485877828) (lf 738668406630522894) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 66528037642313) (lf 9002704740385986658318) (lf 66528037642313) (lf 66528037642313)) (lf 3342661)))) (node (node (node (node (lf 1089541) (lf 3277139) (lf 1089541) (lf 1089541)) (node (lf 12483674284) (lf 8043699237328807100446) (lf 12483674284) (lf 12483674284)) (node (lf 7181295693) (lf 141302814277654) (lf 7181295693) (lf 7181295693)) (node (lf 9150666052579047833768) (lf 9003056021156922195982) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 95118293082253) (lf 702640709056036880) (lf 95118293082253) (lf 95118293082253)) (node (lf 1515701) (lf 8043618181331607306286) (lf 1515701) (lf 1515701)) (node (lf 1089990970954113218) (lf 1157560357452955718) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 140204444672231) (lf 9002956948562189631514) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 1252047979033067543) (lf 7895918111459421437968) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 8389107771) (lf 9371873840927309676616) (lf 8389107771) (lf 8389107771)) (node (lf 6376087579) (lf 7305649318299359805448) (lf 6376087579) (lf 6376087579)) (node (lf 14093889002893577273406) (lf 9224471024023693590598) (lf 14093889002893577273406) (lf 14093889002893577273406))) (node (node (lf 1319057) (lf 9297933718055750565916) (lf 1319057) (lf 1319057)) (node (lf 1728707) (lf 1157503178686709768) (lf 1728707) (lf 1728707)) (node (lf 663585) (lf 9002758782482003574796) (lf 663585) (lf 663585)) (lf 3490077))) (node (node (node (lf 13221798021) (lf 3260771) (lf 13221798021) (lf 13221798021)) (node (lf 1548461) (lf 9150368779262130241576) (lf 1548461) (lf 1548461)) (node (lf 114912724033677) (lf 17248239642) (lf 114912724033677) (lf 114912724033677)) (node (lf 138553767592108) (lf 882795691481792534) (lf 138553767592108) (lf 138553767592108))) (node (node (lf 9961593105864873598986) (lf 783713199668355102) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 12416639143) (lf 8043618184630142189620) (lf 12416639143) (lf 12416639143)) (node (lf 14564368581) (lf 17248993398) (lf 14564368581) (lf 14564368581)) (node (lf 66528440393833) (lf 8560036937906308562980) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 50029859659787) (lf 9372062961325334003728) (lf 50029859659787) (lf 50029859659787)) (node (lf 4228341815) (lf 9371900864724097204300) (lf 4228341815) (lf 4228341815)) (node (lf 1126021967331868826) (lf 115457848393736) (lf 1126021967331868826) (lf 1126021967331868826)) (lf 2105593)) (node (node (lf 1026915284316102788) (lf 9297996768450533867548) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 8412634141899923931268) (lf 1098966828892192776) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 9445732885817342951584) (lf 8560235083095773691916) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3457325))) (node (node (node (lf 92918464454791) (lf 3162487) (lf 92918464454791) (lf 92918464454791)) (node (lf 3288719377) (lf 8043681228427855724584) (lf 3288719377) (lf 3288719377)) (node (lf 122059751022734) (lf 1125990077601628196) (lf 122059751022734) (lf 122059751022734)) (node (lf 2056435) (lf 16778215446) (lf 2056435) (lf 2056435))) (node (node (lf 44533509398537) (lf 981884780365135907) (lf 44533509398537) (lf 44533509398537)) (node (lf 3825541145) (lf 9298122883533751631926) (lf 3825541145) (lf 3825541145)) (node (lf 135804250415303) (lf 9002641686692668473352) (lf 135804250415303) (lf 135804250415303)) (node (lf 69827377979499) (lf 9003056033251550101540) (lf 69827377979499) (lf 69827377979499))) (node (node (lf 1286173) (lf 7527046284777389129752) (lf 1286173) (lf 1286173)) (node (lf 17114325175) (lf 9150566961834990714964) (lf 17114325175) (lf 17114325175)) (node (lf 16980353237) (lf 738667307118805004) (lf 16980353237) (lf 16980353237)) (lf 3482023)) (node (node (lf 1035927981531660455) (lf 6715371534432717832222) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 8486466157489772093634) (lf 945844441829752844) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1876133) (lf 882783596853772302) (lf 1876133) (lf 1876133)) (lf 3375425))) (node (node (node (lf 7379454317793767399558) (lf 3375485) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 16174686353) (lf 9150666016837537234984) (lf 16174686353) (lf 16174686353)) (node (lf 16174948557) (lf 1157552660737228868) (lf 16174948557) (lf 16174948557)) (node (lf 9298276040563618513076) (lf 9076545766473557393434) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 14295441541) (lf 1117012562409111587) (lf 14295441541) (lf 14295441541)) (node (lf 1414164371881811994) (lf 8043744288718243676218) (lf 1414164371881811994) (lf 1414164371881811994)) (node (lf 5973286937) (lf 1044909887320145928) (lf 5973286937) (lf 5973286937)) (node (lf 1144052860663316666) (lf 135251071254566) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 34636696838159) (lf 6715326497336932417564) (lf 34636696838159) (lf 34636696838159)) (node (lf 1564849) (lf 9298276025712291807322) (lf 1564849) (lf 1564849)) (node (lf 14967070927) (lf 9002704739286475030540) (lf 14967070927) (lf 14967070927)) (lf 3522833)) (node (node (lf 128104447402149) (lf 7896026205547059920926) (lf 128104447402149) (lf 128104447402149)) (node (lf 119310502125765) (lf 747675612126429198) (lf 119310502125765) (lf 119310502125765)) (node (lf 1621361844068098088) (lf 7231862345302922264590) (lf 1621361844068098088) (lf 1621361844068098088)) (lf 3293511)))) (node (node (node (node (lf 2483134469) (lf 3424597) (lf 2483134469) (lf 2483134469)) (node (lf 1523886) (lf 8043744273325080887326) (lf 1523886) (lf 1523886)) (node (lf 7181279243) (lf 141303753916438) (lf 7181279243) (lf 7181279243)) (node (lf 16175112365) (lf 9224480000436622770190) (lf 16175112365) (lf 16175112365))) (node (node (lf 774704907479523460) (lf 900799095143424016) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 16443220149) (lf 9371846805035894243374) (lf 16443220149) (lf 16443220149)) (node (lf 64327403610181) (lf 1157552661676752978) (lf 64327403610181) (lf 64327403610181)) (node (lf 136905775308983) (lf 9003056027753991962650) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 10330573028833030774806) (lf 7896026197850478526480) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 4094009373) (lf 9150548940839411433544) (lf 4094009373) (lf 4094009373)) (node (lf 67626072694811) (lf 9224110701968642834440) (lf 67626072694811) (lf 67626072694811)) (node (lf 1153061709118619870) (lf 137454523727976) (lf 1153061709118619870) (lf 1153061709118619870))) (node (node (lf 29140078370853) (lf 8043591149838238384156) (lf 29140078370853) (lf 29140078370853)) (node (lf 46734412128261) (lf 747686057956655112) (lf 46734412128261) (lf 46734412128261)) (node (lf 1827025) (lf 7748515293456293724172) (lf 1827025) (lf 1827025)) (lf 3309861))) (node (node (node (lf 11208351879) (lf 3211625) (lf 11208351879) (lf 11208351879)) (node (lf 11142112670088899641358) (lf 7896026211044618059816) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 990906280989720716) (lf 747687706754334756) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 13577380161131920359472) (lf 891820483057057814) (lf 13577380161131920359472) (lf 13577380161131920359472))) (node (node (lf 113811198713999) (lf 981871586225446942) (lf 113811198713999) (lf 113811198713999)) (node (lf 16577454263) (lf 9372026952319524274228) (lf 16577454263) (lf 16577454263)) (node (lf 9003002018649834406084) (lf 1157560360539963508) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 113643749955258445950812216) (lf 9224119724561060380708) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 10404368998033204142090) (lf 6862891440528599253016) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 4228309039) (lf 8043744299713359953998) (lf 4228309039) (lf 4228309039)) (node (lf 6241869853) (lf 135249057988616) (lf 6241869853) (lf 6241869853)) (lf 3195139)) (node (node (lf 30239724216359) (lf 8043699236229295472668) (lf 30239724216359) (lf 30239724216359)) (node (lf 47834058006599) (lf 725157614727577612) (lf 47834058006599) (lf 47834058006599)) (node (lf 1990885) (lf 127552744914956) (lf 1990885) (lf 1990885)) (lf 3408175))) (node (node (node (lf 110512261111943) (lf 3309943) (lf 110512261111943) (lf 110512261111943)) (node (lf 7583703085) (lf 7896134297435675148328) (lf 7583703085) (lf 7583703085)) (node (lf 7583965263) (lf 945847192018108454) (lf 7583965263) (lf 7583965263)) (node (lf 68727597867061) (lf 7748371185964799000602) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 82209907429036952849055752) (lf 981891933633462330) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 12416639145) (lf 9372026953419035902006) (lf 12416639145) (lf 12416639145)) (node (lf 9076798002144061571270) (lf 7231763262812585050120) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 68727731871803) (lf 7305793449980110340134) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 10478164998020239958028) (lf 9150485864056349065240) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 516157) (lf 9372081013107238862932) (lf 516157) (lf 516157)) (node (lf 16980353181) (lf 945832893064855564) (lf 16980353181) (lf 16980353181)) (lf 3178761)) (node (node (lf 1384489) (lf 8043537107742221467678) (lf 1384489) (lf 1384489)) (node (lf 8486466157489704943750) (lf 1157552656979132428) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16577798375) (lf 1125977980355657742) (lf 16577798375) (lf 16577798375)) (lf 3506497))) (node (node (node (lf 106507) (lf 3473789) (lf 106507) (lf 106507)) (node (lf 16308986039) (lf 9372062974519473537064) (lf 16308986039) (lf 16308986039)) (node (lf 1728595) (lf 1107993268392067105) (lf 1728595) (lf 1728595)) (node (lf 9298276040562678857908) (lf 8560172040397571784730) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 14295670941) (lf 1144050657881211000) (lf 14295670941) (lf 14295670941)) (node (lf 16845873339) (lf 8855419042361449857082) (lf 16845873339) (lf 16845873339)) (node (lf 16711885015) (lf 6051225685288554807304) (lf 16711885015) (lf 16711885015)) (node (lf 68727732084829) (lf 9224263857341322543172) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 999887088878043278) (lf 7600770212876601507868) (lf 999887088878043278) (lf 999887088878043278)) (node (lf 1548465) (lf 9372081028500401651824) (lf 1548465) (lf 1548465)) (node (lf 17114587351) (lf 7231862344203410636812) (lf 17114587351) (lf 17114587351)) (lf 3326231)) (node (node (lf 128104447402121) (lf 7600896314765679738910) (lf 128104447402121) (lf 128104447402121)) (node (lf 114912455614601) (lf 1157540562485264398) (lf 114912455614601) (lf 114912455614601)) (node (lf 132506789404841) (lf 91268994875406) (lf 132506789404841) (lf 132506789404841)) (lf 3490121))))) (node (node (node (node (node (lf 286725) (lf 3342667) (lf 286725) (lf 286725)) (node (lf 6789194545579406164104) (lf 9150422816960100646942) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 8560262142083443769540) (lf 1125988427059118094) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 136905372803241) (lf 9002893891570336563214) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 15944059559941) (lf 3473791) (lf 15944059559941) (lf 15944059559941)) (node (lf 16241868982) (lf 9372026947921477763116) (lf 16241868982) (lf 16241868982)) (node (lf 185823505596499) (lf 1157540566243360838) (lf 185823505596499) (lf 185823505596499)) (node (lf 69826975031351) (lf 8560181047596826542106) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 116560313385092) (lf 5829873768000938803216) (lf 116560313385092) (lf 116560313385092)) (node (lf 2056379) (lf 9298239979323086733370) (lf 2056379) (lf 2056379)) (node (lf 16711885001) (lf 8559982879317617229832) (lf 16711885001) (lf 16711885001)) (node (lf 14020102025499227422780) (lf 135253084520516) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 270367) (lf 9150296715071022415900) (lf 270367) (lf 270367)) (node (lf 2105529) (lf 141303619682337) (lf 2105529) (lf 2105529)) (node (lf 778333) (lf 9076536751577721241612) (lf 778333) (lf 778333)) (lf 3522841))) (node (node (node (lf 11074084997) (lf 3473761) (lf 11074084997) (lf 11074084997)) (node (lf 11879686309) (lf 9372026940224896368670) (lf 11879686309) (lf 11879686309)) (node (lf 1486237360290627594) (lf 882794047985975322) (lf 1486237360290627594) (lf 1486237360290627594)) (node (lf 16980418733) (lf 945840589646282774) (lf 16980418733) (lf 16980418733))) (node (node (lf 1171471) (lf 981868287690563608) (lf 1171471) (lf 1171471)) (node (lf 16443187381) (lf 8855401021365870575662) (lf 16443187381) (lf 16443187381)) (node (lf 119311307530437) (lf 1157560358258262098) (lf 119311307530437) (lf 119311307530437)) (node (lf 9372063017957968363734) (lf 137449289236506) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 1269787) (lf 8043681215233716191248) (lf 1269787) (lf 1269787)) (node (lf 12685107357) (lf 9298140907827865796680) (lf 12685107357) (lf 12685107357)) (node (lf 122610245066907) (lf 8560172030501967134728) (lf 122610245066907) (lf 122610245066907)) (lf 2105473)) (node (node (lf 99517413531813) (lf 7379535384781250838556) (lf 99517413531813) (lf 99517413531813)) (node (lf 1459212463857246212) (lf 1157533965012746248) (lf 1459212463857246212) (lf 1459212463857246212)) (node (lf 2105565) (lf 9224254819355742208012) (lf 2105565) (lf 2105565)) (lf 3309863))) (node (node (node (lf 22541666230281) (lf 3408241) (lf 22541666230281) (lf 22541666230281)) (node (lf 12819226791) (lf 8043618178033072422952) (lf 12819226791) (lf 12819226791)) (node (lf 5302181903) (lf 945846092506480676) (lf 5302181903) (lf 5302181903)) (node (lf 16846332147) (lf 13288128534) (lf 16846332147) (lf 16846332147))) (node (node (lf 927837190414786694) (lf 981879282806915107) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 3825655861) (lf 9150485880549023481910) (lf 3825655861) (lf 3825655861)) (node (lf 65426781003847) (lf 5682227753418909384712) (lf 65426781003847) (lf 65426781003847)) (node (lf 136905641238745) (lf 9224254832549881741348) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 120409073885339) (lf 6862900447727854010392) (lf 120409073885339) (lf 120409073885339)) (node (lf 8523341855) (lf 9150566958536455831630) (lf 8523341855) (lf 8523341855)) (node (lf 6241755165) (lf 6124958620587021942796) (lf 6241755165) (lf 6241755165)) (lf 3285391)) (node (node (lf 100617059377319) (lf 8855419025868775440412) (lf 100617059377319) (lf 100617059377319)) (node (lf 118211393167559) (lf 747686058225090572) (lf 118211393167559) (lf 118211393167559)) (node (lf 133056343867586) (lf 135249326424076) (lf 133056343867586) (lf 133056343867586)) (lf 3424565))) (node (node (node (lf 92919001391241) (lf 3473785) (lf 92919001391241) (lf 92919001391241)) (node (lf 11879702697) (lf 8855401018067335692328) (lf 11879702697) (lf 11879702697)) (node (lf 5436416017) (lf 1157559255793827878) (lf 5436416017) (lf 5436416017)) (node (lf 1675405039931916340) (lf 9224110711864247484442) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 7674638256168252850316) (lf 1144026463994478627) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 16711622837) (lf 9150485882748046737466) (lf 16711622837) (lf 16711622837)) (node (lf 1108007568553951430) (lf 9224011622776840503304) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 13946306040904549089338) (lf 7748524314949199642662) (lf 13946306040904549089338) (lf 13946306040904549089338))) (node (node (lf 1302559) (lf 8043744270026546003992) (lf 1302559) (lf 1302559)) (node (lf 499745) (lf 9372026971011221946454) (lf 499745) (lf 499745)) (node (lf 6376087583) (lf 1125976880844029964) (lf 6376087583) (lf 6376087583)) (lf 3211535)) (node (node (lf 89462576903014139050622984) (lf 8043555122140730982430) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 57729796874309) (lf 1157562552583929868) (lf 57729796874309) (lf 57729796874309)) (node (lf 15503777959) (lf 7748326143371455447054) (lf 15503777959) (lf 15503777959)) (lf 3227973)))) (node (node (node (node (lf 1597573) (lf 3162451) (lf 1597573) (lf 1597573)) (node (lf 8560118009301034123400) (lf 8043681222930297585694) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 8560262142083443769480) (lf 107762944606230) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 9150666052579048063144) (lf 9076689875064563744782) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 42334217805837) (lf 107212852977692) (lf 42334217805837) (lf 42334217805837)) (node (lf 1387172460931514421) (lf 7600878309163263246382) (lf 1387172460931514421) (lf 1387172460931514421)) (node (lf 133605361377491) (lf 17248600134) (lf 133605361377491) (lf 133605361377491)) (node (lf 140204444672243) (lf 9224263834251578359834) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 47830836387863) (lf 6346391609265000529936) (lf 47830836387863) (lf 47830836387863)) (node (lf 4094124085) (lf 9371864833728054919240) (lf 4094124085) (lf 4094124085)) (node (lf 51133398278171) (lf 9224065665972369047560) (lf 51133398278171) (lf 51133398278171)) (node (lf 9445872513900345000124) (lf 127556637229126) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1319071) (lf 8043537106642709839900) (lf 1319071) (lf 1319071)) (node (lf 9445588753034933305504) (lf 725156514947497992) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 729169) (lf 7748380185467472363532) (lf 729169) (lf 729169)) (lf 3391773))) (node (node (node (lf 13221601413) (lf 3162467) (lf 13221601413) (lf 13221601413)) (node (lf 11611185293) (lf 7600842277067709333544) (lf 11611185293) (lf 11611185293)) (node (lf 1679437) (lf 1044923634571608090) (lf 1679437) (lf 1679437)) (node (lf 138554573095084) (lf 1107970178647539734) (lf 138554573095084) (lf 138554573095084))) (node (node (lf 43433863553039) (lf 918820090991108124) (lf 43433863553039) (lf 43433863553039)) (node (lf 65424633159703) (lf 9150666020136072118318) (lf 65424633159703) (lf 65424633159703)) (node (lf 134704470319301) (lf 1157559260223012968) (lf 134704470319301) (lf 134704470319301)) (node (lf 9372063017957162926262) (lf 7231871364596804927524) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 50029725442059) (lf 9371873810140984098832) (lf 50029725442059) (lf 50029725442059)) (node (lf 16980091061) (lf 9298276015816687157320) (lf 16980091061) (lf 16980091061)) (node (lf 9224371956933029675162) (lf 108860778528776) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 1056881)) (node (node (lf 125906229502117) (lf 8043618171436002656284) (lf 125906229502117) (lf 125906229502117)) (node (lf 117111747289221) (lf 1157552656710696968) (lf 117111747289221) (lf 117111747289221)) (node (lf 1777825) (lf 9002902897670079692812) (lf 1777825) (lf 1777825)) (lf 3457321))) (node (node (node (lf 9740205152083120300036) (lf 3506545) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 1450033) (lf 9371783751342576058408) (lf 1450033) (lf 1450033)) (node (lf 122609439662223) (lf 1098968479837356068) (lf 122609439662223) (lf 122609439662223)) (node (lf 16577880275) (lf 1099005860212703254) (lf 16577880275) (lf 16577880275))) (node (node (lf 9346855575561) (lf 981880382318559267) (lf 9346855575561) (lf 9346855575561)) (node (lf 3825639465) (lf 8043744286519220420662) (lf 3825639465) (lf 3825639465)) (node (lf 65427317907479) (lf 7305541231908302716936) (lf 65427317907479) (lf 65427317907479)) (node (lf 9445854497302006923448) (lf 115459727441956) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 981886983952629915) (lf 7379454317788934766616) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 17114325179) (lf 9372062995410194464846) (lf 17114325179) (lf 17114325179)) (node (lf 16980353243) (lf 78074720927756) (lf 16980353243) (lf 16980353243)) (lf 3350935)) (node (node (lf 127005875364007) (lf 9372026939125384740892) (lf 127005875364007) (lf 127005875364007)) (node (lf 118210990497927) (lf 891801246301208588) (lf 118210990497927) (lf 118210990497927)) (node (lf 15638241445) (lf 693632409685639182) (lf 15638241445) (lf 15638241445)) (lf 3473719))) (node (node (node (lf 6198790635083801870468) (lf 3219847) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 11879686289) (lf 9150566937645734903848) (lf 11879686289) (lf 11879686289)) (node (lf 16174948559) (lf 1157533969039278148) (lf 16174948559) (lf 16174948559)) (node (lf 136905641074869) (lf 8560036932408750424090) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 12147990681) (lf 981902372551442467) (lf 12147990681) (lf 12147990681)) (node (lf 1531963) (lf 7896134307331279798330) (lf 1531963) (lf 1531963)) (node (lf 8120901717) (lf 882780298318888968) (lf 8120901717) (lf 8120901717)) (node (lf 138005018534075) (lf 127554489745446) (lf 138005018534075) (lf 138005018534075))) (node (node (lf 34636696870927) (lf 6198817663272125448220) (lf 34636696870927) (lf 34636696870927)) (node (lf 96718788214909369626001440) (lf 9150666044325327929434) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 6375989279) (lf 7305604284502109274124) (lf 6375989279) (lf 6375989279)) (lf 3440913)) (node (node (lf 97318121824421) (lf 6862999530218191224862) (lf 97318121824421) (lf 97318121824421)) (node (lf 99135754527527676485877768) (lf 738678859104550926) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 66528037642281) (lf 9076491716680959082510) (lf 66528037642281) (lf 66528037642281)) (lf 3162439)))) (node (node (node (node (lf 872488965) (lf 3293523) (lf 872488965) (lf 872488965)) (node (lf 12483674284) (lf 8855364983772758523934) (lf 12483674284) (lf 12483674284)) (node (lf 5302231051) (lf 1318934) (lf 5302231051) (lf 5302231051)) (node (lf 9150666052578913616040) (lf 135249460641806) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 112710479126669) (lf 711647908310794256) (lf 112710479126669) (lf 112710479126669)) (node (lf 16443187381) (lf 7600959373956556062766) (lf 16443187381) (lf 16443187381)) (node (lf 1744981) (lf 1126008769299300422) (lf 1744981) (lf 1744981)) (node (lf 140204444672215) (lf 9076743924857162055706) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 1252047979033116695) (lf 8043492064049366286352) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 4094074925) (lf 9371900862525073948744) (lf 4094074925) (lf 4094074925)) (node (lf 67626341195803) (lf 7748371176069194350600) (lf 67626341195803) (lf 67626341195803)) (node (lf 14093889002893308837950) (lf 9003056058540317540434) (lf 14093889002893308837950) (lf 14093889002893308837950))) (node (node (lf 303139) (lf 6862972507520915324956) (lf 303139) (lf 303139)) (node (lf 1613893) (lf 88519813021704) (lf 1613893) (lf 1613893)) (node (lf 106390194915959185433296928) (lf 9076545758776975998988) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3359007))) (node (node (node (lf 9597689991) (lf 3309923) (lf 9597689991) (lf 9597689991)) (node (lf 1417357) (lf 9297942731852075089960) (lf 1417357) (lf 1417357)) (node (lf 121509793800333) (lf 1125988427864424474) (lf 121509793800333) (lf 121509793800333)) (node (lf 1974385) (lf 11006148630) (lf 1974385) (lf 1974385))) (node (node (lf 87420906365063) (lf 878304192522305566) (lf 87420906365063) (lf 87420906365063)) (node (lf 16577405111) (lf 9371846808334429126708) (lf 16577405111) (lf 16577405111)) (node (lf 16443449557) (lf 16778215457) (lf 16443449557) (lf 16443449557)) (node (lf 66528440393817) (lf 91270471270436) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 50031738740763) (lf 9372080975723843518480) (lf 50031738740763) (lf 50031738740763)) (node (lf 4228341807) (lf 9372026965513663807564) (lf 4228341807) (lf 4228341807)) (node (lf 6241869909) (lf 9076743914961557405704) (lf 6241869909) (lf 6241869909)) (lf 2105585)) (node (node (lf 1026919682362613892) (lf 9371783744745506291740) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 8412670170696942895236) (lf 1157559253780561928) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 876579) (lf 115458116829196) (lf 876579) (lf 876579)) (lf 3506477))) (node (node (node (lf 110510650499207) (lf 3211639) (lf 110510650499207) (lf 110510650499207)) (node (lf 7583703087) (lf 9371846801737359360040) (lf 7583703087) (lf 7583703087)) (node (lf 999913480378695822) (lf 1157562554194542628) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 1990867) (lf 6125057707475405668378) (lf 1990867) (lf 1990867))) (node (node (lf 82209907356971112272592904) (lf 1144014369366392867) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 8120639529) (lf 9371909859828724056118) (lf 8120639529) (lf 8120639529)) (node (lf 122609976631495) (lf 9076428662987640897544) (lf 122609976631495) (lf 122609976631495)) (node (lf 69827377979483) (lf 135250937036836) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 33537051025421) (lf 9371765728147973521432) (lf 33537051025421) (lf 33537051025421)) (node (lf 12819226783) (lf 9371927890719907987540) (lf 12819226783) (lf 12819226783)) (node (lf 14832803997) (lf 747674506507763724) (lf 14832803997) (lf 14832803997)) (lf 3514795)) (node (node (lf 1035923583082487942) (lf 6862945487022662680606) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 7896134315035445444742) (lf 945832896219463692) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16443547845) (lf 891790796242731022) (lf 16443547845) (lf 16443547845)) (lf 3408193))) (node (node (node (lf 7379454317793767399556) (lf 3391869) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 12550856885) (lf 9298239969427482083368) (lf 12550856885) (lf 12550856885)) (node (lf 14027432081) (lf 13154656324) (lf 14027432081) (lf 14027432081)) (node (lf 9298276040563618382004) (lf 9224119719063502241818) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 14295670937) (lf 1135026961187029027) (lf 14295670937) (lf 14295670937)) (node (lf 1414197357364871227) (lf 9150548933142830039098) (lf 1414197357364871227) (lf 1414197357364871227)) (node (lf 8120901657) (lf 9126985736) (lf 8120901657) (lf 8120901657)) (node (lf 1135045111048782010) (lf 137450094542886) (lf 1135045111048782010) (lf 1135045111048782010))) (node (node (lf 86441664369572614550798358) (lf 6862900449926877265948) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 1564833) (lf 9372063002007264231514) (lf 1564833) (lf 1564833)) (node (lf 17114587355) (lf 9076491715581447454732) (lf 17114587355) (lf 17114587355)) (lf 3211543)) (node (node (lf 128104984289447) (lf 8043600158137004769310) (lf 128104984289447) (lf 128104984289447)) (node (lf 128106595147973) (lf 882794047180668942) (lf 128106595147973) (lf 128106595147973)) (node (lf 1621357445551554600) (lf 7748371179367729233934) (lf 1621357445551554600) (lf 1621357445551554600)) (lf 3342663)))) (node (node (node (node (lf 4630618117) (lf 3318163) (lf 4630618117) (lf 4630618117)) (node (lf 1417261) (lf 8855419026968287068190) (lf 1417261) (lf 1417261)) (node (lf 7181393999) (lf 137449758998550) (lf 7181393999) (lf 7181393999)) (node (lf 16980517069) (lf 738675003700232214) (lf 16980517069) (lf 16980517069))) (node (node (lf 918820095555379332) (lf 918813493921341456) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 1482917) (lf 8855364992568851546158) (lf 1482917) (lf 1482917)) (node (lf 64327672045637) (lf 14094180434) (lf 64327672045637) (lf 64327672045637)) (node (lf 140204310323415) (lf 9076843004048964386842) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 84628054252200188107210760) (lf 9371765723749927010320) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 8389107757) (lf 9298122893429356281928) (lf 8389107757) (lf 8389107757)) (node (lf 8255135771) (lf 7231871349203642138632) (lf 8255135771) (lf 8255135771)) (node (lf 1153061709118619838) (lf 137455329034356) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 10773132750418941878306) (lf 6863008536317934354460) (lf 10773132750418941878306) (lf 10773132750418941878306)) (node (lf 1459212463857270853) (lf 1157516372826439688) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 2105567) (lf 8560172032700990390284) (lf 2105567) (lf 2105567)) (lf 3326245))) (node (node (node (lf 13355835527) (lf 3309929) (lf 13355835527) (lf 13355835527)) (node (lf 1360121175547961382) (lf 8855256902879259574312) (lf 1360121175547961382) (lf 1360121175547961382)) (node (lf 1695823) (lf 882795691481792545) (lf 1695823) (lf 1695823)) (node (lf 13577380161131920359472) (lf 13153894422) (lf 13577380161131920359472) (lf 13577380161131920359472))) (node (node (lf 96217938911367) (lf 981891931754414110) (lf 96217938911367) (lf 96217938911367)) (node (lf 16577388711) (lf 9372062981116543303732) (lf 16577388711) (lf 16577388711)) (node (lf 1761367) (lf 1157562559563251828) (lf 1761367) (lf 1761367)) (node (lf 113643749955258445145505848) (lf 7305793448880598712356) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 10404369013426366930954) (lf 7526974227183351070744) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 4228309023) (lf 8855401038958056620110) (lf 4228309023) (lf 4228309023)) (node (lf 6241820749) (lf 137448081276936) (lf 6241820749) (lf 6241820749)) (lf 3219847)) (node (node (lf 10846928735012546469922) (lf 8043708243428550230044) (lf 10846928735012546469922) (lf 10846928735012546469922)) (node (lf 1468220762757857351) (lf 1157503178955145228) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 1876163) (lf 9003056020057410568204) (lf 1876163) (lf 1876163)) (lf 3440943))) (node (node (node (lf 92918464454789) (lf 3342711) (lf 92918464454789) (lf 92918464454789)) (node (lf 3288670225) (lf 8855364989270316662824) (lf 3288670225) (lf 3288670225)) (node (lf 5436465169) (lf 1044926383820439590) (lf 5436465169) (lf 5436465169)) (node (lf 66528305913909) (lf 8560027925209495666714) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 79724190736521) (lf 981894675969933347) (lf 79724190736521) (lf 79724190736521)) (node (lf 12416639129) (lf 9372062982216054931510) (lf 12416639129) (lf 12416639129)) (node (lf 999917878962176198) (lf 7305550239107557474312) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 69827243630651) (lf 7748515307749944885286) (lf 69827243630651) (lf 69827243630651))) (node (node (lf 10537361549) (lf 9371846792941266337816) (lf 10537361549) (lf 10537361549)) (node (lf 516153) (lf 9150566962934502342742) (lf 516153) (lf 516153)) (node (lf 1826911) (lf 1044912086343401484) (lf 1826911) (lf 1826911)) (lf 3211529)) (node (node (lf 22542605918217) (lf 8855193846986918133790) (lf 22542605918217) (lf 22542605918217)) (node (lf 1646665) (lf 10805673996) (lf 1646665) (lf 1646665)) (node (lf 15638257863) (lf 6051225688587089690638) (lf 15638257863) (lf 15638257863)) (lf 3522881))) (node (node (node (lf 1812062219) (lf 3506557) (lf 1812062219) (lf 1812062219)) (node (lf 12483739828) (lf 9372080988917983051816) (lf 12483739828) (lf 12483739828)) (node (lf 50033618231379) (lf 1157560357318737988) (lf 50033618231379) (lf 50033618231379)) (node (lf 2023543) (lf 107762474844186) (lf 2023543) (lf 2023543))) (node (node (lf 14295670917) (lf 1144052852273938467) (lf 14295670917) (lf 14295670917)) (node (lf 1564859) (lf 9150566947541339553850) (lf 1564859) (lf 1564859)) (node (lf 14564384921) (lf 6125012661583527231496) (lf 14564384921) (lf 14564384921)) (node (lf 68727732084797) (lf 115461874925636) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 999903581619609754) (lf 7822131141761518780444) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 1548449) (lf 9372081032898448162936) (lf 1548449) (lf 1548449)) (node (lf 14967038111) (lf 7305649320498383061004) (lf 14967038111) (lf 14967038111)) (lf 3408153)) (node (node (lf 128104984289445) (lf 7822257243650597011486) (lf 128104984289445) (lf 128104984289445)) (node (lf 128107668906183) (lf 1157552657113350158) (lf 128107668906183) (lf 128107668906183)) (node (lf 128108608430249) (lf 7305793436785970806798) (lf 128108608430249) (lf 128108608430249)) (lf 3162443))))) (node (node (node (node (node (lf 286731) (lf 3391821) (lf 286731) (lf 286731)) (node (lf 8560118009301034123428) (lf 9297996769550045495326) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 7969930299079227113608) (lf 141297579147286) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 132506789159081) (lf 9076680867865308987406) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 24740957921293) (lf 3506559) (lf 24740957921293) (lf 24740957921293)) (node (lf 1482805) (lf 9372062976718496792620) (lf 1482805) (lf 1482805)) (node (lf 120410953392339) (lf 1044943976006484038) (lf 120410953392339) (lf 120410953392339)) (node (lf 1684415537923154006) (lf 108861986488346) (lf 1684415537923154006) (lf 1684415537923154006))) (node (node (lf 116560313417860) (lf 6198808649475800924176) (lf 116560313417860) (lf 116560313417860)) (node (lf 16845856923) (lf 9372026955618059157562) (lf 16845856923) (lf 16845856923)) (node (lf 14564270233) (lf 84671522357256) (lf 14564270233) (lf 14564270233)) (node (lf 14020102025498824769596) (lf 137452107808836) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 270365) (lf 9297870667660967264284) (lf 270365) (lf 270365)) (node (lf 1450145) (lf 134151224172660) (lf 1450145) (lf 1450145)) (node (lf 778329) (lf 9224110704167666089996) (lf 778329) (lf 778329)) (lf 3244315))) (node (node (node (lf 13221568645) (lf 3490145) (lf 13221568645) (lf 13221568645)) (node (lf 11879686285) (lf 9372062969021915398174) (lf 11879686285) (lf 11879686285)) (node (lf 1486246156383649802) (lf 891801247240732698) (lf 1486246156383649802) (lf 1486246156383649802)) (node (lf 15369609389) (lf 1044919782924828694) (lf 15369609389) (lf 15369609389))) (node (node (lf 25839664226315) (lf 878288799225069596) (lf 25839664226315) (lf 25839664226315)) (node (lf 1499191) (lf 9150548926545760272430) (lf 1499191) (lf 1499191)) (node (lf 14564368595) (lf 1126015366369067090) (lf 14564368595) (lf 14564368595)) (node (lf 9372063017957968363702) (lf 9076897047244492931098) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 17044376608779) (lf 9371846788543219826704) (lf 17044376608779) (lf 17044376608779)) (node (lf 16980091067) (lf 9371927884122838220872) (lf 16980091067) (lf 16980091067)) (node (lf 138003407855771) (lf 107761266884616) (lf 138003407855771) (lf 138003407855771)) (lf 1056895)) (node (node (lf 95119098552453) (lf 7527109337371195686940) (lf 95119098552453) (lf 95119098552453)) (node (lf 117111747322053) (lf 945844441561317384) (lf 117111747322053) (lf 117111747322053)) (node (lf 1810593) (lf 7748524300655548481548) (lf 1810593) (lf 1810593)) (lf 3326247))) (node (node (node (lf 40133852274697) (lf 3441009) (lf 40133852274697) (lf 40133852274697)) (node (lf 11745419407) (lf 8855274917277769089064) (lf 11745419407) (lf 11745419407)) (node (lf 6375989263) (lf 1044925284308811812) (lf 6375989263) (lf 6375989263)) (node (lf 16443662547) (lf 1107994367903711254) (lf 16443662547) (lf 16443662547))) (node (node (lf 927837191354318991) (lf 981891932693938220) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 3825655849) (lf 9371846809433940754486) (lf 3825655849) (lf 3825655849)) (node (lf 47834326425623) (lf 6051162634893771505672) (lf 47834326425623) (lf 47834326425623)) (node (lf 9445854497302812360920) (lf 7748524313849688014884) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 120409073901723) (lf 7895918115857467949080) (lf 120409073901723) (lf 120409073901723)) (node (lf 12819325111) (lf 9371927887421373104206) (lf 12819325111) (lf 12819325111)) (node (lf 8389369885) (lf 7231763265011608305676) (lf 8389369885) (lf 8389369885)) (lf 3293443)) (node (node (lf 96218610196615) (lf 9150566931048665137180) (lf 96218610196615) (lf 96218610196615)) (node (lf 127007486189767) (lf 1157516373094875148) (lf 127007486189767) (lf 127007486189767)) (node (lf 1908965) (lf 137448349712396) (lf 1908965) (lf 1908965)) (lf 3359031))) (node (node (node (lf 110511187435657) (lf 3506553) (lf 110511187435657) (lf 110511187435657)) (node (lf 11879702673) (lf 9150548923247225389096) (lf 11879702673) (lf 11879702673)) (node (lf 7583965201) (lf 891820483057057825) (lf 7583965201) (lf 7583965201)) (node (lf 139104664576181) (lf 7231871359099246788634) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 7674638256168252850312) (lf 963883575726948387) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 12416524441) (lf 9298059835337991585850) (lf 12416524441) (lf 12416524441)) (node (lf 5973401685) (lf 693629111150755848) (lf 5973401685) (lf 5973401685)) (node (lf 140204713140467) (lf 108862791794726) (lf 140204713140467) (lf 140204713140467))) (node (node (lf 17044242358287) (lf 9372026936926361485336) (lf 17044242358287) (lf 17044242358287)) (node (lf 466993) (lf 9298276023513268551766) (lf 466993) (lf 466993)) (node (lf 6376054863) (lf 6051225687487578062860) (lf 6376054863) (lf 6376054863)) (lf 3293455)) (node (node (lf 89464347826477860678582308) (lf 6862972508620426952734) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 57729259970569) (lf 141296773808142) (lf 57729259970569) (lf 57729259970569)) (node (lf 1108013067185733798) (lf 8559982882616152113166) (lf 1108013067185733798) (lf 1108013067185733798)) (lf 3260741)))) (node (node (node (node (lf 1597575) (lf 3195219) (lf 1597575) (lf 1597575)) (node (lf 8560118009301034107016) (lf 9150485867354883948574) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 8560262142083443753096) (lf 141300532297750) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 8855486620552901755048) (lf 115458251046926) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 81000834017446539126980612) (lf 112163272884259) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1387172460663054372) (lf 7896026214343152943150) (lf 1387172460663054372) (lf 1387172460663054372)) (node (lf 1089988771796639938) (lf 1157559257941311558) (lf 1089988771796639938) (lf 1089988771796639938)) (node (lf 136905775538391) (lf 8560235090792355086362) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 47832447000599) (lf 6862900443329807499280) (lf 47832447000599) (lf 47832447000599)) (node (lf 4094124077) (lf 8855365006862502707272) (lf 4094124077) (lf 4094124077)) (node (lf 67626206978075) (lf 6125057697579801018376) (lf 67626206978075) (lf 67626206978075)) (node (lf 2089087) (lf 9003056051943247773766) (lf 2089087) (lf 2089087))) (node (node (lf 1319069) (lf 6862963500321660567580) (lf 1319069) (lf 1319069)) (node (lf 1614019) (lf 630578723279699976) (lf 1614019) (lf 1614019)) (node (lf 1056857) (lf 8560036924712169029644) (lf 1056857) (lf 1056857)) (lf 3440925))) (node (node (node (lf 1351813) (lf 3195235) (lf 1351813) (lf 1351813)) (node (lf 1417381) (lf 7895990182247599030312) (lf 1417381) (lf 1417381)) (node (lf 5167947789) (lf 1157552657918656538) (lf 5167947789) (lf 5167947789)) (node (lf 131956697825452) (lf 1125984577425457174) (lf 131956697825452) (lf 131956697825452))) (node (node (lf 43433863667727) (lf 981870486713819164) (lf 43433863667727) (lf 43433863667727)) (node (lf 11437260579666835849238) (lf 9372080992216517935150) (lf 11437260579666835849238) (lf 11437260579666835849238)) (node (lf 14295916741) (lf 1157560359734657128) (lf 14295916741) (lf 14295916741)) (node (lf 9372058511608756486326) (lf 7305658340891777351716) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 50031738724379) (lf 9371900831738748370960) (lf 50031738724379) (lf 50031738724379)) (node (lf 12684992669) (lf 9372062992111659581512) (lf 12684992669) (lf 12684992669)) (node (lf 1126021967399051418) (lf 9076689871766028861448) (lf 1126021967399051418) (lf 1126021967399051418)) (lf 2105599)) (node (node (lf 810742502202318980) (lf 8855274910680699322396) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 8412670172896167502018) (lf 10805641224) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 2105553) (lf 9076689873965052117004) (lf 2105553) (lf 2105553)) (lf 3375405))) (node (node (node (lf 9740205152083657170948) (lf 3539313) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 3288719405) (lf 7600959370658021179432) (lf 3288719405) (lf 3288719405)) (node (lf 122059751022790) (lf 1157559255659610148) (lf 122059751022790) (lf 122059751022790)) (node (lf 2023667) (lf 1108013059601661974) (lf 2023667) (lf 2023667))) (node (node (lf 26939175854093) (lf 981883680853491747) (lf 26939175854093) (lf 26939175854093)) (node (lf 3825639449) (lf 8855401025763917086774) (lf 3825639449) (lf 3825639449)) (node (lf 65426780905495) (lf 7748263089678137262088) (lf 65426780905495) (lf 65426780905495)) (node (lf 9445854496202495295672) (lf 9224317882944665042980) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 119859250954395) (lf 7527028270378879615000) (lf 119859250954395) (lf 119859250954395)) (node (lf 12819292335) (lf 9372081009808703979598) (lf 12819292335) (lf 12819292335)) (node (lf 14832853149) (lf 9002650696090946486284) (lf 14832853149) (lf 14832853149)) (lf 3416479)) (node (node (lf 127005875298439) (lf 9372062967922403770396) (lf 127005875298439) (lf 127005875298439)) (node (lf 127008023109831) (lf 891789700690919436) (lf 127008023109831) (lf 127008023109831)) (node (lf 2007269) (lf 738668406630432782) (lf 2007269) (lf 2007269)) (lf 3391803))) (node (node (node (lf 7379382255801213173892) (lf 3244411) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 11879653521) (lf 9298140890235679752232) (lf 11879653521) (lf 11879653521)) (node (lf 14027448465) (lf 945863684692525124) (lf 14027448465) (lf 14027448465)) (node (lf 139104664330421) (lf 91269800181786) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 14295474329) (lf 981902379597906006) (lf 14295474329) (lf 14295474329)) (node (lf 67624059232283) (lf 8043708259921224646714) (lf 67624059232283) (lf 67624059232283)) (node (lf 5973385241) (lf 891787497707847688) (lf 5973385241) (lf 5973385241)) (node (lf 1144052860663513306) (lf 9003056034351061729318) (lf 1144052860663513306) (lf 1144052860663513306))) (node (node (lf 52228882915343) (lf 6346391615862070296604) (lf 52228882915343) (lf 52228882915343)) (node (lf 1564861) (lf 9298239996915272777818) (lf 1564861) (lf 1564861)) (node (lf 8523603999) (lf 8559982881516640485388) (lf 8523603999) (lf 8523603999)) (lf 3457297)) (node (node (lf 101716168335525) (lf 8043591150937750011934) (lf 101716168335525) (lf 101716168335525)) (node (lf 99135754527527676485861384) (lf 738668412871671822) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 62129453998121) (lf 9224065669270903930894) (lf 62129453998121) (lf 62129453998121)) (lf 3211591)))) (node (node (node (node (lf 2483101701) (lf 3342675) (lf 2483101701) (lf 2483101701)) (node (lf 1425580) (lf 9150512888952648220702) (lf 1425580) (lf 1425580)) (node (lf 7181393997) (lf 2105366) (lf 7181393997) (lf 7181393997)) (node (lf 1007723) (lf 137448483930126) (lf 1007723) (lf 1007723))) (node (node (lf 112711552868493) (lf 774698303698001936) (lf 112711552868493) (lf 112711552868493)) (node (lf 12685058213) (lf 8855337970971087274030) (lf 12685058213) (lf 12685058213)) (node (lf 64327403610195) (lf 1157562556476244038) (lf 64327403610195) (lf 64327403610195)) (node (lf 140204444672183) (lf 9224317877447106904090) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 1253401) (lf 7895963147455695224848) (lf 1253401) (lf 1253401)) (node (lf 4094074909) (lf 8043744296414825070664) (lf 4094074909) (lf 4094074909)) (node (lf 8255135827) (lf 90169080578056) (lf 8255135827) (lf 8255135827)) (node (lf 140204578889951) (lf 135254024044626) (lf 140204578889951) (lf 140204578889951))) (node (node (lf 319523) (lf 8043564128240474112028) (lf 319523) (lf 319523)) (node (lf 46734412161093) (lf 141296371154952) (lf 46734412161093) (lf 46734412161093)) (node (lf 1827037) (lf 9224119711366920847372) (lf 1827037) (lf 1827037)) (lf 3178789))) (node (node (node (lf 11208302727) (lf 3342691) (lf 11208302727) (lf 11208302727)) (node (lf 11611185293) (lf 8855247895680004816936) (lf 11611185293) (lf 11611185293)) (node (lf 13758931085) (lf 747687700647411745) (lf 13758931085) (lf 13758931085)) (node (lf 1657395039200673840) (lf 1107975676205760534) (lf 1657395039200673840) (lf 1657395039200673840))) (node (node (lf 96216999387271) (lf 927828389891694622) (lf 96216999387271) (lf 96216999387271)) (node (lf 135802102669479) (lf 9371864822732938641460) (lf 135802102669479) (lf 135802102669479)) (node (lf 14832804037) (lf 16778535034) (lf 14832804037) (lf 14832804037)) (node (lf 66528440393785) (lf 9002758795676143108132) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 50031738707979) (lf 5829873772398985314328) (lf 50031738707979) (lf 50031738707979)) (node (lf 4228341791) (lf 9372062994310682837068) (lf 4228341791) (lf 4228341791)) (node (lf 6241869901) (lf 127552476479496) (lf 6241869901) (lf 6241869901)) (lf 3162371)) (node (node (lf 1026919682631049348) (lf 8043681221830785957916) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 8412670172895966150788) (lf 1107974028146950152) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 23757406242) (lf 9002956940865608237068) (lf 23757406242) (lf 23757406242)) (lf 3522861))) (node (node (node (lf 92919001325703) (lf 3252619) (lf 92919001325703) (lf 92919001325703)) (node (lf 3288703017) (lf 7822338313941447966760) (lf 3288703017) (lf 3288703017)) (node (lf 1712209) (lf 1157532867514368038) (lf 1712209) (lf 1712209)) (node (lf 2007157) (lf 7231862351899992031258) (lf 2007157) (lf 2007157))) (node (node (lf 82209907429036952849072140) (lf 1144021519950659638) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 8120639513) (lf 9371927874227233570870) (lf 8120639513) (lf 8120639513)) (node (lf 135804653068499) (lf 9224002615577585745928) (lf 135804653068499) (lf 135804653068499)) (node (lf 69827377979451) (lf 137449960325156) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 51129237069837) (lf 8043618169236979400728) (lf 51129237069837) (lf 51129237069837)) (node (lf 17114325167) (lf 9372026969911710318676) (lf 17114325167) (lf 17114325167)) (node (lf 16980353229) (lf 882782497342144524) (lf 16980353229) (lf 16980353229)) (lf 3547567)) (node (node (lf 1035927981128999046) (lf 7379454321087469649950) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 8486430125394151096454) (lf 1157540562351046668) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16443547813) (lf 9529638926) (lf 16443547813) (lf 16443547813)) (lf 3440961))) (node (node (node (lf 1006739467) (lf 3416479) (lf 1006739467) (lf 1006739467)) (node (lf 16308953269) (lf 9372026945722454507560) (lf 16308953269) (lf 16308953269)) (node (lf 14027399313) (lf 17248583748) (lf 14027399313) (lf 14027399313)) (node (lf 9150688575524852891828) (lf 7305793443383040573466) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 12147990661) (lf 1144034160575987747) (lf 12147990661) (lf 12147990661)) (node (lf 1548475) (lf 9298122885732774887482) (lf 1548475) (lf 1548475)) (node (lf 14564384981) (lf 1107960283042856968) (lf 14564384981) (lf 14564384981)) (node (lf 1144052310303523002) (lf 7748524331441874059332) (lf 1144052310303523002) (lf 1144052310303523002))) (node (node (lf 86441664369572614550765582) (lf 7379409283991684235292) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 2105535) (lf 9298276037806919712880) (lf 2105535) (lf 2105535)) (node (lf 14967070879) (lf 9224065668171392303116) (lf 14967070879) (lf 14967070879)) (lf 3277079)) (node (node (lf 101716168335497) (lf 7379535385880762466334) (lf 101716168335497) (lf 101716168335497)) (node (lf 110514274869385) (lf 1157532865903755278) (lf 110514274869385) (lf 110514274869385)) (node (lf 1621361843598065704) (lf 90169483231246) (lf 1621361843598065704) (lf 1621361843598065704)) (lf 3408201)))) (node (node (node (node (lf 4630814725) (lf 3375457) (lf 4630814725) (lf 4630814725)) (node (lf 11068316686594672459788) (lf 9150566932148176764958) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 6107553803) (lf 738678859909857306) (lf 6107553803) (lf 6107553803)) (node (lf 16980517037) (lf 747682203089190934) (lf 16980517037) (lf 16980517037))) (node (node (lf 918828891648401540) (lf 927820693310300176) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 16443154597) (lf 9150512897748741242926) (lf 16443154597) (lf 16443154597)) (node (lf 12544200349672429731908) (lf 17248698450) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 140204310323383) (lf 9224416956638909235226) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 10330573028833030774792) (lf 8043618164838932889616) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 8389107741) (lf 9371909869724328706120) (lf 8389107741) (lf 8389107741)) (node (lf 138003542139091) (lf 91268592222216) (lf 138003542139091) (lf 138003542139091)) (node (lf 9445881521099733975230) (lf 137455463252086) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 10773096719422698307588) (lf 7896026204447548293148) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 11953868503918762827780) (lf 882794046778015752) (lf 11953868503918762827780) (lf 11953868503918762827780)) (node (lf 1826977) (lf 107761535320076) (lf 1826977) (lf 1826977)) (lf 3162407))) (node (node (node (lf 13356032135) (lf 3342697) (lf 13356032135) (lf 13356032135)) (node (lf 1360121175547961358) (lf 9150404808059149271080) (lf 1360121175547961358) (lf 1360121175547961358)) (node (lf 5436465223) (lf 882795697723179044) (lf 5436465223) (lf 5436465223)) (node (lf 16175145137) (lf 1098986069003108374) (lf 16175145137) (lf 16175145137))) (node (node (lf 113810124955783) (lf 981877083783626787) (lf 113810124955783) (lf 113810124955783)) (node (lf 135802505322663) (lf 9372080995515052818484) (lf 135802505322663) (lf 135802505322663)) (node (lf 48934106587159) (lf 1157562559697469558) (lf 48934106587159) (lf 48934106587159)) (node (lf 113643749955257345633878072) (lf 8560172045895129923620) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 10404369013426501148682) (lf 7895909108658213191704) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 8523341879) (lf 9150548944137946316878) (lf 8523341879) (lf 8523341879)) (node (lf 8389369941) (lf 639588114377064460) (lf 8389369941) (lf 8389369941)) (lf 3227907)) (node (node (lf 1324083581899038754) (lf 8043735265026314502172) (lf 1324083581899038754) (lf 1324083581899038754)) (node (lf 179225630408775) (lf 725164211797442572) (lf 179225630408775) (lf 179225630408775)) (node (lf 1990887) (lf 9076842996352382992396) (lf 1990887) (lf 1990887)) (lf 3457327))) (node (node (node (lf 110510650499205) (lf 3408249) (lf 110510650499205) (lf 110510650499205)) (node (lf 7583703081) (lf 9150512894450206359592) (lf 7583703081) (lf 7583703081)) (node (lf 7583965261) (lf 1157552658723962918) (lf 7583965261) (lf 7583965261)) (node (lf 68727329169461) (lf 90170288537626) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 97316511015049) (lf 981894683016511560) (lf 97316511015049) (lf 97316511015049)) (node (lf 16711622839) (lf 9372080996614564446262) (lf 16711622839) (lf 16711622839)) (node (lf 1108007568621101266) (lf 7748272096877392019464) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 69827243499579) (lf 8560172046994641551398) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 12684861581) (lf 8043699234030272217112) (lf 12684861581) (lf 12684861581)) (node (lf 516145) (lf 9298140915524447191126) (lf 516145) (lf 516145)) (node (lf 6376087639) (lf 9395421196) (lf 6376087639) (lf 6376087639)) (lf 3293449)) (node (node (lf 57727112241189) (lf 9150341752166807830558) (lf 57727112241189) (lf 57727112241189)) (node (lf 57729259987013) (lf 17248124940) (lf 57729259987013) (lf 57729259987013)) (node (lf 15638257831) (lf 6125012664882062114830) (lf 15638257831) (lf 15638257831)) (lf 3547567))) (node (node (node (lf 122891) (lf 3539325) (lf 122891) (lf 122891)) (node (lf 133053390700724) (lf 8043618180232095678508) (lf 133053390700724) (lf 133053390700724)) (node (lf 1522266157846528083) (lf 1126007669787672644) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 69827109511255) (lf 9076680874462378754074) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 98966516727940) (lf 1144052856904466556) (lf 98966516727940) (lf 98966516727940)) (node (lf 16845889723) (lf 9298140900131284402234) (lf 16845889723) (lf 16845889723)) (node (lf 14564368585) (lf 7231817306008113594376) (lf 14564368585) (lf 14564368585)) (node (lf 14020102025499227619420) (lf 9224317900536851087428) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 8191210140627843104910) (lf 7895918118056491204636) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 2105533) (lf 88520082333708) (lf 2105533) (lf 2105533)) (node (lf 17114587343) (lf 7748371178268217606156) (lf 17114587343) (lf 17114587343)) (lf 3424537)) (node (node (lf 101716168319113) (lf 7896044219945569435678) (lf 101716168319113) (lf 101716168319113)) (node (lf 128106595147913) (lf 17248141326) (lf 128106595147913) (lf 128106595147913)) (node (lf 136904835899561) (lf 7748515294555805351950) (lf 136904835899561) (lf 136904835899561)) (lf 3195211))))) (node (node (node (node (node (lf 141839281766404) (lf 3457357) (lf 141839281766404) (lf 141839281766404)) (node (lf 8560081976655523119240) (lf 9371783745845017919518) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 8560226109437932765320) (lf 90170758299670) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 136904835670185) (lf 9224254820455253835790) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 42333143965709) (lf 3539327) (lf 42333143965709) (lf 42333143965709)) (node (lf 1387141674337476644) (lf 9372080991117006307372) (lf 1387141674337476644) (lf 1387141674337476644)) (node (lf 133605092925651) (lf 1157552660871446598) (lf 133605092925651) (lf 133605092925651)) (node (lf 1684415537923153974) (lf 9002902905366661087258) (lf 1684415537923153974) (lf 1684415537923153974))) (node (node (lf 954862087519273092) (lf 6862891436130552741904) (lf 954862087519273092) (lf 954862087519273092)) (node (lf 16845856923) (lf 9298276008120105762874) (lf 16845856923) (lf 16845856923)) (node (lf 16711884953) (lf 9002704737087451774984) (lf 16711884953) (lf 16711884953)) (node (lf 16980599029) (lf 115462009143366) (lf 16980599029) (lf 16980599029))) (node (node (lf 270361) (lf 9371657643955939688476) (lf 270361) (lf 270361)) (node (lf 2105521) (lf 137449759055994) (lf 2105521) (lf 2105521)) (node (lf 761945) (lf 7231871351402665394188) (lf 761945) (lf 761945)) (lf 3277083))) (node (node (node (lf 1155205) (lf 3514795) (lf 1155205) (lf 1155205)) (node (lf 1450157) (lf 9372080983420424912926) (lf 1450157) (lf 1450157)) (node (lf 1486246157188956170) (lf 945844442769276954) (lf 1486246157188956170) (lf 1486246157188956170)) (node (lf 16980222125) (lf 10334978070) (lf 16980222125) (lf 16980222125))) (node (node (lf 25840603766799) (lf 774704900767768604) (lf 25840603766799) (lf 25840603766799)) (node (lf 65424767508519) (lf 9150566940944269787182) (lf 65424767508519) (lf 65424767508519)) (node (lf 121510330785989) (lf 1157562557281550418) (lf 121510330785989) (lf 121510330785989)) (node (lf 9372063017957968232630) (lf 9224470999834437779482) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 32437673631771) (lf 8855364976076177129488) (lf 32437673631771) (lf 32437673631771)) (node (lf 12685058221) (lf 9298239987019668127816) (lf 12685058221) (lf 12685058221)) (node (lf 1126021967399051474) (lf 9076680864566774104072) (lf 1126021967399051474) (lf 1126021967399051474)) (lf 1056893)) (node (node (lf 99517145063557) (lf 7600896313666168111132) (lf 99517145063557) (lf 99517145063557)) (node (lf 112713432342661) (lf 1157540562082611208) (lf 112713432342661) (lf 112713432342661)) (node (lf 1777873) (lf 8560181039900245147660) (lf 1777873) (lf 1777873)) (lf 3375401))) (node (node (node (lf 40134926016521) (lf 3457393) (lf 40134926016521) (lf 40134926016521)) (node (lf 12819226767) (lf 9150422822457658785832) (lf 12819226767) (lf 12819226767)) (node (lf 12322848423588720590862) (lf 1157552658589745188) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 2007283) (lf 14093533206) (lf 2007283) (lf 2007283))) (node (node (lf 927837191354310790) (lf 927837185984806947) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 3825655833) (lf 7896134305132256542774) (lf 3825655833) (lf 3825655833)) (node (lf 65426781003799) (lf 6124949611188743929864) (lf 65426781003799) (lf 65426781003799)) (node (lf 9445854497302812360888) (lf 108862657576996) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 102265185861787) (lf 8043492068447412797464) (lf 102265185861787) (lf 102265185861787)) (node (lf 12819325103) (lf 9150666037728258162766) (lf 12819325103) (lf 12819325103)) (node (lf 14832853205) (lf 7305550241306580729868) (lf 14832853205) (lf 14832853205)) (lf 3318163)) (node (node (lf 127005875314855) (lf 9298140883638609985564) (lf 127005875314855) (lf 127005875314855)) (node (lf 113812943986823) (lf 882794047046451212) (lf 113812943986823) (lf 113812943986823)) (node (lf 16443580645) (lf 9076897039547911536652) (lf 16443580645) (lf 16443580645)) (lf 3408183))) (node (node (node (lf 110512261177481) (lf 3539321) (lf 110512261177481) (lf 110512261177481)) (node (lf 16174686383) (lf 9298122875837170237480) (lf 16174686383) (lf 16174686383)) (node (lf 14027448525) (lf 891820489163980868) (lf 14027448525) (lf 14027448525)) (node (lf 139104933028053) (lf 7305658335394219212826) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 7674638256168252833928) (lf 981897974504865827) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 16711622825) (lf 9371846811632964010042) (lf 16711622825) (lf 16711622825)) (node (lf 8120901719) (lf 738665108095549448) (lf 8120901719) (lf 8120901719)) (node (lf 139105067032763) (lf 115459861659686) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 34636696870935) (lf 9372062965723380514840) (lf 34636696870935) (lf 34636696870935)) (node (lf 1056825) (lf 9372062999808240975958) (lf 1056825) (lf 1056825)) (node (lf 8523604055) (lf 6125012663782550487052) (lf 8523604055) (lf 8523604055)) (lf 3375377)) (node (node (lf 89464347790445215167578120) (lf 7379481342685233922078) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (node (lf 57729796874249) (lf 725164211931660302) (lf 57729796874249) (lf 57729796874249)) (node (lf 1908841) (lf 84671925010446) (lf 1908841) (lf 1908841)) (lf 3293509)))) (node (node (node (node (lf 13020217476) (lf 3227987) (lf 13020217476) (lf 13020217476)) (node (lf 12550791341) (lf 9371846796239801221150) (lf 12550791341) (lf 12550791341)) (node (lf 6107553869) (lf 141301337702422) (lf 6107553869) (lf 6107553869)) (node (lf 9150634525732254580904) (lf 127552879132686) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 95117487743109) (lf 119859854393379) (lf 95117487743109) (lf 95117487743109)) (node (lf 12416622757) (lf 9371765740242601426990) (lf 12416622757) (lf 12416622757)) (node (lf 1089990970819895490) (lf 1107994370789785670) (lf 1089990970819895490) (lf 1089990970819895490)) (node (lf 136905775538359) (lf 115459056353306) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 47832447049751) (lf 7526983229984559317008) (lf 47832447049751) (lf 47832447049751)) (node (lf 4094124061) (lf 9150512912042392404040) (lf 4094124061) (lf 4094124061)) (node (lf 6376087635) (lf 7231862342004387381256) (lf 6376087635) (lf 6376087635)) (node (lf 115457138711704186634616894) (lf 137452242026566) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 1319065) (lf 8043555121041219354652) (lf 1319065) (lf 1319065)) (node (lf 1630403) (lf 1157502079175065608) (lf 1630403) (lf 1630403)) (node (lf 1056849) (lf 91268860657676) (lf 1056849) (lf 1056849)) (lf 3473693))) (node (node (node (lf 1613957) (lf 3228003) (lf 1613957) (lf 1613957)) (node (lf 12684992653) (lf 8855220874082240544808) (lf 12684992653) (lf 12684992653)) (node (lf 12249052440094493409292) (lf 10805788698) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 138554572898476) (lf 747687700647411734) (lf 138554572898476) (lf 138554572898476))) (node (node (lf 9961593097067841052682) (lf 981891931620196380) (lf 9961593097067841052682) (lf 9961593097067841052682)) (node (lf 11437512784544570728486) (lf 9371765743541136310324) (lf 11437512784544570728486) (lf 11437512784544570728486)) (node (lf 16443416787) (lf 17248977012) (lf 16443416787) (lf 16443416787)) (node (lf 2039929) (lf 7748380198661611896868) (lf 2039929) (lf 2039929))) (node (node (lf 32437673615371) (lf 9372026932528314974224) (lf 32437673615371) (lf 32437673615371)) (node (lf 16980091037) (lf 9372081006510169096264) (lf 16980091037) (lf 16980091037)) (node (lf 1126020867820241050) (lf 9224263824355973709832) (lf 1126020867820241050) (lf 1126020867820241050)) (lf 2105597)) (node (node (lf 1026919682631073957) (lf 9150422815860589019164) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 7822338331541218279556) (lf 17248092168) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1712289) (lf 9224263826554996965388) (lf 1712289) (lf 1712289)) (lf 3391789))) (node (node (node (lf 84122371432583) (lf 3178869) (lf 84122371432583) (lf 84122371432583)) (node (lf 3288719401) (lf 7896107275837910876200) (lf 3288719401) (lf 3288719401)) (node (lf 999913480378695822) (lf 1157560355171254308) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 16846315731) (lf 16509747222) (lf 16846315731) (lf 16846315731))) (node (node (lf 44531361882121) (lf 981891933230809140) (lf 44531361882121) (lf 44531361882121)) (node (lf 8120639541) (lf 9150548930943806783542) (lf 8120639541) (lf 8120639541)) (node (lf 119311441748167) (lf 76974940848136) (lf 119311441748167) (lf 119311441748167)) (node (lf 2056315) (lf 127554355527716) (lf 2056315) (lf 2056315))) (node (node (lf 119859250970779) (lf 7895963151853741735960) (lf 119859250970779) (lf 119859250970779)) (node (lf 12819292319) (lf 9371909876321398472788) (lf 12819292319) (lf 12819292319)) (node (lf 14832804045) (lf 9076437672385918910476) (lf 14832804045) (lf 14832804045)) (lf 3449251)) (node (node (lf 819750800968704134) (lf 9372080982320913285148) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 118211393151111) (lf 945832893064945676) (lf 118211393151111) (lf 118211393151111)) (node (lf 1876165) (lf 747675606019391502) (lf 1876165) (lf 1876165)) (lf 3350935))) (node (node (node (lf 7379454313395251101828) (lf 3277179) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 16174686377) (lf 9371927866530652176424) (lf 16174686377) (lf 16174686377)) (node (lf 14027432137) (lf 1044942876494856260) (lf 14027432137) (lf 14027432137)) (node (lf 9298276040563618513108) (lf 9002758790178584969242) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 12147957893) (lf 1080983764853276707) (lf 12147957893) (lf 12147957893)) (node (lf 67624193450011) (lf 8043735281518988918842) (lf 67624193450011) (lf 67624193450011)) (node (lf 8120901705) (lf 945830694041600008) (lf 8120901705) (lf 8120901705)) (node (lf 1144052860663513274) (lf 134151559610406) (lf 1144052860663513274) (lf 1144052860663513274))) (node (node (lf 52231030431771) (lf 6641539521041959993372) (lf 52231030431771) (lf 52231030431771)) (node (lf 1564857) (lf 9372026973210245202010) (lf 1564857) (lf 1564857)) (node (lf 14967070935) (lf 84671790792716) (lf 14967070935) (lf 14967070935)) (lf 3490065)) (node (node (lf 92919941079177) (lf 6863008537417445982238) (lf 92919941079177) (lf 92919941079177)) (node (lf 114912455614661) (lf 1157515273717448718) (lf 114912455614661) (lf 114912455614661)) (node (lf 66527500509225) (lf 6125057700878335901710) (lf 66527500509225) (lf 66527500509225)) (lf 3260743)))) (node (node (node (node (lf 4630585349) (lf 3391829) (lf 4630585349) (lf 4630585349)) (node (lf 1523884) (lf 8043735266125826129950) (lf 1523884) (lf 1523884)) (node (lf 6107537419) (lf 141303619682326) (lf 6107537419) (lf 6107537419)) (node (lf 16980517093) (lf 9224470993237368012814) (lf 16980517093) (lf 16980517093))) (node (node (lf 112711552966797) (lf 783705503086960656) (lf 112711552966797) (lf 112711552966797)) (node (lf 1548469) (lf 9150485876150976970798) (lf 1548469) (lf 1548469)) (node (lf 64327135158341) (lf 1044950573076250706) (lf 64327135158341) (lf 64327135158341)) (node (lf 136905775440055) (lf 127553684439066) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 10330428900450345598984) (lf 8043555114444149587984) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 8389107765) (lf 8855401035659521736776) (lf 8389107765) (lf 8389107765)) (node (lf 6107586587) (lf 9076536749378697986056) (lf 6107586587) (lf 6107586587)) (node (lf 140204578693311) (lf 137453047332946) (lf 140204578693311) (lf 140204578693311))) (node (node (lf 1351717) (lf 6862999529118679597084) (lf 1351717) (lf 1351717)) (node (lf 46734143692805) (lf 738678858701897736) (lf 46734143692805) (lf 46734143692805)) (node (lf 1827033) (lf 7305793435686459179020) (lf 1827033) (lf 1827033)) (lf 3195173))) (node (node (node (lf 13355786375) (lf 3178857) (lf 13355786375) (lf 13355786375)) (node (lf 1433647) (lf 7379517376979811090472) (lf 1433647) (lf 1433647)) (node (lf 14832738445) (lf 747687708901818404) (lf 14832738445) (lf 14832738445)) (node (lf 1657395039200477232) (lf 11140382742) (lf 1657395039200477232) (lf 1657395039200477232))) (node (node (lf 113809185431687) (lf 963857187447529502) (lf 113809185431687) (lf 113809185431687)) (node (lf 12819292327) (lf 9371873829932193398836) (lf 12819292327) (lf 12819292327)) (node (lf 16443416773) (lf 17249026170) (lf 16443416773) (lf 16443416773)) (node (lf 66528306077785) (lf 9076545771971115532324) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 10404224882845128286218) (lf 6198808653873847435288) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 8523341883) (lf 9372081008709192351820) (lf 8523341883) (lf 8523341883)) (node (lf 8389369947) (lf 9003056017858387312648) (lf 8389369947) (lf 8389369947)) (lf 3187075)) (node (node (lf 1368103) (lf 9371846795140289593372) (lf 1368103) (lf 1368103)) (node (lf 1630279) (lf 1157560353292206088) (lf 1630279) (lf 1630279)) (node (lf 1892581) (lf 9076743917160580661260) (lf 1892581) (lf 1892581)) (lf 3359023))) (node (node (node (lf 110511187370119) (lf 3277175) (lf 110511187370119) (lf 110511187370119)) (node (lf 3288702993) (lf 8043699242826365239336) (lf 3288702993) (lf 3288702993)) (node (lf 5436465229) (lf 891803996489564198) (lf 5436465229) (lf 5436465229)) (node (lf 68727597867093) (lf 7305649328194964455450) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 82209907429036952849072136) (lf 981886979388424227) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 12416639157) (lf 9150666024534118629430) (lf 12416639157) (lf 12416639157)) (node (lf 135804116164807) (lf 6051171642093026263048) (lf 135804116164807) (lf 135804116164807)) (node (lf 68727732002875) (lf 9224471005331995918372) (lf 68727732002875) (lf 68727732002875))) (node (node (lf 10478164998020239958042) (lf 7896107267041817853976) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 17114325151) (lf 9372062998708729348180) (lf 17114325151) (lf 17114325151)) (node (lf 14832738461) (lf 891789696731103244) (lf 14832738461) (lf 14832738461)) (lf 3383707)) (node (node (lf 1035927981531652230) (lf 7895963155152276619294) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 8486466154191170060422) (lf 1044923633632083980) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15369543845) (lf 1107963581577740302) (lf 15369543845) (lf 15369543845)) (lf 3473729))) (node (node (node (lf 1812045835) (lf 3441021) (lf 1812045835) (lf 1812045835)) (node (lf 16308986037) (lf 9298275998224501112872) (lf 16308986037) (lf 16308986037)) (node (lf 16174948497) (lf 1157559257807093828) (lf 16174948497) (lf 16174948497)) (node (lf 9298262528114529304756) (lf 7748515301152875118618) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 14295474309) (lf 1144046259834699888) (lf 14295474309) (lf 14295474309)) (node (lf 12685107355) (lf 9371909862027747311674) (lf 12685107355) (lf 12685107355)) (node (lf 14564384969) (lf 1125974681820774408) (lf 14564384969) (lf 14564384969)) (node (lf 2072701) (lf 108864805060676) (lf 2072701) (lf 2072701))) (node (node (lf 855771900802187406) (lf 7526983236581629083676) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 1548473) (lf 9372063014101892137072) (lf 1548473) (lf 1548473)) (node (lf 14967038159) (lf 6125057699778824273932) (lf 14967038159) (lf 14967038159)) (lf 3293463)) (node (node (lf 128105521160359) (lf 7527109338470707314718) (lf 128105521160359) (lf 128105521160359)) (node (lf 128107132035271) (lf 945844441963970574) (lf 128107132035271) (lf 128107132035271)) (node (lf 136905372803303) (lf 9076536752677232869390) (lf 136905372803303) (lf 136905372803303)) (lf 3457353)))) (node (node (node (node (lf 9463472261) (lf 3408225) (lf 9463472261) (lf 9463472261)) (node (lf 1351112876781576228) (lf 9298140884738121613342) (lf 1351112876781576228) (lf 1351112876781576228)) (node (lf 7181295627) (lf 738675009941438490) (lf 7181295627) (lf 7181295627)) (node (lf 16174915757) (lf 882790193923571734) (lf 16174915757) (lf 16174915757))) (node (node (lf 918828892453732493) (lf 963849490866135056) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 2007221) (lf 9298086850338686091310) (lf 2007221) (lf 2007221)) (node (lf 12544308438262711230546) (lf 1157559258746617938) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 140204310192311) (lf 134150754304026) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 12416393353) (lf 7600959357463881646096) (lf 12416393353) (lf 12416393353)) (node (lf 12685107381) (lf 8855419050058031251528) (lf 12685107381) (lf 12685107381)) (node (lf 121510733439131) (lf 7305793433487435923464) (lf 121510733439131) (lf 121510733439131)) (lf 1153061709118423230)) (node (node (lf 10773132748219717271556) (lf 8043600157037493141532) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 1459208065542299652) (lf 1157532865501102088) (lf 1459208065542299652) (lf 1459208065542299652)) (node (lf 1810649) (lf 9002893890470824935436) (lf 1810649) (lf 1810649)) (lf 3211559))) (node (node (node (lf 1122313) (lf 3285391) (lf 1122313) (lf 1122313)) (node (lf 11879702695) (lf 9371765736944066543656) (lf 11879702695) (lf 11879702695)) (node (lf 5436465167) (lf 882795695575695396) (lf 5436465167) (lf 5436465167)) (node (lf 1153054011328954544) (lf 1107993268392067094) (lf 1153054011328954544) (lf 1153054011328954544))) (node (node (lf 783713206245908614) (lf 981891932425502760) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 1107989974287311014) (lf 8043618185729653817398) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 65426915254295) (lf 5239505895649074839560) (lf 65426915254295) (lf 65426915254295)) (node (lf 136905775554793) (lf 107763145932836) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 102815008792731) (lf 8043483061248158040088) (lf 102815008792731) (lf 102815008792731)) (node (lf 4228243487) (lf 9298122896727891165262) (lf 4228243487) (lf 4228243487)) (node (lf 6241820701) (lf 5682236762817187397644) (lf 6241820701) (lf 6241820701)) (lf 3252619)) (node (node (lf 1324087979945549858) (lf 9371900838335818137628) (lf 1324087979945549858) (lf 1324087979945549858)) (node (lf 179226167279687) (lf 738678858970333196) (lf 179226167279687) (lf 179226167279687)) (node (lf 1892547) (lf 9224416948942327840780) (lf 1892547) (lf 1892547)) (lf 3506479))) (node (node (node (lf 110511187370117) (lf 3424633) (lf 110511187370117) (lf 110511187370117)) (node (lf 7583703057) (lf 8043735271623384268840) (lf 7583703057) (lf 7583703057)) (node (lf 5436448785) (lf 11141390374) (lf 5436448785) (lf 5436448785)) (node (lf 1675407239156768852) (lf 9002749782979330211866) (lf 1675407239156768852) (lf 1675407239156768852))) (node (node (lf 97316510998665) (lf 1144024269602144328) (lf 97316510998665) (lf 97316510998665)) (node (lf 12416622761) (lf 8043681238323460374586) (lf 12416622761) (lf 12416622761)) (node (lf 1108004270019068102) (lf 78074452492296) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 13946306041455445885018) (lf 107763280150566) (lf 13946306041455445885018) (lf 13946306041455445885018))) (node (node (lf 14832345229) (lf 9371873814539030609944) (lf 14832345229) (lf 14832345229)) (node (lf 499769) (lf 9371927891819419615318) (lf 499769) (lf 499769)) (node (lf 6376087631) (lf 1098955282677153804) (lf 6376087631) (lf 6376087631)) (lf 3178765)) (node (node (lf 57727112241161) (lf 6862963501421172195358) (lf 57727112241161) (lf 57727112241161)) (node (lf 40136939708425) (lf 1157559254048997388) (lf 40136939708425) (lf 40136939708425)) (node (lf 16577781959) (lf 7231817309306648477710) (lf 16577781959) (lf 16577781959)) (lf 3178821))) (node (node (node (lf 221195) (lf 3359103) (lf 221195) (lf 221195)) (node (lf 16241836212) (lf 7896107278036934131756) (lf 16241836212) (lf 16241836212)) (node (lf 185823237144659) (lf 1157562556342026308) (lf 185823237144659) (lf 185823237144659)) (node (lf 69827109511223) (lf 9224254827052323602458) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 116558702772356) (lf 7526956208386795044880) (lf 116558702772356) (lf 116558702772356)) (node (lf 16845889723) (lf 9371927876426256826426) (lf 16845889723) (lf 16845889723)) (node (lf 16711885013) (lf 7305604282303086018568) (lf 16711885013) (lf 16711885013)) (node (lf 14020102025499227619388) (lf 9003056050843736145988) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 999903581619609742) (lf 8043492070646436053020) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 1515697) (lf 141302814277665) (lf 1515697) (lf 1515697)) (node (lf 14966972575) (lf 8560027917512914272268) (lf 14966972575) (lf 14966972575)) (lf 3473689)) (node (node (lf 128105521160357) (lf 8043618172535514284062) (lf 128105521160357) (lf 128105521160357)) (node (lf 128107132035269) (lf 1157559254183215118) (lf 128107132035269) (lf 128107132035269)) (node (lf 128108474212521) (lf 8560172033800502018062) (lf 128108474212521) (lf 128108474212521)) (lf 3244363))))))
set_option maxRecDepth 524288 in
private def p27881 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x217c431874f0ea221143d5863b03d2119401f891b2057025407350298cae13ac29e86bd093e3ebc42e48d38e961ccc3978629085618ac10d80610e5a234c3988adb15ba2b2481484af095a32ac6388659003a407e80f83a2a0531cb4564873115b610ac3978add0e66182c30985bd07b60e9481482850cb219c465750298e5a234c63a90258736007480fc7e9106206823a5c74b0c8a3d3a547c7990f37206c3f3474b8e5a1cc456d901f158a13bc3998ad908c207643978629085618ac10d806111a62b7446a9025155e068c32985c3050632bc32b8ac9095a03cc4a98a8f188e31c40cd801d0f361d2c1d14a8f8e5e1cb43988adb05aa061c399862b00c22b6439183830bba402c01f811d0efa1d3c422863b04a62a3a812c72d0e622b6c3978add0cb232ba80fc72d11aa407c2fd90238ca6170a80fc72d11aa1ccc397862b0c52408c030873115b62b746558659203e2aba811c7310e5e16b42d486450cde170c1d285fb2046100a030c72d0e662b643988adb0bd628fc2f383870706409403090159ed20832030c72d0e622b6c3998ad90bd628fc2f48ac500b2018480a501f8e661cbc1c383830c56068c80f820ca04f218443b50258e5a1ccc56c873115b617a456285eb147e179c46a85ad0b52173c206901f80b2407a3c1c7550f05408e398872f070e0e0c2e186710bc6068c10250218e9a1f04145501f80c2003a80ec40d041a2b140248a3ea03716d43ef886910552a3e1078a8ea033055c80bc7910ea621ec38250158e5a235400743058ca20c14141501380fa1092808c5d51e8b191c7a24811800e204441f87408eb321a43ac500f9ec607027c6c7a51f1a0efa806c6030d99402e13481a3040526468058311061a2642805c98d063626c27f4c72909ce15742c942c989ce1ca416483390d020dac35d8fe90fa90f661c783d89ffb11bc7fe4a8195020562804c59b08a5401e1ba859b02f940162e483b4a0070cb410b50018b26207c3a68805085d3f9e2c98fe709413ffe0c68323068a0e2a7f8c34d03863fc27fec3a508093fee1d2854f08711f4e3e9836a93cf3fec05580a913cd3fee50480a715253fe62ee81d69fef0e341d94ff5838a09227f9c1a304191aae1c783c7001d1a9e35385bd0d553fc615f8fef8c9a0a027f6c75510513fa63a7885e9503164c3c58875103d29fe2998fe88f5f21d43d744bd94fe2a0439484bc9fd315747f44fe386623f8a7f5c18d0aae025c0b04fe989ca11ec2c9849d1fcf207c7d7c875102d20963a988250b251d5e2c9881d0eae21fc7d74fe5910221fa3b9c86b0ee53b3628b8ecc9fc70c2c1618fdb86d63f6c1434fe190ea1f027efc20b007a102a7eec36b1fb71f0443a87d28a07140c3654fd9868a0d1c7e0c03d1f811e1642a87849faf17241d94fd5848608627e9c6070d992f065e08bbf07153f461a2821898a33144629838a9f9f063c7db85a907151f0e43087c29f9b19242e14fcb8bba170a7e4c5c50b853f1e1938269071505de0c581769f8b0e942064fc38316063c4a04fa7871a3e9a7e0c5e303ad3efe14d82809f7b14047db4fbb853603f27dcc6510b8514160c7850502413ede0c781209f6b110c77a4fb383160d240bb4f839f061e7a407c7ff101d3eb6116821689830c747d644bd898212f42c94fb1860608621e8c38f07a115a639285690e253ebe39287129f5b1c9c2a2836b02b21f4c7d5c8750f153ea631c836b108e21243eb4fa7895a123a7d2c80f10db21544364fa3846602627d0c22b01313e7e32685c29f3b19343544f9b9ec606f2523c82d0b69291641f877494831ccc3988a47148217a45224f9990361fc239ec73d000d3e5e01980c09f2b3d4c3ce4f4b9e961e125b0c7330e622d823a5c74b0fd13e4e00387458e8e1d127c8cf3b07793e3e3a587a49f1b1d2c3f9473b8e761fb41e0476390d61d8a606c4c718193e2e012800e95af1ccc39885ed0bde2b5a5b0c5ed0bde2d827c4c4c31f0f0f042418f858fda3e0e435880c8fff21543ff4f778e5e1cb47bb86510dd93e061d18f7f8fbe1cdc39ac735000d3df600e81a09ef7131c60a48318e961e6a3a1c1dd0e621cbc2da882b10621cdc3a187951022067c2408285092619ca7afc6511ebd3de679c880a9ed31ccc3978f689e67001c79981a09eef168c2cd8f610a51204e40d88129ee33dc42da4f758cba3dce2da84811ee320c47b7c83f10213db6107862a9ed700b40da4f69845a18aa7b3c3f30c113d962da882d0e7608643cf823703813d8e2da879f10d620b27b0c72f0e5a193c7afc3030ddd3d760ee81be9eb700ac0074f598b6e1ccc39885ad0b52176c20286129eaf00b40074f55906216d27a9c8690f291d7e434875e9e533ca43ff4f518e661cbc3144f4f8e621cbc257866e9e9b109c00387ff1e97215439e4f4980a603927a3c5d919613d16398872f1e870a74338473f8e7e10a2400c81b10013d0639f84269e7f00ec007473f8e7e1ffa79ec3c11e773cb43fe47fb8ff63ce643487de9e6f1cc439684d70d453cd614f86709e671e5443487349e6300cc0074f2f905a3cb643587ec953f30c428b8c9c8e7f1cfc417c82f0b692a26398872f15122a7432c8a9e9e57136c3514f2990aa20ba793c86b0f3d3c960ca81c09e471cc4397872d0d4e1a8c13985b70ce13c862f086a49e3f0e1c1c181c30409) (q (ReplayFast.packedGroup 6 0x2f45b98141144a15ac53f41418b520e0c0a0800f01fe015c7db40bd8e621cb42d6859b0abe158c5a58a25089e02f4007449d8a7a1cc439687230b46166c8178b730a5214b423c86cf093a1c0c8138818a05f1cc4396859b07120dd42b1817b14493e4622c8a7f889a2d2a21ec53d0e621cb439185a90b46166c40f874d102e21cc24e870308f21b3c2938b7308f6136c5b3413f8e621cb429e87230b52166c1be831d06220c6c4e68b09150a3fac0a1813f001e2dcc5128563016e164c53f881f16ce1d3440b849d08f2136a05bc72d0e621ccc5bb85ad0b3611642328b4b126202dc2274363805e0e3424985cf07660f6c1ca8435072610ac29e87230cae13ac250881710321d343a7881f10ee1c1437e836315b21c8c6468bdf00f2185421e8f91084910f621e84410b250e562498395071a1aca1cac395134206ac7a885bb0ba21714817865718ee1cbc399862f046610b45ef502f8b5a16a420187310e5a0e1c1c1902f165a31ac63885ed07c229e45cf82052063008401a800e872b26840d584930e661cc439685ad0b5223dc5bb86570d6631dc1ca8b29080617147a846b38b9e1aca802c02f200940be398872d0b5a16a41c9839508062cb2812c11d12a60562429c86b10a51d063a08006a03f00840074b338cf20f945994f438b5216b420287330e621cbc2e386110c122b6c2de8f4295b31cc43978ad8a03b17bc53a4fdf8bd6294a076c7310e5e03b4075867292b716b42d4840d0e661cc4396896512ce2cd44ad4f35808e2eaa797c72f0e5a1cc45bd873316f216b42d4840d165e17a40228baa9e531cc4397872d16f61a045b44c7b8e621cbc33880f90cdd2f661c3838306fa0dd401a8fce966b17a433c8c7116670f7c6434b318e661cc42d485ad080a18443968b2d12ce29e4024867896171ccc39886110e5a2ddc4b28a75165217bc0248baa956b171c39987310e5e1fd430480f915692b6e39987310b5a16a41c38383040610142ee86088f83196418b828b0d7a1f0443a885c83f31ccc39885dd03f2182a56cc6471e692b5612281d28ee3016c02e86108eab1d543b84ad380862eaa564c2d5059d0eee1dd8ac59e5e16d255ac5bd0ce12abe2d685a9070e0e0c02c8fde905720ac2da48e380f2184e2da8f29084906ae4d08ab5050a184c39787330c5e086c39688e30e622cd459b8b330b5a16a42d181ab0cae2cc45578f510b6e16e42e285cf09722b1435885e91616100c79b8c7b204a313a562cbd9188e31c400c901e955f1cbc399822d0c5d06ae55a86130e5e1ccc317872d11c61cc459a8b33155e06ac3144ab58c261cbc399862f0e5a238c3988b35166e2ccc55a89a10cb208b4557cbdf0e5e1ccc317821b189a3d4400c85c50b9e32ac63b85e90bd60e7c51fca8f03392686399872f0b9a18a24a9c78b10ea1dea48dc751108d184e3978733046618ba308c6130b6e184233ccba3173e0f745d546738cf216e433948d5870e0e0c102820b00463cc2469c7330e6206ac0d186128feb1ccc398872f0b8e19bc2de86088d6700bc1da43e981b20b3e3b5874f0efa04720f4cf390fd50186396873115b61cbc56e88d50b5a16a403081e90b9e17142e68cab0cae19645648aaf01f60b3c5d583e9158a100c264c037001d0fa6397872d15ba07a42e785a90b9a168c3988adb0b8a018465586571592196455780f91342151418e87230b7216dc3528cad0d661ad45bf80f312a60b3c08e877b0e9a21cc381878b02ae1dfc3a887f70efa1d3c41084b90e662b6423083eb0b2613242898ad3090a2b52167c72d0e5e2b743988adb03d2171403085cd1956195c5648659155e173c2d480f312a617442d68387070600fc80e41e98e5a1cc456d87330e5e16a42d1859b0c5207a416784e709d613bc2798ad315922b144a983a5097203cc338864109b90b3e0f487330e5e18a4030872d0e622b6c56e87230b52168c2cd82cf0caa195c32c8ac9155e12e407980f907260e944a989a1158a061c2a2831d07d21d343c5887302ae1c0c09185290a362b521f4c72d0e662b64230873115b60b540c387230b52166c3bd87f510ba04641f486bb099a19ec26e8ad2859f0184396873115b61ccc56c872f15ba1c8c2d68389070e0b3c4d081850a8a0c743a5870506ca0b4c16a887310f628fc4a9874d0ea6210c3c8863b02b211842328081158a246c03480e6859f1ccc39786290c560184396873115b62b6439182cf0d7a217442f88650e9a1d3c3a98873108a1e044698953030e047401f902b123640b612f84650c75234e397872d15ba1c8c07680eb15922abc29e8863862e1c12167c2d5059e254c0758aae8e970c742a286bd0e0a164642e848790ea21ca0f4c72d0e622b6c3a58a3f05a611e4399872f0c5218ac0308add0e4640a456488d310c6121c35e8659155e07a42c8902b1236010c0798952a05716b41c48387205516463998731175612b47ac860a83d31cb43998ad904ba1cc456d82d300c21c8c01f81e90f521eac3a78751108a1dfc31d859108c2119408e8ac5123601944a944878e461cbc3968add0e622b6c03084790e9628fc169902911a62b243998ad904ba18a446a85ad0b52162c27384ef0c762b4c5628845090e0e943a785c30f520f240f4803f0809218e396873315b209743988adb05a61cbc314862b00c21c8c2d68389070e) (ReplayFast.packedGroup 6 0x102c2e7802f071a0ecc1c38389076210d4073839d0e661cb4654863b165224940c4825f0881093632c824d156511063968733165211643918caf191618dc32c86b70882211c559875101f2208c4db85450b2518ee399872d0bd224bc31d83e1175d18ee399872d191a2e8c32c8045157203cc4b2439d8e661cb45888b49125617a45d58cab008a19644af80f3156d07e62e787330e620e1c1c181f90c1218442ee8f69040507e62e780b70e621cb42d481f9073a2d5a273c039001d07e62f380b70e661cb439185ad0b520e241c3838303f2139c0d584351ffa039c5aa8b4f125a119412f863b108a1d3c42f86b30e6e0b5433c47378e4616a42cd86bb0cf61382359c72d0b520e0c27986799f6e2582273c5cf08563d42164c31d02b107e605b82c90bce173c2d481f9073b3ff47a841f989760e34399872f0e5a1c8c2d685a30b360e241c38b550d6610d4073892d0312119412f863b1086211c3a687510f16208c0fc8b53091a149c29486ef0246050c4df8545063a055a164c5e70b9e1ccc397872d0e4616a4314862b1ffa40ac5aa892d0312119412f863b108e1d44411839d169e1944164439d8b52166c329864d09b10e5632c886285931cb42d1859b03f22d4c329852683f314dc7f440bd816e1ccc398872f0e5a1c8c2d685a90b46166c1c483871342173405e838d005e12dc21a83b316aa2d5c33780e7081619043218645125a179c26c85270312119412f863b169e2d4c42385370ea2208c7f440bd8e621cb42d685a9080a3d0c06980bd1659034e599867918d60f8463840bd9e86173405b83870706405439685a90b5a101458984af1e86268421586550e4619745298c8718e22eac64c82d3002e0e743ef8737101611fc27384c30e9632b44db864118f502de398872f0e5a16b42d4859b092602f405b865701a607e420282c90b9a19cc3378f430c4a190432284bd09b219746438c71175632b464c83df09862c72164c5a90b5a1014399872d070e0e0c5d98c77191a0f7c59482c9072a294c10687478b8a2b6a1cac7330e6207642f5861119550b2639688df1ead07e606980b70cae02f41ca872d0b5a16a401081f90806157c6558c77191a0f7446f800e849b068c31541f98b8a2b640fc42018ea6061c3c0811c83f317140fc842b18ee323410085d911a508060fc8c63032a2e0c2f387330e62182430583db03b20804626801d073e1f7c3f387370e8e1e743f58799037e06f41df819f033a093418b82c881a702dc32b80bd09261ccc39880d3006a1db42e287f511a6176440b860891a7318c60b838306ea0afc65c82ab00c11fd639987310e5e19bc3fa85bd102f0164305476d8b5a16a4201876d0cba157c655476d806a00241c3838300aa08142b5c29b0205034e06980b70cae02f439685ad0b52166c1c4838707060dd420280e50ad605043128bb319562ffc63b83e50cba249410581c5201205fc4f346258e661cbc2e6862a8ad716b41c3838901a6039405e85a9016e0e5424983830c4a3edc2b5465d8e661cb432e85e920391976399872d1fbe2ca22b5c5a90b5a101400487330e62040c2b5861111a62b6a2b5c5a90b5a1014396895b097a2c2c59a892506c6294a25ec38707063fca1b1c5eb15a5034e00480b70cae02f41ca84930e661cc439685ad0b520e241c3838306fa0dd40518033007210147e780ff0206034c073836320162c2c3088b35124a294c2f58bab0086256a1b1c5a90b5a1014399872f0e5a0e1c1c181410c56082c2e685d116162ecc6318c4d166a076c52940d3870e0dd41be83831f9e16a42d684050e5a020404b80930282256c1058b0b166a249423280d282831ccc3978f9081a7062427586570e661cb416a814101a60354022825f165105060c4853d0e621c8c2d4859b0ed21dac3b6874d0e9e1d4440b88730efa208c24f8705023a046423c831b008a136c25e40b7817a0e5429e84930e661cc43968b7702820d8c4b384ed0cba002407f8103016e2aec04080970126056c542893104b223e4398872d0e4616b42cd8389200e113c5128b4b0ad602a4598c59301aa1e4c41148f98e621cb447c87330e5e0e0c0198039166223548058f918b8a18aa32ec3950cba2aee2d685a3087129fe2c989cd8efa2184410465d8e621cb447c843d804e003a1b1c7310e5a23e41b1865d157603bc21e800e8f271d443b6443d870e0e0c1be83751f9e1cb4398849d144a16b42cd8033087a113c5a5449d8b52166c1c4838306ea3edc019817e887b1cb4398873316ee013c019805700aa24c45968a790c2202a42f68bfa86c71cc439680bd087a23e4249849d01de003c1b1855f8b9a2b6224ec7310e5e1cb42d685a90ce631dc6468105004210145d983df165910f6398872d11f203a407680eb157619740078363991a31dc2d685a906c6015c20243638e661cc43968b2d07be0f745d98cab00aa18420a0c7310e5a06140c389cd12ce03b40758b830cba2aea05ec39509261cc439685ad07120e1c1c6802f0b9e10d41d98363017a061c0c489671262019407340bd8e621cb41b1802f071a124c2e783b30b520e0c05e84ed12ce3edc02b800e827f22043c940bd8e621cb41b1873316ee0e540178393071a14f439185ad0b3604fc21e80bd1f22164a05ec395071a0e4c0178363027e124c2e783b3093a1cc439685ad0b36))) (q (q (ReplayFast.packedGroup 6 0x19645d98bdf01962ffc059803b001e00bc079840c82471ccc397862e819f0154397872d0e662de43988b770b5a0e241c3838306fa0dd409180e71f9e24bc4b280cf0356021c5c7804500862ca453a89a117be196455c862f020f12f4079c5ff1ea1033e39687310e662ddc1c3837506fa0e0c0918fcf12ca0b5427985ad07120154073892f0e5e2de418e8545019e195c5aa80f31ff62ca40228156819f033c2d680550b4610e4017872d0e621ccc5bb838706ea0df41c181231f9e259416a84f30712039c49781510e5e2de43918bb30e962f7c02280430bce02145948a7515063fec25e8106819f16b402a85a30872173c39687310e662ddc1c3837506fa0e0c1e781231f9e259416a84f30712039c497872f16f20c742a281850e4616a42cd86550cf21c14439874d103e217435c867b09ba2d8c26384cb17aa2e9c067859282471cbc396873316f20c742a2873116ee00fc24f8b5501e6048c4b284f30f81055e0c28156824703cc397872d0e661d42079c0550e661cb42d685a30b360e241ba812302f6288c0938129160a2dbc29685290dd616444b280f3093a12b45ef8c77087210b40d5449f8e5e1cb43998b79063a15143988b770e46168c2cd838906ea195c27587c5024605ec511812916de14b429486cf08f21c0443b874f093d1f1639687310e662ddc3978b790cae0c742a281850e4640623e0c18505aa055e08e895302ad1e2e017800e8ea32de418e8545030a1c8c0799018893f206424f45918e5a1ccc1ba859b079e0e240bd8a230e5e2de43988b770e4616a42d184f305aa042c0848b6300c2121426e852b0cf61b3c2c8865904e62ae22c8c31d0a8a1c042c886b8879f1cbc396873316f20c742a281850e461d443a6878b10e61c0c0ab81230d9e1ccc39685a30b3614b41e747ab8ba23da23b6c18502b11d463968733030a1cc45bb877b0ea2259427982d502311d4639687330ea22ae4079829f182d1d4e5b1868100c11d46397872d0e662de43988b770cb2157c60b47378e621cb42f082bb0c9a1a9235bc8490f551ace0c390248cf31cc439784ab0c8a19ba31dc8610ef911063ea836a80ab009c02a872d0e6607e21e5c5c90c1105c600f800e816f0024399872d0e62166c1c4838707060dd401d803d02fe082c1018a230bb6172c1e5860916c61aac0858b4901522f9204bc0090e661cb42cd838906ea1aac01d8b49172205fc0548a2280ab1cb4398873316ee01544b282d509e602043978b7911ee0e0c1be809706c20c7418b831b13962ae4541815b01f23fac04881ab125e117c1f4803f008a010c5948a75155e402c0d190050bfe00f456d40978e5a1cc43998b7700aa259416a84f301021cbc5bc8723071202dc2c485450a7a15044e58b550356056c07c809701262ae4541892f0cb2095c11a9007144605c435e85e707d201140218b29155e29d21f4c18707d10e763be88610ed505c60c3885f10ca1d3c3a9876b0faa1e0406a836b02e2046211ac72f0e5a1ccc5bc873116ee03e455c865912ca16a401d803300723ff42208b29156a01145d940b78e5a1cc43998b7700aa259416a84f30e4602dc01d8033007211042f3863b0d761af433d8655046a0e7231dc72d0e621ccc5bb805512ca0b54279818701021cbc5bc87230b52166c1c4837510ba21943a687530f161e0416481191396056c0bd8a2302162d8c26d847920521f04273cb5501f22ae2220c5ad0b520e1c1c1820b08162c2a11ac7330e5a16a42cd838306ea138415f8b63021a018205bc72d0e6601544b285a90b360e241ba817f144611040858b630796138433d872d0e621ccc5bb805512ca0b54279818701021cbc5bc8723016602dc01f823516a912762e68f4e88831cb4398873316ee01544b282d509e6061c040872f16f21c8c2d1859b02320e743bd86550e9a1e2c43982c90e02272c367815b0a5a30141e7c51b16dd08d608e80fb0ef6196411a43cb8e661cb42d68389070e0f3c01b83cb16920394594892f008a02a45c8439d8e5a1cc43998b7700aa259416a84f3030e02043978b79182e046432b86590ef62d5411acab90e9a03e43c582c9139507e647b800e81e71cbc396873316f21cc45bb86570cb22d540798ab8828322043e24055870e0e0c1be83751f9e007c04087330e5a1cbc5bc88f70e622ddc007805500ae1274027803314ea184432e8a23125e0b4c5bf8c1117f6096c0b88165098230b40ad89ca81f70b5435c80bd823a219405ac8270f0102ce39987310b5a16a40fc8405016617143088141045a2b6a059c5a90b5a07e420280bd016e1ccc398872d07120e1c06988df16522cb4589823516fe32ac32c8ab301f203cc07d89b712b60b541ce8a5304ba0d8c49280e701ca0204260800f016602d4507833f15310e760fc80d30b5216b4202872d0e622cb405e82351956196455987330e5e0e1c1c1820d097a09362e8862a846b07e405e85a90e5a16b420280d30e622cb446f87330e5e0e1c1c1865d041a082c01685d1049a18a4315902b097a08d44928ab30cb22f7c06584e717fd09362e887310e5a2cb432e87330e5e09345d941f98e661cc439685ad0b520e241c38383071a00bc2e781f908160ec421a80e7073a2ddc5968931076629e41058baf0e621cb4022896717b2003a1d9c5ed1e690e762d6859b089a02f40fc85ad0b52) (ReplayFast.packedGroup 6 0x25a422e80fb83120b5427982cf01ad0196027803b00c90256122821880cb1cbc39688fd0f15013e397872d0e622dec02a8387070602543d58065009e02f45fd85e90bd62cbc53d80f187ea083205ec7330e62176c029c3f30795013e03280950abe1cbc396873116f60e242d68387017a03bc35d80531266039401f83fd009d03be2ef823480a703bc02984930f5601945f78bf5003a1cbc39688fb0042009c07880f717222eec4b489cf008a010c0428a3f074103be2af806517fe1eac05e80950e5e1cb43988b7b11fa0e242cd838707060dd45ac865b157a194c246817f17ca289c029802101de2e444b48045008604245978a7b15ba0f0c10181c30cf102f60328bf50abe2ffc397872d0b52168c2278bf880cb02541c485a9070602f403283fd024203ea083c5c5020d03ee396872f0b5a0e1c1c48095017a01941fe80e512660fcc3d585a90b360e0c1ba89690592162c0218a7b04061cdc0bf84dd144e03ec0538add03862ab2164c72f0e5a25a4396872f0b5a0e1c1c48095017a01941fe80e51266166c1c1837502fe289c05380a9155a2d341e18b690bf6042c07d8b9515ba010c15f81c314f5024e013810280cb02f43d580950e5e1cb43988b7b00aa0e242cd838707060dd403285eb14f608340338069126625a40bf8a27014e02a45568b4d1e3e0f0c24f4065817a1cbc39683890b520e0c049896900ca0482049c72f0e5a1cc45bd84f30125019605e80950e5e1cb41c4859b06ea0084032893302fe289c05486ab1699024e1b1803f01260b221b1c7ab0e5e1cb43988b7b00aa0e242d6838707060394106836285931cbc396873116f60b545bf80550e462eac08e83c705921e0205ec6eb00aa1cbc396873116f62cbc2f4804f0e9e2eaa027c7310e6602542ed86090b92013c397872d11fa0f5c02a8b2f08c22dec27783b70bd20fac3fb88490efe157c1c485a90b360e0c1ba817f144e060c3a384d7017a2ecc0908bb712d21ad408e474f809e1d3647e901e8e8f013c397872d11fa407c2c546eb8e5e1cb459783890b5a16a41c38383007e03944998045024225a235dcbff17f61ac460045fb8c96139a2c5cb9f0abe2ecc397872d0b52168c5d3844f8972125c5ac42358c963cda04ac0530e5a1cbc2d68387071202f40728933005e00b42d485ad080a1ccc39882350e8e1842049c03f0e5e1cb43988b7b00aa0e242d683870b161624232845d12662cdc071806700ca0254049808114f625a454389cf05a60c6435943c780aa1cbc396825d04be29ec0338932817b0084029c72f0e5a013c47e800e809f1cbc396873116f601541c485ad0b360dd41e38b2f0bd2113c01f803702fe289c0298bfb182202f44b4804f126602a42298b4c817b060c397872d0e622dec27780550bd21c8c2d4859b05aa042c5b484e10cf602f435d40538e5e1cb42cd8375089e00d401b85ad070e014c4998453049219e2227c72f0e5a0f1c59783890b5a16a42cd838707060dd40728933089e00f4090817f12d2289c0228b91014e0924556444f80aa1cbc396873116f60f1c59785e90b5a166c2fd8bfb190e113c2218b4c8bf71cb439785ad070e0e240728933078e1ccc398859b06ea18442298ff50cf10f1e2d6859b0bf60f1c22746798e5e1cb45a68aad01562ff22fdc72f0e5a2d342fd89330712166c1ba817f144e02a45fe46739096195e413876e8bf70e242d683871e91014e3998731071216b41c380e500a60144308459184be119406a456b871216b41c380e70066038a273c7310e5a1764351436392660d8c53d44bd898a2da224fcadd093b1a9c07d43cf8bb2170a1d9c5fb0b850b26413884b0c7108d602a872f0e5a16b42d48387070608342058a7b07662cba0fcc545202e0b220d5c38f004a0fd41d840fb8e5e1cb479480fb16d1055e41387908247176c20641078e661cc42ed860a81f7043460c40f38e661cbc2db862a81db17342e14097812e27244d98133130d025e04b8a0702522bfa074c72f0e5a1bc2067c5eb05a63ea205bc3f500dd02ce02a87310e5a2c242f58a4a812f04b40938a2080ab1ccc39688f7012e0084264872d0e66025c01088f7001e1cb4398873316ee033c4e5810700aa03b44b28187012e00fc39184f301f619ec2d4859b07060dd401a82bf09c21d4a02ac097020e01541c4872d0e6616b42cd838706ea02cc019803701c62ffc0bf892f144602a42278b4881671cb43998097004207e204bc10700aa025c0748bde812f1cb439980cf139603cc07688f70166003c396873312ca16b41c3838900aa039c49780b714ea2c2c021809681671ccc396872f01662de2079c7310e5e03d407b867281d303a439687330b5a0e1c1c4805501ce24bc08385a31766032c5ff80f3005e10e2079c72d0e6616b41c3838900aa039c49781071766033c4e580f312ca010c53a80e911ee0e0c0078039046a15ac10140f38b520e0c7db40e98e5a1ccc2d6838707120154073892f020e16a41c189a1176603a453a80431f6e2592074c0550e5a1ccc4d0810717be1cbc5bc80f3165203a405941078e5a1ccc06789cb0e5e2de43988b770cae196427340e98e5a1ccc2d6838707120154073892f019e272c47b8bb3008a032c4b28bff01d23cfa079c72d0e6616b41c3838900aa039c497812313421cbc5bc88f70e622ddc2d481071572)) (q (ReplayFast.packedGroup 6 0x16f4397872d01a601842d1859b0df20244296474380421032048c5df01211be637c80610b7e16f424883c900c2177c1c18375057e176c2df8bfd18c232c46548c1511aa0aac3be47138a2a146c61446f980c216fc5fe8cb718c2327401d86150a2a003c0088195193a176c65485df0b7a1be4808874318911be664e8ca919621cc42d485a3195e00bc35884b918ea125c5a846d78e621cb402a8b730bd629ba35dc5ed164103ce64e8cb118c216a42cd838306ea0afc26e80f318291846399872f00aa2db436a8af880c301840e0c72d0b7a1cbc069c6ef060e3dda030cc8b196e2ff403080d306021f1435081c087d714b41f540d397fa168c2cd852d01a508f63f588690f2a066c3d58c4883832ff403085d90c2216fc46a8ca90cba31840ca85b70e661cc4397872d0d4e0a9435d8567047a08dc0e087a50f9e20d47b688170dae16d211ec72d0e621a9c2ec8ca90cf616f4397821904e63c8c657823d0fce1fd45198a290cb228c211ec65d0e661cc439183410e2621fc4418881109221c43de823d04a6093c31c8a3514e21be41ca46bb8cba06543a386d10b6a20b443587ed0f3e0efc5b081be81a71aec03085bf07d61a843e285b70e661cbc7b685ad00c2166c226837507121aec2df83eb02f616f4350827f0bb2184446a80d30e9e157c52846bb9916166c2d1852b00c232dc2d4859b09b6176430885bf11aa15ac35d8ca90e8e19745b086d314c11d16397872d167e2d043698b3881a716fc2db8215018e0314004803320560ec406946bb8e5e1cb458e8b150da62c6a35ac72f0e5a1aec2fd8af70da62bd22b5cc9d098a3052079c2ab098e2b2a048c3010d6901860798c8b0e8a086418082150bca16a42cd84d90b7a0e242d6838306ea1134658877100660afc0bd87f704fe0314805856b0122018463088f7855630523b8c5bf0e661cc41c485ad070e003c47b877101851d163a280f38d6a083c07948f99e4e1f823a2c5bf0b7a1d1424882190602168c2cd852c91ef16fc007838707063d6c00f802904063d6246fcc2d11a7185403f851b08511aee397872d0d762bc2439c7ab0409218e3998731163e2dac2f78a688fcf1ccc39887e690bf065480748178b7e1cc446a86111482205c2f685eb15c51d162cd85a909c111662da80070e8a20ca067ccb1099a3052030c0610e661cc4397872315a22b1c5468acf159a27c44ce8a3908b20d041298183063a033a422c7f7108a32423fbc8190fed21166068c829033130c2668c0e8ea31ccc3a847c180720e242cd83750f81205e32e87330e6218e436a8a41160217bc57046398e661cc439786388fef328c2628c188ea3298c5b08b168cbb1cc439680550cba1d442f68b2c8fbf1ccc39887de8feb17ac2f68a968e9f31843a78ca88fcf2aac51785ef15291f7e5528a2d0bd62a8a3e2c5bd05051f060bd80c68ee31dc4073479187821e0600387ed10d61ce236bc6d70db6013a3bfcf7109051df639987310efa2b5c56085eb15851df63998731147628f42f48a368edf3d8c0df475394b629742f48a4c8ea31cc4396865d14f11d3e0ee829b18911d363998731153a2a6c2f48a928e8f1cbc5338b6116351bae2f48a648d772d7436a8b5e8d6b16f41c183750b151aae41a85b48cf3008c007466d81ea051a31ccb7514e617bc59346118b7e16b42d484030816182e0198f8a8bf71b7436c804e8b170afc141455f9862146c65b4073832a3e6a038c073001201c2277c18505a20472275c04504ae02141f444e78ae61c82204c11f020509c623b827101c9101e20385a7081112f623785490b61127e3958638893b094c31b445d8cda1544385444f8e5e0b8c33486c887d7193424843cb863a1c0a1e3c5cf07690d8e1bf836f0bc609220acc189010e150c0ac42cf830a0c640428158826f001c7a58136824319141c884af091d019616a84f30b26273408c404f809e0194019872f0e5a1d32032c72d0e5e16b41c38389059e039c49981890e622dec2d48383024225a416a84f306c621843be8065165e011408e40658e5a1cbc1c483830b5204844b4836310c21df42d68387059e039c499873116f613cc16a818900ca29ec021811c80cb1cb439785ad070e0e2416780e7126601941c185a9024225a479785ff0b5a168c21c8f5086c71cb439785ad070e0e2416780e71266019479785e700aa1c8c422902c859f1cbc39688fd004e003c0138065009e1cbc39687330e6216b42d48387070600ec01c8405165e034c30882030b960b261158235853606d2034c6490ddd0196017872f0e5a23f4032800e80cf3e340df406587120e0c02785a90066048401c8065017a172439987310b360e1c1ba8067057e1764326860b09ce080c26d829b095a040a033c72d0e5e0e241c1804f0b5200cc090896900ca02f43988add093a1cc439685a90b36136c27086530bb21a92032c04f01461cbc396873116f601542d685a900ca08d45ac84eb059217a42f58b2f14f6102c0338069007e0f1c49989690312119456480d685930194397872d11fa00bc007804f0e5e1cb41c485ad0b520e1c1c1803300722eac205820b02422cbc53d804912d108d60328235190e1cbc39685a90b3612b464c8c1109b612f211ac065009e028c397872d0e622dec02a85ad0b5217a42f58b2f14f6102c1d28067007e0f1c0348b371266) (ReplayFast.packedGroup 6 0x21843d4473786d6164c7f687da8df31f441b546bb86d61f743ed40d3832a3d72067c4c301a5024604886530722033a2afc6531f91136644087b6847b00cc80f40f39e5a1e5a048c09101e5069e0ca806681e7069c07940cf847a033a1c4c4650b26208c4248847205903ce07985a30b36149c2d484d919621d3c5fe41a98b8a1822079c5ad0b3611340798095018e0e242cd8375035103ce2d1859b0a4e32dc64e851501e5033e0678c8a879b086c10b41a9860205ea063c2450072031a067c0cf03521cdc63041c186020862069c5151f0d033e1dc855f0ca60e4436785a90b360f3414184e1091a033c65481a918c201842e182190382070c06943cd8ca60e442d485a30b360c041e646b59e7610a22c5c2450072075a2afc5a90b3613640d48c61195232c4422858b0d6232bc2e6855e8b171b3c398872f0e5a168c2cd8b6516ce1b543698af316b60c04295455f993a1b3c03085a30b36149c35a874f0a2a2ff447682450072170c13c81d687d70c1c10c41a983520ee60488cb68353322c1dc85b90e621cb4030855f0d4a0a9430a819503520c047b241a98b520ee42dc87310e5a01842af86a30b36136c25d85ad089a1b3c2dd81b70b4614b424781c103521e7c1f58ca88abf0ee42dc81b70b161be21f5c5a30b3614b4398855f17fa23543b888630bd61aea0d4c5b9036e06541e087ed0fe221ac40d87fd0f46237c1f581d9035206fc389c2a504fd1be60db83b90b7216ec2d186cf0b3614b42d484e10922166c2d186cf0a5a1c4c0794679860e01a6397872d00d10ee61dc80610e621cb42d4859b0c9a1a8c26d83910b850ee61dc80610722408a2c5c38306ea162a1dcc1b70b5a16a433c838d080617041c183750122162c64585a30b36149c2d6844d0b52136465b871311ba23a41dc88ec8cf31be42d1859b012206dc33c821906ea0e1c124852707060dd40a7814d0176003c15f80f504f51be633c80910b36168c29585a909b232dc42286b48cf3024418080610b86191c2cd85a30a5616a426c8731196e1c4c6588ca90e8e32bc3588b5a834f0184398872d0b52166c0d343a981f2053211ec0611f91072e40d8764839313341e041a9870e0e0c0d48204838316b42d483a90805069e3268f2a81231cbc3968f5e80c308f42df85bd070e0e0c03085dd0392071c007827f034e1be2030c23d0b7e0e1c1c180610bb6081410580370cf10186030879f012201840518375070e092410a859b0b5a114c0e08f4700c2028c1ba8387049208f42df85b7070608141058f4503460694544800f195601643a641c1812201840518375070e09243ba409180c21e7c1c4806101460dd41c3824904320c0480382150b3616b4229823d0b7e1ccc3988383012232c42ec8205041608ac0d280e3001e070402c8ca90396029c48f85e9124d072e50985e91411070650a80a71251024603080a306ea0e1c124859b0382168c10c83010cf614b40e585bf0b7a16a42cd80908eeb166c2d680610146114c1c183750cf60afc3ef47538e621cbc59586d3164108f611e87530bba32a23a9c23d0bc6166c2d680610146114c3ba875304791dd63cf83ea8ea7178c2ee85bf0b5a16a4201840b0bdf00d47c5423d80c2028c1c38375049208f22c5c3010b151796358868887d71ccc3a983eb0bde17ac58643eb8e661cc45a385ed161d0f3627087c4847b1f0411e85df196108f611e87c100c2028c2d6859b08a61e7c1e68f47195108f663087c11e8e072c10c83011ec216fc2d1859b047a179435083ea847b0e2403080a304320c048038215043616f439987310e5a09fc14285e5186232a435384bb182a059411e877d037227744ed85e913a908f6645819507b60efc3f7883f0eea08f40dc81128fbf2a2c398872d154219fc54e47c184320c043e085db0b3619ec2d484e10fbd1f0663087c10cf60e0c1ba82bf19521f9c1e488f70ef91f9e10c83010fbf072c0e085bf0b7a168c2cd87c58a5a12423e0c67b0bc91e961e086890fde1d4641f88568dd7064c7be44c9907e21ba1e6c7330e6228ac54e85eb1535072e0e583cd0bbe32c47bd8c9c879b018405181cb0bc60dd41c382490bb616fc1c18215079a081410581a509910f360e585df0b52166c26e83cd00c2028c0e585e306ea0e1c12485db19521f7c05681cb193a018405185e306ea0e1c12482190712168c2cd81c1060232dc29590071862146450c43cd8396178c1c385db070621cc0e585df0bb616a42cd83cd09ba1ccc3988a5916762cf42f58ca8879b176c1e283cd01a632a22b5c0ab015a24420e5c56b0b7a1bac10c81cb05051bae0e0859b0ad617842d680610146114c180879f0b36168c29585a909b21cc439686eb0ea21c4c5a18b450cfa32c2375c6eb196d1d4e39987310ea51d4664a875119791e5611982168ee31cc43b8456b8b3616a426d80610b36028c2d181c106ea0e1c1248219060214ac3ca856b19151e7e2218c8a8f2b0e24051900718622a7c60a816514311dc64318a6b0bd229423a2c30105051bae397872d0b46166c5a08b3f0e8a1b54295830115d5034e39886eb01a51d462618ca68e9f166c2d680a308a632dc645874708861d123a3c81919151bae398875116c21baa37cc0210419034e3a88b190bd6293a048c4e1092101865fe80610bc6166c2d6824504320c0422687c080c3)))) (q (q (ReplayFast.packedGroup 6 0x123c52c8c7694e702441c78a7294cf17ec397872d14cd29ce2e686cf009e0184397872d0b46166c31285c3041e19142938a710bf6299a538c72f0e5a2b7c59286d5164529a63d58c4c94cf2b9c3698ae494bb064c00e86fa94b3124c1cd4a4b82ca02c202ec05d018128b61c38375007600f4124481b809e1ccc397872d0c5e18a410785b90ddd03a602787330e5e1cb437680e90b723db2371c4c90dc501561c78054903300dc1eb4055806e407a027c04f01220e3c03087330e5e16b42d1859b0f56170c2e285cf0e4610e4317821b17ba31d46248ca9003610b402a819d0f321e6c1cf83db07ca2ebc01b802107aa3cc422847238466085237dd01b074118d62e885c280ab02440ec8a4b00a9127624387a888c3261c2fa42a98a2a120a153c195105d06e600e819c820f01d440d4055820e32a2027cb8101220184398872d0e46168c2cd8819054a28b4630864d0ca2191c6588cb7195e0a9c30a86530a4e327428a82a9037201540278aa916e6094c37d86b10d76213431a41b9854e19fc19e81950e661cc43978723154e2dc45b581b904a61bec35d884d093a18d42308a58903316e439787330c56297411987330e5e16e4315821b0c5202442d685a317ba10e43d580bd195231846248a4b1032298e3cb8f27037d29760488061145a09e410c4a5b846610e252cca4714a71f542fa4a5183de2902526c63b02390806100836a949701840ee81e103b231845d78a41806a074a51fc3dd073e28f60f483bc947728ec5d581dd173528ee0ed81e118b928de00f806e946b1ccc397842b0c5e28d41198bde946b10ac2168c770b9e3d42519c2dd0d9528c61918160945f151c2964a2d807a075a515c64f0a4a123a514c781077917c635885f0944f121c3e94a25898e11fa511c4930a12123a50ac2ab037d284e25d8a0f89261232504c391001d279e19382610715198637b866093bb2f545e8838a93b730a4613838a939f1ac42fa46618d6219824e6c7510f4126fe2ee89be93970f7c68149c989860efa4dfc1f103a526de3ff8426936711fc4c3c3db09760f5a46ac40111a925a639e891f0ffe20224b3c64f091e1234267852092cb20c40ce44e78de61bbc1a884e692c314cc1d1495f85ba1b22402c443100a0ef24adc2371e4924ce0ef81be926312a4247492f8c9e12b4246848f075e133c1f7852090130f6c404492d85ce1b22290c51d0a4216c2495c02b076124a615580d2924f3d4c41149258956123248fcf7f073d23f62218f99078123ee407848091ef3e641df48ed8b4e137240ec517103923a601e88748ff71fec1cf48df87de0f5246ec5db07e60f52411c1db10452356012874e90eb176c43a4885802a3e4a440c2ab1e4921fe1ed84930e9d21d61f983d690e72b141df486f8856124c1da486b8b9200ac3a783b109ea153c2d8486989f21b22431c38d0b92170a430c3db09263fda40bc3dd077d1a1634486850e4a0cf440b871090af0f841df4855854a07640ea484f87ca33fa424c1ef0359211e3588662900f201c2da484588863cf4212483f9f0a11fa41cc0171f2520de2838102906b1b942e1483388660ed2416c34f02fd20a667380171c61202640483d4904f0784411c0150339208625d843b07b1207e28b83d507ae10ec25d881d8852203c3fb481b8196004c39e87610119206600c819c902f2094442480988761092403c81308fd201621283db08560ec23fec47f1ef20e8a3fcc3f5006e01b23fbc51709051fd622183c08fe318dc48d87c0830b061454044eb88c613aa032c18700c907e60c281f88e971c9c3a547ed85b23fc2260c185098113be27684ee893b1cac24e44098042102205bc025016d0f2e39383ca872b1ca41ca47e78e6240323efc2df1f8d1f763988fd28d7b1ca435e470f8e4a1c3a388c7250e211ae639486b88dff1c9c37f419d832606720d0c1930341067e0c9819e8337064c0cd40d98312036206ac18901a918d63958634823b061c08e4119830e046208bc187022d046e0c3811a8e031c9c38047058e4e1c1237ec7270df91c0e39387028c6f1cac31b47b58fba1ed23edc82710111f3e41387f8800f1f3c00347798f9e1de23c4c81b0f111dde40d87768ebb206c3ae47d99092201a3dec8490f791ec642487b08f9321843e447d790ea20123e6c8750f991e1e41f87868ec321543b047d590d620e23adc86b0eb51f46434884e8f8b21a441b45b5906616d22c9c8290b251f0641185928f6f20842c947a9903e164a3cfc81d0b250dae3ec836a8e931f5c1b540078e92001a39cc739000d1df61c68f5a82e7060c0b940d78312035a0dfc195037d06ee0ca81ba837b06540de4175830605d2273c72d09cd1176397845c8a071cc428143c7871a0f1a2c8c1890b211dd6395902c8ee30b7c805476580523e823a7c38d1fad039e0c880e681c3064407040e5832203921d8c38d0761038e0c880e282c306340b0417f831605fa0bdc18b02f518fe399863e875f0e341d743b5871a0ed2246c39109190eb61c683ac87af0e3c1eb43d3871e0f4a1eac38f07a9123e1c8848e89230e4424846cd8e621b32390c72d0e411b2e39886ca8d931cc436446c78e621b1a362c7310d8905e60c5817882fb062c0be471f8e5a1c7a38ec72d0e391c6e396871a8e331cb438c470b8e5e1c2a138c19104e11d361b587d50e8f) (q (ReplayFast.packedGroup 6 0xd45f58c071882136c5cb84c50196227a002c193032a30dc017838d0322063400285b3013610f42158039007a2fac6038c41098a2112001c381032206341bd838506e6064c001888b1782009c7d1400391221d841168002911700b40c6818f1f75222651b83a28ec302040c8818d0b5e1694444888b0872021c44640038ec222440c98c3d0436124c00188ab032210b444d4761832630f40ca8c370b5606442d78039007a00d45f58c41080a2e5c1ef80cb1131000e0c98c3d032a30dc002800308560e8c3f18761011a22ac01c803517d6032c5cb48ab8326065461b81910316003c0108b9701962fac453c245017d224604085af0b4a10e4448489582ca301a448c191031a22444608895010e229a448c1911122022c042889a912306440c688ab0112224251bcf790901249e0ed81bd124e1e724a0c18b031e3cb479383c1037e04340878940945b00bc07f4a07831a063c07f49fd84e6051a4f3c65309191556315862d0656155438549e388d6099c31f49df9f3220ea4e8c5e307a9271e31589b188e218fa0bcc57b02f1268608983c10ef21fca0a2c3490aea05140bd46819e4e3cb41df8681037d259e07382650429259616e895f0d9a1a3c34b8fc892a71a644af494989f21b2a49ec4f5090a13723eec2e70fb917fe3d782208773077c2fa83b9037d0ece2ff83b2925f254c08c492b8b9606ba471c435125521ae10a8347042d21562a4854f091d206e13580e48ffb07dc15a81d4809f013c4f347df809e24ba3d5c04f10d51dfe02789668a43013c29044bd809e12f23b7c04f0fbd1d4e0278ffe8b63013c2d8438b809e0e2a3a1c63f04ce1cce11382148e63013c10a81d303ae089c16c838a8917122c50f472f825226c203ac0751f251cb600e83a1151e067a375c4970ff917ee2fd83a28daf25f4084893c8cf326e4508812715d1197629281488c7325b44f1812d13bd18a618382168c4b1f5442985f510aa1a222fdc193203516b60ca876e8b5300b40d94067832a133415580668b47274451c810b1291166e3cd83a089172bf409389c68913191c2e1442580f6292a1ddc02701390e9e00e839e870f125c1d04383807a07521bec23704290dd6013815b02090716180814e8353131c3bf40f19ea61baa077c9fd13de04344a140e98da6281a05ec4af091902e633e83ba816f00f41eb406f804201ba059c67b0e1d024601180f080d312ec2414061803a0e8a027c069074e173c0488061017a0f6c0278a2d07ae06a42cd843b071e03bc399872f0b461eac0e28f510b8618ac2158435041e03a41ba80b7188e02cc2458526816f02442d681a90b3611440278a2d074e1ccc39785cf0c56086c7a8842b01de091405c81c5016e01a421d8a3b0326184c355800112c90dd61c3838306fa0dd46288be30326238a074c5cf00c2170c2d4859b0c92193c26e4069874e173c0488061017a0f6c0278a2d07ae166c399872f0e5a16a430a862b196e083c07480690dde122c26e43a7874e185465b8f610bf50e9e3d58c49012216b40d4859b08a2013c1228489046e064c1d386ab18aa3e3c2f643a7809e02442d681a90b36114412280ef091202f41f287ab070e0e0c10283a707b6197421d87330e5e064c41786ab0ffe3e3c3128425085210ac21686d30c5e206c1198be28c4b013c0488a2d0b5a06a42cd8451048a03bc24487ab070e0e0c10280b9017a0f6c11b80790bda2f1451b8b9a8bdb07740de448981de32a21d3c3db0e621cbc31c85ed0bd229da0d4c0bd07b6013c0308a2d07a903c60f781b081df02f41ed80610e661cc40d440bd81e203bc05e809081e31ccc39785ad0b4603bc2e2862b14b618a2077cca9009e018439987310e5e1cb42d685a30bce0e9c04887ab01de19e407486250f2a03c424484390c5216e435186a509763c7c0598c53194e31fc5f1801d092e10b41cf8f7908fd12261d38091071e01842e78f9e838b1eac048804f00c216b42cd8387070608141068245038a0fd436b40f18c4a1e541d3867901d202441c787ab0bce01842d685a3070e0e0c3a184390b9e170c3208cbb091203c405947438bce013c03087330e621cbc3968629134216e465d86a51e3e02ca312c3a7012203bc02780610e661cc4397872d0b5a16a42d1820f0c5e189431585b90b9e1a9421c84b904e602441c7838707060df41ba80270206003c01b8fce8cf3024407785a30b36149c33c85288daf11441ea43b99f1e20f21d3c3a707711846152828504fd17ee2d685a30b36206c07484390a520c1c3ca40b38c2202ca1d3c7530bce013c2d685a9012217ec3a185cf074e3d422fdc38f145a003a059c0b30bf61b5a51ac03702e1184639987310e5e18442fd86d316062c1c2f58a488c231cbc3088a350bd629b436a8a42946b1cc43978b710daa2bea3a9ca5918ea185451a86cf0e621cbc39685a30b36299c3588b2b165a1b543a98ae3060214b2533c7ab0e661cbc6278193003a16d43cd839f085610b4317823317c1296604884898b9e013c399872f091218ac1078a668913173c1c786cf009e0184399872f0b46166c2e1862b041e29c4293848909163fdc00483d6946b29cc30a8a69032620bc41587ff1e72296451a8c770b9e3d442158435084e01e45ef4a35803a28d41cf4a59809e1ccc397850914ce14541078c9f0c5e18ac21585b90b9e) (ReplayFast.packedGroup 6 0x2c04457871d012e25fc19a89470caa06041768b210cd2266416690210fa5270e0c5818d1386049c50d4923829616ac1c086cb128e06440c786030c0201c45a48bad008601244914b49831606344c5812713b12bee4f78afa968f010c16880d902a61aea57dc5ab07021b2c0c8891d031e2554301860114862afe0388043175927be2d783850d7e18fa38ec59d06e61c743488b049337052c4cd8afa8917052c0c5818d0915271619b870e842708b4109499b831606344e248358296062c0c68abf13de04a44cd46258d621892310c621106915f637986f10c9215f25a2c2370189245e0c8818d122e021c4c74b4388761cfa0a5c18b031a052c6174abb8c96135c2484a4d84be18da3f8c25f08ca1fc2510c3910b862aec248480f8c8e0a7c140445d8502117424746d9901e109a074c0e90db21b5451040e981d227fa3dbca4d0f6d2af60c6818b031e24d427484f312fa2cf44c1416f8f0604720aac16f08ca097c39b836b02aa195c05a859102ca04620b7c25f02dd019612f84f305aa0c74032816f82de05a455e4065863a1514232825f09e60b5439b816700c92d060c589ff031a0d0c19d809716722afa597c0b509e22cba59fc5ab03160b4416689d913da19ac3ee4b338b560e040c5888710fa1c3c33d86c90caa199c5994b3d8b3a0dcc34987209677062c0c68331066e27cc4afcb39012d080616882008e03062c093819112260c3c2d58381089e1b2c4af8b23143e179c32a870110f2246c3ba4b398b3a0dcc34ac6950e412cde2ce8373166b1c84594871e96671c0450f4b2f808a0472596c4c509052cae334866702010806021825b04012ca632486f2964f19ac4de4b258322062c486825f140128760c5818d140604a44d7472f831606343974939831606340c789390252250a4e2c9c5024e2872591c1270a8a287a4a3c18b031a063c4a38127127d2c860c5818d0dba1b542454a0583160634369872f8e5e281258fc2d7057d2c7658487f307792c6e17a8216916b2c1c45a4b198ade136a58bc785027121ce1ee8872962b006400e842e962715340b04b118af605ea587c2e30cd61b32586c26b01cd2c2e03d800696130654003481d80fe2072583c3d708d20f62582c64101d92c0e32486f49603190c38386f295ff00941d74af78faa1e5a57ac46b0c7d20661fa881895e7200c2144895860200b414d827b050216e40e08217036609841a6822911292bc6180821695d7160438e4ae7848e09041c54833805620ca572c28105ae0a0a091c5970b320f6409183d295c70e7c20883bc95c3007c7984add89023e9437048638bb2218a56dc24701b60e2c08f806a8c1b176c1f985c90c192b660c6818b060e051a39dc73b10192b5e038806d00460812124c2491f612b4e0008a8c95a306440c58f96959f192c7e4494b9296042c4ea4acd974a0f8464b4ac98b5606442d7818f00d601c40128402958f3e540ce4ac5804e026a1ddc19107752b0e561859d0b4a1e543b083030a592b0e03c8bda95830e041c2820d006a081255ec1190c761102497c35906b624bc3b64abb8b5616742f085e309c12ae6323827e956f0f941ee8ba0956b0b7c16b81d4954b0f9435883a1154a17d228cc51909052ace1fe803707a9240648881091201138e2218790873b0b54279811b073a035a26fc4e30b2e137a557c2d904c6070c10546b985aa1ae2556c58102fd2aae0eb81d504fe0a0c1a3826305be0a641c544fd89fa13d41eb4aa98bc600f4297852d0ae2134c1ec44d18d5a1a9426886cc954f11fc7bc83a0954b1e6c41d428d9fba0a32551c26107152a862f08fcc8d8b13e43624a9f898a11fa072c47501c92a760ad8146953707bc01180350b9617744df81b301222a660ea834d05ae013a463c22b042d22d620683d691630d5c2c0817c913b124c081489786a21c7a449c897116a22c44494897918e225c056889c918f029c45888c694eb08fc1078a749507090c1c54a7583e2172c10a821714ea24ac12182d715052a5e11681b0952b192431a4a938bb23f32547c3dd073d2a3624b888895171b5436e88f295130d347e844bd8ade12f2543c22d0ba218c2458c0ab015222c2541c31f07152a060048217042a06c40da8a81063e2a0a542c217042a2a0e1a3826307152a060da82df036129ee1f2839e93a300f44e84a77804607bc53b4a79805a06b253bc1b1064e06ca53ac1f10bba06c400481d494e700f41ec4a718452085a424c023109129b623384508afb15f43904a6989f63eda51dc03503ea073a448c5151475071e0e3821514ce2244135838a94cf0864190821494b308c410b4a4b8326065402182d10e9b1d340f14a498e46038a25ec4f7097928ee214880f901e120a51cc2dd14661b3434780ec85f308c417c8216877708cc1dd48c18bc600f44604a37842a0d1416c88989183074c16c8219068a226e44d821891570d3c453c57b02fd226e10a889984d20c841c5489585b20e2a448cfd1039d22361118214908b00e445345b38322063c01a80230b65000e1c0819103160dec1c2837303260654001888b186e281c004800b004e00145e08beb1156224c3b0889518391d860c5818d0602051a2d9c1ef00d500160c8818b114d000e4458003095a00bc1c6838106f60e141b98193188600145e0800f0326310c0ca8c370b5616740c88039007a))) (q (q (ReplayFast.packedGroup 6 0x19e44e189bb0c3e186c245899102ae1c0c43e86bb05a20b544c5899b0c062bd20abc14b0b3a062c0c683730d9e046636a809f8e3e025a032c14b031601944a3812702ae027c08c835b05de2cec4cd84f302b2122c59183cb10ee18ec08e814b00ca049c0c581911226251c0ab809f02320d6c17781591646122c1e5887b165e282c43c891b066627a419889f3007e010c4ec8aaf0bce18143ba89c282b3052c0328947024e055c04f81190316063419b8097066627a419889f30322244c1878159138605ac31c8623031622ec2ce8373030b1c7c390869d1f9905ae232808504421ecc3d786571086036424f803f0086179c55789d882b3062c45d859d0b5e0e141b986170c7e1c7c5498720813f06440c5814b00ca049c489818d0e561c9c4e18a1f0c361874508809f010e2df20abc1910316052c0328127122616740c6837304ae097c31c89c30c3a2cd40c8818b02960194093891304be270c0c682570c72187c508861d1646122c18780e9079621ec0ab81588233062c0a58065024e0c3c4a38181031a0dec2d281190b0a161c27484ed09e613c450c8a171336282c59e8b3f012e1aec59986cf1642199c38541198316052c0328127128e063408c82c705aa0b344f9899b13da2ce404b815509162c8c59083cb10f621c47f2816b0ace286434c89230e02270a0b5c1910316052c03281271226060441284650e1e270c33d892282ab16ac1bd85a5089e19a4581870a823306440c5814b00ca049c489830f128e06043a487d306d6246c59781190402052c03281270316276450585af070a18dc4e181538c0a18fa08cc1910316052c032812712260c3c0c6845f08ca19e44e1861f0c7202142ff4065829606440c58181031a16bc1c2818f13fe255448e8153023206140fc899b0e5213cc0328b01157e025c1a18155059e2be2032c18f12aa07e44cd84f30e5206140a98191123a062c4ff88d9029606040c6837b0b4a0d7c57c806504be11940aa8afd068605ac0b3833f06761c2c04b839d152220d4372803f008601145218adf07662aba1afc18b13fe23640a5859d031a16bc1c2837306be0d0c04b863f0e3e1c842ec83678c923f221afc18f12aa07e44cd84f3030a04640a98191123a06042d78385059f0b3c2f3863e859f1ca43a586bd15fa219c30e86bb04ae29f20fcc1850232054c0c8891d031e25540a585ab070206045a081f9170a1b342f38b4f15f21f9c3008a4300e2010c5d841f982962d040c2811902a6064448e818f12aa062c4ff8181031a2c0455f80970e4a2bec57c825f02aa1aec2c384ed10fa2bbc382866715f9061608c8153032224740c78955031627fc0a58181031a0d9c16382d5059a20d44cd8ab11672025c2b681850cd219ac2458aef0a8a13b438281f910f60214043882514fa19e4232861f15f106160c7895505aa266c163883511b216ac4b24119831e255446c85ab0caa046416382d5106a25944cd4119832224740c28a7d04ae054c0c789550296060408c858d0b0e13cc167899b02ae2d041b5411986f6169432a835f15fa1c2c0c8891d030a29f40428257031e255446c814b0b56062c0c685af09d62b7c08c85890a8614fc1f4867915de00fc02183a51486103425c864f076504660c8891d031e25540c28a7d09d62b7c04282570caa054c0c589ff029616ac0c082cf0d661e340ab80430c76290c08c87dd02ce266c394836a86bf064448e818514fa021412b818f12aa062c4ff814b0a8a0d7c4cd84f305aa13040b3892e86bf19540c8891d030a29f412b8aed15f21c9c0a9818f12aa052c2d5838103021b345a087e70c02290c56f82d1165e0daa0c2c65502a6064448e818f12aa062c4ff814b0b560e04332848b0e4e15141af836504b6097c5218af90fce187c4cd8ae909e6117c043876d030a1e340b4863b02310d7e332848b032224740c589ff0b3a16bc5768af90c3e2ba422f80870f1e1e4c06a80a301520d7a3c7c191123a19942458aed15f2187c57481530f1e0562576c5450e4e054c0c8891d031e25540c589ff029616ac1c08181031a0194232899b0d9a2d042f387751096213448d86570d762d1c1638a43106a1f7459c8adf012e13c42b687c08ccb054c0c8891d0c3a189c57c8ae9010e150c332878f0ed919960c8891d08ca097c48d863686bf114457641538296062c4ff8125032224740c7895511b20e041bd85a5070a0d7c1b0831902a60c5418e8a7d15622bf430e8af916a200fc02180450cca290c56f865503461c2c106865107652d460c8891d08ca063c4aa85ab01b20fa432b84ed09e6212c577899b093e179c587466594fa2ac40c8891d031e255446c800307020e1401f8043008a01045218adf1f26068c3cc820d03360ecc3328c4a893b1c1422f849c969f097c2328fa8969b06340c889091356052c12b825f131e18744e14abf8b3a0dcc38f471d8c36281237ec14b16962c0432a818b031a063c454871d012e2cac0c5818d12e60d0c2b18191120e24e42d58381031e1cbc50285370dfa21c443c8fe512361c3c33d86cb0bce1dd44d686030c022afc4c44b4b960219540a585ab070206440c5818d031e04b40998903114a24d438e80970dba158419b8b49130a0c4437f887110f23f9448d870f0cf61b2c2f387751302180c3008abf12d52d260c7818d1655286e0c5818d0296) (ReplayFast.packedGroup 6 0x16bc1c2863e816701940a585ab070206440c58181031a063c05981290a7204b44868943140603a407787dd0d9a1f9c4fa85e7016a2804278872b0eea212c5978825058e15844af883481df03a4032814b016604a40c5812d140616bc1c280ef164a180c31f40ef8caa02cc0a58065025a04a40c58a0316921cbc18e85390e0a21e448d88711fca06345808abf012e28142b080e9032224342d5838101de0d6c387867b0d96179c30180b5093e2802077c6550166052c032812d0252062c5018b490e5e0c7429c870510fa21ec0c68b01157e025c39280e903021aec077833d106903be0c588b3031e250c0c8890d0b560e0459789f50c0e1b2c34b8a3881d301940a580b30252062c0968a03031e250c0c8890d0a72274c168804301d219545a4872f063a1c1443b863b0f8613bc4fd866b051627aa074c14b00ca02cc096818f031604a44a18191121a010c12d8a03116616ac1c0818d0d921b342ec80b5022e036404280870c7227dc3138fc90e5e1a2c347868d0c9203a40778c1a822f062c0c8890d070216ac36680b50bce063c4a1804304b60b443b586570c76212c24f8a010c0204d44fa40b588ca118c500860113e902ce032814b0b560e040c8818d02a61bf436680b3023224e448380b5022e119423189ad0c02268a08bc191031a241c4c4804304b6055c06b40b583220634483898900860b440c58973070216ac36685e702ca05644d68775109602d408b41598322063c30080711725055e0c8818d120e2624021825b05a20e042d586cd0bce1dac32b863b1096127c4d68601134604d6278811c82330e042d580650dfa1b342f381190cf6052c0c8818b031a063c0998903126a055c4b58043026a26043008071175904d60c5818f031a052c0328133126a064448180430eea21044258fe5026a2af404b86dd138904d605a82d1023902ce0a5806502a60e042d586fd0d9a179c05987dd026a000c0c8818b0302063449c890712e626b44d181310ac61cac12f84650eea13c4022884b0cae1f3c41280d907da14d4299801b1f0104d61c085ab00ca1bf436685e70296000c0c8818b030206340c781350266240c49a898112ea1cac12f84650eea13c4022884b1236195c3e780d907da006c00387e902ae1f0429a896082af01940a5818b031a15842ae8097167a25f20a9c18b031a28740998982823301942d583810dfa1b22059c0650b560e040c680b3135e1bf43f340b380ca052c2d5838103160634099898316961f9a032c14b0b560e040c8818d00ca26ac48480b304b6097c4c589c30232266c3f3860313de1b2a08cc0650166052c0c689ab0322242412f89c302a62d342458257131e187c4dc854108be186412d898b04a226541b28369031625fc0c7893f115e0e040c0837309e6046408d8109021605a44cf89c1104a070c43d82bf072a266413a86a10b85046603280b3169a122c0c681911212095c4c7814b1356097c4e1861f137215041b0877b090e0464381415582ca05b453f811a82a706340c8890904b6262c0c7893f0b5e0e140228153136902ce0c5818d00ca02cc051897f0322242405489bb025f16742d78450816702cc0ab818d00ca26ac0a5818b12fe04bc19a818f127e0644484800303020dec2d281550d9e0bb43858abf012e1c9436d8a1b13360b543a4879301ae010422c4155831a01944d5814b031625fc097818f127e0644484800302aa00fc021804113163e4c3cc8159061a0c2c4c7819d13321dc40d1809517d505660c7818d00ca24fc059819112120554021898b008a26d40ac899b05aa1ca44d5818b12fe00fc19a88af0b560e040c085af070a1be47f2816b03f21b941d9840b041608342f1863483f3194437a416b831a01944d5818b12fe0cd40a58abf012e15b43884159831e06342d58b2b0fb905560598157031a01944d5818b12fe0cd40c889090b560e040c080d70cae05540b5899b0d9205642278b0113322e1c185836a82d706340c880651212055c06b8657016626ac0c5897f066a063c49f85ab0b3a0e040c083730e520b541ce836b0212042c186830b133e27044c78999057e13743118275144105560c6819100ca24240ab80d70ece3f9432b89ab031625fc19a818f127e052c33d815513360e74084810b02d2267c4e0870f0d3e025a0aac0b3031a01944d5818b12fe0cd4457818102b207e41b5830d0616263c4cc862302aa1a2c0b541f9831a01944d588af0296062c3958725170e270c04b86e50c2e05ae34885c282b3063c0c68065127e0b1c166899f13322ce40aa40b382ae063403289ab0296062c4bf812f066a0644484848b02b2160c2a0853d0cf226f408c8b37012e1bc40b582cf01ae1d9c0fc8fe501650b3e0c7818d127e06444848003008a01044da891f04030e9463e41f98232063403289ab09160c44393818b12fe0cd40c7893f0b560e040c087690cae121c1b586ff05aa1954364899a82d72cdc378818b031a052c08c806512fe059460d41598916056408cc6cf0b3a0dcc0c5818d0296122c0328119135505660c6806513560c443938157031625fc19a818f127e052c2d5838103021c0c438887b10fa3f9435d82c705aa0b344cf899b13322ce404b856d0e1e209433d84ed164e1b220abc18d00ca26ac0c5897f066a063c49f81911212052c0c083850b1e162422f846508b6)) (q (ReplayFast.packedGroup 6 0x4cc49a82d50322240c3948181017218e405a80d18a6e14d44c2862712ed02d60a5818d031601940208133030202cc394812d0322240c0c7893505aa02e431c809f012e13cc452859d07020e141b980b5130a02a43e0891b0c3a188c4c0825f0712045c39b85e712d60c2c38f872112de1b940d185c30bc2081205cc30d04ae1aea05ac0b302960194020812d0316063c0c68133126a0b54279819112061ca40c083110e061aec43d825f04ae20944c0863908be187c4bb409f8166052c0328041025a062c0c7818d026624d416a84f30322240c39481810dba158419b809f130a14dc188870310f621f441286bb08be119412b89771302187c31c409f80820cdc03285610dba02cc0a5812d0316063c0c68133126a0b540c889030e52060404f853512ee186c31389810c72097c18686bb110e1c4204fc14b00ca0104096813301520cdc2b086dd0e1a02cc0c5818f031a24d4279872903020dec3cf8fe50e1e19ec33e897d013e16ac2ce84dc815306340c8818b1206117c23289770c36260204fc6530dea1172020c0b30e5201940a58191031606040c6893909e60b5404f8b01015204a429c890d157e025c2b080ef00ca062c0c6814b013e173458080a9025222cc55f80970ac2064448685390caa02cc49c84f30e52000c0c089f50082117c412851b0a2e103c20a8865194a27e435c86450172170c1e28c92808301940a580a90252062c0c6809f16022afc04b85610322243409585390caa02cc49c82d509e61ca44fb804102ae062c0c8890d0302280423287b68083062c4fb89f5032224342798729000616ac2d7803f008601044e98f93123e0464068840d10ba0e947d784a113f502a604f8b010296019449c80030322062c0c6890712e604c405480450082268c05a85350a6614344d2891f040226a205ac0650296062c0c68973000606444838939015201040988f93008a010c04f8b01157e025c1a185630caa02cc16a84f30e52060405a80d110ca219c41286bb08be11944d289ad0c3e186c4c840d190760b54279872903021af43f885f2816b06340c889070296019449c80a9008a268c0218989031625cc04f8b01157e025c1a18563016613cc394818104be094406889ad13261e7c3028141016902a60c5818d0296027c5808abf012e01944b985630322241c32a80b312720b542798729030202a406c89ad01d20d8412b898d0c3e18744d2849d0e5d03a60c6818112720644483818b12e6158c06c89ad0686054c22f81350e3a269206cc25f08ca054a054c14b013e2c04032850d0a160484652409f83220634032814b01d204a4483813112720dec2d280d90a6e14d4299850b0e5e26a4385809f0086046c4c4409f829601940748129031a0644483809f135a02cc49c80fb014602a409789a6823706344d288a90322241c00180450082046c4d1891f07660e943278c6c81f706440c6890708ca097c07d411b8322063448385ab0b5e00fc0228fc5134503660c8818d00ca052c0748129120e027c4d68563016624e4279872903021fc205ac065029602cc49c82d507020e1401f820b155e06dc41a81090559027e0c68065029603a40948563016624e427987290b3a062c0c0837302b2046c4c480b50b261f0441287550f061f6443d811d131a03644d2861b02aa027c397411d82b206440c6890712720b542798381070a18743978395132e068c08e803f008a083430289a281b306440c689070b5616bc12b808901b210bc01f80450726268c302840c82ab05640c6861f0c362644381872e816b01940a580e90252063408d89890322241c23189a30c0a02d208dc14b00ca04a40ac8191031a241c2b180b312720b5427987290b3a062c0c0837302aa117c4d2861b0e5e046c04fc6cf0da6027a08dc129031a064448381811272158c0ac815508be269430d872f0c3e2644021825b026a1c0c0b388770c76046a0acc18d0a6e14d4397861b13490556021825b02a705542c9875501ad04d60c8818d120e06042c4845f134a187c30d89910e5e1aec43e870281d302cc0a5806512720b5427981910316063448689730a7203a44e98043026a054c22f846513ee28040abc61f0c720c6404286b2826b062c07489d3032224340598065029616741b9813508be11944fb8a010e421c7c30d8b28826b24e40c58191121a010c0c689730a7222cc16a84f30e5216740c0837b0b4a0dcc0b7887d109a164c28983cb0e5e1c2c3728117140202d47e485d90e41045e2f5877481d3062c4598191121a052c0c685af070a03a459282570c72187c4fb845f02a6045c31f40e980ca062c0c689730a72064448680b3029624e416a84f30e52060407480970ac203bc4fa8119026a054c22f846508b627dc50089f90c3e186c4f186390e5e279418c87030682289a0a9c14b00ca062c0c68097026a15844b98539016624e4279872903020dec2d2882510f60f2c39781f90e1504d61bd85a50d9e1c2c50241198316064448681810bce181408c40ef808a118c3db40e980ca062c0c689730a7222cc0c8890d0166052c49c82d509e61ca40c080e901de179c08b81198712280208bc59d06e617e439083670e3d03be0c588b3032224342d7838501de18fc50040ef8b3a0e040c0838506e611942c9816f0e421c7c01f8649041608342f0863481d3052c2888064816b) (ReplayFast.packedGroup 6 0x24ca3c9c4f50d510e5e7cc88130b120e5c54f41f18bba07c235fc6410d7e19ba3c0c51700fe3dcc3c08f408f1f3c9c7a9837c8f1b185475142f7832a064c729423184620bdc10b4787885618c2396c7070e5a2c023c1c7070ced1dae2da88130ed51e061cc84588ed71fdc28b807f0ed504f60b2813c8ef701ec6a6477580fa37a230ec2850c3a19d2373c4970dcd1dae25d8b4307b11da624b8f728ecf1854728419d94c606723aaca330ce91a363018fb1043608dc346437d83ba0df23a5c5790e3d1cee03d81650b661d021fdc3fb0d86182239bc6f70dc11ba603d81650dd21d022d9ca45022502462d9809083df1afc351409194ee29440f7809103aa06cc130834d156a0e2a0f8c9bf03e206cc54c81b08e5f2ad4027472d8dda1c861a587208e3b001412282208e2319dc33782e31291187e0ca861e8e1f1e6c4008809073d1c160ca8f808e03006c6be46ff8ac21aa2375c01d0dd51bf62e68db48df717146d346f18b9a1714708444b8b9a1714786440f889611242d843a380021e6c409840f0745163e2c783a28dd7064c22c46e98f0e04f2373c9b307411b9626388068dbb01fc2218b0b15e51b6e16e86cc8d6b131437545f988861ad43fa441d898a11642da8f99102617e420e84828dab106c241461b8b9e186a369c44310391af62e885cd0b8a3b4235dc497100d1ae62e685c51dd91ace1ee85888d3b17342e28f128ccf1714333469b8f021622339c5d10ce51a662e685c51b751a5e2bf817a8d23173c6cc468f8b8a173474c468d83ba2b1c2f6468b892e2a7a33ec165022519e62628497107e1622339c5cf1af119a62e78d548ccf173472546658b8a363231dc7a31e4918e680d8a8e8c4f076c310ca63033d187e03d84588c3b1abc2fa461b8b9a171477f437d833a0df42f6461981b6026230bc285033d181e1528112841b00142db82450b16081c51b809483a7074c0eb82d904190e960f083a48c0b173c75f44c1898a1302301c303042d0d6e28b807f06b5180628b8f868bff0f7451e80e88bf70aec2c545f9898a0f022f4c4c50e762a7a2c9cf7f01f5163e4db87e28b1b0e840f48589898a0efa2c3c225042d16162b88a2e8b070f6c21d89d082b7056c07f457d8b7628d22b1c5b905f60a0c1a682188ac30b8c366455d85c229a22a2c3e503c21cb22a1c18d0322026229fc151027514f618f812c8a730aec0e84537864e0c7c10b4437869a013a0afc027086e057c05045318fe60efa297c03d08790576013815d045e0262289c24303ad14462dc85b70a211436373850c8a23133c27e848c8a1b0c94385450b83c20d5a278c3dd099a122a277c18f031a03f2276c46707a913ae15d827e89d3064c355801d0971138e0c986ab1062138a1c4c3890e45138e0ed882306fa01ca268c8970d5112860ee84a0898312e440a87f6897301fc00344a1855606fc4e685e4893f28f41d0449d86060472245c3a103d20efa22ec1db104606f41bec21b06f9113e2a385b0882f3e0c0de43fd806e0ff41eb44158a2e01fc7a6440f882e1202201c30105010fb647d8426879708dc39143b39f321e6c57143a5833e196c2fa439d96121aaa1cac41508320d6a1c4c2370bd90dae1ee86fa86d306541b3c5150c2a3dca1b2c42b00c10d867db850509f60f421afc0fd1f7a04121aec151043602821adc81109010d6603e880486af005c55241c78322071a19bc07f103d0cc62ef84d0863b01f427142ef8312292a08bc5d1022d025e198809685ab00742fd42cf805e1f7a166c1931109034612f80d085172c344b3422191823f02104c23f1119081e01c8ad48403174c01784b71fed07e63298490830b08241bf8206830315bc49e416f8bb21ff20b6c6531f7d01961a5806482d70d3c588416989fe2c3a0acc5e314e5055e2ed8ab282ab0d5c575415386ae2ab205bc5e3016d052e2d98a9a826b13e44a941338b9e238a096c65305050476329828082372724261883e8233142425d8490822f08b40d781b500460854557827e81f7005c1f283a081df07540eb81ed03d62a0a074c3dd074d036617a8ae681a3119406a8673149902e629885950a5d02d626683be8167191c33a40a98a961c2a04fc187059a1f4a04bc30b05861d22032c6e90ae61c7a020c59d031606341b9814b013e025c59a818b031a052c04f809700ca0104099812d016602a42ae897d016a229455f86e50b86188c10b40b58b3a0dcc34d872081671b3c55f40a9831606340a5809f012e02cc0328041025a063c099893509e6064448187290b3a06041b980b506b20cc44b880b901522614381887b104a116c4bc857d0e3d02a6059872902960194020812d0266062c0c7818d126a13cc05a8359013e025c1988971017202a43da835d0322240c452859d06e603444bb80d90c72188c0c240d981120882068c627042d02e60c5818d114a14dc29a898512ee16741b9871f0e421a7431040b5831606340a5809f012e02cc0328041025a063c099893505aa13cc0c88903114a1ca42d5859d030216bc1b980b5017218e418680a90a6e14d4299898512ee25ec30d8981169e179c2f489750e3e1c841d286210bbe100a054c87d031606040c685930e0602a44c240b9831a06440c58903030202e42c9845f08ca25dc30f89808173062c0c680d0816b02cc0a58065008204b40c5818f031a))))) (q (q (q (ReplayFast.packedGroup 6 0xcec07082f5041e0e2c46182c103121f2c3e386b71fc204fc466814186260a1a09fc2c10676064c0ca82e105c60b7c45188f1117a042439481e303ca050401f85eb114209c447740e1819a22e40e280630156235c0018193050609ec32686510e3623d4148838b06520cac4568a8b024e398a066c0630156000c0b9827b05220a5c1c5405b80c602ac001805b11720334070838b027e0c040ba413f91a2064c0ca828304f6193432882e31d6e0554478867f11e9038617a80cd042e0bd446b837711a2064c0ca8c39186a018c02880970006013c7f188cc819b018c05580030326065445581f911d63abc066838b05ea032e80180ca819b064c0ca82b31c5e131c75b40cb829a05da02dc193032a058c0e2805a80c7025c0c9819506a6090c0e2855b1171016e22d82f680a3025c0c9819500a2228412b88c300b6018c1218def019a08cc6bb406380a2228412d88bd012e095c461820f00b6018c0558003032606543b7838b045e09ec0e18def019a35da031c2df0195016e02888a104ae08b446140518156223c03188ef04b2097446188bd00b6069411580e100a2003a02dc097041e000c02d81c304861dbc13d405b812e083c055805b04061dc4065c2d904f5016e447805100b6003a031c0ab08ee038c3ca82710156025c0018193032a0c0417a82fb041e3ecc1c588c31172095445e806305b207d40fe88a311a2042471740979196025c129825111de04fc45040979196054c05580030326065406588a102fa22e405382390f761d1c3e4809705ea0bec1c582c10312234416c82db117a228c02181e283130b040ca82ad055e043c084867b11d6228c17488f10cfe23d42bc872082ff15643918160812f232c0ca8153019622840be88b9014e08e43dc87cd09b207140c480ab0006235c06a88ad02fe079c479872706221be41608097071505fe1968210812f232c0a9817d1172065406588a1014e08e43dc87cd11ae035445687bd09b207140c4836d02fe234446b81e711e61c9c18880970df2233416380eb1145079e2ac879502c105fe4658153019622840be88b9014e064c0ca82b7042637ba0bec173043105d61b7817682e70c047d9415386820ccc19f88f511ae22e418088b08197232c0ca80cb047504fe05588368197136442080ab0196292206bc30102990356093830f05e1032e22a84770c6e23ba055c37104960de406580ab114209ac41f80d502ee22e206ac83f1196065419f823b0e46230c0c987b90f5e03544568319043d0356461819302c21564479831b043d02ae06588cb06f2092c0ca80ab117a09a413788c3107e23bc06a88b9014e0cfc11c87bf0cae16440408085011222b4470855702c102ae065837101ae05dc0bf8153107e23d411280aa81af0dfc0b981d90196232c1258193032a22e4053833f04721efc3dd86570e8e04fc6f78cd701ae079c0f18a4108c6179c16985e111b6140c4784173808605cc451413f8196232c0ca824b1172029c19f823909b2062411188c304122fc46e7813f11a2042416288a30ad21be209fc8c30196232c0ca824b1172029c19f823909b207640c480c917e204fc13988cd06260b2c37c413f9186032c46588b9067e071446b830d027d032e1b88261088e032c47a86030e3d04fe45088bd0312064c0ca813f119a0a6c2ad40cb86e2111c13082651142098c45e826711de1cac578817d11720d0c46180cb02ea228c08482ef11a20c4c186857f119905d613082651142098c45e826711de1cac0c488c306fe092c2b4813f119a05cc0ba82c511a209cc10b4175832606543a64173807e011c28288da827f092c0c982cb1fb5032e2b6834311420624461824b032606540a088a30ad205cc46682cb0df21d2409f86b70f6205d40f180cb043905ce461824b11420d0c0a088a30ad20b442b683430312064c042821d0f5a1ebc09f87d302e60b1409388d10aff09cc46b456986260c6446682d181d622b20a0c193032a010c16882ef03c60c4c18687a7119a235c0a08273055a2342223c84b04ca22841318261047e111c06a88b9004e15a414d81ac8ad3064c0ca855b85ee37bc22dc1651c5d111e2ca88c306f2064c0ca8161115a02146bb829b14f103561b8817681570de40ca85950ab615fc2bd88e703f223ac4258161115a02ac465823f04c2230c0428d8e8157116c1258193032a02ac1a0823b0f7e1ef432b87db110603542238569010a130c46182231be5212e00188950382210e0c98195047e3aca41fc301042120de23b8a48906b191424680090ba612f21b5c01d03260daa412c3e1145112f625e8ff6903f20dc33a481d80f210b421346df8a2a185436f467185ae0b7433844bd876a12f4247481187ba2b8a0e6c2370381071e0e681c68bf301f42fc42ef84b60bba048c03501210fee2ed83fa8017172c00546bf8b8e1afa404c64b09d51fe601287f8900b191449243fd8bb60ff23fec01f15b51fc62ef8b048fcf14240a747e3806a10f23efc38f1e7d1c7602d81d28ddb1c1c37645fb91f203ea164c5e10bf500a601482c8841b00e410641f1807a1c72002c0390bba0012005c00b001a07c23eec0171a311f6601d843c8f9f1c1c31847c189861eda08dc3dd023500160028245012a081c10a82ff03ee22623dbc01d154d0e8e2da83a308b11ed624986768f6708fc399479f8f46) (q (ReplayFast.packedGroup 6 0x9ec0e0821706a6013a054c0030152088c114838b05f603341a6829b04f502a609f8003049a0854133886b0715027e04f8ee90a3639a204fc5150a2e39ca04bc653091d014604b809f06060bec17a830100a2000c05c80a907160a3c0a082d90156027c17d82f5000602a41c5805106020c0c05c8097051e050416d821504562c4c07e802d012d02a60c1809f012e088c028830305ea02a20c1c88d012d05d62a4852c8153098c13380ad01520932056c29d0baa06ba04bc19503263acc04f8051028a05d404f82fb05ea000c0568245108a025c15881c7071609b4103409782ea02b442280c708da091404b8fc1089905d604f806500a102b604f830305f60bd41808051000602b411f838b056205d41b1803d156a050405c4175813e0bec17a8003015a08fc1c582b1012e0c0c180805102ea14ac0bfc291028105d6158859f0a8e02e4329848d028213841718f20815b000c1108175015a025c04f82fb05ea000c26d84e10ca60aec40485e10d4a0744171876f150905d604b809f06060c0402881278b3e14b2056c0970006064c0be80ad024e11b423480b70306064c45b88c9113e029c6fa41278442114a056c17d032605640564097813e0c0c17d82f50602014400181930b2a15c42b985750ade05d40bf80970282049c0638aa902fa0ac41c5823f015b02b40c1ce331da613347634127813e01442b8857502ea05fc0934097813e01442b8857502ea05fc2cc82fb000609cc0c1820f0ede049c06381cf006a206c04b41838522027c02885710aea05d40bf82fb05ea000c1c58843042905fe14d82fb05ea000c0ca8141045a29e416c838b04c609b4062889303d637e2077c2fb05ea000c104838b05620bec17a800304120e2c14780ef02ab16f413f40ef85f60bd400180ef001205542dc8277150206cc10781ed1135055600182f505f609fc147815482fb193415d85e10d5902b60c988b711ca23240568df482eb027c1818301017201420b9c59f0a4d03560968b1f0239027e04f821901aa049a0b3c04f0c05027e10c8243047e000c52c838b0562027a0a9c28f056209ea06ac29b04f60a042dc87ed0b51027e148827a812f064c2b888931be9016e1a7828280a3027c7d6809f00b6014400182f505f6054c04b80d502ab08241c5415385f60bd400182b315ce22341c540e1817e1a5c06140d580b60bec15f80978606038446580d506820cfc04b40d580b60b6445e80e11196093c16d88a3030e0b744788729058209cc46682f50602014405181950472035426c88f30df205fc18a88ac81c3016c16c8273013e02ae1078a78813f049c028824504320144122803900b60ac415b82c90006064c18082f5071638cc769809f02d602fc13681c7040d027e0c981f911d6131c765405b80a2000c0c988d100b602ac0708fb10282054c1648fc1013e086410a82fb1132137c38d82e511d623d44518683021a38d20a9c05b024d0506329827e824f06540c98eb281c3016c0288193032a091475940ab852202ac02880030a6e2b9a066c2fb043102ae02d805101560b7c001821905f6226a055c8d111960ce40518193032a22f412782c504721eec3a387c903ca0abc04f8291053e19ec2f38193032a1b1c75a86b111e1027e01c81ce80b70a6c02d409781c222e202dc8d100a2028c001812704f60bec04b805b114603343dd80ab11962b9c10782e5013d02ae0018195047202ac125838a819b016c45188d104f6025c18188cd058606543e482af0cf60334174818911e222e433f80e182aa23d2066c8d104f6233416187c305f6049c00181930716088c066405b91a209ec04b82fb119a0b0c09380510146000c0ca818700b62b9c1c588cb0496088c11c88c3013e1364189826f0df21cac477405b91a209ec04b88cd05860144051819300b61f2c3e387bd1fc202ac465820f019b050446140ab86fe065411c824f04a6094445e88ef114207fc23b863e812f0c0c17d833d067623d445c85810e3d016e17d8301032a062415688b9021a05ec2bd88ea80a3016c0288097052a049a04bc05b0536014413d80ab00060bec1c5805b012e083c14785d11ed5027e0d780638b7209fa028c05b012e02ac001834d027e0e2c14782d900a2038446b40518156025c1a6800300b604fc1c582dd11e21ca403188b9051e0b6c45188cd00a20c2c19a809f019a1f34178413f85ea29c2093c2f504f5033645c8183012e0d3402d80510156000c1c582c1051e0b7416c88cd11e2035447980cd01c3083c13c892b022d033645c81c511ae231c09388ad019715640b04063869a000c44a817680b7064c0ca805b1bde018c06688ab057607e44758dcd1bee131c6f940638326016c6e6805b032607146ed88b917da06546f78be900c6014404b80ab0006059c065838b05820ac4468810911460ba417082e511e2233445e80e106160c4c46b820f118503860c981950e921f4c22086b71fc21f240f282890d620aba06ac193062e196414640cb80b6064c0e28ddb11720bd446b8127115a0cb458d405b80c602ac001805b01c20ac41c585370156018c001805b01c20ac41c582f5012e070c45e82bb00a2233416580cb05ea235c1848193038a22e40c18335027e1f4c3e680d505e622b4367832f0e362a2c47a413f983e059460440e180c6014404b80ab0006064c46880cd1172) (ReplayFast.packedGroup 6 0xe8c3b083bb178e1014611807718fa16740c8818b0b4a14b428d861500820814003827910061e142148427027610ec04580c5041e245a226c4c70839021e0c8818b031a27844b680871215101600c8404882b222c5df4405911630f21e2c01b05810e8e175859d0b4a01040c5818d028e14b21b3c165162e09e209cc16502710cfe30a8890849f0d0c213420b804e06440c6820a84930a7c24e422f80320b02105c09b049e150a102cc2317e60944605412f837a2744021812e837b010c1c28373049106c62e785c280870e040c8818b070a063c422804300662b4422681b1037a0f1456b41b1889a010c0198191031621141c0838503620e44327820b159218d4102420b80aa010a0dec043006603020d8c30306cd04960c8818f004a10040364043808604942ed838f0ca23f22092c1910316211462f8191031621145d68043007602fc0d88125007606440c588450b5616742d2876106060cfc02085df0a52135c3be88b4824b092c11b8125037a2f5a092c125177e00543464125802608dc09241b18b5e0e1431f8381041606440c687650b5e169411685d10c5a06c40188438837b004c092c07908b1010e609844d175a105402183e1098219240c8818b108a16ac2ce8381031a0e1410583a3045e13642348405188a005427584db0cba30ac0de82871586049409589d8837b06440c58f27128206f421d8b4489d713ac2628acd095a1232275c191031e13aa202c405045d13ae48a8045129d13661178381070a082c12584058062175c54b4043898219242028bad0322062c4228381070a113410584d90c06010c275822d049513ae0c5818f1295010e0c8818f1242255c0218a4e89b319242d5859d09b60e4425886a10d3e0c0c3018fb90c461bba226c4c10bb219241818041089a3f22202c5ab0b5e102c4318404898306440c5884507020dcc15f84b98ca212d6181828289630c0c0964415882a2eb2226c391029212c220ac1910316211462b876106063ec411b8041158616742d28529025a1054152825b0c7503062ce8191031616bc22680c0896316742d283910a51066e0ee819a879f19341e74469832206340c78905008a24da231cbcb0032310222dc49313cd11660de84539e4e0a1a125c4530496316a1d1cc5707462e62229c1db03be3112223cf6f04dd1106796825c886f00740cf441d872a120a20ac01718ce0eae0c6818f095a28b21d4c3ab091d0e8e1f08c5a80eb00540ed8075033d0e761f9874e872b001c40a436d800e14c21b3c59d031606342d28041028e14a21b1c4c5099a32821adc42906871ffc13c422f868608bc6334343845e31bc1f08b9c868317943a8826e867f16742d2837300820354294433b877a001c3f9433998b2145c610433588860ef20a4c59d031606342d28149028e0c1c293407584b61e62001c00300e90cce0018824865f000c35d432d80060e8a18ec00307390c6e001876a8633000c1b3431580061e02189c0030dc90c4600187688353000c0d4430f80061cea186c0030db90c2e001841c8613000c31c42f780063cca179c00316150bc6001869a85df000c2c942e580061052169c00306b50b4600184b88597000c26042c5800621ca161c00307290b060018458855f000c18e42ad80063dca14ec0030e7d0a5e0018806851f000c7a0428d800625a2144c0030c250a1e001873884fb000c39a427980061cf213bc0030e8109c600186aa84df000c7aa4267800620aa131c003105d098600185b484bb000c523425b80063e4a003c003000d09660018790826f000c09b425580063dd2129c0031071094600186e8849f0e4c126c5af0b4a296a125c1e103be30da083c003020d08ee001891e8473000c7c0422f956e2ea41ef8c84845312c425a85b082ab193413f406383da0a3c0aa80630365088e2bb84dc816712dc2e980b2843f0f842fa89df077d08762f08f9c80b7194c1a4805a84270a6c0a041ff857614f440441fd8bc214e20fdc5e1057607aa0fac4ff091907ae0ea826303ad05fe158817e83cf13ec280848c83cb1934790817d03c713e42b04155801205540ea41d18c9a13aa0e3c26d01cd070e195870a834b0654784851b1d01065628b85151d15064e131806a83130d1415f418784e60ea404b418385b629a20bdc193003a0f742ff83bd1e5a2c7420c8a4682cf191c2df800d1555058616b8603086e3ec20a9c2b3052209fa09fc5c104fe0a0416c875281fb03f4081855302c104f63238280819b176c2e140a980f604f2028c0510a2e146c77e40519cfe145473b4003819a02a402885090606194437a8003027e054c13e8351042e2a8c10c415381523ec409f80a900a2142418186510dea000c1aa8166827f02a4181865115c902ae0558e630a2a3962055c51b1d9902a605580a900a2064c0774117856e05ea077ced50a363972066c2f514b102b617d8fd4815701442848003038a02b406680ab069e07040278af0819b0a44056c30100a214240a681c50152000c0c98195023a09ec1a781c1042e0984196838b05623ae428a8eae8153000c44a80a9051e08b405682d914f102b605480ad051e01440ca8141013d02b607781528153000c05480cd1f5a0bd417d838b0446082409f870b0c8e0a7405681fb022d04fe0288509032a154404b809e819b000c44a40ab80a214240e283010006))) (q (q (ReplayFast.packedGroup 6 0x20c24844178aba03fa20acfb51bf9030613d80c1042d0c161408ae5009d0996328830502c2100a072c26501c90bf617e86f506a20a0a071c26501c5103e322848e85cf17241ce8f670c1a0024173886910e90c96192808c817b191405e440580fa0a721f6c2e90a0e3eda02fc05f0a090fa602b8504877b192c26a849087773a8471382ab1cd90eae18f8347011901062e386470082170a1d1c515051d0e6e004819f07420a1444e438b888227220c8c4ab03210e1600b801b19890e06371826e86f73bac0f08eb286e711041de431d84ba3cb418e841307790d8e01784ad03790ce63a284030602070414882cf842e0d3402741238ae2048a163c5e302b22c1c2b880b684bf15d42bd81f884b3119c126c3ff0761092e2468585092104362e483b108620432114c515053908861ee839a837b06f4246420b850609fc7ec8203863e02320b3c1df06ad01060208166837b010425e41b180821cba0d1c04104510646020883482c301040b0400b8082002a0c7c041081d036602080d8831b0104573418b80821ff20a4c04114e904be020889a8257010444c412980820882092c0410e61013e020804e821f0104167410d80821eaa083c0410efd03160208520818301043b740b7808216c2046c0410715021e56984970b1d0216569849707d9020e02085b707b215c4583848d0a22113a02cc2a509761792022c6150a2a1b62021cf3904cd01063b08059182616ac2ce85a5011a020c27080430a5a07e40208c8f184a0694640807f08990106617859d0b4a010c296808d0b56020c270804103f2304c1b1818b031e01144b18a19021202145654045810616742d280430a5a02342d584e106e601040fc82eb00b210146098363070206440c5818d031e105442282bf008a1b5c4ce4045810616742d280430a5a02342d584e106e601040fc82eb00b2101420a80c1006606440c5884506720e0415f8c1306c6063c0958129010e27c44a28911008a0aac5da40438086109a043c05918260d8c1b6406d871a06c2021c06d0085020e445818f008606443fc808d0b5616741c0838506e6020c26e8107057e080c0628087016e304a083c59d0b56023404184dd0322062c2d7884508a20562062c59d0b5613740c7804303221fe41c0838506e60afc10180c5010f041c2e485db07e621d4043860f0012191c1ce866b04fd041e1258ba9172e07745cc40c59826062c0c785a2816f02dc087810d1f8502de609818b031e253c08489d6811b02340de8043071a173c550408584e60212046c043071a02347cf80830bbe30bc03f8059191209dc7b78c9b1826131428c8cb4814f0e343c5408d8b9e010a042c043005e13ba041c3ab008501b62ce85a5075614a202cc04300b2004421a808480b301640088043182616ac2ce8191031606340c7888b014e00640098b9707561fe40928c4308c6136c019806d098a13bc5f5808d02ca020c4fe8c1c814f222c0218c130b5616741c0819103160dec1c28373031e2efc00a8b8b07561fe409288d5006a10044ee846309b600cc2498bc300e213145dc81d90bd22a7c2b58416810706440c6899d01062462046cc130322062c0c6818f021e1b5c041890080db304c2d5859d076e131426d808c80b3222c0088043182616ac2ce83810322062c1bd838506e6063c05b8019002a2f5c5c583ab0ff201b44ee84db08c60f6c26285890fd61fbc3e28a4500b224440898945058e029c0ec81dd00d600d45e140a78be617d4232825f09e60fa202cc18f0086064405b8019002a2e2c3fc846306e60e041bd8385075627745eb8c13002201b41ed85890fe63e3c26285ab0b3a136c02c804300220e3400740598322016401a803317862ee40ee85ed014e245205bc0110086304c1c08191031a0dec1c28373031e2f040098b9707561fe4621846300da0f6c2c487ef1ede03fc2498a9e811b06440c5818d1222020c4be406d8322063c0388ac100d9021e2ed85ab0b3a0e041c286c909ba183c1fe80b70405010e2d285af0086021c21c40898ca612bc14f8676810f010c013824d0a85010e63980430022006c1dd80858322063404d4047898a0962021c191031a023402183a315b20312021c0c503160634021865d0291010e04680c5008610b403c8047182603140218be7000e1fa42168087010a042c1578c25111630741d383db025d021e0448086810b06340c7893b0322063c4a8808511fd02360628043041601dc2168603008f09f43af818d031e086c046823909260404142823b05ee10a40838045008e2fac0d1894c885310a45cb8021140d10a60c7818d005a03fa044c191031606340448977010a243a044c1910316063404580891205109e1818040849f17343e7420b832206345628bda818b0314127820b17b5105628d8c028777007420a43a3958a2ef2127c0790b3a16943b0852d018a006c1d18191031610a442283bb186630842168615049e1454613809709261c121ddc761018a062c2ce85a50a5a006c609818f085a0eec2138ca50a2e1162213c615084d116620e8a1102162572214c42d00360e041bd838506e610a422c8c3313b6185428a824e88b31164202cc1308d2101465244699826145c128445998062fdc30a82e4885316742d2852d0777025c24983ba884f146c12744058a3609421ddc01b04710816262841c818b) (ReplayFast.packedGroup 6 0x1542ba40bb8c3610b405d40698c3610b403481298176112a034c06902520a3427943438c2a3c62146c23f04861af430d857f0f3206e410d82b116360232034c61b085a02ec034844a817713ec378807d0d7a186c00e8443055e08e400380bb10061a7423d8422817701f42dc82af142608e2034c5b703b20754152861b085a13ec378807d0d7a0074034869d010612ec333830f0d1e02ec14686150b9a3c6a034c61b085a13ec378807d0d7a007415e868f0686145c2db84230a4210ec3f283d91ede01a22bfc4fb0de201f42bf44fb89f6083435c44fb8b7613ec11e857089f713ec225803b0b01161635e81db0c3600742dc8823033e086c1428215046e09fc1528453037516062dd800f004e1a6403c857b0d7915fe35e861b003a096a27dc4fb0c360f7c35e801d0fe61fa457182708af7186c00e857984fa0a1c7a98f2708b915d622e85718b9a171469b44fb9f1e20c435e820d08ba1ae215ec5b90ac60af213ac2850cc209d2279c5b90b6e0d1e279827e80b316dc01e81eb00b2020a127c4fb049d0c961a383248adb0b6416f8140877316e4142871307710d962e686770c62124c1b2456786e2159a2b5c5b905b60b8413f4227844e09fa105c5b7057607ae01e81eb0b72082c55a827e834700f42f183d503460f5a195c65105061bcc140832b05ae02322b4c65b0d11159e13680e08ab701fc6ee45578c2a0b022a8c16513b110ce21983ae8a7300546754525803235121a4c4b3059a1e620c5c349017d05760c580db02b909ce28a827285330a64082450d8b7640c2230c6b108c2179227cc2a502a913ce0eb828289bf005431342c78a8e13f416342a385461022110c3dd0442284c1df44b383c200540cf436780f60d9a23bc4b3103d062e120818a8177149405d437b832e0dea1d8c07f07610e8e30a83a283cb0aec0f2447187ea13ca09ac5cd02690bf632882fc85d312dc17442c7807a0b1a113c2df044d07be32081ee881f12ac20742358ba208d21c2c01d07090e9600e83a081670a7c05941758ae205d2048c02301210d56325847686a3152c28642ff802a0e920c5c03303150bbe00b82ee8223131416240499e5a0efc7938773022201240df4273888e120a113c2691fe5080e2ad82030c861734383866f05c60c9c113808d05fe1bbc10c8355009d080e32185cd0e0e19bc2ad820304e61bcc377857306a21a52127c5490ade02da101c6430b9a1c1c337856704060e441c784df09f22c6434985508407093c2e687070c5611c4321866f0406155c35f86c30e5a152405b42038ace16fc12785cd0e0e18ac23886430cde156c17182030b2e14e435686ca84071734383862b0c8619bc2ad82e30c7a080c2b986ef07560852101c55116021c5c10145678b9a1c1c31586430cde155c2fb8fc88aaf093c2e687070c5611c43a145398b2e159a27fce450886375a275c1df1a46077468d441791ee09820fac809057617840fa43058282194c0fc89e70aae1ab42ec8168824f15bc09384e082c312c40b0849c857b0c040e08305042d0ad615e82b501190a6620b848c827b0a4c14c808c81270a7c09e80bd095e048408080930a72153451843fb8f36204c37343ed8c9612421f5c5d100510e6e03c82c086a7193419c4307860209ea173c03301b603820a7c2a509d504562ed83f30b9218241fd86c109fe0b9a07bc0170eb23d4c79c804d022a0e6a05dc39101ee0c1c1f5800f029e02ec1a988a682e7165c0b9410387da040a2b3c7150d960dfc31f41df9a1e3af40ef8eaa86f715841bd8d1c8ac3076c0ee8d348a6b158429a853b14bd158652b853314a90cf62b38725067a1a0c63c875683d32a3c0f488168abb01e4147410d805604322adc6430b9a1e0a2acc4ff02d228cc13f4557825a019435345518c861bb22a7c14103eb075c09640838b72020a09ac5c50b7616e42db813503ea28e22a1c6a90d4a0d2c3a541d783d6075c55a83aa8a7b17241b14539890a050c08045318922123c2698529894e02da213c427108d14861cf85830845141e40482bb050601940f2414d8b720f740a6881684470f5c11183d487d317241f445058ca60d8a1d4c5d3095619141d683a91fed140e208825c8a0316e424642298c2a08a2279c0371032068c1ea44ef8c2a110c11444eb850a2ae2273c29f1571137624b831889b71794089877910b51366031829b050209fc1af82090ea5130600b8d14897b15bc296437387ba0dca10ec2bb0439018e158806283f7194423241d18c9a054c01a81d10bc20aec0fd82830756075a23bc00904b3177c26b81b5892212340d9c3d9160e15c42a384fd016d032e19181430195055e2e4802507fa23540d5815709ea153c2bb8259016d002e2e5800b1f9503361c780cc82570d140da81b305b204aa239c4ff0f2507be2ec81ee872b0e5423f4469871a17ba232c303059f0a04167828287d321d446e83f3034715dc0d142e98c8e174c33a838d005e080408182e907d2003a231c6b114a60972167c2d7059e086213ac27304ea139a1d8c6150a360a3a1c1c5e3070508d61168234834700bc1d88ff708ce068a22cc47708e618ba227c44f07ba272a227c84f1d0511061f281e1086e2bdc2fa414d8976283c1d040f79456149418380f7029910e60ee8436877324cc1dc87a30cb6166a214c51f1261109e3e882668107)) (q (ReplayFast.packedGroup 6 0x3de001805501ed053630a827081ef124c03484bb0b9e17340bd80f703ba02ec088844b1abe33442fd8a14822305ec250866902ce330207bcdc300d2000c0c0849309a6133c2e68dc102f6173c00185b90b6e1ac4079803d00b22164428879b1ea61f143e8865f0dee03dc2ca81e1104e24c42f885f5043602dc31983db09da18ba07bc0fb199d03ce0798d8680d3000c2e785cd02f6179c2dc808313ce00f401b84930ab201a46c88d871b2603ce2858cc680d3000c01b85cf0b9a05ec03480bb9b42371c669801d07ca0ee42a2406982f607742f38197000600f401b818500761734034844b1abe334450a83e501ee1e72034c17b03ba173c3588a6500d235542ca8d45142a00542bf87a280d31ac40ee8167171a2e2466082ab142a132c25f87a30f3a1e84793879b0ea2097403080690d0d013624b84c70729000e071804d017603cc00e86fb000603cc24b85c51ab6131435a82c3052d03ce2e283d8809b038c0268111029a05f43488669098a03cc15d85cf1b4103ce2dc84f304fe00d41428595096603cc42b417d829a0444071804d0b9a0f740be8db51b8e0aec6af84f30d6600d43f58cd103c203da0bec01d029a0444071804d0b7205f46db82bb09e609fc01a8285199a12cc7a988310b1e099a0bec3dd0bce125c33c85b91ac20aec279827f006a0a140f2414d8222038c02685b91b5a36942e685cf057636ac6cb84f304fe125c01a82850a8a332a088c0e3009a04446d285cd0b9e36ac6cb8d570d62125c2638a25101a202c4298f530d120a9410f411181c60134088844b0d221ac4261817d0b2a00d427982a50bca0d043d2885910261b52088c0e3009a173400e83dd0222066c0a68d588337125c3e0414d8d620f7433c84cd016a05f43f78ccd0ea200d40ff868882230f746da84c31abe07a4088841905e1038e02685b90b6e05340cd85cd003a07540018dab1b8e0f746af84cd077a07a42458799107610ac249848d091e15bc27085a703ce13dc1e081d903c210940718a40878300742dc819f037217cc142821b0c660a041a8862e83ab066c0a6804d03aa36b42e28dbd07ba0ef400e82610b1e08346a782f3057a35ca0eac1d51ab90ef62dc8f990f3616141df43a58976116a0eac5c51b72066c00e8479009a1ac41d284cd07ba07a440b848b0fd61fbc24987c50ea217d42f282a503a90e96358819b003a01345e68bc9077a1bac003825b10b609f43cc821f054a179434384bb099612fc4f38493047201a679c87d10cbe0e942a086d107c61ea42438068877b01f41068d46843f16e4279827f006a0a142598cca83ff0a94279419b829a013422586690b9e36846cb85c51b361334358817d0a1a3322071c071041a038a0bec1e1043d053602685b9057620240ff8283029a05f41de84b1033507966ad85451981066e02685cd0b720aec14185b70ac61c7c2a181e505c617f4046823f03f905f6242806502f9053602685c5021716e424785cd0b72141a026c04d02f6173c2e68d910216362c6c485cf1b0e00740cd84930299066e1ee85b9091a12ec1df87f3057a0b446b3414d8b9e361c1ee801d06d6127c2bd858e8217361c00e8d8907ba125c2c68d52809b01346d440e985ea1ccc04640a98b7216dc24880650d4501360bd80e901a61e8c7cc879b0796013400e814c809b0f2c0bd80e901a61e8c7cc85cf07820774069879d1ea6173c25d85b909221e8c3c4875d0bce065c6aa80a91992061420384df07c20054026828502160a040a289d48153173c01084bb0b72355424885bb001e00cc6a280a9023a0a141e6819a8153142417580a90b3b0af46b443c190ae0f04664859d088635122cec0210b763cc21e5c0e902f60f2c34880d31e4e09743d188131f32167436a83c08b3b03a40bd83cb0d22131433443cb81a63e3c00e858f04e105ee00185c50b9e366c00e817b0176125c16983ca82f717142e78d9b079605840bd8dbe860708dc39940e981d2199415285b904fe000c2db85c5060616744f381690b3d16762e2859d0b8a0a942dc827f0caa078c14185b70962150a181c5c50b9e366c15285b90506000c05d849706060c646df459f8d5216766de82ab1ab503a615280e90b720a0c1818d950b9e361c15e85039ace05ee03f842281d30a940ee859b0b3e16743f080e90a0605ea2cfc5b9050609fc18182851b5e10dc7a9861504cd16763ea8f2d0b7216dc1ee88170bea12ec35786810d52370a2cdc5cf1b3916562e78cc88b2716ec2db85b90c6a36022c8c3dd0b01163e3f487f3102116262e68dc08b0b12ec50783a48b03110c03e833a8aff01f412d41d587ba16e42db81d903c2075401a8ccd091a12ec162841906d915ee20f80068aeb05944d045719e5a205a290c7f3029913ee0ee82ab0c41112e2e685cf1b3d10962e68cd085d30a7c1744423803a155a1ecc5cf1b350f2e15e8d6c862f110c067428d89ae020a094c5bb0b7216dc2e286351afd02ee2e28db080d3198c32f83170e05000e00182bd0d1d000e27d86f100d2112c22186bd0c36007403e82870ec6000c34c866707961092034c6bd00d200f435c80370ae213ec378807d0af501a62dd8003087a1a62001c61b085a04a403484fb0de201f435e861b003a00dc01e85710d72000c3cc858480d3186c27d86f10d7a007403486b90176112c00187990f46) (ReplayFast.packedGroup 6 0x1d442b48a24820700bc059829f096e040a123c285087108fe25d83fc829f076c12e82671e4e3d4c0df814f018904b62e5812b805a04aa032c1f9025a01941824221939e2bdc21b421f8a9a14b20bdc5d70a09051626b84d3099e174c255817b028a02da095c29b0255063e0c783d482570504095811c8227192c08940cd8b8e033210ec5cd1cbe398c30a821d1cb202ac188421d8c2a0dcc130879b04ba3cb42dc822108261854130879b04ba3cb42dd85b906e608841608443085a005c6ed8d6515c233e2107c2ab1c3507fe410841c83eb02340f982be83d7383c2218f0a83d3185428a855c831f133c0c741e7888637aa0f2c2bb0c9a12d20ebc2bb0c9a0a0c15d85e103ae05520efc6a30db61ab2068cf8f08b9028601580a0801300bc25681df075e0fd40178009095a134c1d783b507de0f0c1e485b90a62034405b41df805e12b428083b480b3194c02c40fb8b3203ea0d5c3f1035600dc57f85b709f9002625183f1075a0ebc004851083b3173c28241d580760f4a0dcc653059d067627a85288313172428240d18a9a03420bdc5d30c8a1c442a5840e82d302dc0b4817b0b92102a0bdc02b094e10ca0b4c4a7106505161f78ff7075a002423388de828714fc082413587e60ea2098c0270fbd00c6018823482530a5c430838a80b3178c24680590921044e2f08abb09ae01642464111898a17e206ec4eb03be03740f08edc81a3041406880fe82170a0c18f827e8213007438040fb8b2e15bc20683d081ef03dc00c80131a1d03de6bc8015199103ce00e80171a2503760ed81de81a30b841b040c583b610da054c653071e07ac2e140a589861fd2027c241048e013c1d58216810702340c6803301ba0382038c23f05ea0232030c5b90b6e294414d8849041e0a0202fc02d09b1016601e82c680070164249800300be360c6a885890ce604a410682bd1a82359403d816505de331401a84f3054a136c25d84cd010635ea02cc00300be360c6a885890ce6173409485c50b7216dc246848f09761b140308d7b03d6016415288590eee083415e8d410cfa3592030c56f09761ac42dc83b707ba205c27087ef03ce13dc3a889590bca04241528a0d028a0a0a02fc0030ce604a42e2820b03ea20246bd8035198a042c249816901f608743f084bb0ae1012e2c98003800605ec02f804b089617341058d9103ba00740308071054a0ae40df819d0f46086c12d82bd163608546b8808d04821dea038c5cd0bce082c6c881dd0b720a0c13f8331063e0a141a5808d086e1e5c79383030bd901862dc81528097166c001817b00be0184038804b00aa02a2025c069107a02ec0ee801d07ca03ec2f982ff0f2e3d4c3ad8f27009617b413e80a501a102a6030807103ba17342f385b90b6e333426b89e701521e5c79380d3054a09fc23986fe815316e421b828502820a0409a80a880d320c47c7806880e3007410585b91b162aec146835509ae00dc01d89e7198e350c24980fb0a8a1fa4142815305e60a041af81431acd018602a8497003a01c405d806105860cb205dc7e10fd23c9c418806880e3125c10580710902331c07d82ef0f3610841304071901a202c7938f531e7201a407d8cc680d316e40ee80d30c2210da02fc5cd02f6000c02f81e100d20154668406982f6017c0ee81e100d2000c2db805519a6165466386b1003a00f40f58cc1054a131c1fd88590d11017e00180550b1201a42e7817b000616dc02f8da10b2a355426384a11b0e07ac15285e510b21ddc40982cd0226120c098859c80bf01a424b85cf0b9a05ec2f380030b7616e42db807119a602ec1f285451b261edc142803d03d612ec007828105620f5c45a805f09fa04043d9875280e3125c2e7817b000616dc1ab8cc1098e11fc088880d01e61f54429803d03d60a94230406980d205ec00185b90d221bf45e98bcf1b6e00743588055199a0f940f08357088201bc2fa849b09320a14428883b107a09fc3ae879b10620a946ac83a703721794265804b04ae117c2bf8b3080df1f147a983e503c20bfc1ab406982f6000c03480f71b8616e424784cf0b9e16dc03881d903c207740c482bd03ca0a940f58cc700de03140ea41e5803a133c25d85cf0b9a079406281e903a9079625d85cd00de334466181ff0bc901be2db803700dd062600185cf02f6112c6c3805910b6167401e85bb001e00441684071800605ec03480f71b8616e424784bb0b9e1734038851d0a3e07940c481e90896368c30a834083d300740f48dc91aea01640ffc2d110b507a630a814d06820b446b8418982f601a407b8dc30b72123c038851d0a3e079425d85cf0b9a07540c481bf1b923e3c0a641e58006173c2db82a503d6075415586691ac618540cd41d59b0e140c6ca40719b8607540388d8f05563572038c1d5000601a426984cf016e05ec07b8dc30b72123c25d85cf0b9a06242258d5f1b22007450a84fb033a1e8c3ce828504361e6c7a987c502820a041a28351057e11642b582d900e20e9c21583c080e3112c1ed83e500e210920c4c5b90d621794428885b1ea61f147c785f5037e361c1f28437198e0a140a08281081206220eac00300d2134c0bd80f71b8616e424785b703d6162402c88510fa20af42968275093901be1fc83d508da01ba0cdc26704e23d4c7c78437037e0a141528140830318540bec2d104e1)))) (q (q (q (ReplayFast.packedGroup 6 0x204c0f7414f829e387a0f7c3a519f904d60fd8069004a39740f781b3043a145430a801d026908761c785150c2a00741308801103a155c03e83111bd21f646b841ef9d4618541308263102621b418c82a9092612ec35f81ef0dee1c3436f4135843a0c4409a421d86223a1a0d9c01d065a3a9a071c07d09dd01a6034802503f6395407181b31cea39e40ee8e7f0c2a39dc05ac64b07220c7413882610b5a33f44188f99054a01940aa84bb050a1fd405a41b381f639da071c2031ced02ce6b88ae10ee901a60fd8025044201a472c8e951d1a185405983091d0102ce746838f03663e7a034c1fb004a0e4432585c301f60874034861501c501a600e8e8b1d3a01a405940e3803a192c1c8831d0336098416a81dd01c6340c5708386843b395c10e8e5a84433a3c101c391159d03ee26b864b1576092c07d848c836701a413840fb836628bc01b80fa84030064182417584ba1e3c133415784de099c7b78f5302ae077421c85ad050a13e20abce991d061a2c7124135861638a205dc493092e080c72f40b5833e377c0088f30816702ec2904025804a39b201fc493055900961b280251d52185473080b501663a9401f8e9b04de3dbc0938e930a2a04d468481571d1238ac0a7c4c5055104d61388831054e21b425982ef050a0a9409a403f83123a4c01f85150c2a076c00a827104de0bbc41884c9054a067c142813584f60bac12a86e081670804059403f9a1223542498368804b0d9409a8e5d016a0094059803f029e05d430a83bb0b5905d630a826f1ede077411f8e82829f3a9c7458e9d09861284716403f9cba009405a8365026a00fc1af8615029a09bc7c78f6f029e055e1fa8037075100fe72e8025016a0d9409a80b3007e061400a81db08f202e41108615029a14541778831054a0e9c0cf40b38c8e174c01784b7020602cc14f847705461b2a012c1351cba0d9405a817502ae095c01286150a2a09bc7b7816719fe00bc166416782ce2352166c4c3082e21fc23e40259a161e3474580250b920b320abc15704ae342c30a826f1ede00bc1ce8ce50926289212bc22101a3053441880d0844300540ed8ea704ae38b2100c2010802040a09ace5d016a0d9409a8221024f064409343878afe3792093c653095a049c7d341918ca600242568fa710aa279c269852c82eb02d42e9838d091104d60c48e8e822b0fcc2e48191095604d446e81750759014e3068053022a24b21b2c0b50ca201b218ec2711062076c00a82ef02bf18440cf4145828a201205ac0b51cf5031650a8e1e816b07ec05a80c51cc2057c7448ea90c2a00741858e2a82bf007475485150c2a0984400881d1ae6009c2bf87df1bd503160fd80b508f20c7400e80c51ce6027c30a834b1cce0984400881d1ace009c3ef8ddd00fa113470e40c583f602d4062815e82cf124c18c415f9d4618541378f6f06960aa42638e20810f145430a826f06960984400881d0992099c79c8d6b0a2a185400e85c502ce08cc3ca8e8702be0bd4043870b0f0d0d2e30a834a847f130c15441678c8e35ac407829f04660bac39b8364818b0c740fd80b508f202e411f81670c2a14541308801103a09bc7b7814d1f1e099c79c8f53071e0074062814f006e0ea41ed838701da10f46b843a987160f5a0a7cd0303ba285467240c5807e076c177814f018a061415283a7850a09ec17583810cfe1a0c53586c514c1059e0b38ea706270e3c07641679d3a125c0b3835e847f08fc18943a587fa0e2e25d82a8847f18541378f6f029a3e3c1c78fc90c8e18541338f530a2a117418882a9047e341a189c78d06250d7e02a8d0a86270e3c7e486471d4e125c1898e2c863b07ec05a84791cc602ac30a831d1cae0d2e2618272863b398c1c7820f1cbe03b632380ec841f185418840b583f602d4730820f1d250c261ee801d063a0c22198c39105aa2b846b9420f9d52185473883511d3607740cd40b583f6083c7398e690c2a0cc4735825d1e5a0d2c73383dd016a38721a5ce530c2a194c13383910b860b542e68d671cde15f40378cfa8663083c1a88e68841f083c74781fb1cba0d4400e82a506620d7c30a8e9d06963a2c3d183dd07650d7e152825d1e4e0e4432982d50b86012c4ad872286630a941af86151d3a07741c8865301da0cc4753879d0f4201bc3e287511a1600dc230435f854a0d7a1b9cae11bc90d7e12e8f2705de01541b04247812e049e09389e6841f07ec1aa820f1cb208867468e9503ba05347c78a151c45083e107835f048e18547458e9d07ba07741c881410ca60a1407682211d4d091e138883104ba3c9c1c886530b860b540718723046e091c792436181a6340a1afc01d0722050432982850b860d7c30a8e9d09f638b21afc27105aa20c40258439018a15f4681420f841e396a1abc0790789083e73186150722050432982850b86173472f820f06820e9421343559d1e0d461c8855e8697034c74e42478556091c71243319c5a24a474e42d5885a157451182d4865b125c161418f8076063c1eb42c3865a0b0c11c842111110c1621e8d68860707742d64247848e0502177c1db0b590b3e1f0838a8253130c0178128859b130c09442c784e2099c52e88310f8a124c30e8436852f0e3c3f8428d871e14ba13ac5ad04e20a944188617157103a606c82fb01d1095e26382ab142a18843d187a11026) (ReplayFast.packedGroup 6 0x99a059c1951d4102960328e8e810f39b42f18e8480df01e46b94067822a000a032c065014a000c3c685df0bc2059c2de85b71cba019c73380870221019e2ef85bd0b6e07740cd8363016a39d2032c003014a1e340b38e5d0b7a16dc03380651d12021c0c4406580ce01940b38e5d000616f42db80b304ce16f42db80871cce03141f281e100de04ba062c5bd05aa35ac2df81a280cf019472e8167014a000c2de85b70bc639c43c6811104ce178c2de85b700ce33ec1f281e100de0492033c5e3006e05c2032c0030b7a16dc1b1806502ce39740ee80a5018a18547548e8b1cfe0f740338e2c818b077412e8f270336031473e4065800616f42db8363014a000c3c681671cba07742df85bd02de39fc0a6831d106233f42d68037054a019430b814082df02940b38e5d03ba1e340cd40a5800639740b3818f014a05ba0cac5e11cd902960ca8e85010e0074052841f083228fa0d1c7e319fd06562f18e6c82e316fc2de82d502e2359a0c7c167000639740b7801d0d1906261b18e7c82df16f42db80b282cf004c74b412f858e3a1a092c2c71cdd02ce1b18e7a810f0f742df85bd04c20b541b58f9909260cd424684bb10ae02ca009c0030bba39b400185d90026045475085bd1cba1e340438e7b1d463a3c18e81671a09021e2ed8ea3010e3a3a08ac5bd08c9004e00185dd002639b2088c3631cc9004e72e800302c216f42db83630f1a17642de80131cfa0c74684801d0b7a0984198818e802704443c685bf0b7a39ec130831d05aa3e646828d6f15c2004a088c5db1d09040e0448121017a1c2425e402580f235a2001c025000607ec029c2bb0c9a0554141808305c60bec038812f03f9004e6f384430392389a001c00303f600940c480bb1d421e340888e21032a3a02001c053004a000c08a803d0312004c1fa881913a2088c2bb8a6d0355004e012800303f6062408a803d00263a843c68103034a01f42e7812502de097401e838d034610f41ed820108c618940f084c719c904962e781251d2106966f68dcb034e378a009c1fb00060e347308cf91bb6386c72c80ab00fa1134009843d1ac9062600181fb024d045601e8207041a091423881b280a7009400181fb00a60454001802508d207ec0c481f1034a04463c68ea31d1e389c0888de6834b3a240d28cff1d02378400a807d089a38820f8ce631cc2395c6ed83171cb106260c48002822b0094103858b03ee091415b812e80a700f446e88e90aee07c40298451022a23b2107c4c3055d082e7cc880106b108061178d7080a700f402988e911ba11ac2bb845083cf13141394195832a06a20f1c8fd04c105be74e8d031c4a145400a844c828b131c1544125807a14141f481a31a023a341ed81e108c5045608a814482371ac40f085f48007000c73d406584023952001c0031cba007401280bb00ca01f46f340a5800e1fcc13e8f3907ba2b8c16040658f1a0b02001c02500063974032816f059200746f385911d2d001630a84468007000c03280051cf6007401281fb014a3aa430a8515017637ac0f3807d06b502ee01c82450b16299c5448124814b0d2c751400580ca000c0128e551cc200141a58e62800b02ec261811b08fe396c40680051e5a02946ed40659cba01947424159885a1572032c0651cf5055e11482610876204c1c5815880cb000c0fd802503c607c401e838f00ca0e8c216815683c707c43c6820f1bd9069e28a81a880cb01f403c81a68007009400180651cee396400e81e31d1a082c74083dd0b020b246f1420b804a000c1c7864d0416170a0f1c16f1d2a0b246f1807d084505be3248fc9001a0be43d9816f011a0ad42894065843e000c10e8391004a0aec4048065010603b40f141f383e607f210fc02503ca000a10ec203000508461ee801d0dd60cec208823a80073a3c0018ea083df2114122820704da1c740074003800639ea0d3c43d1a7d000e012835502c2397400e83910ca6069c123849301da170c108821d0c2a0b5452e81ef000605c422742119d3a1854108421d9c5a13c47454211803a0e447128e83099a122c130844f05aa3e646b687f506e5069e012835502c20e4401e80590a9e12ec15280ed0f1a069a107c07d0dd507be01a844f04ba09c413083bd14ba1f544188e831d0e0bfc67f41b38ace074a0d3ce9706823a7a0c7c57f1bd502ce6b780b31a09023e04782f50421055e21e8d6e829f15fc13040b7816e0fdc0c7403f8a2a18541d1842b005e00fc1e34025804a39b2088c515022104d6325802f095a3e9c246829909aa087a034c14509ae192c55d848d094601a451740b395c2379a034c57303bd009601280690c9a01b2041c64d0a860a0a034c13503f601a423c8025010639540288e7f1cf218541378f6f04ba3c9c32680d305520a9425d86ad0e1a0e0417582828107009409a806903f6020c0a781b30c2a055c28a86150c9a0e3c00e831d04c2200440e83111a0e02cc160414f88f2398c055820f1cbd020e09a8069004a19340fd814f003a069c30a831d04ba0984793829f02aa3fbc15282b3057209d42bf836103ba379417a8082834f3a740ee83131d160f7427382a5034e1314716414f8c9a11e473180ab0b9a1854131886d053e203c17586e10dee1ed4156413583f601a401281351cfe185472a81ef1cea0984409814e83df193430a8261063a)) (q (ReplayFast.packedGroup 6 0x33c00d8d8102c23974077821c82c3194c18087450806061c54e85231059033e02486530672056c6fa806d019d056e0a68049072208f475f8d1500da05820a6c39300921814282410d8fba3b0a067ce5d01de0c32063c64b005606f425180c707da148c0b484310499031e26a814d021901260248ecb018e07ec036815b1c65031e0fd8ecb018e3b4c32683391cba0b2c71940c79d960d2c76a40499d963afc71984c5009237d4221807d067e3b5425c8265054a15d472e4049898a0e340fd81b31daa3454154880d1e5a215c76785c900920f3c7694049898a0aa44068f2d10ae3b3c3b980cf0876031c75982ab0091031e01c8245018e3fe40b186068267191c19c40e5805610d4099823301ca1c8a0b0c6530227005c1ef825d1e5a0efc509811282b70e5c130413d827a2ae20a6c3ff0339051e26286d2825b01fc03241298b9204a2095c3010f29048e15283068207092408140c987c20db204dc0c90135047630a8d3a822f145c18d85b703c1043e03e81ff06b5039e03f825a81ab023c37540b780f21baa043c0870005011603c8515085a04744c380448153098400d842d0e1d023e30a8f1680df017418d405f8036069202ec6151e09016e00e801b1aed0026004803b0446002401d80a7071e194c02d85db001200ec0da80b70b42134c21e84a9126210a411e854d011e039c13f828305220bec027828b01c1016e02f800903f600ec5048011071e10f47ab805d047a058402d8653015201bc78140a99d6e087c0958ee080df01bc0fd80d304b607243cc87a31b7a0df46c140638b6609da02fc05f0151009603f802480c3018c03040a98ca60e3c02e812d01a9023e2ed80090076282412280a9040e045c05f82b703ea023c0e3405d801200ec50481fb0ca607e44f385470672092c29683d304be017409140d5829a002401d80d5036e016c032815b021e00240fd806d00ca00ec504801102f9043e004803b03f60e3c504801100fe155c329810f0ece0c7467b410f9412004421e807f021e07741a181c91b7d0356004803b141200440fd815b02c2016c03280d503023ae206ac009007607ec0a6815b02c2016c032821f09d1016e18080d500b6051a0a6cebf02d606dc004827d00ca00ec504801103f638ec03f82d1021e05340ee8f0082d700240fd86530076056c0b581f913ce048c19c8a2e82d7056c76f8161801200ec1c785e3048a02a410381ef03a605ac134883e82b70024080c38f0479039e0c1816b02020a4415f8371069a039c05f411d80360472037c07f00dd04ae16a8d92823b10b43fd881c820f22c40bb834f0d59018615b806080d30154100404b9d86006c6c2400983b20024025806900bf194c095805f0239012e004829b09390026025800900aa03da004c04b002205843298107095a00247d3819113ce056c218824e82c30a341158161023908ae02581150402083600e80151a4908062608ebe83fb3aac00c8d8683bf14e441441ad9d860054694411182220074292419b807a3aca0b6c0191b41058613680688047008c11a412d8bb63f22034c12d00d10476329812b053605b4016827f068a0afc1bb856d0ad606b4016829b067208ac07e411380860e82025c24702c2012a034c4d71576177c034852303bd012e10086530096177c19c80688097012c02c827105a20a24032404b809603ee0a780d38c2a3c72025c04b0512049a025c04b0ca60ce403282d1029a3b52025c04b0402194c19c806501f60aac168814d0afe1e8c0698f1881f71d9c71d8653063a066c0ee805519e103e6257837480db185476a40598c2a3852025c0f90472044c07d816101f2194c2f1838f0c6a03e42f18059097600f43298347054a0a24032811d00fe08341588113071e01b42e181fd0096096411f827504ad096613a825883fb1e540388722823b18540fe40618412023414a82f50239017e030805e84b338141a08e0284af38fc1a08e3c81f3058407c41df93ce194c0a980bd094a1b3426881de81f712bc05e84cf0ca61734273829f0ea901a603480fa81f303e412b82588513194c19c40f98ca609f426b8abb01f2279a0e4c653039109f632983010e8a2a2406a4275885a099c79c82890b060e7a139c43d1a79094e129826084db177c1c78a9484b3087c160425780fa156a11cc239048f00b411a423f807a01642a784bb04770a9418742398bce0832081c5cd020507d616c81f4845f0bf41954071848601c2054c5e30151048e2b781228447192c12c42038bb2080a07bc38501ed088600b8a7a8113173404441538c9a054a05bc4cf016d087e30a8ef2843b01fc14e420d84023bac2f1803d0a9e0a9402c88ab0976051c0b38e49061e383a0a3c65307220c04201866d001d03e6291830108061d1407c882d028d082e03e85568403176c1a841fd9ca20c3c70a41f180fe145c1ad414382ca050a0f0c2ad10de0a3a0d5c4c5035502de2ed84d3016d072603c8007100610b440e8a23047106ce1c6860a8357111c3fb41a78986131471f41a5885a2a320d1c4c5055d0656210841f1f11063e0b187e6831313143fa417188a622020b7c53d1c01043e2298a14820f12b40878431020d050e26682ab13410506105826081cb039404e412f844a0232092c517061904561c78a34822337c400d8d4081e310ac1ae40c5892611ec0a140b581e2) (ReplayFast.packedGroup 6 0x60a035c80f053e0224257812101960412033c29f01f2040a032c1dd02be0c0a02dc4430809015e2218ef6808f155431f89b10b42070c543403f885a07a2015c0790151004e0fd8013095a025c4f3856f0a0a0af401781270a5a04d42a6854901fe0ebc02b80a6802700c41748013011e00ac1c6802f1e623c5c706807d00aa3c1c2218067053a16dc15e851b000500ae0328013011e138c6984013802600ac02a85150c2a0e340178f3104de3dbc01f82a9098a382403e85cf03c100fe6ea80e31c8500ae0098065071a00bc7988e151ca201f402a8f0f0886011c00c802b1b89004e01f8065005e1f7c02d806b1a56004c679406b8c2a138c032405b9a763c3c00a8069029900fe032802f00b600fc0688cde807f00bc032805b01a233cc03e85150c2a06dc13781e11ede16dc2dc85c9057a05140c28d390ac202e401f85510005016e02d805909c6338a02dcd3b00fa076c00a8e51050e01d47938285142a3c74326806b0806016a035c51700fe005403a82d304f2107414287851fde0bac062406983820c0411b82170436249a033c1411c1901960328049005e019c03282e90b9e00ac28a861500d6004c0348d7a80d73544034c07903c1019e032801b1d91019601e803b014d018e00480c680b7019c751404b81de012a029c05b03f900ce019806a809b3abc01cc039000100f66fa80071d96000401e8eb2808b00ac6bb403d807a010600d8ec6807b00f4323880f09ce0c0415282e900d2033402a8e5d1d9e345403d825b0f3d00f60fd803c807f05e4083403d803600f401f861500fa0104040801b007a00fc30a8261102601f41d18229087e111418c82c105520e6429d84e5187e30ec80040419d7e0f146c0403f9d923b5c7618497007e012c161403f9d86045408682c2807b3b5403e803e8057173c01584350f2a08cc1da80a10c62154c191870a806b110c14e4007803600d2000c007000100d60048ec6802718540f340018002006c76380550002006c76380011d96000401e85e3071e004c0fd843d01ee033a009c0010036063c76340018002001e0dc80ad05ea1ecc0bf808c8003001c706807d03f6001c06a8000800f001c6ea8013000e000400e80411c26193415d8283059600d2020c30b032a113420d80468027001c02080131ba501060038013008201e401e838f04e5010600381fb00b2004c0ab8dd88027001c000801d036e004c2f0864d057607440eb81550506042c01e828519b612e43a282fb0106016404382e300fe07c4038808d069207cc0f5401383f6001c00080590026382c70c838f0bc600f4022843d1a9d004e00381fb00b2131c0038001036e06a419785170a2a014c70b40078002007400381a30026193415d81e50ece1d1402040138002007400381a30026393a020c12500c900d618080648027000400e820f000f001c009800103f600740d84013800207ec01e81d7003a06dc0c8807b033a021a003c007000200740da838f2061001e00380130bc6390a009c007000200740fd81b103f606dc01e819d010e1d9c18d40078002007401a80070bc606c2003c001006a001c263801d0026010403e804c802700740ce806f0476004a020c0630081013602680950899018e26381b7054a0c3c043830100fa018a037cfc10706090c0fb80c0800f00d4000801d029e001c30a8f0e800f00740db838f033a03b4043807b000d014e0998086806b131c000801d097219440db82a5061e0ce4043400180a63bec0298e0100de014c01a80b303ca00040e881de8003110c00084c5067e07440d640b3857619343a2806500f6145c1028e3a80df014c059806f006a38ec00084c508860cfc0c340b3806a014c1328065034e0602037c03500a6069c157405380a611a4059405380de00d470680531c8e0abc2668f1480df11a4029806f1c2607ec07d406f806a01bc06481fb00b204a2064c20f006901be01a806f0192384c15784c500fa05aa064c035041e016470782cf19bd01be132806500de01fc1db816b098a011c178816d03d60f84670406f80fe130c1578cdf0192383a01ac06f037a00d477b40538576178425c8052806b071c1c6803500323d6c6d441c7802a34aa0dec06f071e00f4008800e80df01bc0de8e08800b001428c41bd80de07ec0de81b7033a01fc04341bd80b20b02037c06f036b07ec0d8c20b1e1d01be0fd818f00de3bea0d2c237043620fa037c03d0bc606dc0ce806f010d067601e85e3060208c40e082170f66090c0d8808d05620c1a0c8c5571e39063e01e80a6800f131c2268287000e096c1ca87d510a61e6413886150a663c646598d3b1e36143c17f86b1092a0f9c34240c180e203020c3c01d1e09060622186008233110c03e81e302320a72063c5c9018d046e1f0811a8167005400c80e5199d01960db8067000601940598e8f1bce0c5c75141778886234a0b6c2f30fe61fd20b5c3b71c9a33d427f8332819f01b476a80cf1be905a600e80191b2d056e00e80151a3d03be00e80191b45038600e816c8087010c11040bb80fe1072024c0491d89025628a8f108073091401c80ef017616f42ee8095042a299c17d80e104d602341588a3b044e073a0a6cea305963942035c0db003e01aa031c4c700c6063c226410f8b7a0ce2077c2450381033e28a810e803707ec0a68ebf0092056c6fa806d0886))) (q (q (ReplayFast.packedGroup 6 0x39b40fd806f1de50056174800580c6009c1db800500663bbc00a83eb1cda145c0188d8f00be3b7a00ac015000a00c40678026802b005403c824700a6011a00ac0051dde0054069803104ca011200ac0430c5213747794005804e065c015801500320014029804d036601046fc84c5018d01360958cc6800b00ac00a801d004e39b428b81fb1de6016c0028df91dbe06cc67440418256354a015ce3700da009e77280411dbe009c01d80370056066c07280951dca009c01d804c808338dc77280630056009c0cd801d008200bc7778517007637e412882eb101d01060158087025601940408d8e805f145c04e4027804e00ac0208087005e00d476f402f8056010404380631dca00bc05e4095802a006466340858c8e025c1b7837f06ee2b94149813d012a0bac16e86f70cea124c04c40279dca029c013406580c614541328ef280833b941c7804104ca0c040878ef3014e3b7c042842d025603b40328eee810b018c28a8085101e3bba031c0411dcd00ae77280310055013606a8df8808301040048ee4808708cc1168d76808301040268eee808301040218d8e8083010477886530012091c01980c5015a1f540508d1d017e046c76f853d1dd501063298009048e00cc06280a91ea6019c0218d8f0142347405f80151dbe0b44736840300c60a1402040438012091c0218032818b37e4047c6530189010e00c80c8805b091c72e402b832e009e04787df005a3b7c04787df004234340138d77007610b402185db0055010e0218eb081ab15fc03040bd80fe02f200fc237003d034e0958d8680a704ac0294005898a0012068c02b19a1033e1db803280cb362c6c384dd1b290106020837b033d008e0118064819b008c1ab40cb804605d205bc023016d0326011839a80b7008c02d40438046010a015c0230055031e01181e2818b008c08c40bf8046044a05ec023022d02e6011831c815f008c40e40858046021204fc0230635027601183108137008c30f409980462b72046c023066d01de011826280e7008c370406b80460952033c02304e10136033806a805301dc023400d8b7600a4006403380363ab200fc02300e500360268033003e003201ac02309d1007e152801f046e024200fc21914ce08541a2812e801b00cc2e08283021609fc006801f05f6023406f822501320854075819280670a441bf85bf016a000c1c885c104fe0a0416c8033007a07ec05c8233006a145c46788bf03322312048c02310bd00d603f802303f60e441c6838f008e00740288dfd006a3bd203dc02302f901362df80b50006013404e803d0122007c0118df900f60bac1c8838d071e38dc0b2809f1db63b8c00e844305a204dc143880302a21d8c80980af0856026a04fc38f071a0bac71b80230a2e051c128801d1db1027602680b5013a0dc41bc837f031a0b9a04ec5c1013a09fc019c09f05b60b64019409f868a007c3a9808d0642186204ec0db001a0c7c04e83ab0316023204ec2e105be00ca026c5bf016a000c1c880910b82007c141828105ae02f4026809d1bf2036c05f8587011a0c9c1948618813b0e44048838d1db600741c78ee30046110c03f85c105020a141c88091003e0bcc18682f71006142404f821b202608bc21580df013902f601185c105020a1414185bf016a000c048838d071e007c03f85171c6e03140638ed9003a02f46fc836705ca03c417b40bd85ae036c05e80bf801a02fa063c023012238dc2df80b50356000a062c023012216fc05a8003071a0c5475540c180460c5205fc34d069e02fa05ec04f05cd02d62e08338812316ec2df8091007102ce0118252815b008c12e40a98046099a030c02304c1002e01184e280030184101802300c2002c0008df9048e00f412e8f270ca602a416a8e131a961c8c11b88811ba902a6329816f00c100060a58000812b0234338813c8017002c04a8df880170184329800b000102560118247007a194c18e8cde80c3018404a80131bf10256000817b00c302546fc8001042602546fc80610001025605482a5016602b404a40b38166011a056c161015902ce0118247007a00741818dfe815302a40568023048e00f412e8f270712091c01e8dff003a011a056c023048e00f41338f530ca604440328dff05aa3522054c6530e8a0256123812c811f091c01e408180460562036c023061501a601180b48097008c16240478582008e0fd8023008e087a011c06d009601b40fd8023002a01a403f878c80db091c0fd806c80d315e4011404b80d2008e04a8023009501761428122808f00e4104822d0ba2085410b814900ba0c940f681af0542011a02ec5d1045a271c54340598026347a025c081007207ec02c821f0c2a01f43b3805d0f1a0d4c0e0830101a608dc3ca8013009605c202ec1fb0ece020402c807d0c2a00e410f803d01523c3c221814301a601740fd801d04220b2c1a18203011d02a60fd87670102016403e86150072087c01e80090026023c7828517003a113419680d3052e3c6a02ec01300b9020604a80a90102024e11e8021012502a60fd80950c2a3714050c23d00421c8c3ca82330c32090406c815d052204fa049c5c1012e0ddc19c82910125025e0748219009e0a0204ac1fb0239024e08f80fc8113091c00d408380263c1203ac0131a5101c60fd8ef880df185418a406b89ce01ac04980bd0042) (ReplayFast.packedGroup 5 0x91c00c8003001a007401e8009014200b40608108801b000c123800d007a006c0138001048e07ec1a980ab005a00f405080c1010235f200dc247020200f200bc02f004d00360028247001a006c06080168037003412380350149000e0008247000603cc033802b1a0200a40008003003634cc017c1530c9a025a014c2f319b9006e00080050006019c7c7802900361c8a014c001000600ac680824701e600a4666402b8002001400180671f1e0d4c0e08d33003708dc4408cee8007006c095800300c207ec123803d003a15fc015401b81823412006c00515e2070410d823700d2017404840038726091c00180f7001a001c03680cd198100361238393000600ec07b8061100200346828301021e203c1fd80d0801b07ec28b802f015e334401c8cd4800704c4123800700360014001864d003a0034123812b0182059a015ccbf007e338a00cc005048e002c01e80190602070411b80671f1e3c94152827b0522013a00cc02d00fe02ca00bc0cb02cd0056005803c801b00540024007800a004c006800702563a12003c007001a00d40308247007a028468880170256039c72b400d800e03341238d7b003a003406a8d46801b03341238d7b0016024c6654007848e3aec0038e75025605a40648d96800f000403f8ef5000a01c428a8c6918ca091c75d802b00ee01841d883190452347c3c288130a76115c01087f709ca15947f387a91f561f5c01882ed00f6003400c8f310eda37ec09c80068063019c418807710da1e1409d8073162a10bc045806b034100ae123800b1d75009e00280038006000401580270142024a015c001048e012405b80011a6202846d940038056000c01881fb0696020a018c02b0062024c01940398b9a0212019c02b00b100c605080588057000c01580a1006207ec6978061102605146764031848e130c060804b0256059a015c003012600ac66581fb00f210b41d18d2e805707ec1a58d3a801302d411e4003801208f40d985c10b7e0284123802b1d820ce4070807b000500ae2e085bf048e00aa004c247014634b400980091a4e16fc2e0802b81820ce40014009848e345c0098d27003a01b4004402780263482006c169001a056a004cdd7047a33d2003c0131c71000623c8005048e000403382d1014a02a47a980270c96001c0048745050a0a940d081a50121009e23c8005048e009c03f80a5036e09f2013c001008d002632984028003001c00e8011048e00241c88479004e3cc4011806110020004047816900e204ac052805711a5009e0028013041a001e12380068047004c002401580ce20c4011400b801600161238039000a04cc00a80631dbe)) (q (ReplayFast.packedGroup 4 0x3c003800b0bb600ec01180050006019c04f8f8f1cf6003415281cd1e4900361838537052206340e0400b8002001c098805500761f7c011800503f6000c12381b701ba002c030806710263e3c008810f075210340df8173054a003406b401180c2000c01180070fbe0044012825a8017008c00281fb0006091c761800b00e9003e0078023000e000c02a8d24801f091c00a4009848e001c004803b007a00dc005802300063492004c009000a000c01181fb000e177c2de8247021e176c2cc8719002600f405c838f001e004473d809b00423362009c0010006008c00281fb015a3c9c03088130b4216642958455000e091c0db844900a2120c24084bb09ca124c0ea83f908de11d40c280dd018629bc29a8237067a06ea004c023000e00140018247036e002422483d507f20fdc23a80dd003e030a004c001000a07ec2cc85a1000e149c58384bb00460e3c00180131cf6014400b80bb00120fe40464017800e0e3c21e4013801e071406b88ab001b03d418340078002004c00381fb0006008c03081cb1002005c77e84151bfa05dc03e805b001a14240e28163039a02c200bc1fb0006008c00380611026004c00b8e070a2a2cb46e8401780c23e640fd80030312038c7204013802e001c0058088801b000c73d4009848e004c07b40038002) (ReplayFast.packedGroup 0 0x8023000a000c77d40058012))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27881 : (runProg 6 (evenMask 217) (s27881,get4 s27881 0) p27881).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1.H3 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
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
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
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
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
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
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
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
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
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
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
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
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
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
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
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
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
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
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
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
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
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
  have Z2501 := (m.upC 48 0 [52, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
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
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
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
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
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
  have Z2840 := (m.sepC 55 (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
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
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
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
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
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
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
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
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z3894 := (m.poolC true [7] [16, 32] 0 1 (by decide))
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3938 := (m.poolC true [37] [16, 32] 0 1 (by decide))
  have Z3954 := (m.poolC true [44] [16, 32] 0 1 (by decide))
  have Z3977 := (m.poolC true [7, 13] [16] 0 0 (by decide))
  have Z3981 := (m.poolC true [7, 14] [16] 0 0 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3993 := (m.poolC true [7, 22] [16] 0 0 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4029 := (m.poolC true [7, 44] [16] 0 0 (by decide))
  have Z4101 := (m.poolC true [11, 44] [16] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4129 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4169 := (m.poolC true [13, 44] [16] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4197 := (m.poolC true [14, 22] [16] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4221 := (m.poolC true [14, 38] [16] 0 0 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4233 := (m.poolC true [14, 44] [16] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [19, 44] [16] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4349 := (m.poolC true [21, 44] [16] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4389 := (m.poolC true [22, 38] [16] 0 0 (by decide))
  have Z4397 := (m.poolC true [22, 42] [16] 0 0 (by decide))
  have Z4401 := (m.poolC true [22, 44] [16] 0 0 (by decide))
  have Z4449 := (m.poolC true [25, 44] [16] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 44] [16] 0 0 (by decide))
  have Z4509 := (m.poolC true [26, 62] [16] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [28, 44] [16] 0 0 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [35, 44] [16] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4601 := (m.poolC true [37, 44] [16] 0 0 (by decide))
  have Z4617 := (m.poolC true [37, 62] [16] 0 0 (by decide))
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4629 := (m.poolC true [38, 44] [16] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4673 := (m.poolC true [42, 44] [16] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [44, 55] [16] 0 0 (by decide))
  have Z4697 := (m.poolC true [44, 59] [16] 0 0 (by decide))
  have Z4701 := (m.poolC true [44, 61] [16] 0 0 (by decide))
  have Z4705 := (m.poolC true [44, 62] [16] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [16] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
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
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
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
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5938 := (m.poolC false [54] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [15] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [63] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6065 := (m.poolC false [5, 34] [15] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [63] 0 0 (by decide))
  have Z6073 := (m.poolC false [5, 40] [15] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 40] [63] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6113 := (m.poolC false [6, 17] [15] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [63] 0 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6119 := (m.poolC false [6, 18] [63] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6239 := (m.poolC false [10, 17] [63] 0 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6295 := (m.poolC false [12, 17] [63] 0 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [63] 0 0 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 33] [63] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [63] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [15] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 58] [15] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6638 := (m.poolC false [40, 54] [15] 1 0 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6697 := (m.poolC false [54, 60] [15] 0 0 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 60] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h3 h9 h37 h50 h51 h55 h57 h69 h74 h75 h85 h89 h117 h118 h119
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u37 := posOk (f:=f) (i:=37) ((cell (p:=z) (x:=36) (s:=0) (by decide) (by decide)).mpr h37)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u73 := (R u89 (R u74 (R u65 Z440 65) 74) 89)
  have u10 := (R u74 Z459 74)
  have u21 := (R u85 Z1042 85)
  have u25 := (R u89 Z1254 89)
  have u32 := Z1625
  have u96 := Z1626
  have u101 := (R u37 Z1871 37)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u54 := (R u118 Z2734 118)
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have u33 := (R u49 (R u37 (R u1 Z1678 1) 37) 49)
  have good : Claims4 f s27881 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3668,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1031,Z5264,Z1031,Z1031⟩,⟨Z1860,Z6164,Z1860,Z1860⟩,⟨Z2671,(R (R Z7133 u55 55) u119 119),Z2671,Z2671⟩⟩,⟨⟨Z247,Z3881,Z247,Z247⟩,⟨(R u89 (R (R Z1305 u73 73) u81 81) 89),Z5470,(R u89 (R (R Z1305 u73 73) u81 81) 89),(R u89 (R (R Z1305 u73 73) u81 81) 89)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z6574,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨Z3009,Z7454,Z3009,Z3009⟩⟩,⟨⟨(R u74 (R Z508 u73 73) 74),Z4745,(R u74 (R Z508 u73 73) 74),(R u74 (R Z508 u73 73) 74)⟩,⟨(R u89 (R u85 Z1509 85) 89),Z5747,(R u89 (R u85 Z1509 85) 89),(R u89 (R u85 Z1509 85) 89)⟩,⟨(R u112 Z2281 112),Z6786,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3181,Z7758,Z3181,Z3181⟩⟩,⟨⟨Z777,Z5069,Z777,Z777⟩,⟨(R u96 Z1653 96),(R (R Z5938 u55 55) u119 119),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2437 112),(R (R Z6955 u55 55) u119 119),(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3437⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3760,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨(R (R Z1119 u21 21) u54 54),Z5306,(R (R Z1119 u21 21) u54 54),(R (R Z1119 u21 21) u54 54)⟩,⟨(R u37 Z1891 37),Z6298,(R u37 Z1891 37),(R u37 Z1891 37)⟩,⟨(R u118 Z2777 118),(R Z7298 u75 75),(R u118 Z2777 118),(R u118 Z2777 118)⟩⟩,⟨⟨(R Z298 u69 69),Z4029,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1348,Z5565,Z1348,Z1348⟩,⟨(R Z2162 u10 10),Z6646,(R Z2162 u10 10),(R Z2162 u10 10)⟩,⟨Z3045,(R (R Z7484 u55 55) u119 119),Z3045,Z3045⟩⟩,⟨⟨(R Z616 u75 75),Z4862,(R Z616 u75 75),(R Z616 u75 75)⟩,⟨(R u96 Z1547 96),Z5780,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2333,Z6841,Z2333,Z2333⟩,(R Z3262 u119 119)⟩,⟨⟨(R Z908 u50 50),Z5137,(R Z908 u50 50),(R Z908 u50 50)⟩,⟨(R (R Z1736 u33 33) u50 50),Z5994,(R (R Z1736 u33 33) u50 50),(R (R Z1736 u33 33) u50 50)⟩,⟨(R u112 Z2478 112),Z6999,(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3503⟩⟩,⟨⟨⟨Z152,Z3826,Z152,Z152⟩,⟨(R u85 Z1177 85),Z5363,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u37 Z1988 37),Z6366,(R u37 Z1988 37),(R u37 Z1988 37)⟩,⟨(R u113 Z2921 113),(R Z7361 u75 75),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z348 u69 69),Z4333,(R Z348 u69 69),(R Z348 u69 69)⟩,⟨Z1413,Z5668,Z1413,Z1413⟩,⟨Z2202,(R Z6715 u75 75),Z2202,Z2202⟩,⟨Z3086,Z7529,Z3086,Z3086⟩⟩,⟨⟨Z648,Z4921,Z648,Z648⟩,⟨(R u32 Z1581 32),Z5827,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2362 48),Z6887,(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3323⟩,⟨⟨(R (R Z962 u3 3) u51 51),Z5178,(R (R Z962 u3 3) u51 51),(R (R Z962 u3 3) u51 51)⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z6048,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u113 Z2518 113),(R (R Z7031 u55 55) u119 119),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3564⟩⟩,⟨⟨⟨Z183,Z3861,Z183,Z183⟩,⟨(R u96 Z1229 96),Z5403,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u48 Z2047 48),(R (R Z6436 u55 55) u119 119),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R (R Z2968 u50 50) u57 57),Z7409,(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩⟩,⟨⟨Z400,Z4601,Z400,Z400⟩,⟨(R u96 Z1451 96),Z5713,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R Z2240 u75 75),Z6746,(R Z2240 u75 75),(R Z2240 u75 75)⟩,⟨(R Z3130 u57 57),Z7595,(R Z3130 u57 57),(R Z3130 u57 57)⟩⟩,⟨⟨Z721,Z5041,Z721,Z721⟩,⟨(R u32 Z1633 32),Z5857,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u48 Z2404 48),(R Z6930 u75 75),(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3375⟩,⟨⟨Z1005,Z5213,Z1005,Z1005⟩,⟨Z1828,Z6096,Z1828,Z1828⟩,⟨(R u113 Z2616 113),Z7073,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3686,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1039,Z5269,Z1039,Z1039⟩,⟨Z1868,(R Z6239 u75 75),Z1868,Z1868⟩,⟨Z2675,(R (R Z7141 u55 55) u119 119),Z2675,Z2675⟩⟩,⟨⟨Z263,Z3894,Z263,Z263⟩,⟨(R Z1329 u25 25),Z5513,(R Z1329 u25 25),(R Z1329 u25 25)⟩,⟨Z2115,(R (R Z6586 u55 55) u119 119),Z2115,Z2115⟩,⟨(R (R Z3023 u51 51) u57 57),Z7459,(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨Z518,Z4763,Z518,Z518⟩,⟨Z1519,Z5751,Z1519,Z1519⟩,⟨Z2295,Z6791,Z2295,Z2295⟩,⟨(R u118 Z3201 118),Z7781,(R u118 Z3201 118),(R u118 Z3201 118)⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5077,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1657 96),Z5953,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2462 48),Z6962,(R u48 Z2462 48),(R u48 Z2462 48)⟩,Z3447⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3764,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u85 Z1126 85),Z5327,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨(R u37 (R Z1897 u33 33) 37),Z6324,(R u37 (R Z1897 u33 33) 37),(R u37 (R Z1897 u33 33) 37)⟩,⟨(R u118 (R Z2781 u117 117) 118),(R Z7304 u75 75),(R u118 (R Z2781 u117 117) 118),(R u118 (R Z2781 u117 117) 118)⟩⟩,⟨⟨Z309,Z4148,Z309,Z309⟩,⟨Z1378,Z5580,Z1378,Z1378⟩,⟨(R u74 Z2169 74),(R (R Z6660 u55 55) u119 119),(R u74 Z2169 74),(R u74 Z2169 74)⟩,⟨Z3049,Z7488,Z3049,Z3049⟩⟩,⟨⟨Z622,Z4880,Z622,Z622⟩,⟨(R u96 Z1557 96),Z5785,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R Z2343 u101 101),Z6847,(R Z2343 u101 101),(R Z2343 u101 101)⟩,(R u48 (R u32 Z3283 32) 48)⟩,⟨⟨Z924,Z5141,Z924,Z924⟩,⟨Z1752,Z6006,Z1752,Z1752⟩,⟨(R u112 Z2482 112),(R (R Z7005 u55 55) u119 119),(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3510⟩⟩,⟨⟨⟨Z161,Z3830,Z161,Z161⟩,⟨(R Z1199 u119 119),Z5371,(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨Z2010,(R (R Z6388 u55 55) u119 119),Z2010,Z2010⟩,⟨(R u113 Z2930 113),(R (R (R Z7384 u55 55) u75 75) u119 119),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z353,Z4397,Z353,Z353⟩,⟨(R u32 Z1420 32),Z5692,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2206,Z6721,Z2206,Z2206⟩,⟨Z3101,Z7538,Z3101,Z3101⟩⟩,⟨⟨(R (R Z666 u69 69) u73 73),Z4940,(R (R Z666 u69 69) u73 73),(R (R Z666 u69 69) u73 73)⟩,⟨(R u96 Z1601 96),Z5834,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2376 112),Z6895,(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3327⟩,⟨⟨Z972,Z5186,Z972,Z972⟩,⟨Z1799,Z6065,Z1799,Z1799⟩,⟨(R u113 Z2551 113),Z7035,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3575⟩⟩,⟨⟨⟨Z187,Z3866,Z187,Z187⟩,⟨(R u96 Z1238 96),Z5408,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u112 Z2061 112),Z6535,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2985,Z7416,Z2985,Z2985⟩⟩,⟨⟨(R u74 Z496 74),Z4632,(R u74 Z496 74),(R u74 Z496 74)⟩,⟨(R u96 Z1458 96),Z5720,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u48 Z2249 48),(R Z6766 u75 75),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3147,Z7617,Z3147,Z3147⟩⟩,⟨⟨Z737,Z5056,Z737,Z737⟩,⟨(R u32 Z1640 32),Z5862,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u48 Z2409 48),Z6936,(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3393⟩,⟨⟨Z1015,Z5230,Z1015,Z1015⟩,⟨Z1839,Z6113,Z1839,Z1839⟩,⟨Z2645,Z7079,Z2645,Z2645⟩,Z3641⟩⟩⟩,⟨⟨⟨⟨Z35,Z3703,Z35,Z35⟩,⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),Z5280,(R u85 (R (R Z1089 u69 69) u81 81) 85),(R u85 (R (R Z1089 u69 69) u81 81) 85)⟩,⟨(R u37 Z1874 37),(R Z6272 u75 75),(R u37 Z1874 37),(R u37 Z1874 37)⟩,⟨Z2679,Z7160,Z2679,Z2679⟩⟩,⟨⟨Z287,Z3977,Z287,Z287⟩,⟨(R u89 (R u74 Z1336 74) 89),Z5537,(R u89 (R u74 Z1336 74) 89),(R u89 (R u74 Z1336 74) 89)⟩,⟨(R Z2135 u73 73),Z6596,(R Z2135 u73 73),(R Z2135 u73 73)⟩,⟨Z3030,Z7471,Z3030,Z3030⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z4778,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u32 Z1523 32),Z5767,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u37 Z2310 37),Z6797,(R u37 Z2310 37),(R u37 Z2310 37)⟩,⟨(R Z3235 u55 55),Z7795,(R Z3235 u55 55),(R Z3235 u55 55)⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5100,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5960,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u48 Z2469 48),Z6968,(R u48 Z2469 48),(R u48 Z2469 48)⟩,Z3456⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3771,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u118 (R u85 Z1130 85) 118),Z5337,(R u118 (R u85 Z1130 85) 118),(R u118 (R u85 Z1130 85) 118)⟩,⟨Z1963,(R (R Z6336 u55 55) u119 119),Z1963,Z1963⟩,⟨(R u118 (R Z2785 u117 117) 118),(R Z7310 u75 75),(R u118 (R Z2785 u117 117) 118),(R u118 (R Z2785 u117 117) 118)⟩⟩,⟨⟨(R Z326 u3 3),Z4197,(R Z326 u3 3),(R Z326 u3 3)⟩,⟨(R u89 Z1388 89),Z5603,(R u89 Z1388 89),(R u89 Z1388 89)⟩,⟨(R u74 Z2177 74),(R (R Z6696 u55 55) u119 119),(R u74 Z2177 74),(R u74 Z2177 74)⟩,⟨Z3054,Z7495,Z3054,Z3054⟩⟩,⟨⟨Z633,Z4902,Z633,Z633⟩,⟨(R u32 Z1573 32),Z5801,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R Z2347 u101 101),(R (R Z6865 u55 55) u119 119),(R Z2347 u101 101),(R Z2347 u101 101)⟩,(R u112 (R u96 Z3309 96) 112)⟩,⟨⟨(R Z932 u81 81),Z5146,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨Z1761,Z6018,Z1761,Z1761⟩,⟨(R u112 Z2487 112),Z7016,(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3531⟩⟩,⟨⟨⟨Z173,Z3850,Z173,Z173⟩,⟨(R u32 Z1209 32),Z5377,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R (R Z2027 u101 101) u119 119),Z6398,(R (R Z2027 u101 101) u119 119),(R (R Z2027 u101 101) u119 119)⟩,⟨(R u113 (R u89 Z2937 89) 113),(R (R (R Z7394 u55 55) u75 75) u119 119),(R u113 (R u89 Z2937 89) 113),(R u113 (R u89 Z2937 89) 113)⟩⟩,⟨⟨Z372,Z4493,Z372,Z372⟩,⟨(R u32 Z1430 32),Z5696,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2223,Z6728,Z2223,Z2223⟩,⟨Z3107,Z7554,Z3107,Z3107⟩⟩,⟨⟨Z671,Z4957,Z671,Z671⟩,⟨(R u96 Z1605 96),Z5844,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2386 112),(R Z6918 u75 75),(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3335⟩,⟨⟨(R Z984 u81 81),Z5196,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z1812,Z6074,Z1812,Z1812⟩,⟨(R u118 (R u113 Z2555 113) 118),(R Z7058 u75 75),(R u118 (R u113 Z2555 113) 118),(R u118 (R u113 Z2555 113) 118)⟩,Z3614⟩⟩,⟨⟨⟨Z192,Z3873,Z192,Z192⟩,⟨(R u96 Z1247 96),Z5412,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u112 Z2070 112),Z6548,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2994,Z7421,Z2994,Z2994⟩⟩,⟨⟨(R u74 Z500 74),Z4697,(R u74 Z500 74),(R u74 Z500 74)⟩,⟨(R (R Z1487 u21 21) u25 25),Z5738,(R (R Z1487 u21 21) u25 25),(R (R Z1487 u21 21) u25 25)⟩,⟨(R u48 Z2260 48),(R Z6773 u75 75),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R Z3155 u117 117),(R (R Z7628 u55 55) u119 119),(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩,⟨⟨Z741,Z5061,Z741,Z741⟩,⟨(R u96 Z1645 96),Z5866,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2429 112),Z6943,(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3399⟩,⟨⟨Z1019,Z5252,Z1019,Z1019⟩,⟨Z1846,Z6119,Z1846,Z1846⟩,⟨(R (R Z2650 u50 50) u51 51),Z7085,(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,Z3649⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3710,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),Z5298,(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117)⟩,⟨(R u37 Z1881 37),(R Z6288 u75 75),(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨(R u118 Z2773 118),Z7172,(R u118 Z2773 118),(R u118 Z2773 118)⟩⟩,⟨⟨(R Z294 u69 69),Z4009,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u89 Z1340 89),Z5550,(R u89 Z1340 89),(R u89 Z1340 89)⟩,⟨Z2150,Z6632,Z2150,Z2150⟩,⟨Z3035,Z7476,Z3035,Z3035⟩⟩,⟨⟨(R Z588 u10 10),Z4843,(R Z588 u10 10),(R Z588 u10 10)⟩,⟨(R u32 Z1533 32),Z5776,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2314,Z6805,Z2314,Z2314⟩,⟨(R Z3258 u119 119),(R (R Z7839 u55 55) u119 119),(R Z3258 u119 119),(R Z3258 u119 119)⟩⟩,⟨⟨Z894,Z5122,Z894,Z894⟩,⟨Z1730,Z5978,Z1730,Z1730⟩,⟨(R u112 Z2474 112),Z6994,(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3495⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3794,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1169 u21 21),Z5357,(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨(R Z1972 u101 101),Z6351,(R Z1972 u101 101),(R Z1972 u101 101)⟩,⟨(R Z2865 u55 55),(R Z7353 u75 75),(R Z2865 u55 55),(R Z2865 u55 55)⟩⟩,⟨⟨Z336,Z4233,Z336,Z336⟩,⟨(R u89 Z1399 89),Z5649,(R u89 Z1399 89),(R u89 Z1399 89)⟩,⟨Z2183,Z6704,Z2183,Z2183⟩,⟨Z3075,Z7500,Z3075,Z3075⟩⟩,⟨⟨(R Z640 u9 9),Z4910,(R Z640 u9 9),(R Z640 u9 9)⟩,⟨(R u32 Z1577 32),Z5823,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2352 48),(R (R Z6879 u55 55) u119 119),(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3319⟩,⟨⟨Z941,Z5160,Z941,Z941⟩,⟨Z1770,Z6030,Z1770,Z1770⟩,⟨(R u113 Z2508 113),(R (R Z7023 u55 55) u119 119),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3538⟩⟩,⟨⟨⟨Z177,Z3856,Z177,Z177⟩,⟨(R u32 Z1216 32),Z5391,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u48 Z2038 48),Z6422,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2959,Z7404,Z2959,Z2959⟩⟩,⟨⟨Z379,Z4536,Z379,Z379⟩,⟨(R u96 Z1444 96),Z5704,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2236,Z6738,Z2236,Z2236⟩,⟨Z3115,Z7588,Z3115,Z3115⟩⟩,⟨⟨(R Z697 u10 10),Z5018,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨(R u32 Z1627 32),Z5852,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u112 Z2390 112),(R Z6925 u75 75),(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3351⟩,⟨⟨Z989,Z5203,Z989,Z989⟩,⟨Z1817,Z6080,Z1817,Z1817⟩,⟨(R u113 Z2603 113),(R Z7067 u75 75),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3618⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z3877,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨(R u89 Z1293 89),Z5416,(R u89 Z1293 89),(R u89 Z1293 89)⟩,⟨Z2083,Z6561,Z2083,Z2083⟩,⟨Z2998,Z7447,Z2998,Z2998⟩⟩,⟨⟨(R u74 Z504 74),Z4728,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u85 Z1501 85),Z5743,(R u85 Z1501 85),(R u85 Z1501 85)⟩,⟨(R u112 Z2274 112),Z6779,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3164,Z7740,Z3164,Z3164⟩⟩,⟨⟨(R Z772 u75 75),Z5065,(R Z772 u75 75),(R Z772 u75 75)⟩,⟨(R u96 Z1649 96),Z5871,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2433 112),Z6949,(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3430⟩,⟨⟨Z1025,Z5260,Z1025,Z1025⟩,⟨Z1851,Z6144,Z1851,Z1851⟩,⟨Z2661,(R (R Z7103 u55 55) u119 119),Z2661,Z2661⟩,Z3658⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3670,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1036,Z5265,Z1036,Z1036⟩,⟨Z1865,Z6166,Z1865,Z1865⟩,⟨Z2672,Z7134,Z2672,Z2672⟩⟩,⟨⟨Z258,Z3884,Z258,Z258⟩,⟨(R u89 (R (R Z1306 u73 73) u81 81) 89),Z5505,(R u89 (R (R Z1306 u73 73) u81 81) 89),(R u89 (R (R Z1306 u73 73) u81 81) 89)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z6576,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨Z3018,Z7455,Z3018,Z3018⟩⟩,⟨⟨(R u74 (R Z509 u73 73) 74),Z4751,(R u74 (R Z509 u73 73) 74),(R u74 (R Z509 u73 73) 74)⟩,⟨(R u89 (R u85 Z1510 85) 89),Z5748,(R u89 (R u85 Z1510 85) 89),(R u89 (R u85 Z1510 85) 89)⟩,⟨(R u112 Z2285 112),Z6787,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨(R Z3182 u54 54),(R (R Z7764 u55 55) u119 119),(R Z3182 u54 54),(R Z3182 u54 54)⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5070,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1654 96),Z5942,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2456 48),Z6957,(R u48 Z2456 48),(R u48 Z2456 48)⟩,Z3439⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3761,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u85 Z1122 85),Z5309,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R u37 (R Z1893 u33 33) 37),Z6310,(R u37 (R Z1893 u33 33) 37),(R u37 (R Z1893 u33 33) 37)⟩,⟨(R u118 Z2778 118),(R Z7300 u75 75),(R u118 Z2778 118),(R u118 Z2778 118)⟩⟩,⟨⟨Z300,Z4101,Z300,Z300⟩,⟨(R u74 Z1349 74),Z5573,(R u74 Z1349 74),(R u74 Z1349 74)⟩,⟨Z2164,Z6648,Z2164,Z2164⟩,⟨Z3046,(R (R Z7485 u55 55) u119 119),Z3046,Z3046⟩⟩,⟨⟨Z618,Z4863,Z618,Z618⟩,⟨(R u96 Z1548 96),Z5781,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2334,Z6842,Z2334,Z2334⟩,Z3264⟩,⟨⟨Z920,Z5138,Z920,Z920⟩,⟨(R (R Z1737 u33 33) u50 50),Z5996,(R (R Z1737 u33 33) u50 50),(R (R Z1737 u33 33) u50 50)⟩,⟨(R u112 Z2479 112),Z7000,(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3505⟩⟩,⟨⟨⟨Z158,Z3827,Z158,Z158⟩,⟨(R u85 Z1185 85),Z5368,(R u85 Z1185 85),(R u85 Z1185 85)⟩,⟨(R u37 Z1990 37),Z6374,(R u37 Z1990 37),(R u37 Z1990 37)⟩,⟨(R u113 Z2924 113),(R (R (R Z7366 u55 55) u75 75) u119 119),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R Z349 u69 69),Z4349,(R Z349 u69 69),(R Z349 u69 69)⟩,⟨(R u32 Z1414 32),Z5669,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2203,Z6716,Z2203,Z2203⟩,⟨Z3092,Z7530,Z3092,Z3092⟩⟩,⟨⟨Z654,Z4926,Z654,Z654⟩,⟨(R u32 Z1582 32),Z5829,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2363 48),Z6888,(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3324⟩,⟨⟨Z967,Z5183,Z967,Z967⟩,⟨Z1796,Z6050,Z1796,Z1796⟩,⟨(R (R u113 (R Z2521 u81 81) 113) u117 117),(R (R Z7032 u55 55) u119 119),(R (R u113 (R Z2521 u81 81) 113) u117 117),(R (R u113 (R Z2521 u81 81) 113) u117 117)⟩,Z3566⟩⟩,⟨⟨⟨Z184,Z3862,Z184,Z184⟩,⟨(R u96 Z1232 96),Z5404,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u48 Z2048 48),Z6440,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R (R Z2970 u50 50) u57 57),Z7410,(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨Z403,Z4617,Z403,Z403⟩,⟨(R u96 Z1452 96),Z5714,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R Z2241 u75 75),Z6747,(R Z2241 u75 75),(R Z2241 u75 75)⟩,⟨(R Z3131 u57 57),Z7598,(R Z3131 u57 57),(R Z3131 u57 57)⟩⟩,⟨⟨Z724,Z5042,Z724,Z724⟩,⟨(R u32 Z1634 32),Z5859,(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨(R u48 Z2405 48),(R Z6931 u75 75),(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3384⟩,⟨⟨Z1010,Z5217,Z1010,Z1010⟩,⟨Z1830,Z6100,Z1830,Z1830⟩,⟨(R u113 Z2617 113),Z7075,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3697,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1040,Z5272,Z1040,Z1040⟩,⟨Z1869,(R Z6254 u75 75),Z1869,Z1869⟩,⟨Z2676,Z7143,Z2676,Z2676⟩⟩,⟨⟨Z267,Z3902,Z267,Z267⟩,⟨(R (R Z1330 u10 10) u25 25),Z5524,(R (R Z1330 u10 10) u25 25),(R (R Z1330 u10 10) u25 25)⟩,⟨Z2121,(R (R Z6588 u55 55) u119 119),Z2121,Z2121⟩,⟨Z3026,Z7460,Z3026,Z3026⟩⟩,⟨⟨Z519,Z4769,Z519,Z519⟩,⟨(R u32 Z1520 32),Z5760,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2302,Z6792,Z2302,Z2302⟩,⟨Z3207,(R (R Z7783 u55 55) u119 119),Z3207,Z3207⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5083,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1658 96),Z5954,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2465 48),Z6964,(R u48 Z2465 48),(R u48 Z2465 48)⟩,Z3452⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3765,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u85 Z1127 85),Z5332,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨Z1924,Z6326,Z1924,Z1924⟩,⟨(R u118 (R Z2782 u117 117) 118),(R Z7305 u75 75),(R u118 (R Z2782 u117 117) 118),(R u118 (R Z2782 u117 117) 118)⟩⟩,⟨⟨Z310,Z4153,Z310,Z310⟩,⟨Z1380,Z5581,Z1380,Z1380⟩,⟨Z2170,Z6664,Z2170,Z2170⟩,⟨Z3050,Z7491,Z3050,Z3050⟩⟩,⟨⟨Z627,Z4882,Z627,Z627⟩,⟨(R u96 Z1558 96),Z5786,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2344,(R (R Z6852 u55 55) u119 119),Z2344,Z2344⟩,(R u48 (R u32 Z3284 32) 48)⟩,⟨⟨Z927,Z5143,Z927,Z927⟩,⟨Z1756,Z6008,Z1756,Z1756⟩,⟨(R u112 Z2483 112),Z7006,(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3512⟩⟩,⟨⟨⟨(R Z164 u3 3),Z3831,(R Z164 u3 3),(R Z164 u3 3)⟩,⟨Z1201,Z5372,Z1201,Z1201⟩,⟨Z2021,Z6390,Z2021,Z2021⟩,⟨(R u113 Z2933 113),(R Z7385 u75 75),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z354,Z4401,Z354,Z354⟩,⟨(R u32 Z1424 32),Z5693,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2208,Z6722,Z2208,Z2208⟩,⟨Z3103,(R (R Z7548 u55 55) u119 119),Z3103,Z3103⟩⟩,⟨⟨(R Z668 u69 69),Z4942,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u96 Z1602 96),Z5836,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2377 112),(R (R Z6897 u55 55) u119 119),(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3328⟩,⟨⟨Z980,Z5189,Z980,Z980⟩,⟨Z1800,Z6066,Z1800,Z1800⟩,⟨(R u113 Z2552 113),(R Z7053 u75 75),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3577⟩⟩,⟨⟨⟨Z188,Z3868,Z188,Z188⟩,⟨(R u96 Z1241 96),Z5409,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u112 Z2064 112),Z6536,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2988,Z7417,Z2988,Z2988⟩⟩,⟨⟨(R u74 Z497 74),Z4673,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨Z1466,Z5726,Z1466,Z1466⟩,⟨(R u48 Z2254 48),(R Z6769 u75 75),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3150,(R (R Z7619 u55 55) u119 119),Z3150,Z3150⟩⟩,⟨⟨Z738,Z5057,Z738,Z738⟩,⟨(R u32 Z1642 32),Z5863,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2410 48),Z6937,(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3394⟩,⟨⟨Z1016,Z5236,Z1016,Z1016⟩,⟨Z1843,Z6114,Z1843,Z1843⟩,⟨Z2646,Z7080,Z2646,Z2646⟩,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3704,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R u85 (R Z1090 u81 81) 85) u117 117),Z5288,(R (R u85 (R Z1090 u81 81) 85) u117 117),(R (R u85 (R Z1090 u81 81) 85) u117 117)⟩,⟨(R u37 Z1875 37),(R (R (R Z6278 u55 55) u75 75) u119 119),(R u37 Z1875 37),(R u37 Z1875 37)⟩,⟨Z2680,(R (R Z7168 u55 55) u119 119),Z2680,Z2680⟩⟩,⟨⟨Z288,Z3981,Z288,Z288⟩,⟨(R u89 Z1337 89),Z5543,(R u89 Z1337 89),(R u89 Z1337 89)⟩,⟨Z2136,Z6598,Z2136,Z2136⟩,⟨Z3031,Z7472,Z3031,Z3031⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z4779,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u32 Z1530 32),Z5773,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2311,Z6799,Z2311,Z2311⟩,⟨(R Z3236 u55 55),Z7820,(R Z3236 u55 55),(R Z3236 u55 55)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5104,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1712,(R Z5966 u75 75),Z1712,Z1712⟩,⟨(R u48 Z2471 48),Z6969,(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3460⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3773,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u118 (R u85 Z1131 85) 118),Z5338,(R u118 (R u85 Z1131 85) 118),(R u118 (R u85 Z1131 85) 118)⟩,⟨Z1968,Z6346,Z1968,Z1968⟩,⟨Z2840,(R (R (R Z7316 u55 55) u75 75) u119 119),Z2840,Z2840⟩⟩,⟨⟨Z331,Z4212,Z331,Z331⟩,⟨(R u89 Z1390 89),Z5616,(R u89 Z1390 89),(R u89 Z1390 89)⟩,⟨(R u74 Z2178 74),(R (R Z6697 u55 55) u119 119),(R u74 Z2178 74),(R u74 Z2178 74)⟩,⟨Z3055,(R (R Z7497 u55 55) u119 119),Z3055,Z3055⟩⟩,⟨⟨Z634,Z4903,Z634,Z634⟩,⟨(R u32 Z1574 32),Z5813,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2349 48),Z6867,(R u48 Z2349 48),(R u48 Z2349 48)⟩,(R u112 (R u96 Z3310 96) 112)⟩,⟨⟨(R Z933 u81 81),Z5147,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨Z1762,Z6020,Z1762,Z1762⟩,⟨(R u49 Z2501 49),(R (R Z7018 u55 55) u119 119),(R u49 Z2501 49),(R u49 Z2501 49)⟩,Z3533⟩⟩,⟨⟨⟨Z174,Z3852,Z174,Z174⟩,⟨(R u32 Z1210 32),Z5381,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R Z2028 u119 119),Z6400,(R Z2028 u119 119),(R Z2028 u119 119)⟩,⟨(R u113 (R u89 Z2939 89) 113),Z7398,(R u113 (R u89 Z2939 89) 113),(R u113 (R u89 Z2939 89) 113)⟩⟩,⟨⟨Z375,Z4509,Z375,Z375⟩,⟨(R u32 Z1431 32),Z5697,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2226,Z6729,Z2226,Z2226⟩,⟨Z3108,(R (R Z7562 u55 55) u119 119),Z3108,Z3108⟩⟩,⟨⟨Z679,Z5001,Z679,Z679⟩,⟨(R u96 Z1606 96),Z5846,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2387 112),(R Z6919 u75 75),(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3337⟩,⟨⟨(R Z985 u81 81),Z5197,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z1813,Z6075,Z1813,Z1813⟩,⟨(R u113 Z2556 113),(R Z7059 u75 75),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3615⟩⟩,⟨⟨⟨Z193,Z3874,Z193,Z193⟩,⟨(R u89 Z1281 89),Z5413,(R u89 Z1281 89),(R u89 Z1281 89)⟩,⟨(R u112 Z2071 112),(R (R Z6554 u55 55) u119 119),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2995,Z7422,Z2995,Z2995⟩⟩,⟨⟨(R u74 Z501 74),Z4701,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R (R Z1488 u21 21) u25 25),Z5740,(R (R Z1488 u21 21) u25 25),(R (R Z1488 u21 21) u25 25)⟩,⟨(R u48 Z2261 48),(R (R (R Z6775 u55 55) u75 75) u119 119),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R Z3156 u117 117),(R (R Z7629 u55 55) u119 119),(R Z3156 u117 117),(R Z3156 u117 117)⟩⟩,⟨⟨Z747,Z5062,Z747,Z747⟩,⟨(R u96 Z1646 96),Z5867,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2430 112),Z6944,(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3424⟩,⟨⟨Z1022,Z5253,Z1022,Z1022⟩,⟨Z1847,Z6130,Z1847,Z1847⟩,⟨(R (R Z2651 u50 50) u51 51),Z7088,(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3756,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1095,Z5303,Z1095,Z1095⟩,⟨(R u37 Z1885 37),(R Z6290 u75 75),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u118 Z2774 118),(R Z7293 u75 75),(R u118 Z2774 118),(R u118 Z2774 118)⟩⟩,⟨⟨(R Z295 u69 69),Z4013,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u89 (R u74 Z1341 74) 89),Z5562,(R u89 (R u74 Z1341 74) 89),(R u89 (R u74 Z1341 74) 89)⟩,⟨Z2153,(R (R Z6638 u55 55) u119 119),Z2153,Z2153⟩,⟨Z3042,Z7477,Z3042,Z3042⟩⟩,⟨⟨Z590,Z4848,Z590,Z590⟩,⟨(R u32 Z1534 32),Z5777,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u37 Z2315 37),Z6808,(R u37 Z2315 37),(R u37 Z2315 37)⟩,⟨(R Z3259 u119 119),(R (R Z7850 u55 55) u119 119),(R Z3259 u119 119),(R Z3259 u119 119)⟩⟩,⟨⟨(R Z905 u50 50),Z5127,(R Z905 u50 50),(R Z905 u50 50)⟩,⟨(R (R Z1733 u33 33) u50 50),Z5980,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u112 Z2475 112),Z6995,(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3496⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3799,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R Z1170 u21 21) u55 55),Z5359,(R (R Z1170 u21 21) u55 55),(R (R Z1170 u21 21) u55 55)⟩,⟨Z1977,Z6361,Z1977,Z1977⟩,⟨(R Z2866 u54 54),(R (R (R Z7358 u55 55) u75 75) u119 119),(R Z2866 u54 54),(R Z2866 u54 54)⟩⟩,⟨⟨Z343,Z4236,Z343,Z343⟩,⟨(R u89 Z1401 89),Z5651,(R u89 Z1401 89),(R u89 Z1401 89)⟩,⟨Z2189,Z6708,Z2189,Z2189⟩,⟨Z3077,Z7522,Z3077,Z3077⟩⟩,⟨⟨(R Z643 u9 9),Z4912,(R Z643 u9 9),(R Z643 u9 9)⟩,⟨(R u32 Z1578 32),Z5824,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2359 48),(R (R Z6880 u55 55) u119 119),(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z3320⟩,⟨⟨(R Z958 u51 51),Z5167,(R Z958 u51 51),(R Z958 u51 51)⟩,⟨(R (R Z1786 u33 33) u51 51),Z6032,(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u113 Z2509 113),Z7024,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3539⟩⟩,⟨⟨⟨Z179,Z3857,Z179,Z179⟩,⟨(R u32 Z1218 32),Z5393,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u48 Z2039 48),Z6426,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2962,Z7405,Z2962,Z2962⟩⟩,⟨⟨Z380,Z4569,Z380,Z380⟩,⟨(R u96 Z1445 96),Z5706,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R Z2237 u75 75),Z6739,(R Z2237 u75 75),(R Z2237 u75 75)⟩,⟨Z3120,Z7590,Z3120,Z3120⟩⟩,⟨⟨(R u74 Z702 74),Z5020,(R u74 Z702 74),(R u74 Z702 74)⟩,⟨(R u32 Z1628 32),Z5854,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨Z2401,(R Z6926 u75 75),Z2401,Z2401⟩,Z3352⟩,⟨⟨Z992,Z5204,Z992,Z992⟩,⟨Z1818,(R (R Z6086 u55 55) u119 119),Z1818,Z1818⟩,⟨(R u113 Z2604 113),Z7068,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3619⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3878,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨(R u89 (R (R Z1301 u73 73) u81 81) 89),Z5417,(R u89 (R (R Z1301 u73 73) u81 81) 89),(R u89 (R (R Z1301 u73 73) u81 81) 89)⟩,⟨Z2084,Z6564,Z2084,Z2084⟩,⟨Z2999,(R (R Z7449 u55 55) u119 119),Z2999,Z2999⟩⟩,⟨⟨(R u74 Z505 74),Z4729,(R u74 Z505 74),(R u74 Z505 74)⟩,⟨(R u89 (R u85 Z1503 85) 89),Z5744,(R u89 (R u85 Z1503 85) 89),(R u89 (R u85 Z1503 85) 89)⟩,⟨(R u112 Z2275 112),Z6780,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3165,(R (R Z7750 u55 55) u119 119),Z3165,Z3165⟩⟩,⟨⟨(R Z773 u75 75),Z5066,(R Z773 u75 75),(R Z773 u75 75)⟩,⟨(R u96 Z1650 96),Z5872,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2434 112),Z6950,(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3433⟩,⟨⟨Z1028,Z5261,Z1028,Z1028⟩,⟨Z1852,Z6148,Z1852,Z1852⟩,⟨Z2664,Z7128,Z2664,Z2664⟩,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3672,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1037,Z5266,Z1037,Z1037⟩,⟨Z1866,(R Z6236 u75 75),Z1866,Z1866⟩,⟨Z2673,Z7135,Z2673,Z2673⟩⟩,⟨⟨Z261,Z3885,Z261,Z261⟩,⟨Z1307,Z5507,Z1307,Z1307⟩,⟨Z2110,Z6578,Z2110,Z2110⟩,⟨(R (R Z3020 u51 51) u57 57),(R (R Z7457 u55 55) u119 119),(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩⟩,⟨⟨(R u74 (R Z510 u73 73) 74),Z4752,(R u74 (R Z510 u73 73) 74),(R u74 (R Z510 u73 73) 74)⟩,⟨(R u89 Z1511 89),Z5749,(R u89 Z1511 89),(R u89 Z1511 89)⟩,⟨(R u112 Z2286 112),(R (R Z6789 u55 55) u119 119),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨(R Z3184 u54 54),(R (R Z7765 u55 55) u119 119),(R Z3184 u54 54),(R Z3184 u54 54)⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5071,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1655 96),Z5943,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2457 48),Z6958,(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3445⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3762,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u85 Z1124 85),Z5311,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R u37 (R Z1894 u33 33) 37),Z6314,(R u37 (R Z1894 u33 33) 37),(R u37 (R Z1894 u33 33) 37)⟩,⟨(R u118 Z2779 118),(R Z7301 u75 75),(R u118 Z2779 118),(R u118 Z2779 118)⟩⟩,⟨⟨Z303,Z4124,Z303,Z303⟩,⟨Z1360,Z5574,Z1360,Z1360⟩,⟨(R u74 Z2166 74),Z6650,(R u74 Z2166 74),(R u74 Z2166 74)⟩,⟨Z3047,Z7486,Z3047,Z3047⟩⟩,⟨⟨Z620,Z4867,Z620,Z620⟩,⟨(R u96 Z1549 96),Z5782,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2340,(R (R Z6844 u55 55) u119 119),Z2340,Z2340⟩,(R u48 (R u32 Z3274 32) 48)⟩,⟨⟨Z921,Z5139,Z921,Z921⟩,⟨Z1749,Z6002,Z1749,Z1749⟩,⟨(R u112 Z2480 112),Z7002,(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3506⟩⟩,⟨⟨⟨Z159,Z3828,Z159,Z159⟩,⟨(R u85 Z1186 85),Z5369,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u37 Z1992 37),Z6378,(R u37 Z1992 37),(R u37 Z1992 37)⟩,⟨(R u113 Z2927 113),(R Z7368 u75 75),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R Z350 u69 69),Z4352,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨(R u32 Z1418 32),Z5671,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2204,Z6717,Z2204,Z2204⟩,⟨Z3099,Z7532,Z3099,Z3099⟩⟩,⟨⟨Z660,Z4931,Z660,Z660⟩,⟨(R u96 Z1599 96),Z5831,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2364 48),Z6891,(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3325⟩,⟨⟨Z968,Z5184,Z968,Z968⟩,⟨Z1797,Z6052,Z1797,Z1797⟩,⟨(R u118 (R u113 Z2549 113) 118),(R (R Z7033 u55 55) u119 119),(R u118 (R u113 Z2549 113) 118),(R u118 (R u113 Z2549 113) 118)⟩,Z3572⟩⟩,⟨⟨⟨Z185,Z3863,Z185,Z185⟩,⟨(R u96 Z1235 96),Z5405,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u48 Z2050 48),Z6533,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2979,Z7413,Z2979,Z2979⟩⟩,⟨⟨Z404,Z4625,Z404,Z404⟩,⟨(R u96 Z1456 96),Z5715,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u48 Z2243 48),(R Z6764 u75 75),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3132,(R (R Z7601 u55 55) u119 119),Z3132,Z3132⟩⟩,⟨⟨Z735,Z5053,Z735,Z735⟩,⟨(R u32 Z1636 32),Z5860,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2406 48),Z6932,(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3388⟩,⟨⟨Z1011,Z5224,Z1011,Z1011⟩,⟨Z1834,(R Z6108 u75 75),Z1834,Z1834⟩,⟨(R Z2626 u119 119),Z7076,(R Z2626 u119 119),(R Z2626 u119 119)⟩,Z3637⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3699,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1041,Z5274,Z1041,Z1041⟩,⟨Z1870,(R Z6260 u75 75),Z1870,Z1870⟩,⟨Z2677,(R (R Z7154 u55 55) u119 119),Z2677,Z2677⟩⟩,⟨⟨Z270,Z3938,Z270,Z270⟩,⟨(R (R Z1331 u10 10) u25 25),Z5526,(R (R Z1331 u10 10) u25 25),(R (R Z1331 u10 10) u25 25)⟩,⟨(R Z2133 u73 73),Z6592,(R Z2133 u73 73),(R Z2133 u73 73)⟩,⟨Z3028,Z7468,Z3028,Z3028⟩⟩,⟨⟨Z522,Z4773,Z522,Z522⟩,⟨(R u32 Z1521 32),Z5764,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2305,Z6793,Z2305,Z2305⟩,⟨Z3211,Z7784,Z3211,Z3211⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5091,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5955,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u48 Z2466 48),Z6965,(R u48 Z2466 48),(R u48 Z2466 48)⟩,Z3454⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3767,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨(R u118 (R u85 Z1128 85) 118),Z5334,(R u118 (R u85 Z1128 85) 118),(R u118 (R u85 Z1128 85) 118)⟩,⟨(R u37 Z1931 37),Z6328,(R u37 Z1931 37),(R u37 Z1931 37)⟩,⟨(R u118 (R Z2783 u117 117) 118),(R Z7306 u75 75),(R u118 (R Z2783 u117 117) 118),(R u118 (R Z2783 u117 117) 118)⟩⟩,⟨⟨Z320,Z4169,Z320,Z320⟩,⟨(R Z1381 u25 25),Z5586,(R Z1381 u25 25),(R Z1381 u25 25)⟩,⟨(R u74 Z2171 74),Z6668,(R u74 Z2171 74),(R u74 Z2171 74)⟩,⟨Z3051,Z7492,Z3051,Z3051⟩⟩,⟨⟨Z628,Z4888,Z628,Z628⟩,⟨(R u96 Z1559 96),Z5787,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R Z2345 u101 101),Z6854,(R Z2345 u101 101),(R Z2345 u101 101)⟩,(R u112 (R u96 Z3300 96) 112)⟩,⟨⟨(R Z930 u81 81),Z5144,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨Z1759,(R (R Z6014 u55 55) u119 119),Z1759,Z1759⟩,⟨(R u112 Z2484 112),Z7007,(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3527⟩⟩,⟨⟨⟨(R Z165 u3 3),Z3832,(R Z165 u3 3),(R Z165 u3 3)⟩,⟨(R u32 Z1203 32),Z5374,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R (R Z2024 u101 101) u119 119),Z6392,(R (R Z2024 u101 101) u119 119),(R (R Z2024 u101 101) u119 119)⟩,⟨(R u113 (R u89 Z2934 89) 113),(R Z7386 u75 75),(R u113 (R u89 Z2934 89) 113),(R u113 (R u89 Z2934 89) 113)⟩⟩,⟨⟨Z356,Z4449,Z356,Z356⟩,⟨(R u32 Z1425 32),Z5694,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2209,Z6724,Z2209,Z2209⟩,⟨Z3104,Z7551,Z3104,Z3104⟩⟩,⟨⟨(R (R Z669 u69 69) u73 73),Z4943,(R (R Z669 u69 69) u73 73),(R (R Z669 u69 69) u73 73)⟩,⟨(R u96 Z1603 96),Z5837,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2378 112),Z6898,(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3331⟩,⟨⟨Z982,Z5191,Z982,Z982⟩,⟨Z1808,Z6067,Z1808,Z1808⟩,⟨(R u118 (R u113 Z2553 113) 118),(R Z7054 u75 75),(R u118 (R u113 Z2553 113) 118),(R u118 (R u113 Z2553 113) 118)⟩,Z3591⟩⟩,⟨⟨⟨Z189,Z3869,Z189,Z189⟩,⟨(R u96 Z1244 96),Z5410,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u112 Z2065 112),Z6542,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2991,(R (R Z7419 u55 55) u119 119),Z2991,Z2991⟩⟩,⟨⟨(R u74 Z498 74),Z4676,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨Z1476,Z5727,Z1476,Z1476⟩,⟨(R u48 Z2255 48),(R Z6770 u75 75),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R Z3152 u117 117),Z7620,(R Z3152 u117 117),(R Z3152 u117 117)⟩⟩,⟨⟨Z739,Z5058,Z739,Z739⟩,⟨(R u96 Z1643 96),Z5864,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2411 48),Z6940,(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3395⟩,⟨⟨Z1017,Z5242,Z1017,Z1017⟩,⟨Z1844,Z6115,Z1844,Z1844⟩,⟨Z2647,Z7081,Z2647,Z2647⟩,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3706,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),Z5289,(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117)⟩,⟨(R u37 Z1879 37),(R (R (R Z6280 u55 55) u75 75) u119 119),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u49 (R u37 Z2698 37) 49),(R (R Z7169 u55 55) u119 119),(R u49 (R u37 Z2698 37) 49),(R u49 (R u37 Z2698 37) 49)⟩⟩,⟨⟨Z289,Z3989,Z289,Z289⟩,⟨(R u89 Z1338 89),Z5547,(R u89 Z1338 89),(R u89 Z1338 89)⟩,⟨Z2139,Z6600,Z2139,Z2139⟩,⟨Z3032,Z7473,Z3032,Z3032⟩⟩,⟨⟨Z565,Z4793,Z565,Z565⟩,⟨(R u32 Z1531 32),Z5774,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u37 Z2312 37),(R (R Z6802 u55 55) u119 119),(R u37 Z2312 37),(R u37 Z2312 37)⟩,⟨Z3249,(R (R Z7828 u55 55) u119 119),Z3249,Z3249⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5110,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1723,(R Z5968 u75 75),Z1723,Z1723⟩,⟨(R u112 Z2472 112),Z6970,(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3488⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3774,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u118 Z1140 118),Z5348,(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨(R u118 Z1969 118),Z6349,(R u118 Z1969 118),(R u118 Z1969 118)⟩,⟨(R (R Z2862 u54 54) u55 55),(R Z7318 u75 75),(R (R Z2862 u54 54) u55 55),(R (R Z2862 u54 54) u55 55)⟩⟩,⟨⟨Z332,Z4221,Z332,Z332⟩,⟨Z1395,Z5624,Z1395,Z1395⟩,⟨(R u74 Z2180 74),(R (R Z6698 u55 55) u119 119),(R u74 Z2180 74),(R u74 Z2180 74)⟩,⟨Z3056,Z7498,Z3056,Z3056⟩⟩,⟨⟨Z638,Z4904,Z638,Z638⟩,⟨(R u32 Z1575 32),Z5815,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2350 48),(R (R Z6870 u55 55) u119 119),(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3317⟩,⟨⟨(R Z934 u81 81),Z5152,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1763,Z6022,Z1763,Z1763⟩,⟨(R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u57 57),Z7019,(R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u57 57),(R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u57 57)⟩,Z3534⟩⟩,⟨⟨⟨Z175,Z3854,Z175,Z175⟩,⟨(R u32 Z1212 32),Z5383,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2030,Z6412,Z2030,Z2030⟩,⟨Z2946,Z7401,Z2946,Z2946⟩⟩,⟨⟨Z377,Z4512,Z377,Z377⟩,⟨(R u32 Z1432 32),Z5701,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2227,Z6730,Z2227,Z2227⟩,⟨Z3109,(R (R Z7563 u55 55) u119 119),Z3109,Z3109⟩⟩,⟨⟨Z680,Z5007,Z680,Z680⟩,⟨(R u96 Z1607 96),Z5849,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2388 112),(R Z6922 u75 75),(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3339⟩,⟨⟨(R Z986 u81 81),Z5198,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨Z1814,Z6076,Z1814,Z1814⟩,⟨(R u113 Z2557 113),(R (R (R Z7064 u55 55) u75 75) u119 119),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3616⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3875,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u89 Z1284 89),Z5414,(R u89 Z1284 89),(R u89 Z1284 89)⟩,⟨(R u112 Z2074 112),(R (R Z6556 u55 55) u119 119),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z2996,Z7444,Z2996,Z2996⟩⟩,⟨⟨(R u74 Z502 74),Z4705,(R u74 Z502 74),(R u74 Z502 74)⟩,⟨(R u89 (R u85 Z1497 85) 89),Z5741,(R u89 (R u85 Z1497 85) 89),(R u89 (R u85 Z1497 85) 89)⟩,⟨(R u112 Z2269 112),(R Z6777 u75 75),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R Z3157 u117 117),Z7734,(R Z3157 u117 117),(R Z3157 u117 117)⟩⟩,⟨⟨Z749,Z5063,Z749,Z749⟩,⟨(R u96 Z1647 96),Z5869,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2431 112),Z6945,(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3427⟩,⟨⟨Z1023,Z5258,Z1023,Z1023⟩,⟨Z1848,Z6132,Z1848,Z1848⟩,⟨(R (R Z2652 u50 50) u51 51),(R (R Z7091 u55 55) u119 119),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,Z3653⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3758,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1116 u21 21),Z5304,(R Z1116 u21 21),(R Z1116 u21 21)⟩,⟨(R u37 Z1886 37),Z6294,(R u37 Z1886 37),(R u37 Z1886 37)⟩,⟨(R u118 Z2775 118),(R Z7294 u75 75),(R u118 Z2775 118),(R u118 Z2775 118)⟩⟩,⟨⟨(R Z296 u69 69),Z4017,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u89 Z1342 89),Z5563,(R u89 Z1342 89),(R u89 Z1342 89)⟩,⟨(R Z2158 u10 10),(R (R Z6640 u55 55) u119 119),(R Z2158 u10 10),(R Z2158 u10 10)⟩,⟨Z3043,Z7478,Z3043,Z3043⟩⟩,⟨⟨(R Z591 u10 10),Z4854,(R Z591 u10 10),(R Z591 u10 10)⟩,⟨(R u32 Z1535 32),Z5778,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2327,(R (R Z6814 u55 55) u119 119),Z2327,Z2327⟩,⟨Z3260,(R (R Z7851 u55 55) u119 119),Z3260,Z3260⟩⟩,⟨⟨(R Z906 u50 50),Z5132,(R Z906 u50 50),(R Z906 u50 50)⟩,⟨(R Z1734 u33 33),Z5990,(R Z1734 u33 33),(R Z1734 u33 33)⟩,⟨(R u112 Z2476 112),(R (R Z6997 u55 55) u119 119),(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3498⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3800,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R Z1172 u21 21) u55 55),Z5360,(R (R Z1172 u21 21) u55 55),(R (R Z1172 u21 21) u55 55)⟩,⟨(R u37 Z1978 37),Z6362,(R u37 Z1978 37),(R u37 Z1978 37)⟩,⟨(R u118 Z2879 118),(R Z7359 u75 75),(R u118 Z2879 118),(R u118 Z2879 118)⟩⟩,⟨⟨Z344,Z4293,Z344,Z344⟩,⟨Z1404,Z5652,Z1404,Z1404⟩,⟨Z2193,Z6712,Z2193,Z2193⟩,⟨Z3078,Z7525,Z3078,Z3078⟩⟩,⟨⟨(R Z644 u9 9),Z4915,(R Z644 u9 9),(R Z644 u9 9)⟩,⟨(R u32 Z1579 32),Z5825,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2360 48),(R Z6885 u75 75),(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3321⟩,⟨⟨(R (R Z959 u3 3) u51 51),Z5173,(R (R Z959 u3 3) u51 51),(R (R Z959 u3 3) u51 51)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z6042,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u113 Z2512 113),Z7025,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3540⟩⟩,⟨⟨⟨Z180,Z3859,Z180,Z180⟩,⟨(R u32 Z1219 32),Z5394,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u48 Z2044 48),Z6428,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2965,(R (R Z7407 u55 55) u119 119),Z2965,Z2965⟩⟩,⟨⟨Z385,Z4572,Z385,Z385⟩,⟨(R u96 Z1446 96),Z5707,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R Z2238 u75 75),Z6741,(R Z2238 u75 75),(R Z2238 u75 75)⟩,⟨Z3121,Z7591,Z3121,Z3121⟩⟩,⟨⟨(R u74 Z714 74),Z5024,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨(R u32 Z1629 32),Z5855,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2402 48),(R (R (R Z6928 u55 55) u75 75) u119 119),(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3357⟩,⟨⟨Z993,Z5205,Z993,Z993⟩,⟨Z1821,(R (R Z6088 u55 55) u119 119),Z1821,Z1821⟩,⟨(R u113 Z2605 113),Z7069,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3620⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z3879,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R u89 (R Z1302 u81 81) 89),Z5459,(R u89 (R Z1302 u81 81) 89),(R u89 (R Z1302 u81 81) 89)⟩,⟨(R (R Z2105 u9 9) u33 33),Z6566,(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨Z3005,Z7451,Z3005,Z3005⟩⟩,⟨⟨(R u74 (R Z506 u73 73) 74),Z4732,(R u74 (R Z506 u73 73) 74),(R u74 (R Z506 u73 73) 74)⟩,⟨(R u89 Z1505 89),Z5745,(R u89 Z1505 89),(R u89 Z1505 89)⟩,⟨(R u112 Z2279 112),Z6783,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨(R Z3179 u54 54),Z7753,(R Z3179 u54 54),(R Z3179 u54 54)⟩⟩,⟨⟨Z774,Z5067,Z774,Z774⟩,⟨(R u96 Z1651 96),Z5879,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2435 112),Z6952,(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3434⟩,⟨⟨Z1029,Z5262,Z1029,Z1029⟩,⟨Z1854,(R (R Z6156 u55 55) u119 119),Z1854,Z1854⟩,⟨Z2669,Z7130,Z2669,Z2669⟩,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u9 9) u33 33),Z3675,(R (R (R (R u1 Z18 1) u3 3) u9 9) u33 33),(R (R (R (R u1 Z18 1) u3 3) u9 9) u33 33)⟩,⟨Z1038,Z5267,Z1038,Z1038⟩,⟨Z1867,(R Z6238 u75 75),Z1867,Z1867⟩,⟨Z2674,Z7136,Z2674,Z2674⟩⟩,⟨⟨Z262,Z3886,Z262,Z262⟩,⟨(R (R Z1328 u10 10) u25 25),Z5508,(R (R Z1328 u10 10) u25 25),(R (R Z1328 u10 10) u25 25)⟩,⟨Z2112,Z6580,Z2112,Z2112⟩,⟨(R (R Z3021 u51 51) u57 57),Z7458,(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩⟩,⟨⟨(R u74 Z511 74),Z4757,(R u74 Z511 74),(R u74 Z511 74)⟩,⟨(R u85 Z1512 85),Z5750,(R u85 Z1512 85),(R u85 Z1512 85)⟩,⟨(R u112 Z2287 112),Z6790,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨(R u118 Z3189 118),(R (R Z7778 u55 55) u119 119),(R u118 Z3189 118),(R u118 Z3189 118)⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5072,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1656 96),Z5951,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2461 48),Z6961,(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3446⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3763,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨(R u118 (R u85 Z1125 85) 118),Z5312,(R u118 (R u85 Z1125 85) 118),(R u118 (R u85 Z1125 85) 118)⟩,⟨(R u37 (R Z1896 u33 33) 37),Z6322,(R u37 (R Z1896 u33 33) 37),(R u37 (R Z1896 u33 33) 37)⟩,⟨(R u118 Z2780 118),(R (R (R Z7303 u55 55) u75 75) u119 119),(R u118 Z2780 118),(R u118 Z2780 118)⟩⟩,⟨⟨Z308,Z4129,Z308,Z308⟩,⟨Z1369,Z5578,Z1369,Z1369⟩,⟨Z2167,Z6652,Z2167,Z2167⟩,⟨Z3048,Z7487,Z3048,Z3048⟩⟩,⟨⟨Z621,Z4879,Z621,Z621⟩,⟨(R u96 Z1556 96),Z5784,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R Z2342 u101 101),Z6846,(R Z2342 u101 101),(R Z2342 u101 101)⟩,(R u48 (R u32 Z3280 32) 48)⟩,⟨⟨Z923,Z5140,Z923,Z923⟩,⟨Z1751,Z6004,Z1751,Z1751⟩,⟨(R u112 Z2481 112),Z7003,(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3508⟩⟩,⟨⟨⟨Z160,Z3829,Z160,Z160⟩,⟨(R u85 Z1188 85),Z5370,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R Z2002 u55 55),Z6380,(R Z2002 u55 55),(R Z2002 u55 55)⟩,⟨(R u113 (R u89 Z2928 89) 113),(R (R (R Z7379 u55 55) u75 75) u119 119),(R u113 (R u89 Z2928 89) 113),(R u113 (R u89 Z2928 89) 113)⟩⟩,⟨⟨(R Z352 u69 69),Z4389,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨(R u32 Z1419 32),Z5681,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2205,Z6718,Z2205,Z2205⟩,⟨Z3100,(R (R Z7535 u55 55) u119 119),Z3100,Z3100⟩⟩,⟨⟨(R (R Z665 u69 69) u73 73),Z4932,(R (R Z665 u69 69) u73 73),(R (R Z665 u69 69) u73 73)⟩,⟨(R u96 Z1600 96),Z5832,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2375 112),Z6892,(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3326⟩,⟨⟨Z971,Z5185,Z971,Z971⟩,⟨Z1798,Z6062,Z1798,Z1798⟩,⟨(R u113 Z2550 113),Z7034,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3574⟩⟩,⟨⟨⟨Z186,Z3864,Z186,Z186⟩,⟨(R u96 Z1236 96),Z5406,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u112 Z2058 112),Z6534,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2984,Z7414,Z2984,Z2984⟩⟩,⟨⟨Z405,Z4629,Z405,Z405⟩,⟨(R u96 Z1457 96),Z5716,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u48 Z2248 48),(R Z6765 u75 75),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3141,(R (R Z7614 u55 55) u119 119),Z3141,Z3141⟩⟩,⟨⟨Z736,Z5055,Z736,Z736⟩,⟨(R u32 Z1638 32),Z5861,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u48 Z2407 48),Z6933,(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3392⟩,⟨⟨Z1012,Z5225,Z1012,Z1012⟩,⟨Z1837,Z6110,Z1837,Z1837⟩,⟨Z2628,(R (R Z7078 u55 55) u119 119),Z2628,Z2628⟩,Z3639⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81),Z3701,(R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81),(R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81)⟩,⟨(R u85 Z1070 85),Z5276,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R u37 Z1873 37),(R Z6268 u75 75),(R u37 Z1873 37),(R u37 Z1873 37)⟩,⟨Z2678,(R (R Z7159 u55 55) u119 119),Z2678,Z2678⟩⟩,⟨⟨Z285,Z3954,Z285,Z285⟩,⟨(R u89 Z1335 89),Z5531,(R u89 Z1335 89),(R u89 Z1335 89)⟩,⟨(R Z2134 u73 73),Z6594,(R Z2134 u73 73),(R Z2134 u73 73)⟩,⟨Z3029,(R (R Z7470 u55 55) u119 119),Z3029,Z3029⟩⟩,⟨⟨Z531,Z4775,Z531,Z531⟩,⟨(R u32 Z1522 32),Z5765,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u37 Z2306 37),Z6796,(R u37 Z2306 37),(R u37 Z2306 37)⟩,⟨Z3234,(R (R Z7793 u55 55) u119 119),Z3234,Z3234⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5097,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5956,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u48 Z2468 48),(R (R Z6967 u55 55) u119 119),(R u48 Z2468 48),(R u48 Z2468 48)⟩,Z3455⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3769,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨(R u85 Z1129 85),Z5336,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨(R Z1950 u54 54),(R (R Z6334 u55 55) u119 119),(R Z1950 u54 54),(R Z1950 u54 54)⟩,⟨(R u118 (R Z2784 u117 117) 118),(R Z7307 u75 75),(R u118 (R Z2784 u117 117) 118),(R u118 (R Z2784 u117 117) 118)⟩⟩,⟨⟨(R Z322 u3 3),Z4172,(R Z322 u3 3),(R Z322 u3 3)⟩,⟨(R Z1382 u25 25),Z5597,(R Z1382 u25 25),(R Z1382 u25 25)⟩,⟨(R u74 Z2172 74),(R (R Z6692 u55 55) u119 119),(R u74 Z2172 74),(R u74 Z2172 74)⟩,⟨Z3052,Z7494,Z3052,Z3052⟩⟩,⟨⟨Z632,Z4900,Z632,Z632⟩,⟨(R u96 Z1561 96),Z5788,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R Z2346 u101 101),Z6855,(R Z2346 u101 101),(R Z2346 u101 101)⟩,(R u112 (R u96 Z3306 96) 112)⟩,⟨⟨(R Z931 u81 81),Z5145,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨Z1760,(R (R Z6016 u55 55) u119 119),Z1760,Z1760⟩,⟨(R u112 Z2485 112),Z7008,(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3528⟩⟩,⟨⟨⟨Z172,Z3842,Z172,Z172⟩,⟨(R u32 Z1206 32),Z5376,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R Z2025 u101 101),Z6396,(R Z2025 u101 101),(R Z2025 u101 101)⟩,⟨(R u113 Z2936 113),(R (R (R Z7393 u55 55) u75 75) u119 119),(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨Z366,Z4452,Z366,Z366⟩,⟨(R u32 Z1426 32),Z5695,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2217,(R (R Z6727 u55 55) u119 119),Z2217,Z2217⟩,⟨Z3105,(R (R Z7553 u55 55) u119 119),Z3105,Z3105⟩⟩,⟨⟨(R (R Z670 u69 69) u73 73),Z4946,(R (R Z670 u69 69) u73 73),(R (R Z670 u69 69) u73 73)⟩,⟨(R u96 Z1604 96),Z5842,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2385 112),Z6899,(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3333⟩,⟨⟨(R Z983 u81 81),Z5192,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨Z1809,Z6073,Z1809,Z1809⟩,⟨(R u118 (R u113 Z2554 113) 118),(R Z7055 u75 75),(R u118 (R u113 Z2554 113) 118),(R u118 (R u113 Z2554 113) 118)⟩,Z3613⟩⟩,⟨⟨⟨Z190,Z3870,Z190,Z190⟩,⟨(R u96 Z1245 96),Z5411,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u112 Z2067 112),Z6546,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2993,Z7420,Z2993,Z2993⟩⟩,⟨⟨(R u74 Z499 74),Z4693,(R u74 Z499 74),(R u74 Z499 74)⟩,⟨Z1482,Z5733,Z1482,Z1482⟩,⟨(R u48 Z2259 48),(R Z6772 u75 75),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R Z3153 u117 117),(R (R Z7627 u55 55) u119 119),(R Z3153 u117 117),(R Z3153 u117 117)⟩⟩,⟨⟨Z740,Z5060,Z740,Z740⟩,⟨(R u96 Z1644 96),Z5865,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2428 112),(R (R Z6942 u55 55) u119 119),(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3397⟩,⟨⟨Z1018,Z5247,Z1018,Z1018⟩,⟨Z1845,Z6116,Z1845,Z1845⟩,⟨Z2648,Z7082,Z2648,Z2648⟩,Z3647⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3708,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),Z5293,(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117)⟩,⟨(R u37 Z1880 37),(R Z6284 u75 75),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R u118 Z2771 118),Z7171,(R u118 Z2771 118),(R u118 Z2771 118)⟩⟩,⟨⟨Z293,Z3993,Z293,Z293⟩,⟨(R u89 (R u74 Z1339 74) 89),Z5548,(R u89 (R u74 Z1339 74) 89),(R u89 (R u74 Z1339 74) 89)⟩,⟨Z2144,Z6630,Z2144,Z2144⟩,⟨Z3034,(R (R Z7475 u55 55) u119 119),Z3034,Z3034⟩⟩,⟨⟨(R Z586 u10 10),Z4808,(R Z586 u10 10),(R Z586 u10 10)⟩,⟨(R u32 Z1532 32),Z5775,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u37 Z2313 37),Z6804,(R u37 Z2313 37),(R u37 Z2313 37)⟩,⟨Z3253,(R (R Z7829 u55 55) u119 119),Z3253,Z3253⟩⟩,⟨⟨Z883,Z5116,Z883,Z883⟩,⟨Z1727,Z5974,Z1727,Z1727⟩,⟨(R u112 Z2473 112),Z6992,(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3489⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3793,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1148,Z5353,Z1148,Z1148⟩,⟨(R u118 Z1970 118),Z6350,(R u118 Z1970 118),(R u118 Z1970 118)⟩,⟨(R (R Z2864 u54 54) u55 55),(R (R (R Z7328 u55 55) u75 75) u119 119),(R (R Z2864 u54 54) u55 55),(R (R Z2864 u54 54) u55 55)⟩⟩,⟨⟨Z333,Z4229,Z333,Z333⟩,⟨(R u89 Z1397 89),Z5631,(R u89 Z1397 89),(R u89 Z1397 89)⟩,⟨(R u74 Z2182 74),(R (R Z6700 u55 55) u119 119),(R u74 Z2182 74),(R u74 Z2182 74)⟩,⟨Z3066,Z7499,Z3066,Z3066⟩⟩,⟨⟨(R Z639 u9 9),Z4905,(R Z639 u9 9),(R Z639 u9 9)⟩,⟨(R u32 Z1576 32),Z5816,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2351 48),Z6871,(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3318⟩,⟨⟨Z936,Z5156,Z936,Z936⟩,⟨Z1765,Z6024,Z1765,Z1765⟩,⟨(R u113 Z2506 113),Z7020,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3536⟩⟩,⟨⟨⟨Z176,Z3855,Z176,Z176⟩,⟨(R u32 Z1215 32),Z5385,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u48 Z2032 48),Z6414,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2958,Z7402,Z2958,Z2958⟩⟩,⟨⟨Z378,Z4533,Z378,Z378⟩,⟨(R u96 Z1440 96),Z5702,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2229,Z6734,Z2229,Z2229⟩,⟨Z3114,Z7565,Z3114,Z3114⟩⟩,⟨⟨(R Z694 u10 10),Z5015,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R u96 Z1608 96),Z5851,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2389 112),(R Z6923 u75 75),(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3341⟩,⟨⟨(R Z988 u81 81),Z5202,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1815,Z6078,Z1815,Z1815⟩,⟨(R u113 Z2558 113),(R Z7066 u75 75),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3617⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3876,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u89 Z1287 89),Z5415,(R u89 Z1287 89),(R u89 Z1287 89)⟩,⟨(R u112 Z2076 112),Z6560,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2997,Z7446,Z2997,Z2997⟩⟩,⟨⟨(R u74 Z503 74),Z4720,(R u74 Z503 74),(R u74 Z503 74)⟩,⟨(R u85 Z1500 85),Z5742,(R u85 Z1500 85),(R u85 Z1500 85)⟩,⟨(R u112 Z2273 112),(R Z6778 u75 75),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3158,(R (R Z7737 u55 55) u119 119),Z3158,Z3158⟩⟩,⟨⟨(R Z771 u75 75),Z5064,(R Z771 u75 75),(R Z771 u75 75)⟩,⟨(R u96 Z1648 96),Z5870,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2432 112),Z6946,(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3428⟩,⟨⟨Z1024,Z5259,Z1024,Z1024⟩,⟨Z1850,Z6142,Z1850,Z1850⟩,⟨Z2659,Z7093,Z2659,Z2659⟩,Z3656⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3759,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z1117 u21 21) u54 54),Z5305,(R (R Z1117 u21 21) u54 54),(R (R Z1117 u21 21) u54 54)⟩,⟨(R u37 Z1887 37),Z6295,(R u37 Z1887 37),(R u37 Z1887 37)⟩,⟨(R u118 Z2776 118),(R Z7297 u75 75),(R u118 Z2776 118),(R u118 Z2776 118)⟩⟩,⟨⟨(R Z297 u69 69),Z4025,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u89 (R u74 Z1343 74) 89),Z5564,(R u89 (R u74 Z1343 74) 89),(R u89 (R u74 Z1343 74) 89)⟩,⟨(R Z2159 u10 10),Z6644,(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨Z3044,(R (R Z7483 u55 55) u119 119),Z3044,Z3044⟩⟩,⟨⟨(R u74 Z605 74),Z4860,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨(R u96 Z1546 96),Z5779,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2328,Z6839,Z2328,Z2328⟩,(R Z3261 u119 119)⟩,⟨⟨(R Z907 u50 50),Z5133,(R Z907 u50 50),(R Z907 u50 50)⟩,⟨(R (R Z1735 u33 33) u50 50),Z5992,(R (R Z1735 u33 33) u50 50),(R (R Z1735 u33 33) u50 50)⟩,⟨(R u112 Z2477 112),Z6998,(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3500⟩⟩,⟨⟨⟨Z141,Z3823,Z141,Z141⟩,⟨(R u85 Z1175 85),Z5362,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u37 Z1981 37),Z6363,(R u37 Z1981 37),(R u37 Z1981 37)⟩,⟨(R Z2891 u119 119),(R Z7360 u75 75),(R Z2891 u119 119),(R Z2891 u119 119)⟩⟩,⟨⟨(R Z347 u69 69),Z4296,(R Z347 u69 69),(R Z347 u69 69)⟩,⟨(R Z1411 u75 75),Z5658,(R Z1411 u75 75),(R Z1411 u75 75)⟩,⟨Z2199,Z6713,Z2199,Z2199⟩,⟨Z3080,(R (R Z7527 u55 55) u119 119),Z3080,Z3080⟩⟩,⟨⟨Z647,Z4916,Z647,Z647⟩,⟨(R u32 Z1580 32),Z5826,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2361 48),Z6886,(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3322⟩,⟨⟨(R (R Z960 u3 3) u51 51),Z5177,(R (R Z960 u3 3) u51 51),(R (R Z960 u3 3) u51 51)⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z6046,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u113 Z2513 113),Z7026,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3542⟩⟩,⟨⟨⟨Z182,Z3860,Z182,Z182⟩,⟨(R u32 Z1221 32),Z5398,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u48 Z2045 48),(R (R Z6434 u55 55) u119 119),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R (R Z2967 u50 50) u57 57),Z7408,(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩⟩,⟨⟨Z391,Z4588,Z391,Z391⟩,⟨(R u96 Z1450 96),Z5712,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R Z2239 u75 75),(R (R Z6744 u55 55) u119 119),(R Z2239 u75 75),(R Z2239 u75 75)⟩,⟨(R Z3126 u57 57),(R (R Z7593 u55 55) u119 119),(R Z3126 u57 57),(R Z3126 u57 57)⟩⟩,⟨⟨(R u74 Z715 74),Z5035,(R u74 Z715 74),(R u74 Z715 74)⟩,⟨(R u32 Z1632 32),Z5856,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u48 Z2403 48),(R Z6929 u75 75),(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3372⟩,⟨⟨Z999,Z5211,Z999,Z999⟩,⟨Z1822,Z6092,Z1822,Z1822⟩,⟨(R u113 Z2615 113),Z7072,(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3632⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z3880,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u89 (R (R Z1304 u73 73) u81 81) 89),Z5467,(R u89 (R (R Z1304 u73 73) u81 81) 89),(R u89 (R (R Z1304 u73 73) u81 81) 89)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z6568,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨Z3006,Z7452,Z3006,Z3006⟩⟩,⟨⟨(R u74 (R Z507 u73 73) 74),Z4742,(R u74 (R Z507 u73 73) 74),(R u74 (R Z507 u73 73) 74)⟩,⟨(R u85 Z1507 85),Z5746,(R u85 Z1507 85),(R u85 Z1507 85)⟩,⟨(R u112 Z2280 112),Z6784,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨(R Z3180 u54 54),Z7756,(R Z3180 u54 54),(R Z3180 u54 54)⟩⟩,⟨⟨(R Z775 u75 75),Z5068,(R Z775 u75 75),(R Z775 u75 75)⟩,⟨(R u96 Z1652 96),Z5930,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2436 112),Z6953,(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3436⟩,⟨⟨Z1030,Z5263,Z1030,Z1030⟩,⟨Z1856,Z6160,Z1856,Z1856⟩,⟨Z2670,Z7131,Z2670,Z2670⟩,Z3665⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27881 ok27881)
