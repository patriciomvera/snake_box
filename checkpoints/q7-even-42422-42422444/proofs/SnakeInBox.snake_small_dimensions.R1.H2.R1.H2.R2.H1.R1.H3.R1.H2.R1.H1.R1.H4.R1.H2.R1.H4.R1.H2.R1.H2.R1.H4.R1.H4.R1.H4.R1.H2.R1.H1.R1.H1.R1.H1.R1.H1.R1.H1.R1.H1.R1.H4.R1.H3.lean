import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s25610 : Store4 := (node (node (node (node (node (node (lf 286731) (lf 1080980466318344227) (lf 286731) (lf 286731)) (node (lf 101716168335497) (lf 8855419052257054507084) (lf 101716168335497) (lf 101716168335497)) (node (lf 131405532717199) (lf 1044913185855012878) (lf 131405532717199) (lf 131405532717199)) (lf 69827377979483)) (node (node (lf 6346382602072256233604) (lf 9371927857734559154200) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1532087) (lf 10805690382) (lf 1532087) (lf 1532087)) (node (lf 8120901657) (lf 8187953172) (lf 8120901657) (lf 8120901657)) (lf 3244301)) (node (node (lf 118209782161559) (lf 8043555122140730982430) (lf 118209782161559) (lf 118209782161559)) (node (lf 16980091037) (lf 91270270631974) (lf 16980091037) (lf 16980091037)) (node (lf 17114587295) (lf 127554489745446) (lf 17114587295) (lf 17114587295)) (lf 3506497)) (node (node (lf 52231030431771) (lf 9372080991117006307372) (lf 52231030431771) (lf 52231030431771)) (node (lf 7047028745) (lf 891787497707831304) (lf 7047028745) (lf 7047028745)) (lf 138554573168844) (lf 3342709))) (node (node (node (lf 1188989886728962057) (lf 6862891436130552741904) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 130304007577765) (lf 9372026971011221946454) (lf 130304007577765) (lf 130304007577765)) (node (lf 14027448525) (lf 129751902421006) (lf 14027448525) (lf 14027448525)) (lf 139104127525053)) (node (node (lf 87420906365067) (lf 9150296715071022415900) (lf 87420906365067) (lf 87420906365067)) (node (lf 93696104730989123407757334) (lf 1318932) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 67626072694811) (lf 10067296278) (lf 67626072694811) (lf 67626072694811)) (lf 3211543)) (node (node (lf 972878685320454294) (lf 8855274911780210950174) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 12819292335) (lf 2105460) (lf 12819292335) (lf 12819292335)) (node (lf 1777873) (lf 129755660517446) (lf 1777873) (lf 1777873)) (lf 3539273)) (node (node (lf 8191210140627843104910) (lf 9372026949020989390894) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 50033081278475) (lf 7305658325498614562824) (lf 50033081278475) (lf 50033081278475)) (lf 140203907735759) (lf 3391869))) (node (node (node (lf 1812045835) (lf 9371864802941729341456) (lf 1812045835) (lf 1812045835)) (node (lf 105015105872015) (lf 141296371138568) (lf 105015105872015) (lf 105015105872015)) (node (lf 5704933397) (lf 78073513525262) (lf 5704933397) (lf 5704933397)) (lf 1153061708313116862)) (node (node (lf 82208726765350394861289480) (lf 6862999529118679597084) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 12416639145) (lf 909815645481811990) (lf 12416639145) (lf 12416639145)) (node (lf 8389369941) (lf 130852219371546) (lf 8389369941) (lf 8389369941)) (lf 3490079)) (node (node (lf 102814874558611) (lf 9372080983420424912926) (lf 102814874558611) (lf 102814874558611)) (node (lf 1564833) (lf 111061479604298) (lf 1564833) (lf 1564833)) (node (lf 1621361843598065704) (lf 966738) (lf 1621361843598065704) (lf 1621361843598065704)) (lf 3318163)) (node (node (lf 1315079681179164706) (lf 9298059835337991585850) (lf 1315079681179164706) (lf 1315079681179164706)) (node (lf 5167996941) (lf 8560199052099731406856) (lf 5167996941) (lf 5167996941)) (lf 132507192107185) (lf 711652306357305368))) (node (node (node (lf 42334217674763) (lf 7600842268271616311320) (lf 42334217674763) (lf 42334217674763)) (node (lf 7583703057) (lf 725157614727577612) (lf 7583703057) (lf 7583703057)) (node (lf 65426781003799) (lf 891802890870751252) (lf 65426781003799) (lf 65426781003799)) (lf 3260675)) (node (node (lf 46732801155093) (lf 8043699236229295472668) (lf 46732801155093) (lf 46732801155093)) (node (lf 8389107771) (lf 141297579884570) (lf 8389107771) (lf 8389107771)) (node (lf 8523604059) (lf 11006820388) (lf 8523604059) (lf 8523604059)) (lf 3391789)) (node (node (lf 85837127663781805736280084) (lf 9298077839840896450600) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1630279) (lf 141302814425192) (lf 1630279) (lf 1630279)) (node (lf 13355992209000642732106) (lf 909835984567877702) (lf 13355992209000642732106) (lf 13355992209000642732106)) (lf 3391851)) (node (node (lf 11678318759) (lf 9150503904843137646664) (lf 11678318759) (lf 11678318759)) (node (lf 1695823) (lf 90169349013516) (lf 1695823) (lf 1695823)) (lf 69826975031351) (lf 954855485616750627)))) (node (node (node (node (lf 1204363) (lf 981902372551442467) (lf 1204363) (lf 1204363)) (node (lf 101716168319113) (lf 9298276018015710412876) (lf 101716168319113) (lf 101716168319113)) (node (lf 8781650092566125297862) (lf 7453160223793056235534) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 68727731871803)) (node (node (lf 7527046286980775231620) (lf 6198817663272125448220) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1482805) (lf 909815644944941070) (lf 1482805) (lf 1482805)) (node (lf 14564384921) (lf 693636814174634006) (lf 14564384921) (lf 14564384921)) (lf 3244303)) (node (node (lf 819742003801809042) (lf 7822203200455068467230) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 4228341791) (lf 13557309514) (lf 4228341791) (lf 4228341791)) (node (lf 761937) (lf 11141038118) (lf 761937) (lf 761937)) (lf 3195205)) (node (node (lf 86441664234464075638292494) (lf 9297996778346138517550) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 119310502125705) (lf 74774575480840) (lf 119310502125705) (lf 119310502125705)) (lf 1135039063399170220) (lf 3309943))) (node (node (node (lf 92919001325701) (lf 7379409277394614468624) (lf 92919001325701) (lf 92919001325701)) (node (lf 130303739076749) (lf 9298276037806919712880) (lf 130303739076749) (lf 130303739076749)) (node (lf 14027432137) (lf 9530458126) (lf 14027432137) (lf 14027432137)) (lf 1153060608667254972)) (node (node (lf 113811198828687) (lf 7379454319987958022172) (lf 113811198828687) (lf 113811198828687)) (node (lf 12819292327) (lf 17247649812) (lf 12819292327) (lf 12819292327)) (node (lf 122060556427466) (lf 1044917583902031894) (lf 122060556427466) (lf 122060556427466)) (lf 3408153)) (node (node (lf 17044376608779) (lf 7600959365160463040542) (lf 17044376608779) (lf 17044376608779)) (node (lf 17114325167) (lf 2105466) (lf 17114325167) (lf 17114325167)) (node (lf 1712289) (lf 13288554566) (lf 1712289) (lf 1712289)) (lf 3293515)) (node (node (lf 270365) (lf 9371864822732938641460) (lf 270365) (lf 270365)) (node (lf 12175328519691929477130) (lf 111059801817096) (lf 12175328519691929477130) (lf 12175328519691929477130)) (lf 139654084813006) (lf 3506557))) (node (node (node (lf 5033385995) (lf 9372080975723843518480) (lf 5033385995) (lf 5033385995)) (node (lf 1071961176731410598) (lf 17248092168) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 6241820693) (lf 78073245368334) (lf 6241820693) (lf 6241820693)) (lf 1056889)) (node (node (lf 82209907429036952849055752) (lf 8043600157037493141532) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 12416524441) (lf 1157554856673509398) (lf 12416524441) (lf 12416524441)) (node (lf 8389369885) (lf 909811792627712026) (lf 8389369885) (lf 8389369885)) (lf 3260709)) (node (node (lf 102815008776331) (lf 9150368779262130241576) (lf 102815008776331) (lf 102815008776331)) (node (lf 1548449) (lf 141300801110090) (lf 1548449) (lf 1548449)) (node (lf 136904835670185) (lf 15570223208) (lf 136904835670185) (lf 136904835670185)) (lf 3473761)) (node (node (lf 99517145063557) (lf 8043708259921224646714) (lf 99517145063557) (lf 99517145063557)) (node (lf 100344827939109294114947084) (lf 8781695088973470040072) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 9445818464107209818288) (lf 954846689523687448))) (node (node (node (lf 42334217805837) (lf 7379517368183718068248) (lf 42334217805837) (lf 42334217805837)) (node (lf 16174686383) (lf 10805673996) (lf 16174686383) (lf 16174686383)) (node (lf 122609976533143) (lf 891803990382395412) (lf 122609976533143) (lf 122609976533143)) (lf 3350935)) (node (node (lf 1243039680132481045) (lf 7896161312436369653788) (lf 1243039680132481045) (lf 1243039680132481045)) (node (lf 4094009373) (lf 11007172644) (lf 4094009373) (lf 4094009373)) (node (lf 8523604047) (lf 909817290185850916) (lf 8523604047) (lf 8523604047)) (lf 3457327)) (node (node (lf 121506572230797) (lf 9372026945722454507560) (lf 121506572230797) (lf 121506572230797)) (node (lf 179226167279687) (lf 76974940848136) (lf 179226167279687) (lf 179226167279687)) (node (lf 59930564993069) (lf 108859839397958) (lf 59930564993069) (lf 59930564993069)) (lf 3309933)) (node (node (lf 22542605918217) (lf 9371873840927309676616) (lf 22542605918217) (lf 22542605918217)) (node (lf 61028197556239) (lf 108861046964236) (lf 61028197556239) (lf 61028197556239)) (lf 1684415537855774774) (lf 837769590141796387)))) (node (node (node (node (lf 11074117765) (lf 1117012562409111587) (lf 11074117765) (lf 11074117765)) (node (lf 6789194545579406164104) (lf 9371927887421373104206) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 7583965263) (lf 675618017350172686) (lf 7583965263) (lf 7583965263)) (lf 13946297033705294348346)) (node (node (lf 25839664226315) (lf 6862900449926877265948) (lf 25839664226315) (lf 25839664226315)) (node (lf 12416622757) (lf 1157555955648282638) (lf 12416622757) (lf 12416622757)) (node (lf 14564270233) (lf 747680007018823702) (lf 14564270233) (lf 14564270233)) (lf 3457297)) (node (node (lf 1253401) (lf 6863008537417445982238) (lf 1253401) (lf 1253401)) (node (lf 8523341879) (lf 1056850) (lf 8523341879) (lf 8523341879)) (node (lf 1827033) (lf 909818389697478694) (lf 1827033) (lf 1827033)) (lf 3342661)) (node (node (lf 87421577519247) (lf 9150485876150976970798) (lf 87421577519247) (lf 87421577519247)) (node (lf 972891882211819656) (lf 675614716399370248) (lf 972891882211819656) (lf 972891882211819656)) (lf 69826572574799) (lf 3473785))) (node (node (node (lf 110512261243017) (lf 7527046280379342618640) (lf 110512261243017) (lf 110512261243017)) (node (lf 1062952877965025420) (lf 88520082333708) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 14027399313) (lf 8707773007988211138574) (lf 14027399313) (lf 14027399313)) (lf 69827243663423)) (node (node (lf 927837191354318991) (lf 8043555121041219354652) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 3825655861) (lf 130852689133588) (lf 3825655861) (lf 3825655861)) (node (lf 120960977551514) (lf 1071939182606008342) (lf 120960977551514) (lf 120960977551514)) (lf 3522841)) (node (node (lf 50031738724379) (lf 8043708244528061857822) (lf 50031738724379) (lf 50031738724379)) (node (lf 516145) (lf 1044943976006484038) (lf 516145) (lf 516145)) (node (lf 1908841) (lf 130855440597066) (lf 1908841) (lf 1908841)) (lf 3539277)) (node (node (lf 1319069) (lf 8043618185729653817398) (lf 1319069) (lf 1319069)) (node (lf 120410282221707) (lf 130851011411976) (lf 120410282221707) (lf 120410282221707)) (lf 139654017433774) (lf 3441023))) (node (node (node (lf 13624254603) (lf 8043483061248158040088) (lf 13624254603) (lf 13624254603)) (node (lf 1071961176664227982) (lf 88519813513224) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 14765719765) (lf 82468875190292) (lf 14765719765) (lf 14765719765)) (lf 2105593)) (node (node (lf 7674638256168252850316) (lf 7822257242551085383708) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 67624193450011) (lf 738678859909857306) (lf 67624193450011) (lf 67624193450011)) (node (lf 14832853149) (lf 7305658340891777351716) (lf 14832853149) (lf 14832853149)) (lf 3211559)) (node (node (lf 8043618172539944263826) (lf 7527172394363048755240) (lf 8043618172539944263826) (lf 8043618172539944263826)) (node (lf 1450145) (lf 141303082745938) (lf 1450145) (lf 1450145)) (node (lf 136355079848104) (lf 15838658668) (lf 136355079848104) (lf 136355079848104)) (lf 3162467)) (node (node (lf 98967590576260) (lf 8043735281518988918842) (lf 98967590576260) (lf 98967590576260)) (node (lf 121509793849485) (lf 5534662810227242549260) (lf 121509793849485) (lf 121509793849485)) (lf 68727597867061) (lf 1143997876691820568))) (node (node (node (lf 95118293049483) (lf 7822320290746845429784) (lf 95118293049483) (lf 95118293049483)) (node (lf 11879653521) (lf 88520082227212) (lf 11879653521) (lf 11879653521)) (node (lf 118761685827734) (lf 15570108436) (lf 118761685827734) (lf 118761685827734)) (lf 3514795)) (node (node (lf 47830836387863) (lf 9298140883638609985564) (lf 47830836387863) (lf 47830836387863)) (node (lf 12685107373) (lf 1071946882073083940) (lf 12685107373) (lf 12685107373)) (node (lf 14967070927) (lf 1062939679261343780) (lf 14967070927) (lf 14967070927)) (lf 3359031)) (node (node (lf 8117414157133615939724) (lf 8043618180232095678508) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 14362935495) (lf 78074452492296) (lf 14362935495) (lf 14362935495)) (node (lf 68726792233005) (lf 1071984262045827154) (lf 68726792233005) (lf 68726792233005)) (lf 3408241)) (node (node (lf 89464347826477860678582280) (lf 9371900862525073948744) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 114912858300615) (lf 129751768203276) (lf 114912858300615) (lf 114912858300615)) (lf 113643749955258445950812216) (lf 954865381221548067)))) (node (node (node (node (lf 40133852274697) (lf 1144050653250650147) (lf 40133852274697) (lf 40133852274697)) (node (lf 59926403915789) (lf 9371909876321398472788) (lf 59926403915789) (lf 59926403915789)) (node (lf 5436448785) (lf 108861181181966) (lf 5436448785) (lf 5436448785)) (lf 68727329366077)) (node (node (lf 25840603750411) (lf 7822131141761518780444) (lf 25840603750411) (lf 25840603750411)) (node (lf 65424767508519) (lf 88520216494094) (lf 65424767508519) (lf 65424767508519)) (node (lf 52232909840411) (lf 10067001366) (lf 52232909840411) (lf 52232909840411)) (lf 3277077)) (node (node (lf 84628054252200188107194376) (lf 7600896314765679738910) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 12819325111) (lf 17248911468) (lf 12819325111) (lf 12819325111)) (node (lf 1810649) (lf 91267653337126) (lf 1810649) (lf 1810649)) (lf 3260743)) (node (node (lf 122606218076303) (lf 9371900848231422787630) (lf 122606218076303) (lf 122606218076303)) (node (lf 58829174317131) (lf 7305604282303086018568) (lf 58829174317131) (lf 58829174317131)) (lf 69826438094895) (lf 3195259))) (node (node (node (lf 900812294652502148) (lf 8043618164838932889616) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 91277957943850287122137102) (lf 10805583994) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 185823237144659) (lf 1062927584633438222) (lf 185823237144659) (lf 185823237144659)) (lf 115457138711701987074490430)) (node (node (lf 26939175854093) (lf 7822203199355556839452) (lf 26939175854093) (lf 26939175854093)) (node (lf 3825541145) (lf 1157515274254319638) (lf 3825541145) (lf 3825541145)) (node (lf 6241869901) (lf 111061009776666) (lf 6241869901) (lf 6241869901)) (lf 3440925)) (node (node (lf 10404368998033204142090) (lf 9298140884738121613342) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 96718788214909369626001440) (lf 108862456643654) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 66527500509225) (lf 15570108498) (lf 66527500509225) (lf 66527500509225)) (lf 3227987)) (node (node (lf 319523) (lf 9298239977124063477814) (lf 319523) (lf 319523)) (node (lf 119860459298954) (lf 7453376393276635529224) (lf 119860459298954) (lf 119860459298954)) (lf 111225898279995991730552880) (lf 684626310546522128))) (node (node (node (lf 1155085) (lf 8043492068447412797464) (lf 1155085) (lf 1155085)) (node (lf 3288702993) (lf 1071945231127920648) (lf 3288702993) (lf 3288702993)) (node (lf 1761367) (lf 10334978068) (lf 1761367) (lf 1761367)) (lf 3195139)) (node (node (lf 1237139) (lf 9297996768450533867548) (lf 1237139) (lf 1237139)) (node (lf 104466222637210) (lf 1157536165243994138) (lf 104466222637210) (lf 104466222637210)) (node (lf 14832738461) (lf 127554355527716) (lf 14832738461) (lf 14832738461)) (lf 3424553)) (node (node (lf 1286173) (lf 8855337967672552390696) (lf 1286173) (lf 1286173)) (node (lf 178126521466952) (lf 1157554862176436328) (lf 178126521466952) (lf 178126521466952)) (node (lf 7315742795) (lf 15972909166) (lf 7315742795) (lf 7315742795)) (lf 3309923)) (node (node (lf 1324087979945549858) (lf 9298140900131284402234) (lf 1324087979945549858) (lf 1324087979945549858)) (node (lf 1062970472298815690) (lf 639588120819515404) (lf 1062970472298815690) (lf 1062970472298815690)) (lf 1675407238955171892) (lf 1116978477548199964))) (node (node (node (lf 112710479126669) (lf 7896161310237346398232) (lf 112710479126669) (lf 112710479126669)) (node (lf 12282405011) (lf 725162012908371982) (lf 12282405011) (lf 12282405011)) (node (lf 8120901717) (lf 966676) (lf 8120901717) (lf 8120901717)) (lf 3211529)) (node (node (lf 87421443301523) (lf 6862945487022662680606) (lf 87421443301523) (lf 87421443301523)) (node (lf 12685058205) (lf 11141128230) (lf 12685058205) (lf 12685058205)) (node (lf 17114587351) (lf 90168141725732) (lf 17114587351) (lf 17114587351)) (lf 3375425)) (node (node (lf 34636696870935) (lf 8855355984270085161004) (lf 34636696870935) (lf 34636696870935)) (node (lf 5973286983) (lf 639585921796259848) (lf 5973286983) (lf 5973286983)) (lf 139104396091597) (lf 3539313)) (node (node (lf 92919941079177) (lf 9298276015816687157320) (lf 92919941079177) (lf 92919941079177)) (node (lf 131405532717255) (lf 9396240396) (lf 131405532717255) (lf 131405532717255)) (lf 140754200232120) (lf 1117002666804314147))))) (node (node (node (node (node (lf 17314365450) (lf 1117009263874179107) (lf 17314365450) (lf 17314365450)) (node (lf 128105521160359) (lf 9298140910026889052236) (lf 128105521160359) (lf 128105521160359)) (node (lf 131406606491847) (lf 78073110364174) (lf 131406606491847) (lf 131406606491847)) (lf 69827377979451)) (node (node (lf 7526974222789667537028) (lf 9298239960631389061144) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1499283) (lf 17248141326) (lf 1499283) (lf 1499283)) (node (lf 14564384981) (lf 127551134302228) (lf 14564384981) (lf 14564384981)) (lf 3293453)) (node (node (lf 100615985488019) (lf 6862972508620426952734) (lf 100615985488019) (lf 100615985488019)) (node (lf 9298010295745849426076) (lf 13288874054) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 778333) (lf 129753513033766) (lf 778333) (lf 778333)) (lf 3522881)) (node (node (lf 34636696838159) (lf 7379508373079091216430) (lf 34636696838159) (lf 34636696838159)) (node (lf 99135754527527676485877768) (lf 909801896485748744) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 138554573168812) (lf 3211639))) (node (node (node (lf 84122371432581) (lf 7379400270195359711248) (lf 84122371432581) (lf 84122371432581)) (node (lf 130304007577741) (lf 9372081014206750490710) (lf 130304007577741) (lf 130304007577741)) (node (lf 14027448521) (lf 130851414065166) (lf 14027448521) (lf 14027448521)) (lf 140754468831452)) (node (node (lf 113809185431691) (lf 9297870667660967264284) (lf 113809185431691) (lf 113809185431691)) (node (lf 12416639143) (lf 2105364) (lf 12416639143) (lf 12416639143)) (node (lf 67626072629275) (lf 10067329046) (lf 67626072629275) (lf 67626072629275)) (lf 3277079)) (node (node (lf 7969822190145161576584) (lf 9150422816960100646942) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 12819292319) (lf 1319030) (lf 12819292319) (lf 12819292319)) (node (lf 2105561) (lf 130855172161606) (lf 2105561) (lf 2105561)) (lf 3162443)) (node (node (lf 8191210140627843072142) (lf 9372080992216517935150) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 58829979607051) (lf 747672310437429256) (lf 58829979607051) (lf 58829979607051)) (lf 140203907735727) (lf 3416479))) (node (node (node (lf 5033271307) (lf 8043708236831480463376) (lf 5033271307) (lf 5033271307)) (node (lf 131404458746023) (lf 725162012505718792) (lf 131404458746023) (lf 131404458746023)) (node (lf 64327135158293) (lf 1044913186795225102) (lf 64327135158293) (lf 64327135158293)) (lf 2105473)) (node (node (lf 82209907356971112272592904) (lf 8043591149838238384156) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 12416639129) (lf 88520753037334) (lf 12416639129) (lf 12416639129)) (node (lf 6241820701) (lf 10335715354) (lf 6241820701) (lf 6241820701)) (lf 3522847)) (node (node (lf 120407060603027) (lf 7379481348182792060968) (lf 120407060603027) (lf 120407060603027)) (node (lf 2105535) (lf 141300800831562) (lf 2105535) (lf 2105535)) (node (lf 136905372803273) (lf 999506) (lf 136905372803273) (lf 136905372803273)) (lf 3375457)) (node (node (lf 1315079681447600162) (lf 8043699252721969889338) (lf 1315079681447600162) (lf 1315079681447600162)) (node (lf 5436448781) (lf 1071931485487513608) (lf 5436448781) (lf 5436448781)) (lf 132507192074449) (lf 819738698689306648))) (node (node (node (lf 24740957921293) (lf 7822203197156533583896) (lf 24740957921293) (lf 24740957921293)) (node (lf 11879702701) (lf 141296639574028) (lf 11879702701) (lf 11879702701)) (node (lf 65427317907527) (lf 90165456699412) (lf 65427317907527) (lf 65427317907527)) (lf 3293443)) (node (node (lf 46732801187861) (lf 9371864809538799108124) (lf 46732801187861) (lf 46732801187861)) (node (lf 4094074925) (lf 141297579933722) (lf 4094074925) (lf 4094074925)) (node (lf 6376087583) (lf 11006853156) (lf 6376087583) (lf 6376087583)) (lf 3457325)) (node (node (lf 85837127663781805736280076) (lf 9371864816135868874792) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1468220762757857351) (lf 141303082811500) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 1941613) (lf 108859570667590) (lf 1941613) (lf 1941613)) (lf 3457387)) (node (node (lf 12215189671) (lf 9298077857433082495048) (lf 12215189671) (lf 12215189671)) (node (lf 61028197556295) (lf 91268860657676) (lf 61028197556295) (lf 61028197556295)) (lf 1684415537923154006) (lf 963862685005709347)))) (node (node (node (node (lf 9799024772) (lf 1117010363385823267) (lf 9799024772) (lf 9799024772)) (node (lf 128105521160357) (lf 9372062994310682837068) (lf 128105521160357) (lf 128105521160357)) (node (lf 8191291231262545068174) (lf 675618014934253582) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 69827243630683)) (node (node (lf 7527046286980976582788) (lf 6346391615862070296604) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 64324987297813) (lf 1157536164438687758) (lf 64324987297813) (lf 64324987297813)) (node (lf 14564368585) (lf 90170020102166) (lf 14564368585) (lf 14564368585)) (lf 3375377)) (node (node (lf 963857191877664914) (lf 8043564129339985739806) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 8523341883) (lf 17248632906) (lf 8523341883) (lf 8523341883)) (node (lf 729169) (lf 11141070886) (lf 729169) (lf 729169)) (lf 3227973)) (node (node (lf 86441664369572614550798358) (lf 9371783754641110941742) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 128106595147913) (lf 74774978134024) (lf 128106595147913) (lf 128106595147913)) (lf 1957999) (lf 3408249))) (node (node (node (lf 92919001391241) (lf 8043492064049366286352) (lf 92919001391241) (lf 92919001391241)) (node (lf 130304812884109) (lf 9372063014101892137072) (lf 130304812884109) (lf 130304812884109)) (node (lf 16174948557) (lf 7453376396575170412558) (lf 16174948557) (lf 16174948557)) (lf 2089087)) (node (node (lf 783713206245908618) (lf 7822176177757792567324) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 12819292311) (lf 127554154201108) (lf 12819292311) (lf 12819292311)) (node (lf 999920078253801626) (lf 1071939182068908054) (lf 999920078253801626) (lf 999920078253801626)) (lf 3424537)) (node (node (lf 32437673631771) (lf 8043681222930297585694) (lf 32437673631771) (lf 32437673631771)) (node (lf 17114325151) (lf 1157536168196784198) (lf 17114325151) (lf 17114325151)) (node (lf 9445732885817342951584) (lf 13556662346) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3342667)) (node (node (lf 270361) (lf 7896161325630509187124) (lf 270361) (lf 270361)) (node (lf 12175328519692063694858) (lf 9127477256) (lf 12175328519692063694858) (lf 12175328519692063694858)) (lf 139654084812974) (lf 3539325))) (node (node (node (lf 9814001127880497659915) (lf 5829873772398985314328) (lf 9814001127880497659915) (lf 9814001127880497659915)) (node (lf 1071953480082833550) (lf 891801246032773128) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 7852433429) (lf 10066509844) (lf 7852433429) (lf 7852433429)) (lf 1056881)) (node (node (lf 79724190736521) (lf 7379535384781250838556) (lf 79724190736521) (lf 79724190736521)) (node (lf 16711622825) (lf 141297311449110) (lf 16711622825) (lf 16711622825)) (node (lf 14832853205) (lf 909811795043631130) (lf 14832853205) (lf 14832853205)) (lf 3309861)) (node (node (lf 120407194820747) (lf 7379508369780556333096) (lf 120407194820747) (lf 120407194820747)) (node (lf 2105533) (lf 141300801126474) (lf 2105533) (lf 2105533)) (node (lf 136355549880520) (lf 15570255976) (lf 136355549880520) (lf 136355549880520)) (lf 3490145)) (node (node (lf 98967590600869) (lf 9298086856935755857978) (lf 98967590600869) (lf 98967590600869)) (node (lf 130306155323595) (lf 1044909888260341768) (lf 130306155323595) (lf 130306155323595)) (lf 9445818464106941382832) (lf 963853888912646168))) (node (node (node (lf 9887797121270329483274) (lf 7379535382582227583000) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 11879686313) (lf 17248124940) (lf 11879686313) (lf 11879686313)) (node (lf 122060287959238) (lf 13288128532) (lf 122060287959238) (lf 122060287959238)) (lf 3416479)) (node (node (lf 1243039680132513813) (lf 8043735265026314502172) (lf 1243039680132513813) (lf 1243039680132513813)) (node (lf 8389107757) (lf 17248321572) (lf 8389107757) (lf 8389107757)) (node (lf 6375989279) (lf 8560199067492894195748) (lf 6375989279) (lf 6375989279)) (lf 3506479)) (node (node (lf 121508719730843) (lf 9372062974519473537064) (lf 121508719730843) (lf 121508719730843)) (node (lf 179226167328839) (lf 7305541231908302716936) (lf 179226167328839) (lf 179226167328839)) (node (lf 68727060930637) (lf 1044946171204354122) (lf 68727060930637) (lf 68727060930637)) (lf 3211631)) (node (node (lf 57727112241189) (lf 7896161336625625464904) (lf 57727112241189) (lf 57727112241189)) (node (lf 61028197523471) (lf 111060070252556) (lf 61028197523471) (lf 61028197523471)) (lf 2039929) (lf 954863182198259747)))) (node (node (node (node (lf 90169349832837) (lf 1135026961187029027) (lf 90169349832837) (lf 90169349832837)) (node (lf 8560118009301034123400) (lf 9372026966613175435342) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 5436465169) (lf 84671925010446) (lf 5436465169) (lf 5436465169)) (lf 2072701)) (node (node (lf 25840603766799) (lf 7379409283991684235292) (lf 25840603766799) (lf 25840603766799)) (node (lf 12685058213) (lf 88520216444942) (lf 12685058213) (lf 12685058213)) (node (lf 16711884953) (lf 747680009434742806) (lf 16711884953) (lf 16711884953)) (lf 3490065)) (node (node (lf 13745439023113) (lf 8043600158137004769310) (lf 13745439023113) (lf 13745439023113)) (node (lf 4228243487) (lf 2105426) (lf 4228243487) (lf 4228243487)) (node (lf 1827025) (lf 8560199068592405823526) (lf 1827025) (lf 1827025)) (lf 3162439)) (node (node (lf 105014032031895) (lf 9371846805035894243374) (lf 105014032031895) (lf 105014032031895)) (node (lf 8560262142083443769480) (lf 8559964864919107715080) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 69826572574767) (lf 3506553))) (node (node (node (lf 756688309946753156) (lf 7379481334988652527632) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 8707709976289488437388) (lf 88520216551438) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 16174948497) (lf 909805197839646734) (lf 16174948497) (lf 16174948497)) (lf 115457138711704186634747998)) (node (node (lf 927837191354310794) (lf 9297933718055750565916) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 3825655833) (lf 17247928340) (lf 3825655833) (lf 3825655833)) (node (lf 122060489179290) (lf 90170288537626) (lf 122060489179290) (lf 122060489179290)) (lf 3244315)) (node (node (lf 50029859659787) (lf 8043744273325080887326) (lf 50029859659787) (lf 50029859659787)) (node (lf 499761) (lf 1157552660871446598) (lf 499761) (lf 499761)) (node (lf 66528037642313) (lf 13556940874) (lf 66528037642313) (lf 66528037642313)) (lf 3359055)) (node (node (lf 1319065) (lf 7822320307239519846454) (lf 1319065) (lf 1319065)) (node (lf 119860593524939) (lf 9127755784) (lf 119860593524939) (lf 119860593524939)) (lf 1974385) (lf 3473791))) (node (node (node (lf 10403045515) (lf 6862900447727854010392) (lf 10403045515) (lf 10403045515)) (node (lf 3288719405) (lf 1044923633363648520) (lf 3288719405) (lf 3288719405)) (node (lf 1769685) (lf 1071939182068416532) (lf 1769685) (lf 1769685)) (lf 2105585)) (node (node (lf 7674638256168252850312) (lf 8043618171436002656284) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 1414164371881811994) (lf 10805788698) (lf 1414164371881811994) (lf 1414164371881811994)) (node (lf 14832804045) (lf 108862657576996) (lf 14832804045) (lf 14832804045)) (lf 3260711)) (node (node (lf 8043618172539944263818) (lf 7600959370658021179432) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 2105521) (lf 17247928402) (lf 2105521) (lf 2105521)) (node (lf 1117024664621220008) (lf 15838691436) (lf 1117024664621220008) (lf 1117024664621220008)) (lf 3195235)) (node (node (lf 1368103) (lf 8043744288718243676218) (lf 1368103) (lf 1368103)) (node (lf 130305886871693) (lf 78074720927756) (lf 130305886871693) (lf 130305886871693)) (lf 66528305913909) (lf 954848888546943004))) (node (node (node (lf 112711552835723) (lf 9371846792941266337816) (lf 112711552835723) (lf 112711552835723)) (node (lf 16174686377) (lf 141296640360460) (lf 16174686377) (lf 16174686377)) (node (lf 999917878962077846) (lf 15838576660) (lf 999917878962077846) (lf 999917878962077846)) (lf 3547567)) (node (node (lf 1252047977422454807) (lf 9371927859933582409756) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 12685107357) (lf 141298250973220) (lf 12685107357) (lf 12685107357)) (node (lf 17114587355) (lf 90167738777636) (lf 17114587355) (lf 17114587355)) (lf 3424567)) (node (node (lf 990895282853224588) (lf 9297996777246626889772) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 14362984647) (lf 639585919380340744) (lf 14362984647) (lf 14362984647)) (node (lf 13429788193594314408012) (lf 129750291808338) (lf 13429788193594314408012) (lf 13429788193594314408012)) (lf 3457393)) (node (node (lf 89464347826477860678565896) (lf 8855419050058031251528) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 114912858300559) (lf 130851279847436) (lf 114912858300559) (lf 114912858300559)) (lf 113643749955258445145505848) (lf 1116994970222805027)))) (node (node (node (node (lf 40134926082057) (lf 7379382255796850196496) (lf 40134926082057) (lf 40134926082057)) (node (lf 11068532865974057410572) (lf 9372026969911710318676) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 7583965257) (lf 111060204470286) (lf 7583965257) (lf 7583965257)) (lf 114852675792889672658288700)) (node (node (lf 43433863667727) (lf 7895918118056491204636) (lf 43433863667727) (lf 43433863667727)) (node (lf 65425170161703) (lf 141297310679060) (lf 65425170161703) (lf 65425170161703)) (node (lf 67626341195803) (lf 127553416003606) (lf 67626341195803) (lf 67626341195803)) (lf 3293461)) (node (node (lf 119307280507017) (lf 7822257243650597011486) (lf 119307280507017) (lf 119307280507017)) (node (lf 12819325103) (lf 15973228654) (lf 12819325103) (lf 12819325103)) (node (lf 1810641) (lf 111063962566726) (lf 1810641) (lf 1810641)) (lf 3293511)) (node (node (lf 122606218043535) (lf 8855419035764380090414) (lf 122606218043535) (lf 122606218043535)) (node (lf 58829979623499) (lf 8559982879317617229832) (lf 58829979623499) (lf 58829979623499)) (lf 13503584177088541573198) (lf 3219847))) (node (node (node (lf 900812294652559497) (lf 7527172381168909221904) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 11142328850567594819598) (lf 1157502079175065608) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 185823505580115) (lf 1071934784022396942) (lf 185823505580115) (lf 185823505580115)) (lf 140754603065566)) (node (node (lf 44531361898509) (lf 8043564128240474112028) (lf 44531361898509) (lf 44531361898509)) (node (lf 8120639529) (lf 10805755926) (lf 8120639529) (lf 8120639529)) (node (lf 8389369947) (lf 10335436826) (lf 8389369947) (lf 8389369947)) (lf 3473693)) (node (node (lf 10404369013426501148682) (lf 9371927861033094037534) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 1564861) (lf 141300532691014) (lf 1564861) (lf 1564861)) (node (lf 1621361844068098120) (lf 15838576722) (lf 1621361844068098120) (lf 1621361844068098120)) (lf 3277139)) (node (node (lf 1351717) (lf 9372062982216054931510) (lf 1351717) (lf 1351717)) (node (lf 119860593516682) (lf 891787498513547272) (lf 119860593516682) (lf 119860593516682)) (lf 111225898279994892218925104) (lf 756683904920084496))) (node (node (node (lf 15944059559947) (lf 7379454317788934766616) (lf 15944059559947) (lf 15944059559947)) (node (lf 7583703085) (lf 88519813791752) (lf 7583703085) (lf 7583703085)) (node (lf 52232641470535) (lf 909811792090447892) (lf 52232641470535) (lf 52232641470535)) (lf 3219847)) (node (node (lf 1269907) (lf 9371783744745506291740) (lf 1269907) (lf 1269907)) (node (lf 1548349) (lf 141297579606042) (lf 1548349) (lf 1548349)) (node (lf 16980353181) (lf 129753378816036) (lf 16980353181) (lf 16980353181)) (lf 3457321)) (node (node (lf 15944730714125) (lf 9150485872852442087464) (lf 15944730714125) (lf 15944730714125)) (node (lf 21743894600) (lf 141302814376040) (lf 21743894600) (lf 21743894600)) (node (lf 8255299691) (lf 966772) (lf 8255299691) (lf 8255299691)) (lf 3342691)) (node (node (lf 1324087980348203042) (lf 9371927876426256826426) (lf 1324087980348203042) (lf 1324087980348203042)) (node (lf 990906280989769868) (lf 9395404812) (lf 990906280989769868) (lf 990906280989769868)) (lf 69827109511255) (lf 954849988058570782))) (node (node (node (lf 112711552868493) (lf 9150539907251877609496) (lf 112711552868493) (lf 112711552868493)) (node (lf 1499317) (lf 1157509776159227918) (lf 1499317) (lf 1499317)) (node (lf 5973385241) (lf 999444) (lf 5973385241) (lf 5973385241)) (lf 3326217)) (node (node (lf 118207768879251) (lf 7379454321087469649950) (lf 118207768879251) (lf 118207768879251)) (node (lf 16980091061) (lf 17248337958) (lf 16980091061) (lf 16980091061)) (node (lf 14967038111) (lf 108862791794726) (lf 14967038111) (lf 14967038111)) (lf 3408193)) (node (node (lf 52228882915351) (lf 9371864818334892130348) (lf 52228882915351) (lf 52228882915351)) (node (lf 7047028807) (lf 639585922064695304) (lf 7047028807) (lf 7047028807)) (lf 139104396091565) (lf 3178869)) (node (node (lf 128104447402149) (lf 9372062992111659581512) (lf 128104447402149) (lf 128104447402149)) (node (lf 113813078204559) (lf 9529622542) (lf 113813078204559) (lf 113813078204559)) (lf 1153058409375531192) (lf 1135019264605519907))))) (node (node (node (node (node (lf 1138821) (lf 1135023662652096547) (lf 1138821) (lf 1138821)) (node (lf 128104447402121) (lf 9298239989218691383372) (lf 128104447402121) (lf 128104447402121)) (node (lf 122609439662223) (lf 78073244581902) (lf 122609439662223) (lf 122609439662223)) (lf 68727732002907)) (node (node (lf 7527046280383705464964) (lf 9372026936926361485336) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1532051) (lf 891801246435426318) (lf 1532051) (lf 1532051)) (node (lf 14564384969) (lf 130849803452436) (lf 14564384969) (lf 14564384969)) (lf 3326221)) (node (node (lf 118209782145171) (lf 7379481342685233922078) (lf 118209782145171) (lf 118209782145171)) (node (lf 4228341815) (lf 17248600134) (lf 4228341815) (lf 4228341815)) (node (lf 778329) (lf 130853024677926) (lf 778329) (lf 778329)) (lf 3547567)) (node (node (lf 52228882882575) (lf 8043618181331607306286) (lf 52228882882575) (lf 52228882882575)) (node (lf 128107132035271) (lf 74772293779464) (lf 128107132035271) (lf 128107132035271)) (lf 131957301805228) (lf 3252619))) (node (node (node (lf 92918464454789) (lf 8043483056850111528976) (lf 92918464454789) (lf 92918464454789)) (node (lf 103915460010125) (lf 9298239996915272777818) (lf 103915460010125) (lf 103915460010125)) (node (lf 16174948559) (lf 9530408974) (lf 16174948559) (lf 16174948559)) (lf 140754468831420)) (node (node (lf 96217938911371) (lf 9371657643955939688476) (lf 96217938911371) (lf 96217938911371)) (node (lf 12416639127) (lf 108862456250388) (lf 12416639127) (lf 12416639127)) (node (lf 121510733373595) (lf 8560199059796312801302) (lf 121510733373595) (lf 121510733373595)) (lf 3293463)) (node (node (lf 972878685320454280) (lf 9297996769550045495326) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 17114325175) (lf 2105462) (lf 17114325175) (lf 17114325175)) (node (lf 1777825) (lf 13288505414) (lf 1777825) (lf 1777825)) (lf 3244363)) (node (node (lf 1318945) (lf 8043618184630142189620) (lf 1318945) (lf 1318945)) (node (lf 12175328519692063703115) (lf 747672312853348360) (lf 12175328519692063703115) (lf 12175328519692063703115)) (lf 132507191861423) (lf 3441021))) (node (node (node (lf 1812062219) (lf 7896161305839299887120) (lf 1812062219) (lf 1812062219)) (node (lf 131403384938639) (lf 738678858701897736) (lf 131403384938639) (lf 131403384938639)) (node (lf 7852466261) (lf 1062927585304739854) (lf 7852466261) (lf 7852466261)) (lf 1056895)) (node (node (lf 82209907429036952849072140) (lf 6863008536317934354460) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 16711622839) (lf 141297311170582) (lf 16711622839) (lf 16711622839)) (node (lf 8389369933) (lf 10335731738) (lf 8389369933) (lf 8389369933)) (lf 3178789)) (node (node (lf 102814874558603) (lf 7822203205952626606120) (lf 102814874558603) (lf 102814874558603)) (node (lf 1548473) (lf 1044946175029739594) (lf 1548473) (lf 1548473)) (node (lf 136905372803241) (lf 130857453863016) (lf 136905372803241) (lf 136905372803241)) (lf 3408225)) (node (node (lf 99517413531813) (lf 9298077849736501100602) (lf 99517413531813) (lf 99517413531813)) (node (lf 6241755149) (lf 74774710206472) (lf 6241755149) (lf 6241755149)) (lf 132507057856689) (lf 900803493189935128))) (node (node (node (lf 42333143965709) (lf 7379508360984463310872) (lf 42333143965709) (lf 42333143965709)) (node (lf 11879702697) (lf 725162012774154252) (lf 11879702697) (lf 11879702697)) (node (lf 65426780905495) (lf 90167738400788) (lf 65426780905495) (lf 65426780905495)) (lf 3318163)) (node (node (lf 1243022086335823893) (lf 7896134290838605381660) (lf 1243022086335823893) (lf 1243022086335823893)) (node (lf 4094074909) (lf 747687708901818404) (lf 4094074909) (lf 4094074909)) (node (lf 8523604055) (lf 7453376408669798318116) (lf 8523604055) (lf 8523604055)) (lf 3506477)) (node (node (lf 85837127663781805736230924) (lf 7896161319033439420456) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1468220762757857351) (lf 129753177604204) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 68726792478797) (lf 1044943973120802886) (lf 68726792478797) (lf 68726792478797)) (lf 3178861)) (node (node (lf 12215238823) (lf 9371864833728054919240) (lf 12215238823) (lf 12215238823)) (node (lf 43435743043599) (lf 7453232280287582666764) (lf 43435743043599) (lf 43435743043599)) (lf 1684415537923153974) (lf 954862082686615587)))) (node (node (node (node (lf 9463472261) (lf 1144031961552699427) (lf 9463472261) (lf 9463472261)) (node (lf 128104447385737) (lf 9372081008709192351820) (lf 128104447385737) (lf 128104447385737)) (node (lf 8781650092566125297806) (lf 8559964868217642598414) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 69827243499579)) (node (node (lf 1171471) (lf 6420178592157042720796) (lf 1171471) (lf 1171471)) (node (lf 11363716799950966136868) (lf 88520216166414) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 16711885013) (lf 91269531746326) (lf 16711885013) (lf 16711885013)) (lf 3408145)) (node (node (lf 963870386017198226) (lf 7379508364282998194206) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 4228309039) (lf 671777) (lf 4228309039) (lf 4228309039)) (node (lf 106390194915959185433296928) (lf 891803991187963942) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3260741)) (node (node (lf 86441664369572614550798350) (lf 7600959373956556062766) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 128107132035209) (lf 82472499068936) (lf 128107132035209) (lf 128107132035209)) (lf 69826572574827) (lf 3424633))) (node (node (node (lf 110511187435657) (lf 7379454313390888255504) (lf 110511187435657) (lf 110511187435657)) (node (lf 846773498580074636) (lf 9372081028500401651824) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 14027432081) (lf 8560181040999756775438) (lf 14027432081) (lf 14027432081)) (lf 69827243729007)) (node (node (lf 927828394321764490) (lf 8043537106642709839900) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 12282290327) (lf 141302814277652) (lf 12282290327) (lf 12282290327)) (node (lf 122060556427418) (lf 82471157383190) (lf 122060556427418) (lf 122060556427418)) (lf 3473689)) (node (node (lf 50029859676187) (lf 8043699237328807100446) (lf 50029859676187) (lf 50029859676187)) (node (lf 516157) (lf 108862456348742) (lf 516157) (lf 516157)) (node (lf 876579) (lf 127556905664586) (lf 876579) (lf 876579)) (lf 3457357)) (node (node (lf 270353) (lf 9372026952319524274228) (lf 270353) (lf 270353)) (node (lf 120410416455883) (lf 127552476479496) (lf 120410416455883) (lf 120410416455883)) (lf 131957436039342) (lf 3359103))) (node (node (node (lf 9597722763) (lf 6862891440528599253016) (lf 9597722763) (lf 9597722763)) (node (lf 1071961176731410574) (lf 1157533965012746248) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 14765719765) (lf 891795194289242132) (lf 14765719765) (lf 14765719765)) (lf 2105599)) (node (node (lf 97316511015053) (lf 7527109337371195686940) (lf 97316511015053) (lf 97316511015053)) (node (lf 16711622809) (lf 88520753332246) (lf 16711622809) (lf 16711622809)) (node (lf 14832853197) (lf 1071941381897699354) (lf 14832853197) (lf 14832853197)) (lf 3326245)) (node (node (lf 6862900449933387776138) (lf 7379535391378320605224) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1515681) (lf 127554154201170) (lf 1515681) (lf 1515681)) (node (lf 136355549880488) (lf 130857722298476) (lf 136355549880488) (lf 136355549880488)) (lf 3514795)) (node (node (lf 94569275629700) (lf 9371873833230728282170) (lf 94569275629700) (lf 94569275629700)) (node (lf 114912724082829) (lf 1044909888528777224) (lf 114912724082829) (lf 114912724082829)) (lf 9445818463007429755056) (lf 981868287690563608))) (node (node (node (lf 9887797121271134789642) (lf 8043618169236979400728) (lf 9887797121271134789642) (lf 9887797121271134789642)) (node (lf 11879686289) (lf 1157552656979132428) (lf 11879686289) (lf 11879686289)) (node (lf 999917878962077846) (lf 13556596756) (lf 999917878962077846) (lf 999917878962077846)) (lf 3449251)) (node (node (lf 1237015) (lf 8855419025868775440412) (lf 1237015) (lf 1237015)) (node (lf 8389107741) (lf 1157533966891794468) (lf 8389107741) (lf 8389107741)) (node (lf 8523603999) (lf 909817292467552292) (lf 8523603999) (lf 8523603999)) (lf 3391797)) (node (node (lf 846764701413228684) (lf 9372080988917983051816) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 118211393167559) (lf 639585915219591176) (lf 118211393167559) (lf 118211393167559)) (node (lf 68727060930605) (lf 111058862358602) (lf 68727060930605) (lf 68727060930605)) (lf 3244399)) (node (node (lf 57727112241161) (lf 8855392028460266979400) (lf 57727112241161) (lf 57727112241161)) (node (lf 61029271330831) (lf 9395912716) (lf 61029271330831) (lf 61029271330831)) (lf 66528440393833) (lf 981884780365135907)))) (node (node (node (node (lf 1122313) (lf 1135039055815114787) (lf 1122313) (lf 1122313)) (node (lf 8560118009301034107016) (lf 9372081009808703979598) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 5436448841) (lf 90169483231246) (lf 5436448841) (lf 5436448841)) (lf 68727732084845)) (node (node (lf 43432789811215) (lf 7526983236581629083676) (lf 43432789811215) (lf 43432789811215)) (node (lf 103366442524836) (lf 141296774578190) (lf 103366442524836) (lf 103366442524836)) (node (lf 1794139) (lf 108861718052886) (lf 1794139) (lf 1794139)) (lf 3522833)) (node (node (lf 84628054252200188107210772) (lf 7379535385880762466334) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 8523341871) (lf 15570575464) (lf 8523341871) (lf 8523341871)) (node (lf 2105567) (lf 1071947978161930278) (lf 2105567) (lf 2105567)) (lf 3211591)) (node (node (lf 122606218076311) (lf 8043708253324154880046) (lf 122606218076311) (lf 122606218076311)) (node (lf 1044953874766045320) (lf 675614718815289352) (lf 1044953874766045320) (lf 1044953874766045320)) (lf 62129856700463) (lf 3539321))) (node (node (node (lf 900803498022609028) (lf 7822203192758487072784) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 1433647) (lf 141303082745889) (lf 1433647) (lf 1433647)) (node (lf 50033618231379) (lf 909805198242299918) (lf 50033618231379) (lf 50033618231379)) (lf 115457138711704186634616894)) (node (node (lf 1187857) (lf 6862972507520915324956) (lf 1187857) (lf 1187857)) (node (lf 8120639543) (lf 17247944724) (lf 8120639543) (lf 8120639543)) (node (lf 1810525) (lf 91269800181786) (lf 1810525) (lf 1810525)) (lf 3375389)) (node (node (lf 50031738740763) (lf 8855419026968287068190) (lf 50031738740763) (lf 50031738740763)) (node (lf 466993) (lf 1062958374515998790) (lf 466993) (lf 466993)) (node (lf 66528037642281) (lf 13556957258) (lf 66528037642281) (lf 66528037642281)) (lf 3162451)) (node (node (lf 1319057) (lf 7896161326730020814902) (lf 1319057) (lf 1319057)) (node (lf 981897982156300426) (lf 9127772168) (lf 981897982156300426) (lf 981897982156300426)) (lf 62129856946281) (lf 3506559))) (node (node (node (lf 13624270987) (lf 7379409281792660979736) (lf 13624270987) (lf 13624270987)) (node (lf 3288719377) (lf 1157552656710696968) (lf 3288719377) (lf 3288719377)) (node (lf 1802453) (lf 82471156891668) (lf 1802453) (lf 1802453)) (lf 3162371)) (node (node (lf 7674638256168252833928) (lf 8855274910680699322396) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12685107355) (lf 10335821850) (lf 12685107355) (lf 12685107355)) (node (lf 14832803997) (lf 111061680865316) (lf 14832803997) (lf 14832803997)) (lf 3309863)) (node (node (lf 8043618171440365453450) (lf 7822320299542938452008) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 2105505) (lf 10805493842) (lf 2105505) (lf 2105505)) (node (lf 7449976939) (lf 15972860014) (lf 7449976939) (lf 7449976939)) (lf 3228003)) (node (node (lf 10846928735012546469922) (lf 8855419042361449857082) (lf 10846928735012546469922) (lf 10846928735012546469922)) (node (lf 130306155323533) (lf 639588118403596300) (lf 130306155323533) (lf 130306155323533)) (lf 1675407239156768852) (lf 981870486713819164))) (node (node (node (lf 112709673787525) (lf 9371864807339775852568) (lf 112709673787525) (lf 112709673787525)) (node (lf 16174686353) (lf 88520215658510) (lf 16174686353) (lf 16174686353)) (node (lf 122060220711062) (lf 15972810772) (lf 122060220711062) (lf 122060220711062)) (lf 3383707)) (node (node (lf 1252047979033067543) (lf 9372026939125384740892) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 16980091067) (lf 90170758971428) (lf 16980091067) (lf 16980091067)) (node (lf 14967070879) (lf 90167872995364) (lf 14967070879) (lf 14967070879)) (lf 3473723)) (node (node (lf 1302559) (lf 7527172396562072010796) (lf 1302559) (lf 1302559)) (node (lf 1646665) (lf 8559928836122088685576) (lf 1646665) (lf 1646665)) (node (lf 13429734148749316948012) (lf 130849803452498) (lf 13429734148749316948012) (lf 13429734148749316948012)) (lf 3482023)) (node (node (lf 97318121824421) (lf 9150566955237920948296) (lf 97318121824421) (lf 97318121824421)) (node (lf 131405666967751) (lf 9396191244) (lf 131405666967751) (lf 131405666967751)) (lf 113643749955257345633878072) (lf 954873077803057187)))) (node (node (node (node (lf 1188972293469110281) (lf 7895891089861657165840) (lf 1188972293469110281) (lf 1188972293469110281)) (node (lf 90673421238059478307602444) (lf 9372081013107238862932) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 5436416017) (lf 9530130446) (lf 5436416017) (lf 5436416017)) (lf 114852675792889672121417788)) (node (node (lf 9961593097067841052682) (lf 8043492070646436053020) (lf 9961593097067841052682) (lf 9961593097067841052682)) (node (lf 65424633159703) (lf 90170758299668) (lf 65424633159703) (lf 65424633159703)) (node (lf 67626072694859) (lf 130851950936086) (lf 67626072694859) (lf 67626072694859)) (lf 3326229)) (node (node (lf 828750302635278472) (lf 7896044219945569435678) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 12819325087) (lf 17248927854) (lf 12819325087) (lf 12819325087)) (node (lf 2105565) (lf 13288226886) (lf 2105565) (lf 2105565)) (lf 3342663)) (node (node (lf 8191075032088930599054) (lf 9371927869829187059758) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 50032947060747) (lf 90169080578056) (lf 50032947060747) (lf 50032947060747)) (lf 13503521126143666798638) (lf 3244411))) (node (node (node (lf 1138699) (lf 7600959357463881646096) (lf 1138699) (lf 1138699)) (node (lf 97318524477583) (lf 725157614459142152) (lf 97318524477583) (lf 97318524477583)) (node (lf 185823505596499) (lf 78073110872078) (lf 185823505596499) (lf 185823505596499)) (lf 140754603065534)) (node (node (lf 26939175854089) (lf 8855220867485170778140) (lf 26939175854089) (lf 26939175854089)) (node (lf 8120639513) (lf 891801246972297238) (lf 8120639513) (lf 8120639513)) (node (lf 6241869853) (lf 127553684439066) (lf 6241869853) (lf 6241869853)) (lf 3359007)) (node (node (lf 87421711769747) (lf 9298239963929923944478) (lf 87421711769747) (lf 87421711769747)) (node (lf 1564857) (lf 108862456676422) (lf 1564857) (lf 1564857)) (node (lf 1621361844068098088) (lf 15972810834) (lf 1621361844068098088) (lf 1621361844068098088)) (lf 3293523)) (node (node (lf 29140078370853) (lf 9372080996614564446262) (lf 29140078370853) (lf 29140078370853)) (node (lf 1679437) (lf 891787500795248648) (lf 1679437) (lf 1679437)) (lf 132507192107241) (lf 900799095143424016))) (node (node (node (lf 42332338626571) (lf 7822176175558769311768) (lf 42332338626571) (lf 42332338626571)) (node (lf 3288670225) (lf 141296371925000) (lf 3288670225) (lf 3288670225)) (node (lf 65426781003847) (lf 1071941381091704852) (lf 65426781003847) (lf 65426781003847)) (lf 3227907)) (node (node (lf 29139004497941) (lf 7527172387765978988572) (lf 29139004497941) (lf 29139004497941)) (node (lf 4094124077) (lf 1157552657918656538) (lf 4094124077) (lf 4094124077)) (node (lf 6376087639) (lf 130852890460196) (lf 6376087639) (lf 6376087639)) (lf 3506473)) (node (node (lf 51129237069845) (lf 9298059825442386935848) (lf 51129237069845) (lf 51129237069845)) (node (lf 21743960136) (lf 141302814392424) (lf 21743960136) (lf 21743960136)) (node (lf 7449960523) (lf 999540) (lf 7449960523) (lf 7449960523)) (lf 3211625)) (node (node (lf 100617059377319) (lf 9372026955618059157562) (lf 100617059377319) (lf 100617059377319)) (node (lf 8707854109071898132620) (lf 82472767504396) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 69827109511223) (lf 981871586225446942))) (node (node (node (lf 112710479093893) (lf 9298113859841822457880) (lf 112710479093893) (lf 112710479093893)) (node (lf 1532085) (lf 738678859104550926) (lf 1532085) (lf 1532085)) (node (lf 8120901705) (lf 108859436351508) (lf 8120901705) (lf 8120901705)) (lf 3358987)) (node (node (lf 100615985504407) (lf 8043537107742221467678) (lf 100615985504407) (lf 100615985504407)) (node (lf 12684992669) (lf 909818394999078950) (lf 12684992669) (lf 12684992669)) (node (lf 17114587343) (lf 111061815083046) (lf 17114587343) (lf 17114587343)) (lf 3440961)) (node (node (lf 34636696870927) (lf 9298140892434703007788) (lf 34636696870927) (lf 34636696870927)) (node (lf 4899528713) (lf 675614712372822024) (lf 4899528713) (lf 4899528713)) (lf 132507057627309) (lf 3277173)) (node (node (lf 97318121824393) (lf 9372081006510169096264) (lf 97318121824393) (lf 97318121824393)) (node (lf 131406606491851) (lf 909805195020632078) (lf 131406606491851) (lf 131406606491851)) (lf 1153058409375531192) (lf 963886874261880867))))) (node (node (node (node (node (lf 1204357) (lf 1144030862041055267) (lf 1204357) (lf 1204357)) (node (lf 97318121808009) (lf 9372026965513663807564) (lf 97318121808009) (lf 97318121808009)) (node (lf 131405532684431) (lf 82472901722126) (lf 131405532684431) (lf 131405532684431)) (lf 68727732002875)) (node (node (lf 7527046286980976582794) (lf 9372080980121890029592) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 102266796671122) (lf 1157533965415399438) (lf 102266796671122) (lf 102266796671122)) (node (lf 16711885015) (lf 84672461881366) (lf 16711885015) (lf 16711885015)) (lf 3211535)) (node (node (lf 118209782210711) (lf 7600842271570151194654) (lf 118209782210711) (lf 118209782210711)) (node (lf 4228341807) (lf 13556596769) (lf 4228341807) (lf 4228341807)) (node (lf 778321) (lf 11141021734) (lf 778321) (lf 778321)) (lf 3178821)) (node (node (lf 86440483642843358226989070) (lf 8855274920576303972398) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 128107668906183) (lf 1071931485487005704) (lf 128107668906183) (lf 128107668906183)) (lf 138554371571884) (lf 3277175))) (node (node (node (lf 110510650499205) (lf 6862900443329807499280) (lf 110510650499205) (lf 110510650499205)) (node (lf 130304812884133) (lf 9372026973210245202010) (lf 130304812884133) (lf 130304812884133)) (node (lf 14027448465) (lf 9530425358) (lf 14027448465) (lf 14027448465)) (lf 140754468700348)) (node (node (lf 113811198697611) (lf 6862945485923151052828) (lf 113811198697611) (lf 113811198697611)) (node (lf 101717107859607) (lf 111061479538708) (lf 101717107859607) (lf 101717107859607)) (node (lf 122610245001371) (lf 909809596020375574) (lf 122610245001371) (lf 122610245001371)) (lf 3326231)) (node (node (lf 1269787) (lf 9371783745845017919518) (lf 1269787) (lf 1269787)) (node (lf 12819226783) (lf 1319034) (lf 12819226783) (lf 12819226783)) (node (lf 2105553) (lf 13288521798) (lf 2105553) (lf 2105553)) (lf 3260747)) (node (node (lf 270367) (lf 7527172400960118521908) (lf 270367) (lf 270367)) (node (lf 12175328513094859710474) (lf 108860778528776) (lf 12175328513094859710474) (lf 12175328513094859710474)) (lf 140203773255855) (lf 3473789))) (node (node (node (lf 5033287691) (lf 9372026932528314974224) (lf 5033287691) (lf 5033287691)) (node (lf 855780697969049742) (lf 10805641224) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 7852499029) (lf 1062927585573175310) (lf 7852499029) (lf 7852499029)) (lf 1056893)) (node (node (lf 82209907429036952849072136) (lf 7379517370382741323804) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 12416622761) (lf 1157552657650221078) (lf 12416622761) (lf 12416622761)) (node (lf 6241755165) (lf 10335764506) (lf 6241755165) (lf 6241755165)) (lf 3195173)) (node (node (lf 120407194820755) (lf 8855220874082240544808) (lf 120407194820755) (lf 120407194820755)) (node (lf 1548465) (lf 1157555959674814538) (lf 1548465) (lf 1548465)) (node (lf 132506789159081) (lf 15570206824) (lf 132506789159081) (lf 132506789159081)) (lf 3440993)) (node (node (lf 95119098552453) (lf 9371864826031473524794) (lf 95119098552453) (lf 95119098552453)) (node (lf 7315496973) (lf 74774978641928) (lf 7315496973) (lf 7315496973)) (lf 9445818464107210014928) (lf 918817891967852568))) (node (node (node (lf 42334217707533) (lf 7822230218754297856024) (lf 42334217707533) (lf 42334217707533)) (node (lf 11879702673) (lf 1157507577001721868) (lf 11879702673) (lf 11879702673)) (node (lf 119311441649815) (lf 11140382740) (lf 119311441649815) (lf 119311441649815)) (lf 3326211)) (node (node (lf 1243039678521868309) (lf 8043708243428550230044) (lf 1243039678521868309) (lf 1243039678521868309)) (node (lf 8389107765) (lf 1157516374705487908) (lf 8389107765) (lf 8389107765)) (node (lf 6376054815) (lf 891802894360690724) (lf 6376054815) (lf 6376054815)) (lf 3522861)) (node (node (lf 103914386186381) (lf 9150566937645734903848) (lf 103914386186381) (lf 103914386186381)) (node (lf 179225630408775) (lf 130852689231982) (lf 179225630408775) (lf 179225630408775)) (node (lf 68726792478765) (lf 1071965570885075014) (lf 68726792478765) (lf 68726792478765)) (lf 3244397)) (node (node (lf 1384489) (lf 8855365006862502707272) (lf 1384489) (lf 1384489)) (node (lf 52232104534031) (lf 747674509460684812) (lf 52232104534031) (lf 52232104534031)) (lf 1684412239320891446) (lf 981883680853491747)))) (node (node (node (node (lf 11074084997) (lf 1080983764853276707) (lf 11074084997) (lf 11074084997)) (node (lf 128105521160329) (lf 9298140911126400680014) (lf 128105521160329) (lf 128105521160329)) (node (lf 8781650092566125265038) (lf 8707538820807587446798) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 13946306041455445884986)) (node (node (lf 17043571204107) (lf 6715326497336932417564) (lf 17043571204107) (lf 17043571204107)) (node (lf 93091568025198314593222676) (lf 1044923633766301710) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 16711885001) (lf 7305658333195195957270) (lf 16711885001) (lf 16711885001)) (lf 3440913)) (node (node (lf 963870386419851410) (lf 8043591150937750011934) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 4228309023) (lf 1318994) (lf 4228309023) (lf 4228309023)) (node (lf 1827037) (lf 891803993603883046) (lf 1827037) (lf 1827037)) (lf 3293509)) (node (node (lf 86441664369572614550765582) (lf 8855337970971087274030) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 1044953874766045382) (lf 7305586267904576503816) (lf 1044953874766045382) (lf 1044953874766045382)) (lf 62129856929839) (lf 3449251))) (node (node (node (lf 110512261177481) (lf 7822176171160722800656) (lf 110512261177481) (lf 110512261177481)) (node (lf 1062952877965025444) (lf 9372081032898448162936) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 16174948553) (lf 891790799464349710) (lf 16174948553) (lf 16174948553)) (lf 69827243728959)) (node (node (lf 927837190414786698) (lf 6862963500321660567580) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 105015642742935) (lf 141303082745876) (lf 105015642742935) (lf 105015642742935)) (node (lf 999920078253801626) (lf 1044917584841736214) (lf 999920078253801626) (lf 999920078253801626)) (lf 3490073)) (node (node (lf 50029725442059) (lf 9371864810638310735902) (lf 50029725442059) (lf 50029725442059)) (node (lf 516153) (lf 141300532396102) (lf 516153) (lf 516153)) (node (lf 23757406242) (lf 129755928952906) (lf 23757406242) (lf 23757406242)) (lf 3490125)) (node (node (lf 1319071) (lf 9372080995515052818484) (lf 1319071) (lf 1319071)) (node (lf 113813212455051) (lf 129751499767816) (lf 113813212455051) (lf 113813212455051)) (lf 1144046262788145326) (lf 3383707))) (node (node (node (lf 10403029131) (lf 7379400274593406222360) (lf 10403029131) (lf 10403029131)) (node (lf 8781505959783715618958) (lf 909815644542287880) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14765719765) (lf 909809593067159572) (lf 14765719765) (lf 14765719765)) (lf 2105597)) (node (node (lf 114908697059465) (lf 7600896313666168111132) (lf 114908697059465) (lf 114908697059465)) (node (lf 1531963) (lf 141297311465494) (lf 1531963) (lf 1531963)) (node (lf 16980353243) (lf 91270471270436) (lf 16980353243) (lf 16980353243)) (lf 3162407)) (node (node (lf 8043492070650799079562) (lf 8043618178033072422952) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 2105529) (lf 141302814277714) (lf 2105529) (lf 2105529)) (node (lf 131957033337000) (lf 15838642284) (lf 131957033337000) (lf 131957033337000)) (lf 3539297)) (node (node (lf 98967322140804) (lf 7896161328929044070458) (lf 98967322140804) (lf 98967322140804)) (node (lf 130306960629963) (lf 1071931486024613896) (lf 130306960629963) (lf 130306960629963)) (lf 68727597867093) (lf 1116976278524944408))) (node (node (node (lf 95117487743115) (lf 7527172385566955733016) (lf 95117487743115) (lf 95117487743115)) (node (lf 16174686381) (lf 1157554856002420748) (lf 16174686381) (lf 16174686381)) (node (lf 122060287959190) (lf 671764) (lf 122060287959190) (lf 122060287959190)) (lf 3482023)) (node (node (lf 30238650343447) (lf 9150566931048665137180) (lf 30238650343447) (lf 30238650343447)) (node (lf 12685107381) (lf 1157552658589745188) (lf 12685107381) (lf 12685107381)) (node (lf 14967070935) (lf 909817292601770020) (lf 14967070935) (lf 14967070935)) (lf 3424565)) (node (node (lf 990895282853224602) (lf 7527055302971760164908) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 13826064583) (lf 5534662808028219293704) (lf 13826064583) (lf 13826064583)) (node (lf 62129722466349) (lf 1071967770176766026) (lf 62129722466349) (lf 62129722466349)) (lf 3285391)) (node (node (lf 57727112224777) (lf 9150539933640156676168) (lf 57727112224777) (lf 57727112224777)) (node (lf 100949364644900102929432590) (lf 127552744914956) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 66528306077753) (lf 1116992771199516707)))) (node (node (node (node (lf 22541666230281) (lf 1135043453861691427) (lf 22541666230281) (lf 22541666230281)) (node (lf 1417261) (lf 9298122900026426048596) (lf 1417261) (lf 1417261)) (node (lf 7583965261) (lf 91268994875406) (lf 7583965261) (lf 7583965261)) (lf 68727329366109)) (node (node (lf 43433863553039) (lf 7600770212876601507868) (lf 43433863553039) (lf 43433863553039)) (node (lf 1499191) (lf 88520216461326) (lf 1499191) (lf 1499191)) (node (lf 52232909905947) (lf 111060741341206) (lf 52232909905947) (lf 52232909905947)) (lf 3178773)) (node (node (lf 84628054252200188107210760) (lf 7527109338470707314718) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 8523341855) (lf 17248878696) (lf 8523341855) (lf 8523341855)) (node (lf 1826977) (lf 91267384623142) (lf 1826977) (lf 1826977)) (lf 3227975)) (node (node (lf 105014032031887) (lf 7896161322331974303790) (lf 105014032031887) (lf 105014032031887)) (node (lf 1663051) (lf 84671522357256) (lf 1663051) (lf 1663051)) (lf 69826438324303) (lf 3187075))) (node (node (node (lf 900812294115631236) (lf 8043564121643404345360) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 61026049777679) (lf 10805583988) (lf 61026049777679) (lf 61026049777679)) (node (lf 1522266157846528083) (lf 1044913185855520782) (lf 1522266157846528083) (lf 1522266157846528083)) (lf 115457138711704186097745982)) (node (node (lf 9346855575561) (lf 7379481341585722294300) (lf 9346855575561) (lf 9346855575561)) (node (lf 8120639541) (lf 738678859641421846) (lf 8120639541) (lf 8120639541)) (node (lf 6241869909) (lf 108861986488346) (lf 6241869909) (lf 6241869909)) (lf 3391773)) (node (node (lf 50031738707979) (lf 9150566932148176764958) (lf 50031738707979) (lf 50031738707979)) (node (lf 1056817) (lf 1157555959406379078) (lf 1056817) (lf 1056817)) (node (lf 62129453998121) (lf 13556990026) (lf 62129453998121) (lf 62129453998121)) (lf 3195219)) (node (node (lf 303139) (lf 9371900852629469298742) (lf 303139) (lf 303139)) (node (lf 113263389532298) (lf 9127804936) (lf 113263389532298) (lf 113263389532298)) (lf 111225898279995991998988336) (lf 3539327))) (node (node (node (lf 13624369291) (lf 7895918115857467949080) (lf 13624369291) (lf 13624369291)) (node (lf 7583703087) (lf 1157554855733985288) (lf 7583703087) (lf 7583703087)) (node (lf 14765719765) (lf 82471291109396) (lf 14765719765) (lf 14765719765)) (lf 3187075)) (node (node (lf 10403111059) (lf 9150422815860589019164) (lf 10403111059) (lf 10403111059)) (node (lf 12819325083) (lf 17248239642) (lf 12819325083) (lf 12819325083)) (node (lf 16980353229) (lf 11006525476) (lf 16980353229) (lf 16980353229)) (lf 3326247)) (node (node (lf 8043618172539877081226) (lf 8043681228427855724584) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 9445588753034933305504) (lf 17247944786) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 8255283307) (lf 15972876398) (lf 8255283307) (lf 8255283307)) (lf 3260771)) (node (node (lf 1324083581899038754) (lf 9150566947541339553850) (lf 1324083581899038754) (lf 1324083581899038754)) (node (lf 130306960629901) (lf 8559928838321111941132) (lf 130306960629901) (lf 130306960629901)) (lf 1675405039931916340) (lf 1080949679992365084))) (node (node (node (lf 95118293082253) (lf 7896134288639582126104) (lf 95118293082253) (lf 95118293082253)) (node (lf 12550856885) (lf 141296773791758) (lf 12550856885) (lf 12550856885)) (node (lf 8120901719) (lf 950292) (lf 8120901719) (lf 8120901719)) (lf 3178761)) (node (node (lf 1252047979033116695) (lf 9372080982320913285148) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 12685058221) (lf 11141390374) (lf 12685058221) (lf 12685058221)) (node (lf 14967038159) (lf 90168141709348) (lf 14967038159) (lf 14967038159)) (lf 3350935)) (node (node (lf 17044242358287) (lf 8043699245025388494892) (lf 17044242358287) (lf 17044242358287)) (node (lf 5436416071) (lf 8781289765007005958152) (lf 5436416071) (lf 5436416071)) (node (lf 13429788191944845393964) (lf 7919796306) (lf 13429788191944845393964) (lf 13429788191944845393964)) (lf 3506545)) (node (node (lf 101716168335525) (lf 9372026963314640552008) (lf 101716168335525) (lf 101716168335525)) (node (lf 122609439695047) (lf 9396207628) (lf 122609439695047) (lf 122609439695047)) (lf 140754200363192) (lf 963880277192015907)))) (node (node (node (node (lf 1188989886728896521) (lf 5829873768000938803216) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 97318390243469) (lf 9298239994716249522262) (lf 97318390243469) (lf 97318390243469)) (node (lf 7583965201) (lf 127552879132686) (lf 7583965201) (lf 7583965201)) (lf 114852675792886373586534460)) (node (node (lf 9961593105864873598986) (lf 8855148809891132719132) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 11437260579666835849238) (lf 270356) (lf 11437260579666835849238) (lf 11437260579666835849238)) (node (lf 50033349713947) (lf 10067279894) (lf 50033349713947) (lf 50033349713947)) (lf 3162391)) (node (node (lf 972865490711134344) (lf 8043618172535514284062) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 17114325179) (lf 1319028) (lf 17114325179) (lf 17114325179)) (node (lf 1810593) (lf 127556637229126) (lf 1810593) (lf 1810593)) (lf 3490121)) (node (node (lf 8191210140627843104918) (lf 9150666020136072118318) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 58829040082955) (lf 91268592222216) (lf 58829040082955) (lf 58829040082955)) (lf 13503584176538449985582) (lf 3375485))) (node (node (node (lf 1006739467) (lf 7822320286348798918672) (lf 1006739467) (lf 1006739467)) (node (lf 131403519221927) (lf 88519813005320) (lf 131403519221927) (lf 131403519221927)) (node (lf 7852433491) (lf 78073245089806) (lf 7852433491) (lf 7852433491)) (lf 140754602934462)) (node (node (lf 26939175837705) (lf 9371729701549977747484) (lf 26939175837705) (lf 26939175837705)) (node (lf 12416639157) (lf 1157533965952270358) (lf 12416639157) (lf 12416639157)) (node (lf 6241820749) (lf 129752707727386) (lf 6241820749) (lf 6241820749)) (lf 3408159)) (node (node (lf 102815008792731) (lf 9372026940224896368670) (lf 102815008792731) (lf 102815008792731)) (node (lf 1564849) (lf 141300532723782) (lf 1564849) (lf 1564849)) (node (lf 1621357445551554600) (lf 950354) (lf 1621357445551554600) (lf 1621357445551554600)) (lf 3342675)) (node (node (lf 1315075283132653602) (lf 8043681238323460374586) (lf 1315075283132653602) (lf 1315075283132653602)) (node (lf 7315497035) (lf 891787500929466376) (lf 7315497035) (lf 7315497035)) (lf 132507192107217) (lf 702645107102547992))) (node (node (node (lf 42333143932939) (lf 7379472332187444281368) (lf 42333143932939) (lf 42333143932939)) (node (lf 7583703081) (lf 88519813840904) (lf 7583703081) (lf 7583703081)) (node (lf 47834326425623) (lf 11006148628) (lf 47834326425623) (lf 47834326425623)) (lf 3252619)) (node (node (lf 46731190542357) (lf 8043681221830785957916) (lf 46731190542357) (lf 46731190542357)) (node (lf 4094124061) (lf 88521021751322) (lf 4094124061) (lf 4094124061)) (node (lf 6376087631) (lf 11006804004) (lf 6376087631) (lf 6376087631)) (lf 3375405)) (node (node (lf 51129237069837) (lf 9371846801737359360040) (lf 51129237069837) (lf 51129237069837)) (node (lf 21743960140) (lf 127554154348648) (lf 21743960140) (lf 21743960140)) (node (lf 8255266891) (lf 999542) (lf 8255266891) (lf 8255266891)) (lf 3309929)) (node (node (lf 100067236446375) (lf 8855355999663247949896) (lf 100067236446375) (lf 100067236446375)) (node (lf 1062970472298815628) (lf 84671790792716) (lf 1062970472298815628) (lf 1062970472298815628)) (lf 66528440148023) (lf 1080950779503992862))) (node (node (node (lf 112711552835717) (lf 9371909843336049639448) (lf 112711552835717) (lf 112711552835717)) (node (lf 1482899) (lf 747686058359308302) (lf 1482899) (lf 1482899)) (node (lf 5973286937) (lf 7919517716) (lf 5973286937) (lf 5973286937)) (lf 3490059)) (node (node (lf 118208171548823) (lf 6862963501421172195358) (lf 118208171548823) (lf 118208171548823)) (node (lf 16980091053) (lf 91270270304294) (lf 16980091053) (lf 16980091053)) (node (lf 14966972575) (lf 11140743206) (lf 14966972575) (lf 14966972575)) (lf 3473729)) (node (node (lf 52228882915343) (lf 9372026947921477763116) (lf 52228882915343) (lf 52228882915343)) (node (lf 57729259986953) (lf 9126969352) (lf 57729259986953) (lf 57729259986953)) (lf 139104127393965) (lf 3309941)) (node (node (lf 128104984289447) (lf 9371900864724097204300) (lf 128104984289447) (lf 128104984289447)) (node (lf 122609439694991) (lf 78070828662798) (lf 122609439694991) (lf 122609439694991)) (lf 69827377979499) (lf 981901273039798307))))))
set_option maxRecDepth 524288 in
private def p25610 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x194c32885270a460e442a546df8ba2367209ec13d1c491ae63298651040a15321b1c6730d290bae1a9813d0c9a1cec3278a0d0ca6281c1a5823312f615b458c428f86c6060e6c2852e827b19443268a0b0ca6281c09e89630a6a2c5c32886530a9a04f65798059037619343288a0b0c9e28343298a070c8604f44f2841b0a66060c4bd81c5135217444de418384b615b4175821d0b76372c370413d95e601640dd864d0c9e28343298a07030600540178841035a098420f80c90d1a19ac370813d135207144bd856d05d6087209ec64d030600c443a802f10821944505864f141a174409e41838c9a1944505864f141a148c28e81830b9e11444ff418395e6004402c81bb0ca21934505864f141a149c291835506a60d3c0c1884101a6013414788e30112132417681c513520adc35c80dd1c3d1ae60d486b8851f149c1a9835501a60234579805903761cec326864f141a194c50386430a4614741a7834b00ee25ec12d856d05d628d452b821d0dbe1b8c33a866f0d7a1e9c0928aaf02de187c43a8113024e140c5648189032224ba0c1caf3002214741aa834b016a060c0e2808b010a0a36027816e830719342918355069e26a470f813d8ca2193450582b70c9e28341738af3002206ec28e83550696060c06e88e302de013c09e866b0dda0a3209ec6510c9a282c15b864f141a0b9c3298a0704c206b432186fb0672050400589c7027a0c2449741838ca219345058481056e193c50682e70ca6281c20f8261035a2bcc02c81bb0c8614541aa8343051e1bb4335868d0d521bec0628115067202340768183034624ba579c73b06a60d2c118864d0ca2282c3298a0715e614cc4f2853512c638b4420873b0c9e283428e8355069625ec2b68a6f00c638aa716c52706aa0d4c01780d49c5705cc4714b598ca2194c2a64af396b2193432886530a3a0d541a5817311c62bcc2a64e278f2217d2579c64d1c4e26a45ac873b0c9e28343298a070a4e0d541a981c5039208344bd80d515e62102714c6530ca207ec2a64e278e7619443268a0b0c9e28342e88b630c9a193c506873b0ca6281c1a9834b1c4d2d661a5873b06a619343298a070c9e28345ac8e278ada08c44bd47518ea214ba6cbc52f1b2e0e9a712cb210ca21934505864f141a0d3c1a585d1052a26a2711c6b70f461aa2710c66f0ee5387e09288749c3b0d4c1a5822c9c370d3c1a582949c3300341194af382b2085c2b68063011629ba52ac6530ca22d6c579820d0aa52936526837b14a9385e006800a9c2b06ec14a4e13838a08ba708c52306aa0d3c00580d90241383e06b800a9c1b015c0054e0b80e6002a704c36906ba381e6c787129687128c5a14e0584c2107c2dd4e0385ce187a700c2ed099217d430f878b1bfb1e8c3d04b538d961c3e3a0870e937b152c5ad49bb838a0a524dbc64d0ca226ec32789bd0a46147422689b70b9e37f45a94dff8ce61ac26fec44115652ad655a85ed155937ee098860915c537e606d82d89bef05bc6fac0db001537ce1ad87078a5e1c1c3cb87509be314741aa834b02e537be02383a68e77194c32785808cc3000c39d876f0cc11c562938523001a0e5233bc7970ced076e36881da8daf1b5c38a83689bdb0a2c0e14149863a05240d045fd8a8a17f2459cded05c20b744594ded915e0bac46c4deb8c9211dc26e850c828b0d0c28a81a0828305140a0800a9bd306c40b742f985f206c40a1816e9bcf06c4179831906ad054e131823082a3054c00481508b9b194c21785cc9bcb194c2e649298df60ce22cec5b50b3924164948097012a2412494c929012626326efcddf0671378e0e282149bc3013c040478d8ce61d3a336c66d0f191d2e3d186e08ce319c43a5850c8e5f1d343974ddf8df21eb63d787ac9bbb0eb425546a18f361a8209dc13b0e721ace3c286b29bb715242fe4dd984d60bdc0e2822c8ddf06cc6ea852306ad1ae60b2828f0d721e3c377411d836604726ebcaf715f60d5a6d4cda90d412a8e5508aa306ad048e0d98491024537560d981229ba71c9439c46398c8a18e26e8c7a30d6d373e32585b91b9b0ce43b987750dfd372e3d187709b931ce43cec7850f391cce3d787328ecb1e5c3b24dc78da2075a3a9c7530a5d371636986a38ede1a8a6e1c2371505370600683de8e371d0438d4dbf8d8a1b3a6dec6510a46147422b844b13dd19a633486d69b771b5c1b587158cd21c7232dc65b0e2a0daa343c79b0d0d36e60dc8d869b6f06e432986510a9615341ba81e706ce075c38d87410da936d633080029b67194c32685a89b6311746d7c36b1b5b10f46d5c7151b531e6c39b47258f0a1c926d3c35f0caf1c1c32b86558caa000a366c6690d9936966c787348d2f1e5c34b4d9f8372367a39ec7410e791d5e3ab852e9b4714bc21d87578eae36863b7873a8da314bc368879b0ea5367e11b81da9b3b03845594d9b8a46147422b40eb82b603aa6ccc7570a5d1b163cb86c49b2f35fc392465d8f0a19726cac0cb009a02ba6c0cd8107551ca63a087288cbf0ea4392865f1b2719740014d819b021c926c8c7231b1f1e5c38346598cb21b42332c52f0eb2198e33286630005363606c800a9b1701340054d8986d6361e38a86598cb619640014d858ea6360e3cd87149b03197c3aac7550a5d35fe3c287549afb1e6c3684d7b83722bea6bcc1b903b5) (q (ReplayFast.packedGroup 6 0x5cc47a40b98b121bb453740a5814a03b4327864d0ca628b417684c90ca228ac2918355069e03fc09380b9002a366c50d814508f206a415e80df0232388c0b040b98ca6193405d864d0ca2194c515835306860d2c1a780a501da1bbc44282bd0902149c1aa814101aa211c3278a2d0352190c29185cf01be02e433586a90f1604642fa80190a620e544fb4149845a160a07fc64d0ca6029407683550a460d3c07f81458242221207fc64d0ca60d0c28a80a501da0d540cf893f0a4603c42378a20814b194c326864f145a194451582ed014a19ac3d084c90c8603fc2b18ac90c3d03fe0a085270a3a0f7c09e814106a60d2c07f814514dd03fe0a086530c9a0d4c1a5806901fd051611886ec8287158c293851d06a60d2c02b823107ba1bb409e40ff846225fa07ec0531c1d02ee6cd8a1a81731934329852706a60d540a080d5108e1e8435b864f145a0bb426481a90ca228ac321851d0b9e187c2b180b913fe01941ef82ea8173194c326852306aa0d3c06f81251109029632686530352194451585230a3a1aa4052888509020af408a80df14f502962918355069e04843c581410c9a19443298a2b0c86149c1aa835301fe288423b80a5108e0354146802b005a25a42a982bb14da2ab42f9815b0175029632686510ca628ac07f8a21017226b40c480a50576050c4b440a58c9a194c05c89ad01fe288437d81a90c9e19343298a2d05da190c0c483390e8a148c1aa834f06960494052800f05290296708864d0ca2194c51584770c9e28b426481a90282190c052893f09ce0b9c28640a58ca6193428a835501fa26dc182830d13ba2684052814882870d541a78523024a005432686510ca628ac23b87450d1a193c51684c90352190c018802913ee10742868deb018e139c513808d127e03e40a2814b001503fe32686530df6193c51682ed03521944515864301fe040449f89b7056a0c3c19c864d0ca602e44d686bf035205043288a2b0a4e148c1aa8353069e04940a18189108e00ac068828d0aa602345568a6d02b6061a0c4c1410ca6193412e825912d237644bf41438ca619340168031108e09744b440b98df61afc354864f0c9a194c51682ed035205043288a2b0c86149c1aa8353056e050c44281890a0a11dc23e8a2113ee293407f8101127e26dc1878339031e023406888470be2194c3268523069e0cc412e80b912d2063c018893f01fe37522f8c64d0ca61944515818908fa27dc23b8a210a0a1aa40a18885056e1bec35f864f145a0bb40d481410c86299c07f8101127e26dc1878339031e097405e8969006228ea0c4c64d0ca61944515864f145a17440a0818914e50b9e20c8a1305d50a36015802d11c506261aa834f0c9a194c3288a2b0d52050c4428523051a048415b864f145a1744321878b0be21bec35f82ed03520504293835302b602ec51080ff020224fc4db830f030e0ce404680b905cd02ee3a286bf0c9e19343298a2d099206a40a086511456190c293835506a6177c4db80fd127e139c2868189011a02ec173c0d1108d0a3632686510ca628ac3278a2d0ba22aca0a1c2b70352120406e81148283193c3268653145a19445158059051a22140d58481057a2b2c4d68ae116962b8436f864d0ca621d449f828d110a06ac28e8355069605bc093804f02820b9c00589dd0f3e050c1848675144e1af4271818a85cf193c3268653145a19445158acb135a174417386df0c86013c0a0800b13ba050c51384bb0c12186a579c1ab099203744ff4ae18ca61934146888510ea24fc0788a2101da148c28a846e95971b7c326865310ea24fc146888515e62b8400580d904f22ccc5654ae18c9a194c28e835506960134027805102de2b8447a4ab5956a2aca36dc7750db525ee0d5897a9c07035c6e5c04f00151aae3c786aa8dbf193432986de90eb21d432686531b3a002c36fc011051a22143278a2d0ca228ac291851d069e0d2c36f4d9d8a2a0d541a180d901b6067a5a5c8f5099203744ff8e2302291bf637e833890eb0d540268874966703bc4db46df88ae0a5450d86df1359295e0d58119019212be355878f0d1d0a3652680d914ae293407680590ca6193428e851506aa002c026804f00a20a340a288f5127e12bc4db81011442139c599864f0c9a194c51682ed099206a41a5834302c61ad433a86bd03160c2416c89dc895f193c3268653145a0bb426481a90a3a14541878b4b02c61ad433a86bd0316138c2574b4b8c9a194c28e851516651bc63d786f095c319343298355028a24fc28e851515c22cce09684af895e289a579c64d0ca6193c516865114562b26291851d0b9e29ee2288a1a94af148c1aa834f001a0492146c51d06aa0d2c1464a4d86aa0d3c29181209427194c32685270a3a0d541a9834b07b60ec402a8057075e289c0688171028a284c42388f5127e02540968a7a946b1d343574a0b960a0dec58b4a0780aa002a4ffc2ed02c927962e88e0292bf0adc2fa48e38ca61934471853312bd238e329864d11c627da4e3c50d137b1aac3c787468cdf19bc34849a98f5e1af24bdc1191c4605923c1c79b0f05258e206837290eb013c0a2406f80de002a420ca4d07022102376c6530c9e193437688751459257e29c8968925f0efc5a548e38a6a257a43ac56f13011bb6329864d0dd921061be8b328ddb15ac2b8897e8dc3) (ReplayFast.packedGroup 6 0x5ca0b2c26d04610526176861c828704041618068817306a4174806302c902d615e84810a1a26f408a406989120482015c0690c9e193405a802b009a02e41a5851d06aa02d4015804d1bed02d60068011028501a605a8069001e118c59040698a3a149c03483db00560154327864d1be202e647b864f0c9a148c28e8457143a02e406f8e11110d02e6327864d0a46147412f40698c9e19341a9834b141a1cec1188981017201a46f888f6816b193c326865306aa149c1a9834b01aa212405a81490b0208c20a4c64d0c9e28344c08067017102d6293835306aa0354015864f0ca6148c28e834b06860f6c1ef8055016a0fec0578db304920dbc1ca8e29029102d62b180a50c9a193c293835306aa0354424841f04c206b4015808d0ca228bc3218523072227f42998e050eee1d343498b0506fa031a03bc6d703b100b611683db0b1100ae03b802b016a00b41c581438c9e19341aa85230a3a0d3c1a58295024a118c22b89af110e050c559402d816a01dc327864d0ca228bc05285230a3a0d4c1a7834b052a05bc4d7853512da0854018802d08ae221c0a1c0e1143902d605a814282df2d6c577864f0c9a0d3c1a5844682870294327864d13fa106c3288a2f08fa00ac1b0853307061c7c3a6879300ee190c1a7834b052a118c4af89ae816b193c32689fd06aa149c1a9801501a607c44244079857607ca03bc1bb0056193c3268651145e029432983550a4e0d4c03b884901a602d44fe853314aa152c03c40b58c9e19343288a2f014a0e2c017807912da14d45ad40778056193c3268651145e02941aa85230a3a0d2c03b800f02de05cc47b80b50716115c03c8a1d16b62acc53980e30a6a018c4d7896d038a260205ac64f0c9a0d2c28e835500ee003c0b7817311ee0054052841f016a00ac1b08651145e190c291834f13fa00d401b853308fa048410681870706035c38f800b0e9a050c3bb8e0482df0054052841f04c206b401583610c9e19343288a2f00b2032434a86910e0a1dd43a787210d5a05bc4fe853308fa0e0a0b7c0150056193c3268651145e029432183550a46147428a83430716115c50e8479156a01e454a8b5b0a6a11244b6850d0062221c0b782bd030a045a03cc64f0c9a194451782b7156901de327864d0a46147403c801100ee097e5598457143a10fc55440778c9e19341aa834f0a460494443851d00ee14120f8c64d0c9e0d541a78523024a221c00c8a5d056e290203cc64d0c9e0d541a78523024a221c28e834b02e6141403c402b8c9a193c293802b0ca61944291839113fa152c420407994c6290405b8a7680ef0d5428e834b051900ae327864d0ca228bc05285270a4600ac2988533071e27f2016c64f0c9a194455a8a2e8057193c3268651145e00ac15a802b04be17cc273864d0c9e00b442481ad002a01dc3a68693019207c43b987750f221944517864300f225b4018820d110e120423185f483e30164052864f0c9a190c293851d05cd01e60f38b5880ef1934327802d109200ac2f984e704be00543288a2f014a190c36e87770b72162c2e981d3040a25b415d81f0805b00ac12f80150c9e19343288a2f06aa149c1a980d1005e00b402c896d110e0aec0d5848100f2366c50e8477130201dc47b80df0a16046417286af135e1d3470d86dd037607ca23bc64d0c9e28340528653042e15bc2c48b63056e2aba03cc64f0c9a1944517848100b2148c28e807b00f2260447b82e908ee142e06f84c312f5139e00a864f0c9a194451780a506aa149c291851d06a6142c284841f082e212450680d1005e00b403d807900b225b4443898111ee0aec17484e712f517ce01585270a460e3a223caad052a0a2c4d7425f814a193c326825f04c225b40178848805700ac5ad8aad056f193c32685230a3a112c23b402b8c9a193c22388870ca228bc4fe847d014a106c3298643069e0d2c2a98205041a00ac14a8849135e098415b85d30b1616e43b9877508c6389a2e9c5270a2a0d4c1a1867488c7193c3268651145e148c28e834f06960a5422b89af0ba62872223c64f0c9a19445178643057a27f423e80150d1a03b40d581170d5e1d343c985f3014a106c35887050e420e0c3a785230a2a111c286846308d6288a223c64f0c9a27f400a8651145e11f407681ab057a045c32186af0e9a1e4c2fa85230a3a111c23b468d8c9e19341aa85150686068c4a08a4d110e1adc3468ac68d6f19343278a4d110e194c3288553041a1afc327864d0a4614741a7834b052a26bc35b8ab301c211da35fc64d0c9e2934443851506860d540d189410d1a2ae235bc64f0c9a14541a18355034625041458a9b0d1b193c32685230a2a03c42398a228ceb103c127864f0c9a285405289a30b2a193c3268a150ca6268c2d78097152119ce3bb866b8e9a1a4a2f8c261083e03120c2c1a3030a25020b7c64d0c9e221c1aa85230a3a0d2c701816f0a0b23dc273c0df08ef113c50e42eb8a46149c1c842e78b76158c1e383df14190ad615d82bd12da00c4443428d82de013c6fa4189955a11045a740b98ca6193c05c813c8283050447988db026a22920a0c141124e04b44ed418794da2b740ad8aac82c319cc361414b878229ba0a2cdcd0b750506098812b127503fe32688bf0c9e19344d1899d1bf6262a05dc13115c50296329864d0a3a0d541a58141014a))) (q (ReplayFast.packedGroup 6 0x28ee17b826306ad28be2f68540945b10fc2ec4a2b84de1722513c289039d288e35f86d2930311844c04a21853a17a250ec45d06d1286e212836e942b07ec0f04a139bbe18da3b0c3810ec1284643a875c941f09bc0e64a0d88c2261a4ffc0111b1527f6106838b0a9d27de21c89e986ea11641b849e788b20daa045cd93135e1c943c240878116001404349e5858a17e21c2c3f5070a0dba4eec35b13b72d4c0df49cd86f60d6a3c2c3750f09272e3b28750938b1b144be49bd9b1e0d6a1d3c4390e721cd43928d8f074e1e8c1ac49b786ea0dba4d7c65706b526b61f289a38e360daa4d0c203133f0a9c0f1499d884a17224cdc3ab1ba610ea4c8c71b06d126362da853e83ff07fc0f04169829e06c40b4852a930f110c21c483d893e20f24c0c29d01ed1a1634287108f2f0dcc1b883e106ea1e5a4bfc2bd0e0525f60f481be92f70f8c1b54977853a35e2360c6c1067125ce1f0817501651df63be87888307060c1b4496d877e365a4b5c4870bf125a624a843c92cf0dec1b4495f819600da4abc37f06d125260f381cc928f17b42eb49418efa14ba49fc36911ef36ac21c48f5822603d43518db491e7136c180816e91c708fc0fa81e080d702dc03548db87ca362245fc37d06d11e163c2836e917b110463248a5877e11041af4887852e0792442c1e7037d21d622c884987c20dca423c49f06de0dc41f08459107b0eac6e9875c906f1cf436547af848a07823d1c37507c20dba3d0c5b30b591e7e22087748d0302dc6c9868100d51e6e15681e48f2f0e9c6c8835a8f230a2410b81d08f1f1e0c2f3478d887e10e23c5c6710f691e1e1df835e8f0b0f841d3477d8e7a10e23bdcdd307511dd621c876f9b4a0d7a3b3c3a71b220d623b1c0111c051d861df835a8c5718ac2f1475d893e10f23acc3e506d51d362db87419c421c020e2c1a9038902ee24a80ba816b06ac05a450b8c8e3802273c58b09cd11ee23d850a8293191c0a447058c9227922fec6510bf91bde3288dda8beb19242fa41638352058a31ac6450c6918de32286368c67191431940c1835a0302061c1ad018506fe0db81be838306dc0e040c9835a0322062c1ad018916ee32585ba823306ac08c41158356045208bc1ab022d186e323861a8c3f191c30f461d8c8e18722dbc64b0b6d1b9e38286e6834f1d340d346c18e9a1b02001c6f700051a9e37b86a68d3b1bdc34e46858dee1a1233dc6f70cf51a963a086a48d371d0434d46838e821a0a2b0c7750ac11cb63ba872c8dd31dd437446e38eea1b8a379c78f0de51d0e3d1874280971ebc025474f8ede1df234cc76f0d311d263c287668d031e1434047478f361d7233cc79b0cf11d163cb877a8ac31d8c2b047438ec21582297c7590a5d14363a7850c8e031d2428646ff8e8e143233fc7450a1919f63a1850c86731c0419c46678dfe0ce2025c67d0095069e33f804a8007199c001418b834e062a0c6c1a70319031e0d680c683b306e40ec41d5837207520ebc1b903ad063e0d3818e8df7156c37d41f18c9e07c20b9c1b502e501a60d980688ee70bc40a945f1835a17c23b6c64b1c091dae0db8dec81ab06d406a40d3836a034a068c1b501a105b60d8816c82e306c40b841a3835e068a0cfc1af033d172e32985ca8b93194c2e445c78ca6171a092c1b30249047e0d9811e824306cc09045fb8ca217ea2fcc6510bf117de32885f6833b06bc0ce41a1835e0682320c64d0c8118fe326863e8c7b193431e463b8c9a18ea314c64f0c51189e32786268c4b193c31246238c9e188a0a1c1b302850be626882f88db31e3c36c4703867214343c687028df31be419c475b86721c143814757832202b2390c40706e5021602680cb01091c7e2af85571a5d1bee2aa8d528b73014c2dc46e188ba1bea128c52f1afe1db2125c24b067e094235cc6b90dc1174e2ad85d28e2f06e403b46fb893a36ba377c3eb1b611bb6022866089cf1a341f18a8a88f311e4282864f0c9a139a36fc46506d5097e022825e8d8717b42f346bf8ede1e1a0e1c1b703851a2e328868a8d7b1b0c592468d8d7e1af459b468b8d161a344a4853312851b764b3853312ad1b5e57d823716391b0e589845d16091afe1f483eb16551af61f28b468d6f1adc5a18ada8d6f128424e8ad88d63194c32780a5144a180c4ea46af9b7635e215ac6530c9a0ad2349c6930e2d1a563c2876c8d17194c328868a83b706e40ed46938f0a1db42cf45f38be61a5459d45f38d2617ca34acb2f08c22afa349c45d08ca2b12348c2ad021d17ce5ab845f159d14de328864d014a238c2f9853713f51a3629a853713211a2e4cf89470a72263a344c0d70322043a33ac7570879197636881d88be7194432688e312d5174e316859e8b73064405945998f361daa2cac75b0a5d141630686090055139e23c8a110c06283a23cc64f0c9a27244e68601139511de327813d138a18044e144638b22266a224c60112e5111e4b8860312f902ee05d841b8b32165405240bb8ca603fc2c88987117a183405d43838372371a1aac2e71056026c41b42e7812a025c48542bb940628042b68976856f14bc6c28366856b26344f4859313cd0a36482883c84bf05dc04f80030cba1a220f9c4f908d507c61808628838b063435e87af0d161ad4062833302c5061e21484cd0a55061632585b882e710c4068416f8362) (q (ReplayFast.packedGroup 6 0x202147c0a50312149c28e802d07b2148c298838f16162c841df802d0ca6194432783530696277c4f189e108fa174429a8975051e269a23ec6530c9e277c2b689e2851f384c4a8418b8bb60a3a052c0a51651058658c8aeb043229aa082c00f03f200e2080c00f0ff1029601686530a4e147428a8105014a0404300816107b212a450041618312040430a8816820306242ab81050ca619443278a29102a11f43a887650ae61054329864f0a3a14542548a2509721adc09380a509c2194451486430a4624bc31785dd0bb626e450f846f01da04040838883127a06ac0c581610a19205e1df8b489023116421e4105820a1fce0168b190fdf1854590473b8c5a178a082cb0b0a6600b4328864f0a4e147408281890ade0f6450445f3893a2c4a082c105031300b458c41058ca2193c40b855f077e02ee4e58576805b041458581050ca2147428a87f310320f84016840701762a0c0238b290abe1cec1de8b211b2e2c942548b130bda127440840bb8fde2c5a053c1eb03ad00b605d87f30312206429381050a2a103405387ef0be6002c4d9802d001a255458b49b38fde003c58b818912ab0e0452445f38fe606241ba85f306e120664db81888ff307e40e647f38fde282c0c447ef83120dd432986510a950c4614581c08313062458b80bb046a194c328864f0a4e148c1a983430a9a152c0f383110d720e44124820d1b661cec2c183e1077a085c4ee8ae71b6e2bb2188c73b077a0c4471486530ca215340f3864f0b06085c4ee8aea8313062459446f383ce289a188c0bb0ca619341a983430492091c20385a8831306245928311164117ce291851501b211ba2f7c34b068637e2188c1051616157c05d86530ca2193c32685270a2a17b4188862d163a16a41f085ef048a102c541836d008e17cc40588170bc2180c3f782810fe517ce0828b0b0abe194c3278aad1b2d17be1f083530686091c6bd84070a5e2b5c58243118bda02ec32986510c9a0d4c1a188191b3214bc3a986bf0e361d1c2f28541052e079c18885a907c2078c1238407089b0d9c582431186a60d0c0f1824881ff03fc58e418983122c82150c1b70d01062659285ed06a60d3c1a583431b7a2a8a082c6510c9e1934293852316420414563838f03121fe45058b17164a17b44fc85ff13f506260828ac716c22b2c3fc80bb020a2b240e985230a4e2b1c1c78b210ca61944326851d0a2a1134235818913d627c44f789ed0be613942f685ef0b1a14d4076863312aa1ec40ee86f313660c44150418983122c82565c105158e2b2a570c8f706d52b26329864d06a60d0c1248247080216a23fccb210a46149c0828ac7071e194c328864f0b020ef45058b1715921fe42f68b24856f2c1450582b695bb17b42f1410581762b6429385230a2a0d4c1a18add049a092402a83fb1c520dbc1b9839503f2003c0f1800b020a11ba56ec6530c9e160c2c083d31c392b6e1fd899295b3194c32683f90b512b5e38d8366955f0ef41ad4aa9887e25024ccc23703ad258e02286628d1710fc21b46818e0e0d72081c103033d11e601380d488c737f433f441b893a10f215ac3ad0951062621f8b1280d700fc0354171807e1a0205dc2b512c602ec1fd864f0ca616041d783ad0a3a148c22683d3155e160c326852706a60d2c116817101b6002c0e3800f16b207841ca841b0d162d845ae81890c5a266220dc353069e0d2c1a18dc31bad05c6326851d0a2a0d2c1a1817105b2068456b814101ff2ca43168b248177147432786530b02258c1e98aaf06960d0c5548057076205c416c84790ca6106c05d846301fd2aa628a8523056a0dcc23780d906de193c329858107a6160c29383530696002c11681c7001e2d641ca49638ca6193c2c18581056a2aa429385230a3a14541ed807b00fe01cc0058d9d01b202ac2378962956b16342974a87837e263e3638d7d03b119663a38540856b2aa415a8b1c85d719640ec42b5856a194c328854b06ea2b6c1758e29160a0f8c2ae82b795d606dc15b42eb856a194c328854b05d62b6c1ba8d7b15b22c141b38a6b0e3a010c00146d787d20f8c54344e786a60d3c1a58343160a2a0c6eb86d71b6d0bae3288653056a15342a5898f0a4e2aa428a840905d608346ca8ab51b86139c5824ab5956a1ae415a447988f22ca256dc98f1615139e32886530a9a0d4c1a781d31b6e08446ca84e695b30f8c5824acf83f20782565cb3f06f62d82557caa9163900b6329864f0a4e14741a9834b0059264e02883d3076d263e56382b5955e148c293838f15522c7450586530c9a0ad420d898f0b22264a564c52f0e1e282c1ad4ac78ca6194432785270a460d4c1a5854b0b0616042a6839107a608341164ac586f62ae255fce0706cd2abe55783e114162c1455cc367137a1c4a55ac353069e0d2c1a18dd695670dec6f94aaf8ca6193c556c3bd0b012aa6329864d0b5518c6130841f05da13240d487a90eee187430f85b70b7617bc31883388dff06b438086ff0cde1aac063833502312a6e17e8230952b09a42e44a8b8496093413281e294f70c9c0d04a7780620b240924a738bda14f2537c0b3015a29b613380d4910f08d44434a6788ba0daa0cbc197048202ca531c1090912049252ecdfd1251295614b81e2949b08341c589fd039a0dbc137899c94830a740ec4949842e2522510c4651441) (ReplayFast.packedGroup 6 0x1eee1be8ab88f7302dc3dc87bd00361eea4f7c1fb058a078a4f6c43f103927ae279863e864b13f419249e386de0dcc0c3c4ef030d27861e0835a93bf127421d44d989b205ba4eec1d1058e07324edc00f0412073a4e5c38106b527061b78373085227024e2c36f06e627062428394937302dc00f49b7885e172a4d9c00f03f226324d3c24503c926360e682f7039d262e0fd81e29313108420649798cf61c424bac2c9021125be08980208d7b17b435e8540875712741d54961892229da4a8c37b06b9252610281e0830f12140c343ab8756374c21e492f899a0f6a480c4ff0a0216c247fc26b05e202923e3c44b06b91f060fd85508f7f0d340da81af03620d241a88341036606dc3e3800911fe215c5518ae91576210452381130f721efc3e0890115a6014c0278a81016e29a2480c15b02ee29a40268a8091ff06e457b47c783721f1c00380db01b22bdc28b834d036a06bc0d883490a3e0d441a081b3036e2a8c5748ad31576210452381130f7e1f040ad8177025a29a454087cd0106377405647c7836e2ba43e38a690022002a3e3c1b1035e23fc0a7805906a206e41a0834d0692375c0db8ae91082291c55181b50a52147c0d988571576044c3dc87bf016e019454087c7015a0eb41ed4841836a06cc42048ff836e2ba41a4834d06820d4455181b91bae06c40d98ad302b6215c3df8abb0226002c0078a469083003c420488b822602dc3dc487782b6044c3df4857835e06cc497484183f200ca40ec81d06bd20c61de835e903b369421d481588be36ba367c1e903ae27143674813836a06bc0d98877103a025442b47f98b06161417d87ef89ae189a3ccc4250b4a09a42e546f786f614fc1b386bd8e361d7a215c42b0b95194e21785c68ca313ec0ce464f8d4e1c72326c4f701fd17be0038d830cf235f41b4802103b2116408882970219174e16586f68a571d2c10d452789f20c92291c0b1015e13ec083832300a6067a192c3250c7d147624982cd0249145613a80d48a0b1214248810c88fb124c090444d8b7a112419485a8889316f42d640d38112020c13680d286af16f42c242b78d0e1a8404f887501ed00ae0158a3a82d300ac0b441878056061a0c4c02b1bcd03fe015852a814b00ac1ab407b88ba0d92016c65706b900ae05280ff1b662b645828b29005614141f08b130d7a36ba015c02b0312145429180a501fe2b642358b290ca6193c59086bd0c2a287a015c02d163200ac2e98b290aae194c328807b0a960dd43a98d83014a03fc6d983e115b2113203dc02b014a03fc6d983e115b22ca40c48557056d00ae0168b19014a194c32680ff0b562b247148ad90a4e148c01582170ada15bc1c7807b08fa0404420402b80562ca42ab87ef014a194c32680ff0b562b247148db307c22b64594807b0892125430887991b062c14505836680f7148c29380a50ca6193407f85ab159238a456c838f1b6600b4327851d075e0f7c008807b108227042f7800a80f700443fc81f900f600da3f7c7ef165100ae59487ef005503fe5908b2901fe00ac016895090230ef43fdc3e1076d1fce4aa89388e2b04b446c46d7807e198a35cc989131618044c246b186be1a36387877e8ce7176421d873d0efd197641b843a8be70d745a981c08aeb14fc4a485748b5f07e40f1453787f60eea273c3170c6d11de21f8774851f0a3c1af43dd8ea61d1c4c6435391c224b409589c2869f222c480813111fd0d2e0658034814b029459443438cde1aea15dc1e70a8104f60db8664814b194432980a50a960624293851d005a0f641ba8b0b0abe193c1df87f302790a3e0db8706829706e432e413d8ff637ca052cb17005a2c64052814b0a3a14542548b0b0abe00b42938b13093a0d0c358813d0ad60f6423b413d827a2c2c3278813077e095e3aa87251b32368414783a4814b02940a5851d0a2a12a4585802d0a4e0d4c1a7800d0022095c29b83d9042a127430084e71029052e28e8515095200b42d78b19005a149c28e83dd1616052c0168353069608c415d45af8be62c2a273c02d077e2d421a1c34b068617bc6e582d8851f0f84408837284af194c3288353069e1c54006801113ea27cc10a85350db9058643a8436827b0a3c58b816112ea04f20b0c6b903a6194c32685270a2a0d4c1a1840b048e16bc4b0868d09cd04f61a58353005a08bc35c81d3051e2c2c32986510a4e14741a7808d134e25842a686d7042200541ec8085029605844b78831027a25e412b8593083e061433980c6934f1ae41478235134e1ae40e9835306860924329864d07c216a24d3cb171b6e2c1236bc6530ca20d4c1a7854d0a9600bc108468d96161b5c3468a9092eb194c32885270a4615342a5820d07211ae64b08353069e0d2c1a186b91bad01de0dc8465053a01da4b0c28f162d1d5e029875692ab276409588f08a6f0d4c1a7800d0e2a085429b44778c9e04f4501860308ed0aee329864f0575254630a8b1882970efc016814a927b014c6fa492f855a0422042c00d0109249e24f843a910701241d545d3836e2baa128c2510ba520661ba835c902f10fc1ae48158ca619443278a0512c214d4504476593b60d72368c7490ae91126016864f06a60d2c1a183b900ae014416c8231088e141422446b780aa02ca348c0d90d2119d60dc86d11b3d190e23086748c5f18044934573845e)))) (q (q (ReplayFast.packedGroup 6 0x253c4eb859313aa107c2fd85310a9206144df877708fe19c22c9c52906a215146f2418f8a3e0d2431481af0362050442f885d11a62764176891f09da0c5c0da88390c8a14a41a8858b0b9227542c98261083e1ae40d9886d036a20e40d7891f034a0d441a08249049a02340c789b103ba253c00b82b90d83031c3378666831f03bc15986c1031d217e0d781b10c1a180c3f9485d835e06c430087158e2a249242ac45d130d213e411871d06cd15ce1a88349036206d42b9483f89a237a241ec36f06e620ee1ba845914d520d621f88bc8cc3198421d465b8cb627c20c1c37b0305041e08384fb033d09b613680d4905f011400148238372000a3b2c0491079196e1b8842306e5159e2b385d882772b8c250813a8c230ee421083ba8b3b1d1c363450188820d743868da107b1130e280863e87b3110421d424f8d321b22108c00d1b15063621d8dc90c21058e3aa86950b3900b628f8517005a12a2094c1b503620d24294851f06a20f640438129045d024632d8736805b024426183ad161e12540b1802d0422058c24a8b0f0986024401e840107c206d40d783510682001c055824910ae06320b1c09106c2130c1d68525036a06c4294803d0686020c0068162805b0f840da81af036206cc01e8daf08b2117c016808314ca0364085402d86c214940d785290366001c0858a65001a0e44521837d00590846020821101fa2b4a108c09109860f845878495031b1ad46d741638722058c0164129836a06c40088082812302441a1803d0251024601e8091025309dc5814091836a06c458785250a3e130c1d6803d0106113c00680070122145c0d9818d14ea04a451e885714f2044c54b846f08c221e20c6c4c3012206341fc8b02831b011426183ad007a06c40da8083000e06bc0c681e515a60a040a6418d86a20d041264091869a0d241a883411606375c26183ad14360fe4587834306a20d041278525069a06d40d8851f007a021c041821700220034108844f031a024453a8a9d147e07a44be8dbf133102460da81b3012229f45228237088225144318017106902460da8091088220bc41a81e9046e28f2048c441036206cc04881e9115621743b28afa812306bc01e8a3d0122023c4844765836600f442e8945003202420c6c5250a3e113c0da81b315e22ac452c81e9088220bc42e80190ec901761b7818c805b0174016481b81622a021a1c34314d11ad622e845f1599130e01e83b7077a2c3c24a89ed163d0d0e01f8a8085cb06d40d780ac80bb06d40d8805d1076016c46e4277836a06bc1fd80ac838b2c240238a80837b29a40218b088177185405d418d9606058e1be8a4682531104546402d8a4a06d40d8851f036600b4411881b1542037c22b883e81c71aac37e402d954229a40088ae914d2003452381b3035e22dc42a81b1109e29a40168129011e001c002886b029e05340de84c301c6219413b8869061e0714174825902c61ad435d89a90cde063428380c4838b06cc0d788b710aa2194534827710d20c3c0d8884f005a04a4047834110be01fc4378419038a13b44f58872837b0d7438487110cf21a7401080e904ba0b940de885f00fe21bc263841902c60d0c062486b836606bc45b88550362213c534802d025221ac2258ade90d7149428f81b308a221c2016c1b3035e21540d8884f0022001c002890d029a21ac095802c921b001c008800d121900b656887bf005a2532486c1b30362213c3df890d129600b6071802c929706cc4328277157606cc43487bf0caa19dc362894b03ce25340f18ae5053a2bd24a6c7bf0caa1b140da81b1135e070c1de8217010d252e01081c1148924360d981b1109e06bc084805f10e2038c13b8864812306d40d78235012202ac51e48b7800a001c5348011001a22dc00b8a46918f085c0e148b7921a0d340d781b106a206cc57d88931152084445b81dd0212231c0778aba916f06c40d78893036a02ac45b8093147a044c42b8a78921b0d340da81af03620d440d98a450226005c55b8109121a224c454821103ba02ac58288b6921b06cc0d78a4502262adc0848017069a06d41a880dd129a252c486821103ba02ac4c18b05812629f24a6c1b3035e04241a681b106a2215c13b8211029a253447d812b15a103866c786c506ba03840e04afb81be03742f9405f8a4a147c227405d836a06c402e805f10452bbe1c0837b14950afe16382be95db0bdc17d858695d7112c2a0c3810bda0d74514854095cf004411481d095c7128421e4ad985aa02920b7c4d102dd2b5e1c5836e959703640878109091211aa257c261083e061223ac2bd0902045c25780c688e311d428884709593024c189818e958f0b0413281dd04252ae6250843a955b122c2418370952309fc0e84a838a1e146c2064a7789a212b2112c2270442029210fc21f044a0292535c439149336941ae4a3b809a0904055832303c928a6387875e943701541fd83b68fb303743ec49b7936e286c2e545cd8b9a286c6f24a2784d21e644db836e944b10041db4a1f8cee007a505c45f0871282634e8710940b090c0f042bf857e078a4fac00f03f2040456788e3039e090c4fa802a94070abc0f24a0183f2003c50a81cf020227ee0f18321057e00aa4fac00f13ea27e616181e293eb00cc0b9810493e7121423749f1872a0dc23dec32b0a0206820e4c1c903c1) (q (ReplayFast.packedGroup 6 0xbac37f82bd09021c0c33886190f2617d2175c1b5036220844318a5f0032005c4658549114d08e60da81b100f204b441081d511aa107c13081af01620504322811509c615140618525069a06941a4851f0b1618dc3d987b51c42061429886290d7212ec33884810bf61bfa0eac1af036202c40a08645022a06d403c812d1042138c2a280c30a520d440d985c91bca162c29886fd0c6e1ae43d887b50f6e12ec5b2866d03aa1bfc2c9854310b2229a0eac1b5036220840d282bd090217d4338861908261d6c46782550b4a22d2058c1b5036201e40968821018606bc294835103aa23542e485d30b4222d405880931531075608a807903aa1a3c2f8858b036a06c40968821116a024c20f82610c9604cc27185450f7e069424084e70ce219f43758777135208e40c28ac90a6a03bc175468f8a2e0d0432041d580f2145c1a08641036a06c4096882109c615142c585a7119e025427381d50be313a437f41d589020752273c1b10692147c25d862911b107560da81b11042107c130864b0a4a069429486710cfa14343bb873306c606141f780c70a6214cc1b080150726232a08ac1b5036201e409688210266151406187bf035e0cc418b817d02f20c4c1878141116a23142e9878b11aa1bfc20f8475002e198c45386d503ba07545804079835e06c403c891f022a27542738317062605042e9898489cf06c403c88d3035e247c2948351022a27542e486fd12aa0bb4264858b036621b427489d709020af436081b51072030c0d284e7028213b431b87b50f6e19c43ad841304aa27242d2898489cf14a41a885c9036a20e40d7891f034a174c2d089851392095427584130e05060627684e6822b06cc03c886d09d2275c36081b111a606d441c81af123e06941a4851f0d1e02d61308481057a0bb405a818102fe05ec19c866b146a045205ac2ed0992107c1308481057a1c0c286817d02f20d8c2f8815b01691b060618a388d5b06bc48f830f0f1626c2347c62912a9185e51a866b08fe21ba03cc1af0316185c0958079090224dc274c525069a17e2119c1af060a1e2c4894079835e185c09581b510560b7c0c580c3069a06940d8834909d223f400b825d057221940a086c1126a192c20f80e3060a244c3c589370a6a08cc52b80c901ba1a3c48786d91c2a01e2119c2b904ba005c0d781b106920d4402c806302b60d3c08c82330d5a06ec36d807881c70ae412e80170672038c33588688d8306d40d7882b034a14a41a885c90b42174c49880b11216104c173830714661b02432c18b057206d40d7812b1056097400b82df034a14a41a886450616038c3ad833902b61edc33580c90a0e107c31b89350b161722274c1af0c2e04ac0c584e905660af448989370f1714944f244e9835e06c4274830b10a6050237ec3490a3e18a22e9c52906a2168c2e444e98c2e04ac43281b5035e20ac06181a503620d24294851f06a2174c12a8261121624d42e488710b1616942d1892b1262050420e84e90c5218dc0c7878a8ba7185c0958865036a06bc41582df031614940d286fd06721aac335886f125621cc2e9893690e7185c09581af031606d441581a510ca0b7c37e86ab067219ac437892b10e224d43ad87ab0692147c314861705be04ac06181af03620d241a8818f1272052430d85d10ada243c709834e90e314a41a885471bc921be00c841d10d70464434c15b019121960d7864b0c9224d42c989368c2f06c41a4851f0c2e18a447840e3802e0974071811890bf00541c94617835e06c444e830903160b8442f88ef057a120432381b1036a20940d7889d0186145c0d2852906a20d045b2863f028213b430b85311bca23b413085b51425185e0d781b1113a13b432381b5104a069443288ed04c2107c3ad87030f2a185c2fa4865835e06c444e84ed0c8e06d441281a50a520d442e4858b0c6e1ec43da87b70cda1d6c2fa82550c2e22ec33885a50826239a42fc18b0a4a0d342fd80c316ca06c40da8825035e217c476856b0ada0d4c458886314be006400b88df0a9222b2431c1b50a52147c0d988630a9237040194863836a0d241a881b3007600d41068e1890bf06c40da88250366164c2a188ad10b300ec00b8a5e90a7145c1a0863e8187145c1a0863f018521360d781b1026a04c430488a28e2b06d40d7882704c2248237fc1af0362248c09688d68d7306bc0d887148c7306d40d78827083e104c49085a1123115160d781b1036621340968852822b17c40ad8114888f23bc0958936831f04ac2648938831706bc0d881b310b204ac42840c38a3e0d2431481b5035e06940d8852906a206cc0a0864510be217448f883913b2234c43684ed0992063c0c5825904c2097412a844713aa253c35c8a2b1bca15142a385a513ae26fc4e484810032107404a87010dfe19bc0ad80c2831706c4469851f069218a44ec84c905da06bc48f84ed062e06cc43681b5107219140d2852906a2218c19c875b0f6e1e5431c886513aa3794298818b13ae150c4df841d08fe1c0a0c5c1b111a6147c1a4862913b213242ff81af123e13b40d9886d036a20e432287bf034a176c24089d30ce217d420e84130c2a26fc0c589c906da2cd2432c1a50eb61de40d9886d036a20e4292834d083e12bc3818531090217ec4eb4863835e247c27681b310da06d441c86450a4a0d340d282b9057a) (ReplayFast.packedGroup 6 0x1e2c22340b5836a06bc0588093025620ac16f818b00f2158c29281a5036214a4333875b12520ce43718e210f56374451a86171256057c07180b501721c0c0c784c702ba0d4c08c8579002a18641ca8531028902e60588093025606bc47e892b036a20ac16f80790ac614a41a8850307da16dc30c85470b9602e42f8861d018616842d182e7126102e60da81af0162024c095882b05be062c03c8563036215ec1a78063043a2bec05c43ed811a06bc05880930256145c0d885290682162c1f68931081e0db449984e50c82050205ac1a501260b7c494815f0eb61eac3338e210cde06d40d780b1025620ac03c85630a2e06c41a080b5018a140c0318065069e0d4c2bf857d0be2186430e847f01860ae62c5864082bf06d40d780b1012604ac41582df00f2158c0d88419083e0d4c30c857d069e018c29540b58cce1c0c337815f0189024e0d9886d0a86111c32481b5107206bc48f80b1034a0d2428f809313aa02d43174093835e247c058851703620d040498317062605044c280958b461902049c1b310da150c22384810c920ae404a8631036a20e403c8563034a06c429483510a1614c42e584630eb6024c3d5897100c629c404385790be2132430f4463836621b42a184470902192404a8631036a20e40d7891f016201e42b181a50362096412a8971130a18cc2be85a30be2270c0a084c90c3e106427684628a1719242b1850b0bea27643ca857b0eb609644b845438572025431881b5107206cc43680790ac614941a681a50d5a28dc2fd8531028a27542fe8543129e00ec00b8a5a857306cc43682bd088e0ae44a783350a4a0d341a4851f0bfa275431386450be102561a4851f0c5e02542e78446812b06d441c809512e2096432289d50c8e18c40d9886d016214941a681a50bf61ab42fe8543129e26fc15c86170671173e292851f0b9e115c4e84095836a20e4292834d069218cc2f8809304ba09844a789d50bfa111c2e889bb1349024e31985f1099206d441c81af123e01e42b185170a5219144ea857d13861064032866d0cde1cb406283c9011a024c04a8397130a2724347c5a5081919b60da883900f218cc2f8864513aa15f44e18065036621b41a683490d762bcc4d28295045229a2322c6470c6206d441c81b310da06bc48f80b100f2158c292834d034a02d422385fb0d5a14c43b687790eb60acc3c585928c670d2428f86268c630d2428f82ed0c5f189c4ec414584c2107c0a24629836206d441288d3016201e412c8261116215ec30c461b883e1d043b64619835e06c4476812b1269111e058844713ad17c605881af03621fca2e9c0eb0d2e1952223c1af0362111a2c9c0b1035e06c44d88911025a23122b6c7450bb115ae02883b88a9306d40d789311086024c4ca44e78b7a16aa257c401077511fe13085b683ab098420f874c830b12044bf41518c5a17a2097c05107a60ee208ac20d039902ee2ab80ba8187030c30486031275030e317891e816306bc0d8815115a501e60d781b102a22b4c292834d036a06bc0d281b10692147c0d980c300f202c409a81311096207c08a889f0c96098420f812f03aa162c4298141061618a431b88a30f661eb425d8e210cfa061424085310bf622820eac12f036201e40588135036a06bc098881f022a227c20f82610c9606cc4258525069a0d2428f8629114612ec170868f02820c2c0ea848108fd07560d781b30362212c29281a50e060acc15e888f13ca2282097c079036206bc28b834109c2050432081b100f202c40988135035e0d2428f812f05c218a4451412f816201e409a8131035e06c4270814109be225c2d3888d060e162c0d9884b09ba226c27488a1057a06d440f8115113e107c1308137018606946e7853311260db42938b3d03ca0d946dc8b00822b01e40588131026a06bc0d8852906a2172408a84e109be05042d08896822b01e405881350262045409781af03621bf445182e10976191c0618525069a069433887a90c36075423fc5f9114107560d781b10a4a147c2e78457113104560d781b30362212c23f848111260454450412f816206bc03c8135026206c429483510b921bf445182e10c8e162c0da881f0366212c06181a50a0e104c20e8897112607542d2811502822234450830b04aa0af450940b180f2030c0da81af034a06c41a485290a3e0d442a280b11122209c36084e90dfe0af40978507083e104c49089190b9207542d286290b16050448186b9062a09541768a12825f01e42a284e90dfe120415e86c1035e06c40588891097a06d441380c3034a14a41a8885302821384338850d0f6a0d8c6ff812f0b92162c31b833110de0bac48a801710e223e2097c0790a8a13a437f8481034a06bc0d880b1112212f436088530282138433887770f521ed409781b5104e030c3df83490a3e248433184af09ce162c31b86330c520cb42f6861b0d7112be55a84ae89cf06bc0da80b1104e01e42a281b1112213a437f84810d8212f40d2885302821384490867101860d2428f8629035e06c40a086b90c6216d45b342eb9bfe0d8c4354239835e0db41fc89150a662d120eac52906a216842e441158a520d442a18de481630d2428f8629047206d40d88079025a20840ea88d5083e09840d780b10282191408a84e30a8a030c0d286b909762d945b3856d0ad616d445788cd16be))) (q (q (ReplayFast.packedGroup 6 0x14343d68dff0c6a045c2ed80ed08de226a00bc0b100ca005c031812d036212dc02f88d0802f06d40d880650162018c0968821002e235420f826109c604cc05a8545057a120432480790ac61efc0d280bd03aa186c33e850d114e14c43788363012602fc05c88b50b1e199205fc0bf018d02e603280b1016a151415e834d06a200541098ac703a6164c077829e812702d405880650a8a12040da81b100c604b4410801711aa107c32484e3034a14341b180790ac6186c29882bd017a229c130817d06260c3c06388b50b2600545634017836a06c403280b100c604b441084e3016a151415e84810c9201e428b81af034a0d040608017114e024c286867106c61ea406488af04b20314466857901721ae445986010e06050418986410b4622d2064c0c10362158c1a683490af61ae438289bb118103160da81b110421494294825900ce032400a80191196151c1ca40b98182158c0d8857d0af222cc30e86b8812701940588063025a06c400b88a7036a208405a8545057a192403c81af0832104c20e88cd119e232c2be8547115e031412c8141062e05ec05c401780f202c4032812d018206d40d8882109c602d42a282bd0902192428b81af034a0d0405e84190826233446785790d72005c3008092802f04b40d881b5104206942a284e3018202f420c88cd0af21ae42be88b3002e09742b180b90c3a05e43d286ab022d03060d884bb09721ae42bc88cc817b005c12e80bf0a1a0d8c06340b9836a06c44108563034a142420c88cd0afa15e445986b90eb61eac30e4063816a02c40328545057a01e429281b5035e06c428f88271122030447c8017017a05fc20c841f122e24842be834f05d2018c23d80b8817b06bc06088f9016a019405880790a2e0d0405e86390c8102f62a281af036a209c00b825d0362224425e82bd090219242b181a50692147c17587ab0a1a126c05e40c38a6a1db2060c1af036a209c0588079036214a41a880c10e2a096412a834f120615f448b841902fe030c2d185ca818301940d781b1112212f40da8827016a02c42a282bd0902192403c8563034a03040a084e1023224540ae817b02fe106420f8413122e248448c857d0af21e641a786b912060ba430e831514b905fe0588065035e06c40a0817b09c2224425e80b50a8a120432480790ac606941a4851f0ce21ea405e417b8692147c313885c82bb06bc0da8827034a14c42a3815c8233006420e82eb0a19030603281af0362224425e81b5104e02d40588545057a120432480790ac6069406081190a62030c0aec61b1241030e28b8341018504660d781b1112206d44138525034a14a41a881191242172c062858b0c72168c48c867d0a1a240c39983631bfe0bac04b83ef10de00541b08393122904662b18517034a0d04071c2b903a903060d780b100ca151405a80790ac6145c1a085070932137c26e8919123a030406289210c8206bc0d88891036a209c15e84810a4a14a42c5823908fe1ddc3bc861705d6217c48a40c58a520d442d085ca818306bc28385630a2e0d0429880c10b762484061c5bd0c8103060d7849b0362224425e85630692147c3b88dfd017b052431386b8816b02c403280b5026206bc09684e9124502e622b891a816b019405884e9035e06c437f8135114101960588525069a06d40d8806511a6209405a825d04c222b430c80b90bfa111a05cc07900ca02d405881b111a606d441282610c3202f431485f104b222c42be88e1098a106419a8337035e22740d988510ac6069424080b9022e03bc0bd88c90ce21ea4382827b118502e603280b50c5217c40d881b5104a096445880790162234c13086190afa238426283330ac61aa46fe80b90c3902fe0bb817f138e045a05ec1b1036a209412e88ad04aa22ec12c88b1036621441a6852906a2005400c80bf017a237c2a382150426172c114824514c102d631981b1016a01942f884c100be23aa05ac5f1016a02e628b8341035e06c405885f100ca234c301863f028102d60d8806511a60b8432381af113a0c240d9885100f2158c292834d034a18743d5875b057a17e42234093828216843204065816201e42b187bf036a06bc049818b025620ac05c80c3016a0cbc16883070466111c24080650be2063c0a487a50f4e1eac355866f018a0464175811702b6104c12f80c0818b02c4049812b035e06d4415818b0172030c05a832f00f2158c1688065031e17c40a487a90c2e24ac3d38e21060e242c1828913002a005c47e8ac70a62151c3b6861880cb02c4049818b025602e406180b50466111c24081af03620c2c0a0830712160c1448981b510560b7c03c85630a2e069429480e30c32107c0ae834f0afe24b403284c7043a1ddc335872f0ce203141e483e7011a0e5c49885a7081908760da81af1056107c1a883410b7611fc29a858b11fa057e0ee824882bb107c031821b0dca1d2c3358771019216ec00a80170a622b1c47e40e3835e06d441581b10af215ec496808700ca29a2061c1b5035e02c4049812b105601e40d8864b0c8e186449c85790af624b40438065146102e60da81af0162024c095882b0a2e0d0412a82611216186404a81b5035e02c4049812b1056098430c8079036209641a7857b0be2030c59340b58162024c0c580b5090213a422340b5835e02c4049812b031602d415982bd1226) (ReplayFast.packedGroup 6 0x852127c28b0886093a2c9c009075a051c0564591906e0c42127c0e9049e0c422c7c37d0f8d15ee36683108af30df4220835c866f117c19b457786fa15c621f84dc8ad30df422084dc8acf0df41b3454594120d7a261c4c30065150e368870a8a670df418a452b84ce029228ac4a10ab6368a287c113070202f44bc80208a1b117c1b5450b81b2312a284c43f088231f2048c45f0122282a283c43f088231da281c3e1062913b632b80bc856714bc1598da289d30c9c0cf44e581b2322a270c49f066a1cfc21b44df88820dec26ec35d1c0e131e22f8368898b0a8c0f244c3823a048424880368983120c227446d8a1e146423643d787ae03fa25ec3bd051d12ee36584b78e1e1cf4259c9f706b90a7e028829f01fe0fc41db44b1877e022a24dc3bb076e13bc26684ac89330fdc14f4481800e0e2c01c447f8e3622fa173c2e7183502060d881b501010f761bd83dc88fb0edc27884ac88f7282c1be8a4885f30dec340408985f20222231c71d06d10a7e1e6829e88af08140f143198632107222ac51b15062712229c3bb0c221932223c2a712ea078a20ec31b03c91066121863e87eb08040f143ef858604821f6c3f50b7e16b21f3c4cf0c45088e115822301490f761be8b7487a31d3c2eb4331877a0cc21cec49f07510e4e21c8da901e90e3e2ac870711490e1e024866486db0df41ae436388ba25021a9c52f0b2a1c3c6d1835f073a000a1a7c6cb06210d2e1c3846706e10ce626584d307710cde19a873f0eb90cd6024800284ef09dc0d28c3c84ef10fc13b433387f20dca198c4950ad50cbe1fc832d8776278c1db431f86d60c5e1f0896907750c5655f835c861f0df4704430b86f60302184c38b06e10c1622a851908a50bae175830506be1c4438686cd0e9e159c0e143058ad215940e182df85be1762175c1b71b321654147874f0d9a17642b881c285d318542bb42e78abe30a2170c39b073e198216fc74f0d910b7616e855f0aae30c216ecc350ab2311a168c49d0abe368a15cc1eb06f617ca159c4950e1e20c41dc429f87a203fa0c3c187077509de2258bfe84bf30a42ab8c2084b30fe44c942558a2212b211cc3b707760ef424a881c84671cfc55c421d892a07c61de83b883ab0ef40d6c375135d069621f84411805063e21f84390e6e1cd46c18d8f06be20441b54185835606120b1c55502c5062e0248846828b06b40a2417f86322b620bec04711b505ee2aa83dc82f315644b64169809e05a20afc84113e90576006834a8293001c548414181b2215a09bc4c90291041e19181068263015413b41198656130a08bc8411401038e24389e4819310cc28a40c7859a11f2062c31f13d5030e26d81f0818310fc05fca1d08ba23da05ec38106b902e62de854c816b0fac11b86ae816312cc28784b0812b110c6d1409388ca0da203cc4cf0c4d019e131824680cb0bd43134063802208a40e6405f84ca0c840ee8246802f145c0d781b1068201e42b180b100ca005c098813500be050403380630a06141c26f88970c66228c170861d0f4e388432081b1036a06bc40f858b0b4211fc44f40678692147c313884c80c706bc0d880b100be050405a8065002e04c40d98135109612040da881f0c9201e42b18517034a0d04049832d060e22340608063114618743d48671083e025444f406380f202d432480b100ca005c0988135035e06cc0d8884b0902024c1968305111e0c1c44680c1017a1b9c19881b5103e158c0d283510682018c3808e21017e2254033834f0af6227c0ea80c30171019e033821a817f018c2b181af036215e405f889e818306bc0d883490a3e12ec31388a2817f06c40da81af103e0d441a080c30b6e02e6444858b02bd024e0d781b10162017c0a080b500ca005c09881b3026a212c24081b5103e192403c85630a2e0d04049877901720d3c16e8259017a142425d84b9114622542bc889f057216da05ec7ab0ac606bc0d281b10a1a187403188a2817306c40da81af103e069405c850d0832107c44a857d113d02e60d781b10179024e05a80b100ca005c09881af036606c409a884b057a06d440f864900f2069405c834f012602f625d84b9114615fc44a4093816206c40d78065002e04d40d280b50c9204c40da881f0366212c15e80b9069e017c0a0848100f2158c28b83410126228c2bd80e3113d02e616e82590eb5024e05a80b100ca005c09881af036606c409a884b057a12040da881f0c9201e42b181a505c218743ad87a904c20964338889f069e10642be889480bf02d40588065002e04c40d781b3036204d442582bd090206d440f864900f2158c0d2860d09c20c2c02f88a309760b8430e87a90f5619c43ad8419083e096444a889f0afa0d3a02fc01706160194270860d016a02c409881af036606c409a884b057a06d440f864900f2158c29281a50a52017c25c88950af215fc44f834f04c20b740a2875b0a6214cc3db88930c6e18d42c885db071e225c1b6889a80bf01e40588065002e04c409a80630616138430680b5035e06cc0d8884b090204dc32481a500be224c33e87ad0c6e18d42ed889b035e06c43df85250a2e11ac1b688970b2e1992031c1b1036a06bc40f8419083e22542bc889e80bf005c185806509c2183405a80b1026206bc0d981b1026a212c15e8481036a207c32485250a2e069400c841d0cfa)) (q (ReplayFast.packedGroup 6 0x1c946d08161093a195a1acc1070302193435681d5826219aa036c007008201b2098c563000e00240ea83a718ce040409881fb0d720efc2ac849f0c8a0e7439187271b1e36841ac8b890ec216ea1d3c1d518d90406420810083ab158c003800903aa1bac2ac83bf0ece04c40f381fb03ea07e42e683bf0ab211042878575074e1e7c0238461184d143e2208bb10a1e35123b3c4411a0a19841d38407008e305a379c1130a1e1bcc07441d5888215540ea86eb8882158c003800919fa09e409881e703f234b42878ba88c9b317c3268107088233542ac83bf0cc20e9c0238cdd080e3052326cc5f0aaa041c2208cd503ab0efc452870f074e00043754181820e06040ea864d0ece002463a8aa1065d1d9e33083f90dca1d3e2ab8d588cc3110441e465781b21982326c6570a15151606c8ca280db15143c8806c83ab0604083800901da0754326874f0ece0fe4197877186e6145c292846e8ecf036c62e474f820e060432681d50012049c63a874187f212c2326c64d03aa1ae235dc43d092a0ed2326c1d50aaa06e4297873d18f62b8c22c837307f61aea0eac0db037207543268657199a155c360464d837207542208657107a0fec12bcd590dda308a0c0c18104ae041c2d3864d03720e3a330c0db1911060608382570d7206042ac86e4834f036c661418198da19842aa8557037211043a0829d08c21e7c21c83c70e6e1cfc3508d7d0f06000c4c08d790bd2060404c81a70f691d0606d8cca8cc31b943304707870207b405e897912dd095e0dc810704ae1c1c2ab8d368e0f1b9463646ed8dda2ae232bc5550dc912c624d837284af15641df8256873b0efc1ce42b781b632ca131c20d0716098c2404107820e335c15b84b10cae1c1c13c87408e0f041c15b8cd7096206e469e81d580120fe4383836f03aa0eda32bc0091ae22d3419744b18962036c32b874f1975195e3b381b902f2195a15bccd7020e001c3b882b68963001c2588d3884f3001c0fd8278896333fc5878652856f18640838cd70962155415b44b18c32001c258877183721efc69c865319fd12c62aa80070ee212c46b58b410ca634423b8cd2b0e9f15640dc84b084c7031c2a8410193662b3c0fc810103c6073c1318321057e0292329ca1503f6073c4fd81cc80570afc0154107820e31ba0bdc17b07022dfa13cc1cf04f2078a328c047183915d620382450b59041e08386188263073c0e6898d03c6078415f826304620c84094821e820f041c09880090a622c3c19745318aaa34f2098c107001214c419787bf026217d45464531820e049c29885630aea34f406c85b519321b4460e81770e920dbc1b986530ca21f7a3a4c3f707e206742e387de8aeb041c15bc7511b1e17d460e83fb06de0dd41ad83bd1435041e3b381790aea049c0dc800101b234ac3a784591932335c67f81070ee2307438481770d420adc07981f902262eaa2bacd3d000e16d40bc80011a560efc66b87710e121c2c3a387250e921e142ba47718f0e1db62258d3e8ecf156469541798ea2363c0bc8d2a8eb7156469b474f877e01243cb4179877e01241ad87a302f11d362aa86c08d5b15641df86ac8e97110441e83e10de11d060048aff065e3452399c4410d011cb63a3853e87af0f541eb4715822603a2258c04909611c1e004832f07f200b41dd42b783c6078414b82b68d5f01242ac83bf0d5d1c1638787290f0a0d6a381cc1d030e34aa37fc4fb01591bf660b84071a091bc624f88831ba60f62375c55d0a5d09462ad82508dcb06e436043a5836e1b020b0c16107491b6e2aa80db198101b61e3815b00da0d7a36cc3c7007e369a360c67d0a5d10de076808d02ee1b043ed435986b227a421b46d18012061a360c4ff03391aee2fa8bfa8d73036c62c46af836e022a291c1b718bd08563908407048a269c3d7802f042a148a017c721080e09144d387af0a4600bc1b742b7846a0ada1d3c3a708b20dc41b9837507c21d9a12bc49f04ad1ab61ce818b0e460dd44de46ab808e022a354c77d0d8512661dd849907711a162aa8c74830f04c40c346818e7e1c44259467d888212da338c461128119be1af821d0875041e0048721048a269c2038107016504ce099843c8ae7001c00483f9065e0edc28f85290ae60f7a0c3ca1b07f60dbc0c383728c8b1564322439d80920e72336c443087519161df86448cd7036464b43a188be0e82330c0db18b5195e06d8cc8874314bc38d873d0a1a10f41d086648c9b325c06b8cb88b4f169c625453d8c96192429e44c79b0e131a322c049093e1dec320c43f124d15161e3854501d518e621f844b18dd01b6342806c8c670444319463781b232620cfc4ff033d18d61f089e68c670dd401c46318896174a317c43f1415174e02081b70516174a314c0d901b6321a311c041000515c61bd857082e700cc0b980388b7711042dd461f898e164c38984951b1e2abc1dc461d887e254230dc0410cc5186606d8cba8c2f13cc256460d88960a2c17545fd931e07022fac0450cc917c61de87fb06cd176e1bd871d0e220d9c40889cc8b9f07ac0e0421584e2085204fc177013d172e0fc87ae8b7710fc64145a781ae31622d1c4a10aae368a04fc6870d42027a2cbc71d0e7e0c7a04fc09f110e03da2c9c45f1b5a131a07cc009019636540ae80ad0b260c9c27a80f9033d08560f081e50582) (ReplayFast.packedGroup 6 0x1042de844d17d6153c2c2820f04450d6664b8641070d0ce604c844101b603640698009067205ec22f80910f3e0f841de83b503021ff4277846d09590606265818082f706dc220864519462ae439a8d8f06ba0dec0bd43398882002419c8359082b02441f0848086b31104651851519390ce6220800909020f84200809119461bb460340998882036c069809901620d640ce8da308820c143ff419d9a5204de2af8d1a826734a42ad8d228133067406c80d308e202646948c951a4e348c25084610c5a202440684f30c75026606980d908e206741cb844101b60024240809902663254230879f08720ef439a8da10772363c27884ad06ba12d419c84cf09a2105409b419d8012120420080db01b20ff40ce844101a60a14182812b183220bc39f8ab91a51100e22f849d07c636ba1d2c7ff101211b426043598942127c6b042b788ba0f8c3b2425587c61b820c0c255089d04de3fe8a1711d236640ad856507921cbc3d481370bfe181c50c80c5139d04ce6b3855b1ad104c626784ac825b04cc33140f380862f7a069c0db0a8a03b40c080d3026204b42208661056e06e40db80f307ee0fec1ac863b060a10dc4038c290c5a309a1acc35919b903ce0038cfd19aa040413c8ba901e634b215bc181026204b433080d30e6620bc15b83fb1852169c61142b7873a1b02096c13101a6060406d854518da31d463d86d1025a156c2508bfb18f20c1428384370c8504c6069818101b6151407680090e8202c469b8c6d094219843998403080e306c0ce81770fba20ba069c18101b61ae465c84410cc204c41fb8cc1198e156c662863b060a034c3604181856e0e940c0874b0beb15742af8d5883030e9415b8c750aba060463b43a5856e0e5c1d286610e661d2c203852d105e0b9a1d2c39701b602c424f854518f6157c63c83050a0e1ffc33842b781b6151400386b915a6110433082b7198215742fa8cbd0dca32d432983a5196517d622080070d8206e40db8cb5196604040798b96856f036c2038cc71826157c02382b6811304bc1e9822901122b9a2e3c4f90c750e4e220811307250fb624f873f0e562844441402f880e1c84122802f06de12141f683948a8b03642fa85c7193a156c2a245c78bea171c314850b0882036c06c8c9d192e151409684a107ee18ec6508c9f060a18b440381d48c8b06e464645f58012036406d8741192e171e06c850b0c8217d42e346418abe328a2fac3e10cc1171e37886288b6b16f42a7413388c21a9439e81328b4f156c360409f8ab6027a10ac2150b4716f42ba4481888212041db457388820fec50d848187760ef424a848086b3001c58d8d050ca604041ac8d448a6300fc5ee450f888231d2240c76f07b1098e08980f481f7098c184820d01f612020bdcabb02f51396685855b1a0913562ad8bb68967350c2ad8d3c896334ac1f8c55f1a850e9e2678580873b34dc2ad8d3085bb1c7c6a942b782b220f2159c43f0d01095e1f883f701fe0f3c25283b8831710fc259418183020dd40c541d5887e368a0c0c43f149219020bdc0071936194c64541798ab6328a0b1c70f0179056624e83e1133502662208098826300243a0406d82b205e4098853102c605640bc8131072e01b40db80090b2a20bc381413182b2058c098806d036e110433086c107f6155412b417980da06ec2b1857282b30564695817902b2058c098806d036e110436085a302f505e60ac816300da06dc0c08d6d0aae05e20c0c163026201b40db85630cc21ccc20386c1105e0b720acc15902c505ee2aa8d6e82c718640b181310cc20fe403681b702f5058e30c81310cc2058c203806d036e04c40bdc6db0d81058e0b180db1971058e0b180db182504c663780090d72049c09887410d0a01b40db86d10bea09dc04c413182621ae20b1c3bf0ab201b40db86aa82b31abc03641338266260209ac04502ee041c6da41318d5a31b2096c0090961026600482b2811f26044bb8099000501b60c0806d011e333a095c7db0fe204d409587ff14ee1f4a083c6a301ed034e3168806813f366435f8150811f034c083808f088201b4098866107c20fec60a804519c62ae439b87351b1e0d741ba837108b2027c27240d380da0ada047cc5f00db04c40c08107025a0564220806d011e049c2b180070cc21ccc1f883fb07f203646828c1701a62934646882f02ee34042da874881a7049c0038009191a20bc21b8be3155a113c26984d501a504b6083818102620564633808f800e0404093800901b209e43a086d103aa0fc41fb819d02c61104399812d1936023c60f8d4b02ee10dc2508aad089e132c3ee412d8882158c00481270e820fc42e3817b06b216d43a48801155a113c26a84cb0fae04b44074359993a03cc5d8417b8e66023c3a68c9c82c709e46388127000e040413c81d507c21b4400480d90e82158c0b18c7518962fec2da81770e91058e003810118ea058c11a81e103ce05ea0eac009138a14a4196415981b632d413c80db01b21ae422080070202321c5cb8cbd01e7075450480bc811f0d645d686a70d3a19ec22080070012044c00180e901ce0a240ac81cf03ce25bc00e837500b60dc422c879f01e60ef404780d317ad0d6634e84410e9a2ec40eac0070de5058628d8513085212b41da41318302041c326813103aa15641df83590b4e1104452870b0e1a))))) (q (q (q (ReplayFast.packedGroup 6 0x4ae00d8d5b193e2ecc08986f0820b1cc40f180c98036047c156812b020a32840648c9f1936110c0e4c5ed060a200a082c2ad0546006c08f80c9020a1164230845f1a92356c6938443039204745da8113060a1f220e4c373019209e409581f9159e0c143cc8534820b072413c8297023e09b421c87370e6a1a846c780f502222064082426d8036110408f41c981920a5c00d811f03920e4c5d941c98036047c22184390e6e1a8407a8113176a09b45d640c984f204ac15682a90546006c08f87bf022e07ec3e0811d0a9a10bc0e48399039603241828225145628540a9824505fe1b9c221870b100509e615682970036047c0db8ce11916118413c8cd919be110c21c87370d4203d40898b9d061211c418287fc84f306dc14b8ce1023e0ab4645846119be09b600d811f08861aa2095c2ad052e006c08f81b70bd604ac6708c8b08c2179c3c4873d088210e2095c01b055a031c15482a3023e1efc07185f70bf2045c0fd85190a421444246848f04f2153c0e483990396073c2d0826d044a09bc00283df0b92285414083b7048a12a437381a30dca055c22187fd0256118464341c985520a8c3df82930391006e08f87bf0372148c633872705220a4c20c872f05520ab407180a51896031c63c85f903ea1184295848f0fc61fdc3e5801b16fd1cbe20c85230e4e0a440dc8c67131617da0e4c6ab014a0724507441998f21c9c13d852318ee06e4633811f0a0e0c1440187eb0bda177c2ee8c710ffa201c0fd84f90c7610640ef47278372319c291811f0f7e1c9c63c872f0e660aa41568c4b08c231dc18285070732200c3ba8bdb0bda0f1c6388c7303f608940e547338e661cbc63c811f0a5a0a1c63d82cf18ee0c1428388030fca1fac2e885df0bba10e46e4860e8e67024408f472f98f217ac39381b918ce148c397873183f617da397c1b918ce047c0f186af052e312c23085e70f121cf4395c50708711c9e0dc8c670a461c8e151871783ee078a385c8050ba21f920c6c11f036e14b421f881d031a0ef430a858719b51c0e36881e5064e02922b7c7bf050e0bcc2b781e48def044c1c087c48de723fc0e846f18f861f3c2ee87d08ddb044c3e446eb891e2792373cc9f17ea30945d9888b18ed180e2f685dd18e22eb43018c9a8dcb309c5da87b917ed05de6138cc502ee328229ac8030fc214d440046db8f7e0294368c1e304ca0792360c1fd047a07822b7c31b014914e60db8cd319c2322c66f8cd908ca17b4405452b801e07e414982910f7e00cc2d781a903c112fe19481e4823f06dc66b81b919fe047c0fc8bab03f634e40f38c6f1a7e2bac6a0411f897e06e467f83050fc214ac357811e8a5734fc25f81b719ae06e467f81171a7235042f681e310060a8c2fb411f993231bc0db8cd7037233fc5d581130f92031c08f880309221f043fa85391a71136e26d83010c4d12fe3b68c6e886709c406a4417867a0cec14a43c985f6189a1cfc051001506a6190852a81a310cc068416d888206a2038c2fd00e205b212dc1eb036e0dec56286f70ade0d9c18a87131b0612fc36281c105c6213c030825b073e1d4a12dc41704b60f2439886e7043515be562856f0ded1ae61218a028d5f0ab40f146ad83da2baa223c0d9088d180e08987d08a2b145407b42758fe2180c403419f8156067c05740d184ea0342070c67703d2038401046ab864209a405245a183f6072c1378a1503c6169419082251339149e27c8091023218fc293863b067a1aac2378109024a2b5c2d089fc8d571214243854b0b420dba342ccb509321d8c3428cfc85f306dc17c468587822f8a337c03d047119ae200823885d30f1c1744661807e2f8232bc37d0b250a7e027829e873300441cc41618846058212bc05704ad051632581448c9b00344af449980ae32d214fc29f094e1262314c03f18490a7e24c84a5053d181e01f8bfa83e300f40f8402f8aea1ebc01785cd84e617322ffcc61001e2e022f8c045182d169e106838b0aa115962178a2a8a8b10bc242839086132b5c184838b040a13dc2a8848708dd145635087370879142e10684e1801e073a26ec73f0e2219ba226c5bd0892113403382470ff209940e5418780aa061a260c45d09821202268c5bd0a95132e38d85f08113001c0048088856f157415b44c187c22b82236c61308d912d639f8711087e19ba236c2170b0d113e18289b4886f0a2c4d5441586f6187a1dac4df1a590e961bd81eb0e2d06ae2f383750bd615420d4c1a90356039a1ccc1cf03a207dc10f408f8d4e19a404743398aa209cc2e4420f88ba10e20bdc401089103e624a812e81a7100424040998aae3482048c0910d7202440bd809901a631b463d849f0abe164c1c3837b06fa06e42918c71041e2dfa069c0910d72034c0bd845f012231ec2508ae30b26205439f8da106ea0dec1be83e118e22dfc19c80091b6a20bc0208bfb07760edc07c8bda867306e4291820f822e319a0bdc0910a15034e048809981a631aa048c20f02f6026422080db01b2034c314845f01221e7c0588cb9198e12741cc83a51b45083e0bd84410012105404c862882f7026406d80d3196d026606c80990672083c06d80b108820364069817b08be0e942508359893e34da107c44106b2117c26f85691416024426e879f128213846968ba90e7e0f841ba8d37077a0e7458480030e3e) (q (ReplayFast.packedGroup 6 0xef40da81af0136002405680c7950200045348171148d026e09c800506a20d2401c822d038e08c42be809b036a06bc056851706a20d040f0824d0c7e16a204dc1b5035e04e400280ad06a20d2401c822d038e08c42be8525069a026c2fc854c81370d0403380ef06920d4401c82310afa15fc2b1851f0a520f6c292834d072a17ec1b780c7013504e628f852900720f6c1a48341001638341d8811f85b2005a04dc34d06a2084c04d811e82570ef40824121829e0b6204dc34100ce026c53f8a8f03da28f204dc1b5035e026a08fc1b5035e06c40d9895910b623ec454895d12b620b44a1864b04c20af426482ed083e0c4c0c2814509c613ac36e83ad12a5041600089ae81df00e428f852907b60d441a4822d108204141de80ee820b06d40d78351068200f41a182e50156100412440ef80020d441a4822d035a003c0da81b30069027600b85250a2e06bc1a485290682027206ec0010cc503260008da680e70d341a4835106822c0c5238abb0ad22a8a01cc07300fe00e2063caef14a60df4598409b920a031c419809b1051031e0da81af051902862928517035e0d24294851f068212a400b809d850a05a416c40398016006e0488b0e803302f43468946800306e408f801b018e000414b8019054a0b0c162864500723424050846107262e7a00cc001037206dc0638ccf0036047c13d8d0708860c1404e80c90fca142c00c834b13ca049440181770ba2136c40240c98036047c0dc80c7088234240008cfb007211740a187fc813b06e40638d011a1217dc04e4019818e191400d81b9173e047437640018036047c2208001037206dc0638ccf023e00641828091050e0a444b580c88033006414283050193031c0dc8d09023e1fac3fe85e108c2201c3228119021d006600085eb037206dc0638ccf023e116421c87370e6a1e0c3a280191a0e342c4b58d090baa0d1416582cd0bc6073c300830500221ffc0b78176803306e406382890bae341a000c0010036047c0dc80c7088234240db8ccf060a02743f588031a0217742ef88070ffa122429381f28003047c0dc80c70122006c2208d09000200e40508b9f00321914086810908b20c741958439050e341c1828d0b0e6a0a2413a8745145902860dc80c7036e333c04e85a71a01027600d811f0372031c22081c91a0d00e600d811f0372031c2208d09036e333c67d845d08721cdc6c188bf06d22e7c1ba837b001e340410680388003006c08f81b9018e110468481b7199e1efc0008cfb08ba10e439b8d83117e0da45cf837506f6003c680850b041a045414882930076087c11281648003047c0dc80c70122006c2208d09036e333c3df80010c8a118421c87351b1e0d741ba8019173e003c01c8209040e375c14986f3050d00660dc80c70036047c2208d0908c210e439a8d8f06ba0dd40db8ccf0dee044c680809d0f95000608f81b9018e024400d84411a1206dc667810d0212116423481750eea10e439b87350d0e16646c7835d06ea00645cf80bd0002340404ec5270de100660dc81b7018e333c0078d8d006a1a1405081270341000600d811f08820d741ba81b9018e000429680bd003234042a5836f0b660f8404e86fd1a1618b42cd40c7818e06dc082812b1916337c064801b07ea2e740898ce103c60b2c10182c90f9e17b466c40c7836e04140958c8b023e006c66f84430192037414480c708b210e439a86970e8a1c545ce845719b2251c67040c7836e041467080dd0512031c0db81050256322c08f801b19be110c064846108721f2c39a81130e8a2e744a3845719b1037606381b7020a04ac64580c901de04e406e40c782560414064811d00d2031c090845709220dc429c413981921efc06d82870da20b5c05240dd836e338c08f801b19be110c6598ab909421ce435980dd030220fc0bb40ef823e024409d40dd803600043f687cd0fce03bc06e813882770d1c08f801b036e041466f844301920a1c2b782d519c605dc659818109421f543e680dd0fcd04ae08280c9023e1efc0db800101b204ac084810d02ea116409f8149050e0b3c671870302760b546594149823e006c0db8cdf0886116421c87350e8a0a2414a85d905de0bec17b8ce30c2a046466d82750b0e120c2698450827f0afc0db8105134233641a2833d023e006c66f844301920364095810d08b210e439a874502121abc1438ce105960b6408c85ed128e04fc3ec86f0825704ac16486ae8257044406c811f036e041466f80c90f7e04ac35782870da20b3c67181e50636029447f82f505aa32cc250818c8257047c00d81b719be110c144829501d20bbc34d86970efe1cd467185d90bae10e421d860919c2177c3f441058192006c08f83050e2e04140958441019216bc14980c90e2e1efc0a4870301b2032453186908293200c0648717023a1f240a480c90e2e0a4c36d414981921fac0a485dd097e201a0a4c01b1942044c5da412b860a09b43f280c90e2e041440187eb02560a1c0f181f903ea1efc2b781e502ee0c6c0928489014a1ff417a85df100a17446ad412b8192078c0fc81f50e2e0c1400d811f0f7e03640a4811d025602941cc82fd02ee110c64f8bb3034e21dc5fa417780361f243f280dd0fa504ae064871703c607e400d80d9023a079406d81fb020a0c1408f832904820c9c09584430fd6200c3ed860302ed) (ReplayFast.packedGroup 6 0x83407d806f006f0e2c01b422f893a06820f6c71f0eb60b72015c1ed0a81005e00b802a8353005c0d44225802e1aaa111c01708a5087e00b829e837b005c1eb41b5802e194a0d9c01704ad06c600b832c835f005c1974199802e088a0bfc017043d05a600b817e82b3005c112411f802e23fa07fc01701fd029600b80a4820b1e243af85ed020a1634539853b03ce0dd40f18371052e116436141058bda1e243af8add0bca116414b837103c60dd415d40e580aa12ba040c053033229ba02ec35f0073363c0a14035801a372a016c3e51bdd006e0a0850c802f00d400b805700720ef40d781b101b6053c01683ad00360204082837500b9006e01c801b069214a428f83df01ca189c2c185bd002e06bc0d8803500ae036c0a7802d05b1039601a8039035e06c400b805701b6053c1d6802d077a039408ac34d06dd039601c83bd020a03240728441169a0dec59640e595560dec55240df8d320392050c00f022900d6584811f006a00b424a8039077a02841d4855f164d028608f8035005a056201ac0390a4a145c0da81af036214a428f83db006a05a40038de0810f155409d40738aae04ea01cc039024e005a01cc0a1036606d40d781b106920d4406f8ad301b6015c5348b0f029e021c01c808100e600b4117825905b1037e05081b50362037c53440a180b20cf458481bd164e2c3c24e80a0867b0cf40d781b1002e036c02b8b0f029e125401682d9076e0fe41408b0285b32c9c58d855b0359005e1a4834105b2005a1b1c05514490d56230812883030df442740a1964e06045344017802e145c0d781b10a3e12b425480db01410d4e2af83aa8503117c094418196120f042af8180810300340408280869b0dd4082434580061c42040c01b010100e600880388687174443e433d83662aea19bc6c506210cd633b8170865701142508128863b1104535431383d20702142c24903ad0a060da81b1001a020a0e2c441019106ce06c81c5002e06bc0d98281021109f638c86bf0d85092606e86d4848f125409441c581b206bc0d9810b08b20712109cda102890716016849502522c3a0a0cd83027100e60da81b1010200e40414129816a10f2078c2470b61037e01a8086818f07a40eb40b580061cfa050c057029902760018462806b00d428b81af0362147c08f84a901b6014c0a74035862600d442082170a4a145c1a485290a3e0d440a0809d08de0dcc2068337002e0284118812903ca01942d28581077a031a04ec0350282071404e8a7915822af456183e50d6a048204ec313006a0504292851708e614a420588410362027405a80f1149e28f45288a3f07ca204c47280df15c103c605a81c501e22a9c53a83e5024103c605a811310262a0205ac45f08ca2d5204eca4b150a2ce45528b2d02261184409406788ca048201ac0671606019c1428009000a06cc0da809d006602d401a837503ce03c45618aff00ee2d52078c09d050a00140d981b500ce002405a803506ea00f41288aba816b149428b81af03660c7204ec0b5013a0a1400283130a2e147c0e784a904fa005a04ec313050a019c28b834d069214a41a88213066e027408f823100a6102c22640b5850a019c19a800901e202d457b40f1807a0cd41a883410492145c2948409035e06cc5848b1b16062aec1f2832b10c2241c0788120816b06bc0d9810902160a5c22c8b1b016a2c0a19ac1b5035e145c294840906a20d04124881a863b11ac0854285835e06c41428337029e047a142c5170a3e0a1419a416f86ce000c38e41598e4a05ba033c11f035e06cc06d8067063a06f4094833d0212014c3b88a8914ea2a641738a8d02b22a4a18ec3130022362c540415988860562033c0db035e06cc03381090253145c28f84a90502005a033c341011a019c0e280db063a149428b81b503662c6c31f812909ce16ac2d9833d08de00141b8865b162a0dd401981e7068504a61a483510462013c09443438a7e03743af433d8a2e06bc0d8851f0952053a18ec33d063a014c08fc3410692145c28f84ab023d0c7618e8a80867b0c741a883410b1609240da81af01562a0218ec5170a52162c046840d0ee2145c294858b011a10341a88341049206bc0d980d902120a5c0858459066e0c7419e8d9f15fa2bfc24e8b00867b1b4c35f8b2302a22c9a19bc5170a3e12a219ac4a9002d0cae1a6834906a20d0411b8dd6863b06d40d783550a910c4e1a88349014208b203fc07f1c15000600086d6861300041b142ed80022aa2172c00106a5023e000808e85c30004311409f8002027a096c00102590b46000861a8597000416842c380020e1a15ec0010ce1075600081d4854b00043214135800204d2146c0010db109e600083a084eb0004559426d8002258a130c001105d094600084c6840f000427641f380020cd20e4c001066d06e6000838e830700040c140958002025205dc001017506de00082e0835b0004332417d800205f20d3c0011b4506860008d80831b00044a04185800209420c0c0010cbd022e000808a82ef000447a4171800219520b7c0011b2505960008db4829300042ca4145800236620a1c0010ea104fe000875482770004297413980021d4a001c001000504860008d8881df0df4082409b800205c200dc1af03620d24294851f068200e41ed809b075a0ebc00b801b0241026e0778039042e))) (q (ReplayFast.packedGroup 6 0x13f601e81ac89df1d1c09c44e787c6006a257c0b513bd0e6e023839a894b0a2446387f889370d141ae448d88ba04a2109c55f0425106e22081b6877f0f0402187048747116420d421388ba084a016c3bf00590b9621f81b785ca06dc06483a31039052e14e814a890b07a40a5430f88ba0c3a192c4e7064a1122123c24702a111e621f830888df07840f18235052e061443a809e88d3117445f440d8b6a1bac05c43d1807a208a068c45d06fe1af44ab40a388860a2c18884eb0bfa1b242ef83d080df118414e82631b8a290201bc00f041a2b5c03789fd006e028c06843f9902e28a451743f389ae0f6a1e5c3c700b90ece1be80c0876300e42c7439588ca024c3278262868f07ec2a685450f810cee517859d03810cce1c685c30aa50c9e0a088be85ef01b400542f192f60f8c34942cd89a20d242f5862a855721d40944271813234a2137c4fd0c7503566dd81d8804b09c42168075004a0352133c263081a25ba123c7890d4a098a118c0311a39088e02b8223045b015c0d983b684470f3c1e584af0445086602a83f2841305641cc82c481fb03f402985b9015a099c23c41af8ada050a0b9c2631b52261a0a9c057094a0eea095c48118cd03c65b8803f16d100c60a983f900620ccc24d836f06ea00f4078812b0765054e02b81ae822b10f46d4826281e3116412340df983a098465d403187f2045416683f9091a06bc028805707620dbc19984ef090a12b428d84cf01e2054c13783950b02170401881cf02e60a240888c1d17da32ec637815b01be138a018c0f102a606bc02b833309de12b426783b10b0e089c2c085c10a360fe41b7848504de0e54234848d041200c4052846f064e0aac2d887bd0211054e07881af07f20dbc02882cd0462054c0e6c5470b99054e0e6898d02a503c60d783f906de0dd402880f1043216cc11842198a76335c69d8bed04320f1c29c40f1835e014402b833309de12b426783b101e208c42e0822d0b0d03c60d78057066613bc25684cf0762161c19984ef07f20dbc2428469091a0bdc178834706760a1c23782ad01e1086610c8bec8a7734ec2ab8d428a73150c1ad423187f216b411885a881e318fc078411587760ecc01e83bd022903fe1e783cb01fd14de14e8a41144617a2243c44b00b911a600481ae81070dbc1b9846901050b3600281ae84df0fe422483490b7a08c619483f909920dca0a9c153046209bc2d642c583ea07dc052404d81960132071c0e3058a0ea41b8419b8bf20b34243810c816701541b180e5080213342dc80b3033612b229ac45d0eb114be23281828a5b0dec1a0452b89ee02b2294c43f057909f613e89668a4f10fc23083a08a4b157c5f5452388ba04ec39e8ae28a3f117422183a08a330f94370447788ba165a222c44506f20d72218c6470c921752006c00d073d0da6230847686370c6c1b4433f80a602ca013c027086203520cfc33f033d145e1e983628a1b0e044dc44fb87d61b7a27cc61107720f3c07f44f18122335a276c4e902390cd619a8020833f09c40cf44eb862220dc4c344e9859227e2271c03f02c9136e2c8866c87db127c33641f383e60fb2109c49d0425118e00483730dfe118a19cc3390a9513662f585528647002408641038646040a040c5130101057e2e5815e84d70b1c13542b5856a0eaa100c0d704010406007810089ab101c1b743ab899a0eaa269c4cf00c9132e51381e0864f0c9c19081088427084c21e44c989ee13e42d444c79b9a16da25fc44106110b6616c84bf1a1e117c68b44bf88c21194686426b84d6378a257c4cd09de03fa255c3eb0ab605041b54493932204ea246c055035d11b6387873d0315107620e846d0cba1daa241c37b04ea132c09d408980a20044044800a85770dfc15d44738b1e2d4c18842bf855a1b4415f80a488c702b427480ae88a331342288c5688a7114c62a84411959114e21f844b18a10ad628885190569114622e8c50889b05040494433890a121c26844298516251c0f5857b0f01109e02181ac88470dec3e3442186f60c7220fc4d517610e3e1c78946883b110c14586728833108c21880ac810f021c1f589a287e70fcc1db416d82da2c32117c55f045d0e6e2af83e5045d05b654f844102da1a64386835f02ca00f41de816d0d2e1cd434e8441029210ec1cd849507722c1a206c6770d3d102e21f82ca802f078c0e781e1002e0732204c24114050fd62dc86350d1102a627a83f5095a02c402a80a9099a0eda1fac4f514f50f5e02a8536875f156c09d43ad8a4214641ed43ab89e2108407f43a9891e17e21d0c0b508710bce0ab814f05e613620ebc5ed0cb204e200fc01f03ad0e6657681d0855f280c157832702110e4e2af8d5c843f0d2c10f43678e361c3c1b3881106b50e3e3a28142803f025c00f438b86760d1c1264329865218fa1c3c04900822faa1b4c2f501490d462348372810710a407f404d801a013404282fd01050b3624982cd0bf10d3611b8c28857f0794193833b057e078c084810f09120a540fc8124823f07440e78287083a047a00bc321002d0d262de85a88683050450e433d884e10ca197c48f084603fa196c19102110b7627d846a85b3323c649845d19210aee0a08366853f0df40704259906a33cc2258c6284af18e42838d3e8403064408541fd8ab619d2050c1fd04020292037c00d0142) (q (ReplayFast.packedGroup 6 0x3dc0ba814f029a125447982fd0b2610f42c383750e6e0ef42a887830bd6179c3cf8c8480ff13a401d807f13260f7c097407f940e13a40ff80550026252422b8241052e0a8c0b480a500fa117c2cb86a701ee05d40a7814d092a23cc17e843d0b0e0ef41a9407d82f2144a01dc4e9140e00942a784b300fa35d465584650076124c108837d178501f6503802505ae00ec50384e9004a12cc1088c99027201f46c18c7f02a62e1203eca07004a12cc0a481390d4e1b346c18d410422281c02a84650dbe0f840cb84d9052e1b440f181e704060eec1db81c1014a0f9c03e807f05120b5418144d984c6027c5e3403b940e009416b84b309d2004c4a4820508ae00ec14b8a951932172c26c8c7e8b9713646b9860d1aed136609c8d8308ca024c26c85428a9f13a450380250a9e15e622885cb196212fc62944518e9e3532193c5790b962df422883268af315e42e5c45f00aa0c5e09d801b0e7a0c5a2bcc1431b1e12fc2bc8b948a9f1bec274851382761cf428945158b96153a289c2570612282c65044e9855a115c223402580aa1004122802506c510b66d883ef990a2f3c2b48cb087bf0f8424a838d902a114c216415386fa024a067c15307be0eda01dc521071a033c1f7803a88770c44637442d88761cf40bc813a87d3117439d43538e6a363c12b835e854b156c66340ad80aa02b405483ba83132e4465683b118a102be22f8514804b02bc01281e082af05642c2414f82ae06240a74237846e12b20b0c161072108de02a851307fe29ba0c6c58b031908ce1308232831b335c1a982a50c56193c62f8ce3182a333c11b8ce1088217740c64353885a13a2152c62b0c9e0a941cb86550cb2036c18c8ce3182a3384645804707d211841a94655854a0e5c315864f0caa19660f9854a8cab0a94315864919c6322c2a98ce08c9324f406d8447055a064432481e2854b13c432a84e90c560c646718ce11966322c25082a48cab13a406d83190c56317c6708c8b082f110415e4319855a1e6c5458319082e0a1a274c64f030e3352265c0db1c1900ce01984e9014909ce2658273136d194e0d981b08c9f0b5c66946018c0216e21e6c367075d08661e682188c9b10fc1e542d789e20b5a325c023015517de1be85f6805300a408642d799ba335c16b8c8b08be18ac2dbc2ed19bd14ae102864c85af335c16b842d8836317a16bccd5085a00345f0862b18be110416b85b68873064408d412187d6048216bce0d00ae0d84670845d08721cdc6c187830c3630540c8811b052e0b5c671411b8212043c08d80230a5611aa324c029021110b666b862b173a0df41a08ce0875710b41d58756888f0ab40c88689088e298a16bc45d02a10a5606d89a1055a191c0f286d10716093414a82d7050d191e06d89a1055a064453186888b6f16dc659461b87d6299a12cc61b04b23394673855b0b410f46220831506ba0f8438883d1090119161bd8441017d190e01f851e84b3335c66c825906f624fc22e8ce08c7f01040b2463b8a3e317a31ac55719b518ae671855b19b9188e2c585a081a7015406946098c12336230dccd719b2334c304cc5f06f6180e22080388c0329b43ab45fd86fa00e22fdc0ff076d17de1b3813a8bdb0dfc04e45e98d3a1c522f2c55f176d0d5624e83548bc71c8426a844110751786220851a87e716f41f983568b37010c09e4215896206b20e6c215039907161e081c48597110416541bd887e166a026c1bd0099171e69a804317ed14960218be2820f041c0b2419f847a067c0f044498a4a2fe2045c04301150dce2248329069109be2e3826f06e50d1e1a38d2c8b83170466a45df872634ca2eec459109206122ecc00f1c19175e01f8bde8bab00fc5f143f387e6160a1c1c2370ab60e0a2e8c55b185117362ad813c8b970ea42a641fd853a07f22e4c045183501a62748068807300e41ae45c38abe357a0b1c163027517062af8ce2884b010c0238bd2883b08d40c243478abe352a07dc55f1a1500de07d800f006e002a15fc117068d099606c82be823f1c8c08f419f84ca067a20cc4250d1d03ce02480f287c7110c20e401d822600721edc5bf07b503f620c80fc83430f8c24f8049034103f60c880fc85bb10cc16e45b785c205222cdc0030d0102162cd80848b63011c6954559807e2faa29ac6e90de905060a0853480bf017c206424984922902016c559005916b635f82cc8b57287c0b845a7996e00c466045a583d22a1a281c23906fa140a0b7c81102dd1686669803119b90c7e39e871b08ba0c7a2cec37d06cd13661ba84d881ab0a7423280d48b370dd410b88850c990e7e048839e8b3317bc3844595892a0f846d844c1888213022b3cbd5078e30e200fc1e90ace0df400f4591887e083a2aec4650ab91636048800c83171c440c5457f808201145e9457d8882000c26e40b5816a10ea2bdc1e9049226622bacd1d006234f22aec29d0269139e2ae84e681c30df42b380e10e2509e62af827886ab011c1aa456f88be12aa2b6c5bd0b0515564d6813a82ef11940bb44af808e12ba0ffc23d03fd0aae02382ab03410e8e117813b07c21cf41d183728aa7127415241cd89aa15d40e687ae81170f04045454b997632e420d8c588a9311b409d454787c20dd4166454586fa1132032c065050d150e3c781388a730ab422b44af887e12ba28dc4b70275) (ReplayFast.packedGroup 6 0x5be09d816f02890aae3208c968547170c69a426f9a6614646ae41c18aaa04ec38d81c084cf35245da8d5707d60aea12ac03f17ed091e27e811a847717945d441a389ea068a115c05f064908562d88214843313ac6364203807e2fa20f9c0d90631073666b863b19bd072631a8ce2838334c469a861b1a5506ae5f8855717f1068660d8c290426309a0cfc057001a0bca0cdc5d1184506661128514832f2fcc2c68d3c8313011465d41798afe304a0b9c57f0bad05be38d86bf08ba299c2a38a1c82d3357c2ab8d5082cf2fe42ad8bf282c300fc019415d868a205a03cc3570b0208ac03c4153864a07920a3c34b0ca504c624e855f055502de01f80b6824f08142068456816f02dc2d54115808a06f2082c03f0379040e082813a819b06342d040cb807e2fb2058c179193902be6af855b1aad02ae6ae855b1aa900960558024815b12f41db40698df61142033c49507c5013626d8c6a80670df40b780ee802702bc0098067039a036406d8d4318de18640c38d2b094601b469d81871a5602c469e8d43096609bc6a0862d075e02b41df8bed0012067c00380cb1476118c0198405009a0e241b8806902b9019e05780130012033412289a701560a5c68e8d2b0c3218dc6a0804900cd033605780130966347469e86371a863504232844d0306027c1be8d39052e115c5d540af8122004a055c245134e039420086b7028e24040814025804a281a050c9cb1a3d02562fa839c806702840194013812a31bc00981cd012a12cc66b8d43015634f2056cc99175613b4089888081573504237814903ce1b341888d3e812b004c0e68187015e152c0568013030e02bc2a581cd01560e7469b84a1012a34ca057c013030e073432480af18f231b463d8c4b0bea154a057c0130c92073405782cb0bea357c20b8ca2815f19240c3839d192e105c69a40ad98da02ae2fa81f280ff0a2c38a403b831a3372009c03b1a3a00ec0098d1b008731ac1658d288077010c009803b0962152c1618d2a8077010c009854b007601fc12289a7129202b405581c9015d02b669a8c6d0c8a34b203fc0ad1a6a34dc1ce85228077004c021854b00fe127c05689a7052e02ac5da8c79007602be1568ca0815b17d405581a11aad02ae24f8049091901fe69a8d3719722ea422e8ae30e6e360c2344043815601fc009811508e202b469584b11a823264232813d030611340218d3906ea14ac5f640ad824e02340e980ad0b1609144d387af098a252436081690552028416d8257060a02bc066845f139e265c183823b0a6a0b4a066cca10c820c22057c131076a31b2056c0ad02a60e7469a84bf18d902ae06687af03ce269c14b8013088e02ac6a08c6f17563264232837d04cd02ae4d382a9052e09143d7805302c2059c0b9849d015602ba0b9c45f052e31ec5db81731ab9059e22f829718da2ea40b98d3282c3111c64b841b18950336009844708e203342598d2b1a8234f46378d4317563264232862d048e221c17840cd815a03340a9c1070806106c63a4107883631ea066c0ad08be34c469a8d3718da2ea4316824702260a5c27681e510fe090431e40ad992e328465182551939019e232806712e6041a055c175067e02ac19e80cd015905461bf8492826332946278645194d04560298447055a10e449e40ad854605a4052816702aa053424a8175015d01fe66b82d70026338c66a85c10c12127462f89a7052e09144a48b9d0076191c645403b88be0452009c03b002634745038025026634a465b807d98d6128404a8d2480eb110455c4013940e009403a8d3d00ea004c02a8d391a860dec1e64075940e009400980751aae11746a2842118e901d6503802505ae004c03e80750ab6357a03ec45d0406117401d807d0a46070203ec45d197a108462c407598f206ac6a44013807601d40098d1d140e009403e89a1081201fc097899307a606641ff81310b0d01fe4d08211140e009402a82ad00fe066c10c8338802701d468e8a07004a004c03a853900fb349c0998197192901d601d8a07004a058403e821102a612cc03a8cab178615146ba40759932281c01284b3027235046c1821100aa281c36f83e102a20a5c0f283b700ea02b20a8c4650f061a840c481511901054e01d816100fa0844503802502a604bc4c9849507c20e342164153940e00942bc86fb064d01f6503802500fa12cc0a9407d940e009402a807d193a117c0c78d5480fb01f422f811b0b2e156c152800300822fe20b0c03b140e009402a89a1055a115c0f2819b0026086403f8339025e264c05483ff159501fe2828160807701fc01d8c951a3a349c5038025057b04cc0cbc509057900ee03f8a07004a015401d819709660b5469c852f1a810b562418ca8832f01fc50380250076065c64e8d4509be31d20cbc07f0076281c01282d700aa065c22f811b0407156c0e0cc7b0842352a0cbc179032e315c65781ab88820be20cbc45d19361084625418988ca136208dc45f062d01fe02a8a07055a064408d8446807713a401d807f140e0094259813b0e361c3c0a9821113260f840c486df18fe2f142c78d7682a704ec38d81450d7e004c64c820508ae0a5c6a0814f88ca06ac049407f940e0094274803b00fe32740a78211132604bc2ca83ee829f281c01281ff00aa004c4a4820508ae09041518169014a0a5c22f85970d4e)))) (q (q (ReplayFast.packedGroup 6 0x5ce0188c9c82df0df45d6415d840630620a9cb690c9a2eca0a3c22915ce16f43fc4141870214344bc89e0826b16d41d480b8826300f400541298a62301a093c43f06f6187418a871107c219bc41141218e5a1c2201dcd251832348401d8be882070a2428540ff8c5a288207cc4ef0a7d03ce11a83f481b30e1c0798cb8819f10942ac8c1a819b01fc0bc40c58a420eaa060c0d7088d02b62928cfc80ff01142eb404980921722009c0130035011e1a28422805b305401685c1008e06b203cc557079500b601680cc808f011c66a403b887e0a32016c02d19ae33840e4845d0b6d00b61b0802d072e096416b803b19c219840e6406787fa16f405c85b5091e0cbc07f83a709f100b62e0807f00f2019c09d87290e7a164401640678b82019c66b402d99d200b4678406785ae05bc033407f99ea33bc1cd8cf880f333b4679851919ed00ee2de83d300f204ba00dc03b0036335a01dc01b182a006c01d8ce080cf05041a0837b19d500ee01d801b19aa338c2578cde8077006c01d807f00ce036c02b80350cc202b203fcb9d08d20df43898d8f102e337a033c45d0036019a01dc01b0c46006c01d406799660cac671404d8ca2037200dc04d183a013400d821480bf01b469d404d80be013400d81a080bf006c026805f00ce30a424e8c07055a30945fd81e303ce136a033cc2b18120ab40f181e7186611b41a78bfc80bf0134613801b009a017c17385531851017e026801b18350136033805f008e0f94026822f1abd019e02f804d1abe04c4693405f809a006c69a404d809a11740be805f009a117400d8067192e0ab40f181e7043209ba033c45d04de15dc2b882ed175234b409381ec80bf013422e801b012a0702026c01b00be019c64a8d1b1a520ab424e81e303ce0134692406780ce011c0de839307463572033c01b00be325c15681e303ce34cc21f8c6d09760c4202fc05f1a360d54694405f80ce152c02f80470262149c6ae405f88c2024403f855900be00d414b8c6d1752078c08981e7049e34ca03fc5271a65019e230804506560d64094405f812200f42ac8e171752098c636401b8036307402f8031003608c403380d918de18dc13f8d4108e2119469f8257060a10da033c01b1a82006c02f823100ce326415681e303ce34fc03f8d3908ae2eac2398c6e80ff0dec19d828b18dd019e00d805f0462019c23280c11a72115c5d5837d00fd0306232808786f601fe12b8e0880cf119414b81351976015c033853b027617dc0c185430e362eac69c85eb0dbe0034102833307c2033a033c29708ca08ac69f827d1a71017e00d8c1d00be006c0f98c9880bf006c0338d411a7a13ec38d805e80cf006c6a08d3f1a7a34742598d43029211bc36681e70875017e1d78d428037019c00d8c2700be309406083b306f6301c1568c1f08ae2dc202fc45f00be01fc624405f88be03e4612401b80ce006c048805f010e10fc0908103198a015c65082ad03c6079c0628d4908ae2ed42398c78818b0dec18a83670be60f843af8289077614fc14380c50b6616a2081c43f008a0574119837b06fa040a090c45d01820ecc1bd81030656063c02b8c87172e14e465e4103976e352c29c8ca2810f356c6ae845d0656330c02b84c118ed017e033845f00be01fe317873f010e000a02fc0670036357403f803d007e356c0488415048e11dc2ab86cd1a9e351c5fa81530b7a129409783d300be0a1c269858080ff0a0425080030e7e282c2208cc300ae11dc63c4067803600c460c801b0062019c64a82ad03c6079c0188d25087e34a41198cb700ae12d4366831118d5019e0188d27006202441788cb700ae019c01f8be9001a2e9c692843f096a1a7403f8c6a81f3149c043c03d031d019e23085090741006e033801b0336309c0d283088037019c00d80871aae330422e8057015a00fc0cb8bb106fa0c7463a40ad88ba000c2cb408784c20114081873f091a0f64642401b80ce006c0488121008a00fc056808708ba2fdc6af8ca1001a156c14a8266810f0fac04384ab1b5e354c07c8bf8815b02b4662412180ce048422e82bc803703b400d8147007e355c0cb82db076635520a3c0030e7e143c50541038942356200dc45f07d6048401e80450036117c0768361012236bc24a83bb077218441de840f0f7613fc0cf82da80370fac152801a815b11743778121010e12540228173025e32fa033c067184e02b40f98c06815b11840cd807d85da3092033c1031a4e040c0338d23192a01f415681e5046a04cc6948d25196e061421f805707c202b203ec13300fa34a2081c067020607cc650410380ce0954179843f028e040c387873d102e0d7c1ba83bd06e20dbc22c83e10d16125416a805707710b5666382d5190d051e0f98c9c82070ebc081813b198e015c6518d4b028e01a2179cd551aba330c316855b00ae327c09f879b0d2a08d42cf83e103610956022811505e5019e0338d2701220be412a800d176a31e422086810d3a1c541458d5a85f3355c15ec5cd1abd019e15e82f9007e019c17e8d5484c7110413186a70d010bf6033843f0d021a740cb8bb100fe31d2033c46105fa11b41b482ed075e0ef4034816718f6019c2b542fd8156105c63b42f98a4e0bce6aa80dd075e3572178c461008a04a429384a11ab90b6e5d88bb70ade2e3216ac2ad083a0792169c2a51981) (q (ReplayFast.packedGroup 6 0x10fc04880b3183208cc2d38057096a000c01f800d17d100d611d812b033a081404a85df0bc60acc17381150006152c01a80ce82570a8c102845d03da0254220842101320d1a08cc41b0409042e14584db0622181416f41038206042c08c8069004a006c080817d0233040c08c8012823b35142ad8d4a823707ec2da80b913de0ea208cc1030232040420f41198236042c08187230112057c01881350231046e085810303f607e420f803102332ed45d68ba717660c2c5d5410b820608ec0808012820713940b68b9f01f6040c0488cfe8207040c68185571a15040e67f803119f6040c60b839715f2162c2b1810b007a014424c8be304c21c4408c823301920d7405a8561078a0f0c1bc84970e01046621f8d06821700342ea857d18cd040e2008cff00aa04aa07dc0fb19f903f60098cce8147081405185de81eb000462f40eb87fa015c25383ba81ab100435b408f88c2023c0a585370e7e182c21e40c38516112c21482b91ac502fe23e83b8816f0e0405b408582921b3414782a1077a0212059c43f00aa19aa04ec1e906fa17ba04cc45d041e02fc570873706ea0f843c182cc810f16f421984c908d501de2328a4100ee0354369837507c216b2040c49d04fd01c65f683c11a55011e6a085751a720dec03b403b84ee159c02e400180020044023839f01010006023803b0102095c043800f00e231ec5ed8c750122156c09d8a0700022fea038c0810076011c182825703a6021c00780f10472059c50385d90496066c00582d301d608cc0ad82891ab20d3445c807103a1021e0438c7b18ea156c0784087810e03c40558167026606cc0cd803f09c6208c6d0818a810f03c40e6841e808f020402380890102011c0288011007612cc69f8d431a7601cc3878257035e0a2404382f71a39021e69f8c6f084606942858d38808f00ec2598d3f18de02040238d1d090e0ef450d8c1d019606b2023cbed007634f42598d430102069409d800f05a2186465d8a0701fa307464c81fd1a8100ee040858b007600440288089008e021c63d821518e6155c08d8d8d1895021e02380810076022412b8031010e34a404c80b2810f011c040803b0112095c02880f1098205a2023c0810076022412b858b1a8615d469f8d3b0a7600e41bd81af034a040c69c403b810200ec04880070b1631bc2ba8bed0c3218dc6a080410c7e0924232829d02ee027435181e701ea18cc5d5403b8102162c023803b018631dc63d8bdb042a042c6398c79023211740438c708217155c32640c38076003c0408a07008e00c42c580c30232095c0858d2517d234a46938c19046600fc2d3852701fa05ca085c3d106f6351c5f78d490c86307a061c0470076003c0408a070062095c08580f08077011c040858b007631dc10a8b7f076631e201dc257008e0204018803b000a030c25a84810802000c0e0815c818734945d9830f1ab500ee04080310076011c12b8131140e030c08e4131810200c4078811d039e04d40f38131174e349c0378c94826307241e8837d17662da45c68bb5172e0104293411d84aa05bc1e840f1834e01740d6849503e100ee0238257010200c408e800509021004078803a823b011c0408031140e00ec0a9810b82d205e40d5825f007e147c138407989960682023c0810b1631bc6a185751a7e2fb412b80791a76042c0078a07183a032c08c80471a710466007820c821735042c5857517560df4299802b1c120f8469c845908ca0d2410c8c990232042a059c05d0662069a054c0c501ca0d8c05984cd015208da061c2190456043416e81088103098c6958c6d0882024469b80810022030c6c58035183608cc65c40c38102004413183051a5631b42208d3701222ea46c58c1b046632e40278763192e044c3838d2d039e04740618063028e079c1c18d30818734cc69b8d2f0c2a21f431280c307ce0bd40aa40d99a660a04695408184c634cc6958081001e036468d826f03790366040800f04c62fac6958d3718da110403c8d2f01b202540988d2d041b08340e78134826311041bd80bf1a69036622083091a6902061318d2b1a6602445d48267012a0a0468d828d0262036404080ce851b208c1594281876634d2133cba91a6634ac63683b10a92346a131c263036f095c0db4263896234fc1318bed04ce00446c586510359098e1318c6e84ff128465c403581b600d213ec29113b5073e148820b039d09be09880db01b1099e161861884c70f042434177853a05da0d7c6150aae06ba075c0eb0c7d09566358d25174e347c3568d26848f032c60e4239812212ca118c37f03ad08be5fc803f185108b63148bf4818b10041b180e5018a18020bdc40101ca05ec1a484f30651086628e84d112c202e207ec0d71c190206002840709aa1c8407e808113e506ce02a857281fb064426a840701f9020e1a5822d03660f3c041421598d600c463a420598f6157c63641f380ae07cc1dd420388020dca0e4c057039207020f9c4a706e507361be83d081d71a6407541c984720f842008533083d07060e081c91756307406580328393110407841c197b62dfc0b08bfa81e3137411c882307c214cc078416f86f605ba0a9c257034a00e41be8153175d06966378bab076234fa0d0c0cd0359067e06781ac832f10bc2a64183887e08ca0b9c173192905f65db8557175d05e66ae85571a9d) (ReplayFast.packedGroup 6 0xf84014858b019a011c000802d006601de2be80e11a3900ce01480330429019e03480130056089c2c340158052014c034801507a602a4033406b996a0b845f1406780a600c40338d1d00d20f4c01080cd077a03bc014406780a601a41e783bd004200a4033806b0f760f841dd8617069101ae0188c19196e34a40c18d2480cf014c03483d3004203341de802901de00c41a28065814200a2029c4b300420b4c029819b008a000c25a80aa80a7008403480290472281c03283bd079e019c27280010c5607a4035813307ae014c256406b80520df42cc835a80cf12cc0098187013604ca032c4b300520edc50d83e1026614cc21f80aa80a70fdc1a8402b91c61ae405282a70055013e014803319f5011e0148cb519f617c4019402b8d720b140f1402180a6019402b8029002a011c027802101d600ac0f381ef03d2340403485bd0b6a1534033848f0bf500ae01582170052014c0df86cb00ca0084018807700ae01ac2ce8c1880d700ac10b802900a606fc3658065004200c402b8015008e013c035859d19f501ae015821700a606fc010806500d201ac041812e80d70194010802b042e014c01481bf0d8e35f436586830cf2360c0188097077a01ac00f8be8812f0194010802b042e014c0df80570772020e24a80310b161b2c39e86c71afa19e46c18029003e34741ec8214804301dc0298029002a011c027802b042e066c272897d0d8e360c33c8d7d0042007c099402180520054023804f09ca014c0f4802b042e25f4363867901460a5c03280d700d2020c08e8021022204342338222804300a41c0802080ef014c0328029002a011c027802b042e01a403b84e501460a5c04b8689014e12241118132814f00a4029802b042e25f43638d8301460a5c07986ce81471694014405380ca011c01680770c5500ae0238065005618ac0148015009e1394259806900a60474041813306fa0f440954053805207a4055802907020fe4057402b808e019402b80d7005201dc016801b0056014c0518d0119fe341c0f780d11a11028e029816d00d200a42c58563006a351c69c83b31a9100ae018802919f6347469280a3087e00ac69340a380a6347a03bc0690052005428b80c480cb011c2e08029002a011c02780fb03d212c405182a280a701a41ab856d09ae16f411587f900c9013e060801a808f013c06b800b00a6011c04a86b900ee238c052806902b200a405382ef05ea072c2c185870ada079c2d983bd068e0e0409089ca814f011c04a806900ee014c35c815911c60294053804f01ae05340aa8195016e055c26684a8816f013c06b8047012a01a403b80530d72056447180a5014e05340ca801102aa16fc49785870c4212a2053c01100d223cc0b5858307b6161a023c053009e01a404480a7016600c40c3819b02ce04ac02384b2816701a4044813317d231ac2c58025183200fc2be8574814f014c0278069011200a404d8bed096600940b08c1c813700a403480890066021c220812b17b6009430340878a0600a2029c04f00d20004014801500a602240438031018a33ec60b85d50065021e00084e480a7000407d404f8002015c07d82ad010e07d400281b500a6015c01e807700d2035c0148015009e0c8c0848459032a064c0ac82c503a20bec2c38583085616fc0f28419068e27142f6819c809f021c0278057000a01dc03480d70052005409283ad0912043c0c98208810f001400b407780ee07dc4cf407780ee013c00289dd042e014c02b8001182e33f45f180290782026a03bc00100d200a403b81e703ee0b1c160820b05922b9c04b8087182e029c5f181411a01029e0348ae7000200a45f280b71a25021e0348077058e2b9c0fb8001010d025e06b832c80ef01a4000806300ee267c043cc6709ca00a400a80c5182e17542be8cfe80ef00044cf80fa80d305e401480690a760ecc0b4406983da01a4018827080c30df40c085ab012e0a12023c03f0af900d61bd81eb0bb60d9c36686690ebe173c0df80a703b214f429f82b104b60b8c129830d0822131a014c103000200d42588bab19ae00a402b805119762fb469f863118dd00a601484b11a86156c2ba84b3006214ec6a08047010e18dc1418465053a095c22740478002335c69c81eb008e18da014c4b3096200c40008cd718de00a469c80c31a7d00a6258853b1a8612cc6a0855b0aea00a464c806102f63072014c00119ae34fc0068bed001600c40438c6f0c72174c65d80eb005207ca030c00119ae1574232829d19760e9469c81f300ee079c03340358206000401a80610c5600b40698c5e80c300d40818061176602cc02b805518ee11046618d5d04663092059c09118ee110426e80ab01a60034116882280c300d40b6810300c22edc2ab8baf083e00c45d3843f0206049c5d680991769018603081148053080c033822b00510186098809101660034064803d045e063c22e8135007a12d4366843f0386085c0a3881d0ce60ef403086130b0e06aa0a3c43f092a18141dc8a2d077a1ac2064c1310b1610fc1cb8823016a032439f87110f0212e43c6820f102e1114218845b06ee19fc09a82eb145a18143a14135851631e2098c13105a610fc048800d02ce010431880b5094231ea098c057031e1174057411581220454099800d020b061c0b38105033504ae63a855b18f504560188d290b16))) (q (q (ReplayFast.packedGroup 6 0x7e435740218006008400c8c190036262c612802b16e60ec45ff402b8006051409d8da10e1e016c001845d10aa2db40a88c008043006460c82ad18162dbc60880030091006600d8723020230940108289052600ec015826518162dbc608843f00323032015cc25005630fc5bc8c0504ee00c201dc1fb1316066450a402b984a00ac61b85bb16ea3004018c5e9056500ae0018c2504ee0e3a010c0030042085c00d8017184a30a4391802b05520ab40bf803b00622f443268c0e8063000c018846d17b231143b482e88077309400b8c390ace02ea018c0030a5100ae010801b002e078c0e3811f00da024461c4021803607440088003002e09dc28d803a802f309400d8101002e00c40108003002e051409d86bf0e1e307400d881706ea0f741be87c116f617ac1f48b788043000c61d8b77087e17f200bc031003630640108273002e02240298005000e06c402b85850b060ad43f782f5060205540154057803608840e3806303c1014e001801b002e022403c40178062306401082730036040402b845500ca005c0308ae700a5019600d8c19020200c4139805708aa01940f081c70b09019600d838b0c4e162411081c700c7093415481e280c30f24135858880af27044c484f70a22196a029c003033d008600d81fb131628540718321004100c60188c190006018400d805703f6079c080806318862de41bf805280c7000c00d805703f630940f3810100c62dd41ee81d680c7000c612805703ce08c400d805703f6307a029c2bb07c21e8402940618036015c0fb824300c607ec080803103ba07d40f3800302b230940e880070272050c3a38d8f00b6018453985b30b060c6c14340638006006c02b81f70486056416281fb03ce00c408082fb0b0630942d9813902861d1c6c7805b14e601866168b750b1e300202dcc2f180a108c6214057803628140f0823f00ae089c14981ca80af006c39180a480a7000c07c40318036015c0188ae700a609ec0f240318062000c5e9808b1835015e01881fb070a285405c806307e6090c4f7815880a7018c1148ae70202090c1628aed0ff20f543cc89c4809f000c09c404986fa0d02023c003061101160018142806b000c27e4033800604ea017c003051e08740d3402b819a0022014c1170035008612685c50a99007600182c2802b07e42704009835a000e00483f100050026001855f020d000e00e8003001200cc00a8029004233fa014c01d000600240198031005d0086015802900060074004803300420df4128402b803a000c004802b0067009400d40098006005400984e48007000c00e8009005204ac2c58c4b04ae085423d8c6e805700540048c8c8007000c0158009193100ae0148009000600740588031192a114c043837d007a126a001c01d000600ac0148069011202ac2b48105026500ae00e80690056000c0448031004a046c019803d008a02ca019c02902ca36841ec872b08be118421a82071ac900ae001801d002a002401084e502ca00c46d0803305b200ac4c38ae31a31000e259801d00d200a4044803500061c4438e80311a3a0df42c780931aed00d600e802109660094123401d808e081401a804f00921cdc39a86790d2e007422084b0803b00a40898095002a03ec03480e701d20a245738449019e016c3d781e70039013e0b28da10093177c1518a0d0961011e00a801301f5011601e8009005204a41be861f048d00d60048c968067005402b804e805f005467d402b802a32d2010c01509ca00c40048c8d19f600ac2ea8c1701ca12540108cfe805700540348993025e0f8424a881519fd008600a80090052323432b8cfa802b0054102802f005600545fd8c6b0256008402a816d002a01a42b1858b02f600d4638402f802a00246258015004231ec01481e918de023c63c402b802a00c4095402181ea005600a8021000217040c680290b4215a466b40218002002464540158012005401481e91932328c0108c9e802b005401481e9005612cc0188d1d08e634fa015c029022607a4127806f1ab50086221810a802b12c400a841b1a6d0056258802903d200242af82ab00de34d2004c029001200ac00a80d91a35005600a802b001200cc67e8069004231b465c8d2b088200bc60d82331a6d00be2d1802e80670084004802b197231b401480151a6e00cc09b8d2b010211042f18049016900ce0008cd503d211cc699402b8012046400484b0802b0254004c01500aa00f40108029005600c425982d30336002400d802d09ca15ec6ac81830155002600a803d005200ac01880030e2200240028069000213940da8017023a09cc0f381f70702272c19a83bd02220abc0ab402b802a015401e800500d200cc00d81b5008e00ac1de80030e220112023c029002a00f4099837d0256126c22084b2805700ac1138398808b00a40778064806700540288021005200cc0008cfb00d6319c388858f1a0d00ce00a8055005a00cc00a8051004232d45f18c670c62341a019c01500aa00b401e8021005205940b88da10066347465b8d2900ea31aa019c1e900c20a7c5fd401580a600541dc8021017e133c0338495076e0f841b180310b1601a40148083011200b40198077008a06242d3804718b101de0148c1d18322fec023c37d0a0100ce023803300ee00a2041c053002a0ee401080bf099e019c0188363076e) (ReplayFast.packedGroup 6 0x2eac0f18d3f04ae079c2a04009801234e40598c6e8013001c66b800119fe35040fd8049004a2eac64c8c6f06fa29541ca4007801200342838006801b003401e802f000d003602180078376004c01c8021001a2fb46a0829d003e307403b8027000d008600f8c1d001a2fb40108023004f01f40c38d2a804306ec00980391932007c60e800d06c200840278027006a02740544021803e30741b0800d006601b40148070803f00340658008803b006c011400d80b206ec009803902da007c5888d431a82018403380330d9a19a43ce801d00a200345d5807712fa0c4c063829705360a6417182530512199c04886e31a7e0b3c10d861500ca16743168574803b007c0198d2b003a2eac053804c803b06ec009803903d231bc00e8d3e803f010c00f8c79008606ec0098039001a2ed404480ad0045007e02280b70376004c01c801f00a207a4010807900a501160198441012a12dc01140438086110400d8441036e008c0238d34808702e46364021808a141c6c780bd06da31c410f8022803f00cc00f826d008630a40108ca3025a357a010c0a7176e013c0548c7b013a0224011401f80b2013c6c180610cd21b3433d816d072e2b540068b9712fa01dc063831304a60b8c18682b10df2007c0258020803f07a400f89990b4d010e0348da1094201bc1ec8c76807333fc684803900e6008a01cccff0112319a014c02300aa167401c40238046010c68e4025855a262a011cd1b18d6008c68e40078102009403d8007004a017c0dd8039000e02140458029011a17fc220805d00220282046cbbd00661cf404680c117320fb45c0408d977e2e3c230875d127a2e62045c029177102160148bb50072024c013c027010300a4003802500bf33f402f8038804f0094013807b80262e7a013c039004a009c5d08ba500e7020468340278072001c5d38073010a01ec0138bc9134e0ab45c982791799009e04681ff03f6262c0da80ab0f5e0a5c0138b86810b2f2c0588bce80e72ed403d82b700e60304156898b173501ee0468bc103fe262c0da80ab052e009c5c1407389ce2e3201cc025000e2eac053802919fa2f9c1e080848053004c007827d03f200ac4d984c3014a00a40ef4025800e00040128bab19ae029c01acbed011e34aa012c007004a00d405380391a3602546364039807234a416580ba8073084c04b4035974e2ea41098bb6804b001c5da80a717ee34d42e381c518f1001e0038d4118f2008e220808a800f00e40118035000e009404a801318cd009601a845d004a01cc683402588ba02340ff80250152045c4c580ab052e009c5c3809f1715009e0fd845d0882083c39b8d830f06053c2f385eb0f820afc05a8375004e1244245807b108a259443c841304ba11d2003cbab0152003c0034035806a34345dd8049822e004a01acba700aa02a4007801301923342011c0550002008c68e809b19a5008e0248bab1a86029c0548061006601a45f686a70cd21c6c35f82e1197600d40118c9908ca0a7407f897701ee34f411a817501a900d605483e108020dac36f8d3d08b232640c28201032208d401a40498066015418f4023832216e43ab82350046012414b80a2807302fc0618397015e096402a80391a8202fc0618397015e096402a80391a4e0dec0318c78807300e4062809b813631aa059c0b31a7d032604d8c68818b00cc39e870f0e3627341bd845d077a0d941f086ba815f02bc0008ba1174a024c5d140c3802602a40078ba7176a2dfc04a8baa817f35246388d1f012a34e205dc0b91a35025e04b8bf8817331bc63b840b18f502de0068b7e816b045c3e0839103f6065c3e040b386f600cc38787c6805b00b466a4035800a192a005c035001502c60fd87ae814b08f412080a4805b00b407282d6815f003c05440ad853e011204dc441005d014e229802e8063014c0fd85150aca00c45154053813627bc2b287c08007000c029400d80060032055c00313fd02a60018a06814f000c10840a380060422005c0030015026e0fb809a808301046ea409180060a1a02fc2e51a0d0106091848906e1007619b8044800f004c67f40038122000c67f8013000e06d469c801d1a561864004804117da036c0c4801900be00e668e837b04ae00e2001c00109e2036c0488619014e34ac01080a300822fb402f80031a39017e56d805e8007036c0488c6f008a028c30c802100822fb414f8bab04ae000a053c091003b007430c40a380c2024406f40a187822daa04dc9ef0a99015e04d818700ad026e6338059015a071467e408599fe341c21f805c8007000c04240978006109a04ac003097d024e001852c811f000c2cd408b800603c2044c0030bc1021e00185f68107000c0b14081800611e201cc003007101f6001808a80f3000c0a540778006121203ac003071d0176001805c80e7000c176406f80060752036c00304e901ae00181a680d3000c0a24067800604fa032c0030c1d018e001860280c3000c0a4405b80060ec202bcc17007f00fc004405382aa068c0a640498006076a010c0030279006e001851a8033006460c8021009230fc232801b16e6005c61c8c4108fe01ca024c0191832008422f800300f900c629085f90f81006e01080ed00361c8c00781f9002a0a4c26185af00531c8c0d481e08043006460c801b004200a4612802b181630341858c108057)) (q (ReplayFast.packedGroup 3 0x2e7c5f180570046016c683400d8012001c006800119b2317c220806300360dec011400d8012001c07e8011001a31c45f784410012001402e806b077a0f0424a83b91a59003600380fd001e00440068005001200cc009806302de19f4011401380661c3c5bf8bdb0702272c4f083bd078e31b46398087076e008c1fd803f002d00360048d0118ce2e7c22080828013003464c800719ae00240008cff004631bc3918d3f04ae0c140098d39006e07ec01d898b1756010414980e30226072c433887b05fe0d0a009c00719ae000467f8d411a7e095c03a8083051200545d5400d800e335c0008cff1a82009401582ad1a72) (ReplayFast.packedGroup 2 0xb0012001c0008c5f088200740008007031a3374001800d0012317c220809919c1000e00080070012317c2208cdb00d6006c0dc8495005a008a000c00d0022003c002800103f6262c50a8723004a0aa428a8269044a0a4c0e5822700621dcc54d824500660064001807f01b90006000800918ce))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25610 : (runProg 6 (evenMask 217) (s25610,get4 s25610 0) p25610).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1.H3 := by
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
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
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
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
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
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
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
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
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
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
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
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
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
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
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
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1654 := (m.upC 31 1 [27, 63] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1656 := (m.upC 31 1 [23, 63] (by decide))
  have Z1657 := (m.upC 31 1 [15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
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
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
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
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2501 := (m.upC 48 0 [52, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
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
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3114 := (m.upC 60 0 [61, 52, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3224 := (m.upC 62 0 [60, 58, 30] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3368 := (m.bitC 4 4 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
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
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3985 := (m.poolC true [7, 19] [16] 0 0 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4049 := (m.poolC true [11, 13] [16] 0 0 (by decide))
  have Z4053 := (m.poolC true [11, 14] [16] 0 0 (by decide))
  have Z4073 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4081 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4093 := (m.poolC true [11, 41] [16] 0 0 (by decide))
  have Z4097 := (m.poolC true [11, 42] [16] 0 0 (by decide))
  have Z4101 := (m.poolC true [11, 44] [16] 0 0 (by decide))
  have Z4109 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4161 := (m.poolC true [13, 41] [16] 0 0 (by decide))
  have Z4169 := (m.poolC true [13, 44] [16] 0 0 (by decide))
  have Z4173 := (m.poolC true [13, 55] [16] 0 0 (by decide))
  have Z4177 := (m.poolC true [13, 59] [16] 0 0 (by decide))
  have Z4225 := (m.poolC true [14, 41] [16] 0 0 (by decide))
  have Z4233 := (m.poolC true [14, 44] [16] 0 0 (by decide))
  have Z4237 := (m.poolC true [14, 55] [16] 0 0 (by decide))
  have Z4285 := (m.poolC true [19, 41] [16] 0 0 (by decide))
  have Z4289 := (m.poolC true [19, 42] [16] 0 0 (by decide))
  have Z4441 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4449 := (m.poolC true [25, 44] [16] 0 0 (by decide))
  have Z4469 := (m.poolC true [26, 28] [16] 0 0 (by decide))
  have Z4485 := (m.poolC true [26, 41] [16] 0 0 (by decide))
  have Z4493 := (m.poolC true [26, 44] [16] 0 0 (by decide))
  have Z4501 := (m.poolC true [26, 59] [16] 0 0 (by decide))
  have Z4525 := (m.poolC true [28, 41] [16] 0 0 (by decide))
  have Z4541 := (m.poolC true [28, 59] [16] 0 0 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4577 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4613 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4653 := (m.poolC true [41, 44] [16] 0 0 (by decide))
  have Z4657 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4661 := (m.poolC true [41, 59] [16] 0 0 (by decide))
  have Z4665 := (m.poolC true [41, 61] [16] 0 0 (by decide))
  have Z4669 := (m.poolC true [41, 62] [16] 0 0 (by decide))
  have Z4673 := (m.poolC true [42, 44] [16] 0 0 (by decide))
  have Z4681 := (m.poolC true [42, 59] [16] 0 0 (by decide))
  have Z4689 := (m.poolC true [42, 62] [16] 0 0 (by decide))
  have Z4693 := (m.poolC true [44, 55] [16] 0 0 (by decide))
  have Z4697 := (m.poolC true [44, 59] [16] 0 0 (by decide))
  have Z4701 := (m.poolC true [44, 61] [16] 0 0 (by decide))
  have Z4713 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4721 := (m.poolC true [59, 61] [16] 0 0 (by decide))
  have Z4725 := (m.poolC true [59, 62] [16] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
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
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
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
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6185 := (m.poolC false [9, 20] [15] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [15] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6303 := (m.poolC false [12, 20] [63] 0 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [15] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6403 := (m.poolC false [18, 20] [63] 0 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6461 := (m.poolC false [20, 36] [15] 0 0 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6465 := (m.poolC false [20, 40] [15] 0 0 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6467 := (m.poolC false [20, 40] [63] 0 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6470 := (m.poolC false [20, 51] [15] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6482 := (m.poolC false [20, 57] [15] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 58] [15] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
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
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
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
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  intro h2 h3 h9 h21 h34 h50 h51 h57 h67 h74 h85 h89 h98 h115 h121
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u121 := posOk (f:=f) (i:=121) ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mpr h121)
  have u1 := Z1
  have u65 := Z2
  have u25 := (R u89 Z1254 89)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u114 := (R u121 (R u113 Z2508 113) 121)
  have u117 := (R u121 (R u113 Z2515 113) 121)
  have u97 := (R u121 (R u113 Z2518 113) 121)
  have u81 := (R u121 (R u113 Z2519 113) 121)
  have u122 := (R u121 (R u113 (R u89 Z2928 89) 113) 121)
  have u123 := (R u121 (R u113 (R u89 Z2934 89) 113) 121)
  have u125 := (R u121 (R u113 (R u89 Z2937 89) 113) 121)
  have u105 := (R u121 (R u113 (R u89 Z2939 89) 113) 121)
  have u33 := (R u49 (R u34 (R u1 Z1669 1) 34) 49)
  have good : Claims4 f s25610 := ⟨⟨⟨⟨⟨⟨(R u1 Z13 1),Z4657,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1023,Z5807,Z1023,Z1023⟩,⟨Z2019,(R Z7047 u74 74),Z2019,Z2019⟩,Z3108⟩,⟨⟨Z294,Z5050,Z294,Z294⟩,⟨(R u121 (R u89 Z1293 89) 121),(R (R Z6122 u21 21) u85 85),(R u121 (R u89 Z1293 89) 121),(R u121 (R u89 Z1293 89) 121)⟩,⟨(R u48 Z2261 48),(R (R (R Z7277 u74 74) u105 105) u125 125),(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3375⟩,⟨⟨Z548,Z5217,Z548,Z548⟩,⟨(R u96 Z1561 96),(R Z6446 u125 125),(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2437 112),(R (R Z7572 u21 21) u85 85),(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3618⟩,⟨⟨Z740,Z5508,Z740,Z740⟩,⟨(R u34 Z1834 34),(R Z6755 u74 74),(R u34 Z1834 34),(R u34 Z1834 34)⟩,(R (R Z2781 u114 114) u117 117),Z3849⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z4757,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨Z1134,Z5859,Z1134,Z1134⟩,⟨(R u112 Z2058 112),(R (R Z7113 u21 21) u85 85),(R u112 Z2058 112),(R u112 Z2058 112)⟩,Z3204⟩,⟨⟨Z328,Z5070,Z328,Z328⟩,⟨Z1385,(R (R (R Z6186 u21 21) u74 74) u85 85),Z1385,Z1385⟩,⟨Z2314,(R (R (R Z7341 u21 21) u85 85) u123 123),Z2314,Z2314⟩,Z3424⟩,⟨⟨(R Z614 u74 74),Z5264,(R Z614 u74 74),(R Z614 u74 74)⟩,⟨(R u96 Z1603 96),(R (R (R Z6484 u21 21) u85 85) u122 122),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2481 112),(R (R Z7655 u21 21) u85 85),(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3660⟩,⟨⟨Z774,Z5583,Z774,Z774⟩,⟨Z1886,Z6809,Z1886,Z1886⟩,Z2821,Z3874⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4875,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1191,(R Z5964 u74 74),Z1191,Z1191⟩,⟨(R u34 Z2145 34),(R (R Z7157 u105 105) u125 125),(R u34 Z2145 34),(R u34 Z2145 34)⟩,(R Z3261 u125 125)⟩,⟨⟨Z374,Z5116,Z374,Z374⟩,⟨(R u96 Z1444 96),Z6262,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u48 Z2360 48),(R (R Z7430 u21 21) u85 85),(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3465⟩,⟨⟨Z650,Z5312,Z650,Z650⟩,⟨(R u96 Z1646 96),(R Z6602 u105 105),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R (R Z2652 u50 50) u51 51),(R (R (R (R Z7671 u21 21) u85 85) u105 105) u123 123),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,Z3756⟩,⟨⟨(R (R Z907 u2 2) u50 50),Z5715,(R (R Z907 u2 2) u50 50),(R (R Z907 u2 2) u50 50)⟩,⟨(R u34 Z1931 34),Z6857,(R u34 Z1931 34),(R u34 Z1931 34)⟩,Z2870,Z4053⟩⟩,⟨⟨⟨Z257,Z4971,Z257,Z257⟩,⟨(R u32 Z1221 32),Z6030,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2205,(R Z7206 u74 74),Z2205,Z2205⟩,Z3323⟩,⟨⟨Z475,Z5160,Z475,Z475⟩,⟨(R u32 Z1523 32),(R Z6340 u122 122),(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2404 48),(R (R (R Z7510 u21 21) u85 85) u123 123),(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3528⟩,⟨⟨Z694,Z5388,Z694,Z694⟩,⟨Z1765,(R Z6672 u125 125),Z1765,Z1765⟩,⟨(R Z2705 u21 21),(R Z7775 u125 125),(R Z2705 u21 21),(R Z2705 u21 21)⟩,Z3803⟩,⟨⟨(R (R (R Z985 u67 67) u81 81) u115 115),Z5758,(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨Z1977,(R (R Z6947 u21 21) u85 85),Z1977,Z1977⟩,Z3018,Z4285⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4673,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1029,Z5814,Z1029,Z1029⟩,⟨Z2024,Z7060,Z2024,Z2024⟩,Z3115⟩,⟨⟨Z298,Z5057,Z298,Z298⟩,⟨Z1307,Z6138,Z1307,Z1307⟩,⟨(R u112 Z2275 112),(R Z7306 u125 125),(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3385⟩,⟨⟨(R Z559 u67 67),Z5228,(R Z559 u67 67),(R Z559 u67 67)⟩,⟨(R u32 Z1575 32),(R (R Z6462 u21 21) u85 85),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2462 48),(R (R (R Z7576 u21 21) u85 85) u123 123),(R u48 Z2462 48),(R u48 Z2462 48)⟩,Z3633⟩,⟨⟨Z746,Z5540,Z746,Z746⟩,⟨Z1853,(R (R Z6761 u74 74) u122 122),Z1853,Z1853⟩,(R Z2786 u114 114),Z3856⟩⟩,⟨⟨⟨Z181,Z4774,Z181,Z181⟩,⟨Z1140,Z5869,Z1140,Z1140⟩,⟨(R u112 Z2067 112),(R (R (R Z7117 u21 21) u85 85) u125 125),(R u112 Z2067 112),(R u112 Z2067 112)⟩,(R Z3208 u125 125)⟩,⟨⟨Z346,Z5078,Z346,Z346⟩,⟨(R u89 Z1397 89),(R (R Z6208 u74 74) u105 105),(R u89 Z1397 89),(R u89 Z1397 89)⟩,⟨(R (R Z2342 u105 105) u125 125),(R Z7377 u105 105),(R (R Z2342 u105 105) u125 125),(R (R Z2342 u105 105) u125 125)⟩,Z3433⟩,⟨⟨Z620,Z5269,Z620,Z620⟩,⟨(R u96 Z1607 96),(R (R (R Z6492 u21 21) u85 85) u125 125),(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2485 112),(R (R (R Z7659 u21 21) u85 85) u125 125),(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3668⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5624,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R Z1896 u33 33),(R (R Z6821 u21 21) u85 85),(R Z1896 u33 33),(R Z1896 u33 33)⟩,(R (R Z2834 u115 115) u117 117),Z3878⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4903,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R Z1196 u85 85),(R (R Z5984 u21 21) u85 85),(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u34 Z2154 34),(R (R Z7170 u122 122) u123 123),(R u34 Z2154 34),(R u34 Z2154 34)⟩,(R u48 (R u32 Z3283 32) 48)⟩,⟨⟨Z379,Z5133,Z379,Z379⟩,⟨(R u96 Z1456 96),Z6276,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u48 Z2364 48),(R Z7461 u105 105),(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3493⟩,⟨⟨Z658,Z5337,Z658,Z658⟩,⟨(R u96 Z1650 96),(R Z6620 u122 122),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨Z2674,(R (R (R Z7676 u21 21) u85 85) u123 123),Z2674,Z2674⟩,Z3761⟩,⟨⟨Z923,Z5727,Z923,Z923⟩,⟨Z1948,Z6870,Z1948,Z1948⟩,Z2890,Z4093⟩⟩,⟨⟨⟨Z267,Z4992,Z267,Z267⟩,⟨(R u96 Z1236 96),(R (R Z6054 u21 21) u85 85),(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2233,(R Z7218 u74 74),Z2233,Z2233⟩,Z3328⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z5172,(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,⟨(R u32 Z1533 32),(R (R Z6354 u21 21) u85 85),(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2409 48),(R Z7539 u105 105),(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3540⟩,⟨⟨Z706,Z5414,Z706,Z706⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R Z6719 u21 21) u85 85),(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨Z2744,(R (R Z7796 u123 123) u125 125),Z2744,Z2744⟩,Z3816⟩,⟨⟨Z992,Z5767,Z992,Z992⟩,⟨Z1993,(R (R Z6973 u21 21) u85 85),Z1993,Z1993⟩,(R (R Z3025 u51 51) u57 57),Z4469⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z4697,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1036,Z5831,Z1036,Z1036⟩,⟨(R u48 Z2038 48),(R Z7066 u123 123),(R u48 Z2038 48),(R u48 Z2038 48)⟩,(R Z3130 u57 57)⟩,⟨⟨Z303,Z5062,Z303,Z303⟩,⟨(R u89 Z1335 89),Z6156,(R u89 Z1335 89),(R u89 Z1335 89)⟩,⟨(R u112 Z2286 112),(R Z7325 u105 105),(R u112 Z2286 112),(R u112 Z2286 112)⟩,Z3395⟩,⟨⟨Z565,Z5247,Z565,Z565⟩,⟨(R u32 Z1579 32),(R (R (R Z6467 u21 21) u85 85) u105 105),(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2473 112),(R Z7605 u105 105),(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3641⟩,⟨⟨Z761,Z5548,Z761,Z761⟩,⟨(R Z1866 u98 98),(R Z6772 u105 105),(R Z1866 u98 98),(R Z1866 u98 98)⟩,Z2795,Z3862⟩⟩,⟨⟨⟨Z187,Z4804,Z187,Z187⟩,⟨(R Z1145 u85 85),Z5879,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R u112 Z2074 112),Z7147,(R u112 Z2074 112),(R u112 Z2074 112)⟩,Z3226⟩,⟨⟨(R Z351 u67 67),Z5097,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨(R u32 Z1414 32),(R Z6218 u74 74),(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R (R Z2346 u105 105) u125 125),(R Z7393 u123 123),(R (R Z2346 u105 105) u125 125),(R (R Z2346 u105 105) u125 125)⟩,Z3439⟩,⟨⟨Z628,Z5287,Z628,Z628⟩,⟨(R u32 Z1629 32),Z6578,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨Z2628,(R (R Z7663 u21 21) u85 85),Z2628,Z2628⟩,Z3679⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5658,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1906,(R (R Z6825 u21 21) u85 85),Z1906,Z1906⟩,(R (R Z2839 u115 115) u117 117),Z3883⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4916,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1200 u85 85),(R Z6002 u105 105),(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R (R (R Z2185 u74 74) u105 105) u122 122),(R (R Z7181 u74 74) u105 105),(R (R (R Z2185 u74 74) u105 105) u122 122),(R (R (R Z2185 u74 74) u105 105) u122 122)⟩,(R u112 (R u96 Z3309 96) 112)⟩,⟨⟨Z403,Z5141,Z403,Z403⟩,⟨Z1482,Z6294,Z1482,Z1482⟩,⟨(R u112 Z2378 112),Z7492,(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3500⟩,⟨⟨Z667,Z5373,Z667,Z667⟩,⟨(R u96 Z1655 96),(R Z6636 u105 105),(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R (R Z2678 u114 114) u115 115),(R (R (R Z7680 u21 21) u85 85) u123 123),(R (R Z2678 u114 114) u115 115),(R (R Z2678 u114 114) u115 115)⟩,Z3765⟩,⟨⟨(R (R Z934 u81 81) u114 114),Z5733,(R (R Z934 u81 81) u114 114),(R (R Z934 u81 81) u114 114)⟩,⟨Z1959,Z6885,Z1959,Z1959⟩,Z2959,Z4117⟩⟩,⟨⟨⟨Z281,Z5014,Z281,Z281⟩,⟨(R u96 Z1244 96),(R Z6090 u122 122),(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R (R Z2239 u105 105) u123 123),(R (R (R Z7232 u21 21) u74 74) u85 85),(R (R Z2239 u105 105) u123 123),(R (R Z2239 u105 105) u123 123)⟩,Z3337⟩,⟨⟨Z519,Z5185,Z519,Z519⟩,⟨(R u96 Z1547 96),Z6386,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2429 112),(R Z7547 u105 105),(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3572⟩,⟨⟨Z721,Z5459,Z721,Z721⟩,⟨(R (R (R Z1815 u67 67) u97 97) u115 115),(R (R Z6736 u21 21) u85 85),(R (R (R Z1815 u67 67) u97 97) u115 115),(R (R (R Z1815 u67 67) u97 97) u115 115)⟩,⟨Z2754,(R Z7819 u105 105),Z2754,Z2754⟩,Z3827⟩,⟨⟨Z1014,Z5773,Z1014,Z1014⟩,⟨Z2004,(R (R Z6977 u21 21) u85 85),Z2004,Z2004⟩,Z3075,Z4525⟩⟩⟩,⟨⟨⟨⟨Z159,Z4725,Z159,Z159⟩,⟨Z1114,Z5842,Z1114,Z1114⟩,⟨(R u48 Z2045 48),(R (R Z7109 u21 21) u85 85),(R u48 Z2045 48),(R u48 Z2045 48)⟩,Z3176⟩,⟨⟨Z314,Z5066,Z314,Z314⟩,⟨Z1369,(R Z6166 u125 125),Z1369,Z1369⟩,⟨Z2310,(R (R (R Z7336 u21 21) u85 85) u105 105),Z2310,Z2310⟩,Z3417⟩,⟨⟨Z591,Z5260,Z591,Z591⟩,⟨(R u96 Z1599 96),(R (R Z6476 u21 21) u85 85),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2477 112),(R (R Z7631 u122 122) u125 125),(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3647⟩,⟨⟨Z765,Z5571,Z765,Z765⟩,⟨Z1874,Z6784,Z1874,Z1874⟩,Z2807,Z3867⟩⟩,⟨⟨⟨(R Z191 u67 67),Z4854,(R Z191 u67 67),(R Z191 u67 67)⟩,⟨Z1173,(R Z5951 u125 125),Z1173,Z1173⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R Z7153 u105 105),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,Z3236⟩,⟨⟨Z356,Z5108,Z356,Z356⟩,⟨(R u32 Z1430 32),Z6240,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u48 Z2350 48),(R (R Z7426 u21 21) u85 85),(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3454⟩,⟨⟨(R Z640 u9 9),Z5305,(R Z640 u9 9),(R Z640 u9 9)⟩,⟨(R u32 Z1642 32),(R Z6594 u123 123),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨Z2648,(R (R (R Z7667 u21 21) u85 85) u105 105),Z2648,Z2648⟩,Z3701⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5703,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R Z1922 u97 97) u117 117),Z6848,(R (R Z1922 u97 97) u117 117),(R (R Z1922 u97 97) u117 117)⟩,Z2865,Z3973⟩⟩,⟨⟨⟨Z247,Z4932,Z247,Z247⟩,⟨(R u32 Z1215 32),Z6014,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2189,(R (R (R Z7190 u21 21) u74 74) u85 85),Z2189,Z2189⟩,Z3319⟩,⟨⟨(R u89 (R u65 Z446 65) 89),Z5146,(R u89 (R u65 Z446 65) 89),(R u89 (R u65 Z446 65) 89)⟩,⟨(R (R Z1516 u85 85) u125 125),Z6320,(R (R Z1516 u85 85) u125 125),(R (R Z1516 u85 85) u125 125)⟩,⟨(R u112 Z2389 112),(R (R Z7506 u21 21) u85 85),(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3510⟩,⟨⟨Z671,Z5378,Z671,Z671⟩,⟨(R u34 (R (R Z1734 u2 2) u33 33) 34),Z6656,(R u34 (R (R Z1734 u2 2) u33 33) 34),(R u34 (R (R Z1734 u2 2) u33 33) 34)⟩,⟨(R u49 Z2687 49),(R (R (R Z7684 u21 21) u85 85) u125 125),(R u49 Z2687 49),(R u49 Z2687 49)⟩,Z3773⟩,⟨⟨(R (R Z960 u3 3) u51 51),Z5745,(R (R Z960 u3 3) u51 51),(R (R Z960 u3 3) u51 51)⟩,⟨(R Z1971 u98 98),(R Z6899 u123 123),(R Z1971 u98 98),(R Z1971 u98 98)⟩,(R (R Z2971 u50 50) u57 57),Z4177⟩⟩,⟨⟨⟨Z288,Z5036,Z288,Z288⟩,⟨(R u89 Z1283 89),Z6106,(R u89 Z1283 89),(R u89 Z1283 89)⟩,⟨(R u48 Z2254 48),(R (R (R (R Z7236 u21 21) u74 74) u85 85) u123 123),(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3352⟩,⟨⟨Z539,Z5197,Z539,Z539⟩,⟨(R u96 Z1557 96),(R (R Z6403 u21 21) u85 85),(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2433 112),(R (R Z7566 u123 123) u125 125),(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3614⟩,⟨⟨Z736,Z5477,Z736,Z736⟩,⟨(R u34 Z1820 34),(R Z6746 u123 123),(R u34 Z1820 34),(R u34 Z1820 34)⟩,Z2774,Z3832⟩,⟨⟨Z1018,Z5786,Z1018,Z1018⟩,⟨Z2015,(R (R (R Z6981 u21 21) u85 85) u125 125),Z2015,Z2015⟩,(R (R Z3101 u122 122) u123 123),Z4577⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u33 33),Z4661,(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u33 33),(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u33 33)⟩,⟨Z1024,Z5809,Z1024,Z1024⟩,⟨Z2020,(R (R Z7050 u74 74) u122 122),Z2020,Z2020⟩,Z3109⟩,⟨⟨Z295,Z5052,Z295,Z295⟩,⟨(R u121 (R u89 Z1296 89) 121),(R (R Z6124 u21 21) u85 85),(R u121 (R u89 Z1296 89) 121),(R u121 (R u89 Z1296 89) 121)⟩,⟨(R u112 Z2269 112),(R (R Z7280 u74 74) u122 122),(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3378⟩,⟨⟨Z550,Z5224,Z550,Z550⟩,⟨Z1570,(R (R Z6458 u21 21) u85 85),Z1570,Z1570⟩,⟨(R u48 Z2456 48),(R (R Z7573 u21 21) u85 85),(R u48 Z2456 48),(R u48 Z2456 48)⟩,Z3619⟩,⟨⟨Z741,Z5511,Z741,Z741⟩,⟨Z1843,(R Z6756 u74 74),Z1843,Z1843⟩,(R (R Z2782 u114 114) u117 117),Z3852⟩⟩,⟨⟨⟨Z178,Z4758,Z178,Z178⟩,⟨Z1137,Z5862,Z1137,Z1137⟩,⟨(R u112 Z2061 112),(R (R Z7114 u21 21) u85 85),(R u112 Z2061 112),(R u112 Z2061 112)⟩,(R (R Z3205 u122 122) u125 125)⟩,⟨⟨Z330,Z5071,Z330,Z330⟩,⟨(R u89 Z1388 89),(R (R (R Z6188 u21 21) u74 74) u85 85),(R u89 Z1388 89),(R u89 Z1388 89)⟩,⟨Z2315,(R (R (R Z7342 u21 21) u85 85) u125 125),Z2315,Z2315⟩,Z3427⟩,⟨⟨Z616,Z5265,Z616,Z616⟩,⟨(R u96 Z1604 96),(R (R (R Z6486 u21 21) u85 85) u123 123),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2482 112),(R (R Z7656 u21 21) u85 85),(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3661⟩,⟨⟨Z775,Z5586,Z775,Z775⟩,⟨Z1891,(R Z6811 u105 105),Z1891,Z1891⟩,Z2822,Z3875⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4878,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1192,Z5966,Z1192,Z1192⟩,⟨Z2146,(R Z7161 u123 123),Z2146,Z2146⟩,Z3264⟩,⟨⟨Z375,Z5122,Z375,Z375⟩,⟨(R u96 Z1445 96),(R Z6266 u105 105),(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u48 Z2361 48),(R (R (R Z7431 u21 21) u85 85) u122 122),(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3467⟩,⟨⟨Z651,Z5330,Z651,Z651⟩,⟨(R u96 Z1647 96),(R Z6604 u105 105),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨Z2671,(R (R (R (R Z7672 u21 21) u85 85) u105 105) u125 125),Z2671,Z2671⟩,Z3758⟩,⟨⟨(R (R Z908 u2 2) u50 50),Z5720,(R (R Z908 u2 2) u50 50),(R (R Z908 u2 2) u50 50)⟩,⟨(R u34 Z1937 34),(R Z6865 u105 105),(R u34 Z1937 34),(R u34 Z1937 34)⟩,Z2872,Z4073⟩⟩,⟨⟨⟨Z261,Z4972,Z261,Z261⟩,⟨(R u96 Z1229 96),(R Z6036 u74 74),(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2206,(R (R Z7208 u74 74) u105 105),Z2206,Z2206⟩,Z3325⟩,⟨⟨Z478,Z5164,Z478,Z478⟩,⟨(R u32 Z1530 32),(R Z6348 u125 125),(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u48 Z2405 48),(R (R (R Z7511 u21 21) u85 85) u125 125),(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3531⟩,⟨⟨Z695,Z5389,Z695,Z695⟩,⟨(R (R Z1786 u33 33) u51 51),(R Z6680 u122 122),(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨Z2734,(R (R Z7780 u105 105) u123 123),Z2734,Z2734⟩,Z3806⟩,⟨⟨(R (R (R Z986 u67 67) u81 81) u115 115),Z5759,(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨Z1989,(R (R Z6959 u21 21) u85 85),Z1989,Z1989⟩,(R (R Z3020 u51 51) u57 57),Z4289⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u81 81) u97 97),Z4681,(R (R (R (R u65 Z34 65) u67 67) u81 81) u97 97),(R (R (R (R u65 Z34 65) u67 67) u81 81) u97 97)⟩,⟨Z1030,Z5815,Z1030,Z1030⟩,⟨Z2025,(R Z7061 u105 105),Z2025,Z2025⟩,Z3119⟩,⟨⟨Z299,Z5058,Z299,Z299⟩,⟨Z1327,Z6140,Z1327,Z1327⟩,⟨(R u112 Z2279 112),(R (R Z7308 u21 21) u85 85),(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3392⟩,⟨⟨(R Z560 u67 67),Z5230,(R Z560 u67 67),(R Z560 u67 67)⟩,⟨(R u32 Z1576 32),(R (R Z6464 u21 21) u85 85),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2465 48),(R (R (R Z7577 u21 21) u85 85) u125 125),(R u48 Z2465 48),(R u48 Z2465 48)⟩,Z3635⟩,⟨⟨Z747,Z5541,Z747,Z747⟩,⟨Z1854,(R (R Z6763 u74 74) u125 125),Z1854,Z1854⟩,Z2787,Z3859⟩⟩,⟨⟨⟨Z184,Z4779,Z184,Z184⟩,⟨Z1141,Z5870,Z1141,Z1141⟩,⟨(R u112 Z2070 112),Z7137,(R u112 Z2070 112),(R u112 Z2070 112)⟩,Z3211⟩,⟨⟨(R Z347 u67 67),Z5081,(R Z347 u67 67),(R Z347 u67 67)⟩,⟨(R u89 Z1398 89),(R Z6210 u74 74),(R u89 Z1398 89),(R u89 Z1398 89)⟩,⟨(R Z2343 u105 105),(R Z7379 u105 105),(R Z2343 u105 105),(R Z2343 u105 105)⟩,Z3434⟩,⟨⟨Z621,Z5272,Z621,Z621⟩,⟨(R u96 Z1608 96),Z6572,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2487 112),(R (R (R Z7660 u21 21) u85 85) u105 105),(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3670⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5632,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R Z1897 u33 33),(R (R (R Z6822 u21 21) u85 85) u105 105),(R Z1897 u33 33),(R Z1897 u33 33)⟩,(R (R Z2835 u115 115) u117 117),Z3879⟩⟩,⟨⟨⟨(R Z218 u21 21),Z4904,(R Z218 u21 21),(R Z218 u21 21)⟩,⟨(R Z1197 u85 85),Z5994,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u34 Z2156 34),(R (R (R Z7176 u21 21) u74 74) u85 85),(R u34 Z2156 34),(R u34 Z2156 34)⟩,(R u48 (R u32 Z3284 32) 48)⟩,⟨⟨Z380,Z5138,Z380,Z380⟩,⟨(R u96 Z1457 96),(R Z6284 u122 122),(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u112 Z2375 112),(R Z7466 u123 123),(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3495⟩,⟨⟨Z659,Z5342,Z659,Z659⟩,⟨(R u96 Z1651 96),(R Z6624 u123 123),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R (R Z2675 u114 114) u115 115),(R (R (R Z7677 u21 21) u85 85) u125 125),(R (R Z2675 u114 114) u115 115),(R (R Z2675 u114 114) u115 115)⟩,Z3762⟩,⟨⟨(R (R Z931 u81 81) u114 114),Z5730,(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,⟨Z1953,(R Z6872 u123 123),Z1953,Z1953⟩,Z2891,Z4097⟩⟩,⟨⟨⟨(R Z270 u2 2),Z5002,(R Z270 u2 2),(R Z270 u2 2)⟩,⟨(R u96 Z1238 96),(R (R Z6056 u21 21) u85 85),(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R (R Z2236 u105 105) u123 123),(R (R (R Z7229 u21 21) u74 74) u85 85),(R (R Z2236 u105 105) u123 123),(R (R Z2236 u105 105) u123 123)⟩,Z3331⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z5173,(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,⟨(R u32 Z1534 32),(R (R Z6356 u21 21) u85 85),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2410 48),Z7540,(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3542⟩,⟨⟨Z707,Z5416,Z707,Z707⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z6722,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨Z2748,(R Z7797 u105 105),Z2748,Z2748⟩,Z3820⟩,⟨⟨Z993,Z5768,Z993,Z993⟩,⟨Z1996,(R (R Z6974 u21 21) u85 85),Z1996,Z1996⟩,Z3052,Z4485⟩⟩⟩,⟨⟨⟨⟨(R (R Z87 u74 74) u98 98),Z4701,(R (R Z87 u74 74) u98 98),(R (R Z87 u74 74) u98 98)⟩,⟨Z1040,Z5834,Z1040,Z1040⟩,⟨(R u48 Z2039 48),(R (R Z7070 u21 21) u85 85),(R u48 Z2039 48),(R u48 Z2039 48)⟩,Z3158⟩,⟨⟨Z308,Z5063,Z308,Z308⟩,⟨(R u89 Z1338 89),(R Z6158 u122 122),(R u89 Z1338 89),(R u89 Z1338 89)⟩,⟨(R u112 Z2287 112),(R Z7330 u123 123),(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3397⟩,⟨⟨Z567,Z5253,Z567,Z567⟩,⟨(R u32 Z1580 32),(R (R (R Z6468 u21 21) u85 85) u105 105),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2474 112),Z7606,(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3642⟩,⟨⟨Z762,Z5550,Z762,Z762⟩,⟨Z1869,Z6773,Z1869,Z1869⟩,Z2796,Z3863⟩⟩,⟨⟨⟨(R Z188 u67 67),Z4816,(R Z188 u67 67),(R Z188 u67 67)⟩,⟨Z1147,Z5883,Z1147,Z1147⟩,⟨(R u112 Z2076 112),(R Z7149 u122 122),(R u112 Z2076 112),(R u112 Z2076 112)⟩,Z3232⟩,⟨⟨(R Z352 u67 67),Z5100,(R Z352 u67 67),(R Z352 u67 67)⟩,⟨(R u32 Z1419 32),(R (R Z6224 u74 74) u122 122),(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R (R Z2347 u105 105) u125 125),(R (R Z7399 u21 21) u85 85),(R (R Z2347 u105 105) u125 125),(R (R Z2347 u105 105) u125 125)⟩,Z3445⟩,⟨⟨Z633,Z5298,Z633,Z633⟩,⟨(R u32 Z1633 32),Z6580,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨Z2645,(R (R (R Z7664 u21 21) u85 85) u122 122),Z2645,Z2645⟩,Z3680⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5665,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R (R Z1918 u97 97) u117 117),(R (R (R Z6826 u21 21) u85 85) u122 122),(R (R Z1918 u97 97) u117 117),(R (R Z1918 u97 97) u117 117)⟩,Z2840,Z3884⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4926,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u32 Z1203 32),Z6006,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R (R (R (R Z2186 u74 74) u98 98) u105 105) u122 122),(R Z7184 u74 74),(R (R (R (R Z2186 u74 74) u98 98) u105 105) u122 122),(R (R (R (R Z2186 u74 74) u98 98) u105 105) u122 122)⟩,(R u112 (R u96 Z3310 96) 112)⟩,⟨⟨Z404,Z5143,Z404,Z404⟩,⟨(R (R Z1487 u21 21) u25 25),(R (R Z6302 u21 21) u85 85),(R (R Z1487 u21 21) u25 25),(R (R Z1487 u21 21) u25 25)⟩,⟨(R u112 Z2385 112),(R (R Z7503 u21 21) u85 85),(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3503⟩,⟨⟨Z668,Z5374,Z668,Z668⟩,⟨(R u96 Z1656 96),(R (R Z6644 u105 105) u122 122),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R Z2679 u115 115),(R (R (R Z7681 u21 21) u85 85) u125 125),(R Z2679 u115 115),(R Z2679 u115 115)⟩,Z3767⟩,⟨⟨Z936,Z5738,Z936,Z936⟩,⟨Z1960,(R (R Z6889 u21 21) u85 85),Z1960,Z1960⟩,Z2962,Z4161⟩⟩,⟨⟨⟨Z283,Z5020,Z283,Z283⟩,⟨(R u96 Z1245 96),(R Z6092 u122 122),(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R Z2240 u123 123),(R (R (R Z7233 u21 21) u74 74) u85 85),(R Z2240 u123 123),(R Z2240 u123 123)⟩,Z3339⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z5186,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨(R u96 Z1548 96),(R Z6392 u122 122),(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2430 112),(R (R Z7549 u105 105) u122 122),(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3575⟩,⟨⟨(R Z723 u74 74),Z5462,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R (R (R Z1817 u67 67) u97 97) u115 115),(R Z6741 u105 105),(R (R (R Z1817 u67 67) u97 97) u115 115),(R (R (R Z1817 u67 67) u97 97) u115 115)⟩,⟨(R Z2755 u50 50),(R (R Z7825 u105 105) u123 123),(R Z2755 u50 50),(R Z2755 u50 50)⟩,Z3829⟩,⟨⟨Z1015,Z5779,Z1015,Z1015⟩,⟨Z2007,(R (R Z6978 u21 21) u85 85),Z2007,Z2007⟩,Z3077,Z4541⟩⟩⟩,⟨⟨⟨⟨Z161,Z4741,Z161,Z161⟩,⟨(R Z1119 u21 21),Z5849,(R Z1119 u21 21),(R Z1119 u21 21)⟩,⟨(R u48 Z2047 48),(R (R Z7110 u21 21) u85 85),(R u48 Z2047 48),(R u48 Z2047 48)⟩,Z3181⟩,⟨⟨Z320,Z5067,Z320,Z320⟩,⟨Z1378,(R Z6172 u74 74),Z1378,Z1378⟩,⟨Z2311,(R (R Z7337 u21 21) u85 85),Z2311,Z2311⟩,Z3418⟩,⟨⟨Z600,Z5261,Z600,Z600⟩,⟨(R u96 Z1600 96),(R (R Z6478 u21 21) u85 85),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2478 112),(R (R Z7652 u21 21) u85 85),(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3649⟩,⟨⟨Z768,Z5577,Z768,Z768⟩,⟨Z1879,Z6787,Z1879,Z1879⟩,(R Z2808 u51 51),Z3868⟩⟩,⟨⟨⟨(R Z192 u67 67),Z4859,(R Z192 u67 67),(R Z192 u67 67)⟩,⟨(R Z1174 u21 21),Z5956,(R Z1174 u21 21),(R Z1174 u21 21)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),(R Z7154 u105 105),(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,(R (R Z3258 u123 123) u125 125)⟩,⟨⟨Z357,Z5110,Z357,Z357⟩,⟨(R u32 Z1431 32),(R (R Z6246 u21 21) u85 85),(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u48 Z2351 48),(R (R (R Z7427 u21 21) u85 85) u105 105),(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3455⟩,⟨⟨(R Z644 u9 9),Z5306,(R Z644 u9 9),(R Z644 u9 9)⟩,⟨(R u96 Z1643 96),(R Z6596 u123 123),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R (R Z2649 u50 50) u51 51),(R (R (R Z7668 u21 21) u85 85) u105 105),(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,Z3703⟩,⟨⟨Z883,Z5706,Z883,Z883⟩,⟨(R (R Z1923 u97 97) u117 117),(R Z6849 u105 105),(R (R Z1923 u97 97) u117 117),(R (R Z1923 u97 97) u117 117)⟩,Z2866,Z3985⟩⟩,⟨⟨⟨Z249,Z4942,Z249,Z249⟩,⟨(R u32 Z1216 32),(R Z6018 u122 122),(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2200,(R Z7194 u74 74),Z2200,Z2200⟩,Z3320⟩,⟨⟨(R u89 (R u65 Z449 65) 89),Z5147,(R u89 (R u65 Z449 65) 89),(R u89 (R u65 Z449 65) 89)⟩,⟨Z1519,(R Z6324 u105 105),Z1519,Z1519⟩,⟨(R u112 Z2390 112),(R (R Z7507 u21 21) u85 85),(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3512⟩,⟨⟨Z676,Z5379,Z676,Z676⟩,⟨(R (R u34 (R (R Z1735 u2 2) u33 33) 34) u50 50),(R Z6664 u122 122),(R (R u34 (R (R Z1735 u2 2) u33 33) 34) u50 50),(R (R u34 (R (R Z1735 u2 2) u33 33) 34) u50 50)⟩,⟨(R u49 Z2692 49),(R (R (R (R Z7685 u21 21) u85 85) u122 122) u123 123),(R u49 Z2692 49),(R u49 Z2692 49)⟩,Z3774⟩,⟨⟨(R (R Z962 u3 3) u51 51),Z5746,(R (R Z962 u3 3) u51 51),(R (R Z962 u3 3) u51 51)⟩,⟨(R Z1972 u98 98),(R (R (R Z6905 u21 21) u74 74) u85 85),(R Z1972 u98 98),(R Z1972 u98 98)⟩,Z3005,Z4225⟩⟩,⟨⟨⟨Z289,Z5039,Z289,Z289⟩,⟨(R u121 (R u89 Z1284 89) 121),Z6112,(R u121 (R u89 Z1284 89) 121),(R u121 (R u89 Z1284 89) 121)⟩,⟨(R u48 Z2255 48),(R (R (R (R Z7237 u21 21) u74 74) u85 85) u125 125),(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3359⟩,⟨⟨Z542,Z5198,Z542,Z542⟩,⟨(R u96 Z1558 96),(R (R Z6404 u21 21) u85 85),(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2434 112),(R (R Z7569 u21 21) u85 85),(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3615⟩,⟨⟨Z737,Z5480,Z737,Z737⟩,⟨(R u34 Z1821 34),(R Z6747 u125 125),(R u34 Z1821 34),(R u34 Z1821 34)⟩,Z2775,Z3842⟩,⟨⟨Z1019,Z5787,Z1019,Z1019⟩,⟨Z2016,(R (R (R Z7041 u21 21) u74 74) u85 85),Z2016,Z2016⟩,(R Z3103 u123 123),Z4613⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z4665,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1025,Z5812,Z1025,Z1025⟩,⟨Z2021,(R (R Z7051 u74 74) u123 123),Z2021,Z2021⟩,Z3113⟩,⟨⟨Z296,Z5053,Z296,Z296⟩,⟨(R u121 (R u89 Z1299 89) 121),Z6134,(R u121 (R u89 Z1299 89) 121),(R u121 (R u89 Z1299 89) 121)⟩,⟨(R u112 Z2273 112),(R (R Z7288 u74 74) u123 123),(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3380⟩,⟨⟨Z554,Z5225,Z554,Z554⟩,⟨(R u32 Z1573 32),(R (R Z6460 u21 21) u85 85),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2457 48),(R (R Z7574 u21 21) u85 85),(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3620⟩,⟨⟨Z742,Z5537,Z742,Z742⟩,⟨Z1850,(R (R Z6757 u74 74) u105 105),Z1850,Z1850⟩,(R (R Z2783 u114 114) u117 117),Z3854⟩⟩,⟨⟨⟨Z179,Z4763,Z179,Z179⟩,⟨Z1138,Z5864,Z1138,Z1138⟩,⟨(R u112 Z2064 112),(R (R (R Z7115 u21 21) u85 85) u122 122),(R u112 Z2064 112),(R u112 Z2064 112)⟩,(R (R Z3206 u122 122) u125 125)⟩,⟨⟨Z340,Z5072,Z340,Z340⟩,⟨(R u89 Z1389 89),(R Z6198 u74 74),(R u89 Z1389 89),(R u89 Z1389 89)⟩,⟨Z2330,Z7371,Z2330,Z2330⟩,Z3428⟩,⟨⟨(R Z617 u74 74),Z5266,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R u96 Z1605 96),(R (R (R Z6488 u21 21) u85 85) u123 123),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2483 112),(R (R (R Z7657 u21 21) u85 85) u122 122),(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3665⟩,⟨⟨Z777,Z5603,Z777,Z777⟩,⟨(R Z1892 u33 33),(R Z6816 u123 123),(R Z1892 u33 33),(R Z1892 u33 33)⟩,Z2823,Z3876⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4883,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨Z1193,Z5974,Z1193,Z1193⟩,⟨(R u34 Z2150 34),(R Z7165 u123 123),(R u34 Z2150 34),(R u34 Z2150 34)⟩,(R u48 (R u32 Z3274 32) 48)⟩,⟨⟨Z377,Z5127,Z377,Z377⟩,⟨(R u96 Z1446 96),(R Z6268 u105 105),(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u48 Z2362 48),(R (R (R Z7432 u21 21) u85 85) u123 123),(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3488⟩,⟨⟨Z652,Z5333,Z652,Z652⟩,⟨(R u96 Z1648 96),Z6606,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨Z2672,(R (R Z7674 u21 21) u85 85),Z2672,Z2672⟩,Z3759⟩,⟨⟨Z920,Z5723,Z920,Z920⟩,⟨(R u34 Z1942 34),(R (R Z6867 u105 105) u123 123),(R u34 Z1942 34),(R u34 Z1942 34)⟩,Z2879,Z4081⟩⟩,⟨⟨⟨Z262,Z4981,Z262,Z262⟩,⟨(R u96 Z1232 96),Z6038,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2209,(R (R Z7212 u74 74) u122 122),Z2209,Z2209⟩,Z3326⟩,⟨⟨(R (R Z480 u2 2) u9 9),Z5166,(R (R Z480 u2 2) u9 9),(R (R Z480 u2 2) u9 9)⟩,⟨(R u32 Z1531 32),Z6350,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u48 Z2407 48),Z7531,(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3533⟩,⟨⟨Z697,Z5397,Z697,Z697⟩,⟨(R (R Z1787 u3 3) u33 33),(R Z6686 u125 125),(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨Z2742,(R Z7785 u123 123),Z2742,Z2742⟩,Z3810⟩,⟨⟨(R (R (R Z988 u67 67) u81 81) u115 115),Z5760,(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨Z1990,Z6963,Z1990,Z1990⟩,(R (R Z3021 u51 51) u57 57),Z4441⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z4689,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1031,Z5816,Z1031,Z1031⟩,⟨Z2027,Z7062,Z2027,Z2027⟩,Z3121⟩,⟨⟨Z300,Z5059,Z300,Z300⟩,⟨(R Z1329 u25 25),(R Z6142 u105 105),(R Z1329 u25 25),(R Z1329 u25 25)⟩,⟨(R u112 Z2280 112),(R (R Z7320 u21 21) u85 85),(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3393⟩,⟨⟨(R Z562 u67 67),Z5237,(R Z562 u67 67),(R Z562 u67 67)⟩,⟨(R u32 Z1577 32),(R (R (R Z6465 u21 21) u85 85) u105 105),(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2471 48),(R Z7598 u105 105),(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3637⟩,⟨⟨Z748,Z5543,Z748,Z748⟩,⟨Z1863,(R (R Z6767 u21 21) u85 85),Z1863,Z1863⟩,Z2789,Z3860⟩⟩,⟨⟨⟨Z185,Z4789,Z185,Z185⟩,⟨(R Z1142 u85 85),Z5871,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R u112 Z2071 112),Z7139,(R u112 Z2071 112),(R u112 Z2071 112)⟩,Z3222⟩,⟨⟨(R Z348 u67 67),Z5083,(R Z348 u67 67),(R Z348 u67 67)⟩,⟨(R u89 Z1400 89),(R Z6212 u74 74),(R u89 Z1400 89),(R u89 Z1400 89)⟩,⟨(R (R Z2344 u105 105) u125 125),(R (R Z7380 u105 105) u122 122),(R (R Z2344 u105 105) u125 125),(R (R Z2344 u105 105) u125 125)⟩,Z3436⟩,⟨⟨Z622,Z5280,Z622,Z622⟩,⟨(R u32 Z1627 32),(R Z6574 u105 105),(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u49 Z2501 49),(R (R Z7661 u21 21) u85 85),(R u49 Z2501 49),(R u49 Z2501 49)⟩,Z3675⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5649,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1899,(R (R Z6823 u21 21) u85 85),Z1899,Z1899⟩,(R (R Z2836 u115 115) u117 117),Z3880⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4910,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1198 u85 85),Z5996,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R (R (R Z2183 u98 98) u105 105) u122 122),(R Z7179 u74 74),(R (R (R Z2183 u98 98) u105 105) u122 122),(R (R (R Z2183 u98 98) u105 105) u122 122)⟩,(R u112 (R u96 Z3300 96) 112)⟩,⟨⟨Z382,Z5139,Z382,Z382⟩,⟨(R u96 Z1458 96),(R Z6286 u123 123),(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u112 Z2376 112),(R Z7485 u125 125),(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3496⟩,⟨⟨Z665,Z5363,Z665,Z665⟩,⟨(R u96 Z1653 96),(R Z6630 u105 105),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R (R Z2676 u114 114) u115 115),(R (R Z7678 u21 21) u85 85),(R (R Z2676 u114 114) u115 115),(R (R Z2676 u114 114) u115 115)⟩,Z3763⟩,⟨⟨(R (R Z932 u81 81) u114 114),Z5731,(R (R Z932 u81 81) u114 114),(R (R Z932 u81 81) u114 114)⟩,⟨Z1954,(R Z6873 u125 125),Z1954,Z1954⟩,Z2892,Z4101⟩⟩,⟨⟨⟨(R Z272 u2 2),Z5007,(R Z272 u2 2),(R Z272 u2 2)⟩,⟨(R u96 Z1241 96),Z6080,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R Z2237 u105 105),(R (R (R Z7230 u21 21) u74 74) u85 85),(R Z2237 u105 105),(R Z2237 u105 105)⟩,Z3333⟩,⟨⟨Z512,Z5183,Z512,Z512⟩,⟨(R u32 Z1535 32),Z6368,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2411 48),(R Z7543 u122 122),(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3564⟩,⟨⟨(R Z718 u74 74),Z5417,(R Z718 u74 74),(R Z718 u74 74)⟩,⟨Z1796,(R Z6731 u74 74),Z1796,Z1796⟩,⟨Z2749,(R (R Z7802 u105 105) u125 125),Z2749,Z2749⟩,Z3821⟩,⟨⟨Z999,Z5770,Z999,Z999⟩,⟨Z1997,(R (R (R Z6975 u21 21) u85 85) u105 105),Z1997,Z1997⟩,Z3054,Z4493⟩⟩⟩,⟨⟨⟨⟨Z141,Z4713,Z141,Z141⟩,⟨Z1041,Z5837,Z1041,Z1041⟩,⟨(R u48 Z2041 48),(R (R Z7083 u21 21) u85 85),(R u48 Z2041 48),(R u48 Z2041 48)⟩,Z3163⟩,⟨⟨Z309,Z5064,Z309,Z309⟩,⟨(R (R Z1359 u74 74) u122 122),(R Z6160 u122 122),(R (R Z1359 u74 74) u122 122),(R (R Z1359 u74 74) u122 122)⟩,⟨Z2295,(R (R Z7334 u21 21) u85 85),Z2295,Z2295⟩,Z3399⟩,⟨⟨Z588,Z5258,Z588,Z588⟩,⟨(R u32 Z1581 32),(R (R Z6470 u21 21) u85 85),(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2475 112),(R Z7614 u105 105),(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3644⟩,⟨⟨Z763,Z5561,Z763,Z763⟩,⟨(R Z1870 u98 98),(R Z6777 u123 123),(R Z1870 u98 98),(R Z1870 u98 98)⟩,Z2797,Z3864⟩⟩,⟨⟨⟨(R Z189 u67 67),Z4819,(R Z189 u67 67),(R Z189 u67 67)⟩,⟨Z1148,Z5934,Z1148,Z1148⟩,⟨Z2084,(R Z7151 u125 125),Z2084,Z2084⟩,Z3234⟩,⟨⟨Z353,Z5104,Z353,Z353⟩,⟨(R u32 Z1420 32),(R (R Z6228 u74 74) u123 123),(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2348,(R (R Z7411 u21 21) u85 85),Z2348,Z2348⟩,Z3451⟩,⟨⟨Z634,Z5303,Z634,Z634⟩,⟨(R u32 Z1636 32),Z6582,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨Z2646,(R (R (R Z7665 u21 21) u85 85) u123 123),Z2646,Z2646⟩,Z3697⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5687,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R Z1919 u97 97),(R (R (R Z6827 u21 21) u85 85) u123 123),(R Z1919 u97 97),(R Z1919 u97 97)⟩,Z2841,Z3885⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4927,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u32 Z1209 32),Z6008,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R (R (R (R Z2187 u74 74) u98 98) u105 105) u122 122),(R (R Z7185 u74 74) u122 122),(R (R (R (R Z2187 u74 74) u98 98) u105 105) u122 122),(R (R (R (R Z2187 u74 74) u98 98) u105 105) u122 122)⟩,Z3317⟩,⟨⟨Z405,Z5144,Z405,Z405⟩,⟨(R u89 Z1498 89),(R (R Z6303 u21 21) u85 85),(R u89 Z1498 89),(R u89 Z1498 89)⟩,⟨(R u112 Z2387 112),(R (R Z7504 u21 21) u85 85),(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3505⟩,⟨⟨Z669,Z5375,Z669,Z669⟩,⟨(R u96 Z1657 96),(R (R Z6646 u105 105) u123 123),(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u49 Z2682 49),(R (R (R Z7682 u21 21) u85 85) u122 122),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3769⟩,⟨⟨(R Z958 u51 51),Z5743,(R Z958 u51 51),(R Z958 u51 51)⟩,⟨Z1966,(R Z6894 u105 105),Z1966,Z1966⟩,(R (R Z2967 u50 50) u57 57),Z4169⟩⟩,⟨⟨⟨Z286,Z5028,Z286,Z286⟩,⟨(R u96 Z1247 96),(R Z6102 u74 74),(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R (R Z2241 u105 105) u123 123),(R (R (R Z7234 u21 21) u74 74) u85 85),(R (R Z2241 u105 105) u123 123),(R (R Z2241 u105 105) u123 123)⟩,Z3341⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z5189,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u96 Z1549 96),(R Z6394 u123 123),(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2431 112),(R (R Z7550 u105 105) u123 123),(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3594⟩,⟨⟨Z724,Z5464,Z724,Z724⟩,⟨Z1818,Z6742,Z1818,Z1818⟩,⟨(R Z2757 u50 50),(R (R Z7828 u105 105) u123 123),(R Z2757 u50 50),(R Z2757 u50 50)⟩,Z3830⟩,⟨⟨Z1016,Z5780,Z1016,Z1016⟩,⟨Z2009,(R (R (R Z6979 u21 21) u85 85) u122 122),Z2009,Z2009⟩,Z3078,Z4561⟩⟩⟩,⟨⟨⟨⟨(R (R Z162 u2 2) u3 3),Z4745,(R (R Z162 u2 2) u3 3),(R (R Z162 u2 2) u3 3)⟩,⟨Z1121,Z5852,Z1121,Z1121⟩,⟨(R u48 Z2048 48),(R (R (R Z7111 u21 21) u85 85) u105 105),(R u48 Z2048 48),(R u48 Z2048 48)⟩,Z3182⟩,⟨⟨(R Z322 u3 3),Z5068,(R Z322 u3 3),(R Z322 u3 3)⟩,⟨Z1380,(R Z6178 u74 74),Z1380,Z1380⟩,⟨Z2312,(R (R Z7339 u21 21) u85 85),Z2312,Z2312⟩,Z3420⟩,⟨⟨(R Z612 u74 74),Z5262,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨(R u96 Z1601 96),(R (R Z6480 u21 21) u85 85),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2479 112),(R (R (R Z7653 u21 21) u85 85) u105 105),(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3651⟩,⟨⟨Z772,Z5580,Z772,Z772⟩,⟨Z1880,(R (R Z6794 u21 21) u85 85),Z1880,Z1880⟩,(R Z2810 u51 51),Z3869⟩⟩,⟨⟨⟨Z194,Z4860,Z194,Z194⟩,⟨Z1180,Z5958,Z1180,Z1180⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R Z7155 u105 105) u122 122),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,(R (R Z3259 u123 123) u125 125)⟩,⟨⟨Z359,Z5111,Z359,Z359⟩,⟨(R u32 Z1432 32),Z6258,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u48 Z2352 48),(R (R Z7428 u21 21) u85 85),(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3460⟩,⟨⟨Z645,Z5308,Z645,Z645⟩,⟨(R u96 Z1644 96),(R Z6598 u125 125),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R (R Z2650 u50 50) u51 51),(R (R (R Z7669 u21 21) u85 85) u105 105),(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,Z3704⟩,⟨⟨Z894,Z5707,Z894,Z894⟩,⟨Z1924,(R Z6853 u122 122),Z1924,Z1924⟩,Z2867,Z4009⟩⟩,⟨⟨⟨Z251,Z4945,Z251,Z251⟩,⟨(R u32 Z1218 32),(R Z6020 u122 122),(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2203,(R Z7198 u74 74),Z2203,Z2203⟩,Z3321⟩,⟨⟨Z471,Z5148,Z471,Z471⟩,⟨(R u32 Z1521 32),Z6328,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u48 Z2402 48),(R (R Z7508 u21 21) u85 85),(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3514⟩,⟨⟨Z678,Z5380,Z678,Z678⟩,⟨(R (R u34 (R (R Z1736 u2 2) u33 33) 34) u50 50),(R Z6668 u123 123),(R (R u34 (R (R Z1736 u2 2) u33 33) 34) u50 50),(R (R u34 (R (R Z1736 u2 2) u33 33) 34) u50 50)⟩,⟨(R u49 Z2693 49),(R (R (R (R Z7686 u21 21) u85 85) u122 122) u125 125),(R u49 Z2693 49),(R u49 Z2693 49)⟩,Z3794⟩,⟨⟨Z967,Z5749,Z967,Z967⟩,⟨Z1974,(R (R Z6920 u21 21) u85 85),Z1974,Z1974⟩,Z3006,Z4233⟩⟩,⟨⟨⟨Z291,Z5040,Z291,Z291⟩,⟨(R u121 (R u89 Z1287 89) 121),Z6114,(R u121 (R u89 Z1287 89) 121),(R u121 (R u89 Z1287 89) 121)⟩,⟨(R u48 Z2259 48),(R (R Z7262 u74 74) u122 122),(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3361⟩,⟨⟨Z544,Z5203,Z544,Z544⟩,⟨(R u96 Z1559 96),Z6418,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2435 112),(R (R Z7570 u21 21) u85 85),(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3616⟩,⟨⟨Z738,Z5501,Z738,Z738⟩,⟨(R u34 Z1822 34),(R Z6748 u74 74),(R u34 Z1822 34),(R u34 Z1822 34)⟩,Z2776,Z3847⟩,⟨⟨Z1021,Z5788,Z1021,Z1021⟩,⟨Z2017,(R Z7045 u74 74),Z2017,Z2017⟩,(R Z3104 u122 122),Z4649⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4669,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1027,Z5813,Z1027,Z1027⟩,⟨Z2022,(R (R Z7056 u21 21) u85 85),Z2022,Z2022⟩,Z3114⟩,⟨⟨Z297,Z5056,Z297,Z297⟩,⟨(R u89 (R Z1301 u81 81) 89),Z6136,(R u89 (R Z1301 u81 81) 89),(R u89 (R Z1301 u81 81) 89)⟩,⟨(R u112 Z2274 112),(R (R Z7295 u21 21) u85 85),(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3384⟩,⟨⟨Z557,Z5227,Z557,Z557⟩,⟨(R u32 Z1574 32),(R (R Z6461 u21 21) u85 85),(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2458 48),(R (R (R Z7575 u21 21) u85 85) u122 122),(R u48 Z2458 48),(R u48 Z2458 48)⟩,Z3632⟩,⟨⟨Z745,Z5538,Z745,Z745⟩,⟨Z1852,(R Z6760 u74 74),Z1852,Z1852⟩,(R (R Z2785 u114 114) u117 117),Z3855⟩⟩,⟨⟨⟨Z180,Z4773,Z180,Z180⟩,⟨Z1139,Z5865,Z1139,Z1139⟩,⟨(R u112 Z2065 112),(R (R (R Z7116 u21 21) u85 85) u123 123),(R u112 Z2065 112),(R u112 Z2065 112)⟩,(R (R Z3207 u122 122) u125 125)⟩,⟨⟨Z342,Z5077,Z342,Z342⟩,⟨Z1394,(R Z6202 u74 74),Z1394,Z1394⟩,⟨Z2336,(R Z7375 u123 123),Z2336,Z2336⟩,Z3430⟩,⟨⟨Z618,Z5267,Z618,Z618⟩,⟨(R u96 Z1606 96),(R (R (R Z6490 u21 21) u85 85) u125 125),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2484 112),(R (R (R Z7658 u21 21) u85 85) u123 123),(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3666⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5608,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R Z1894 u33 33),(R (R Z6820 u21 21) u85 85),(R Z1894 u33 33),(R Z1894 u33 33)⟩,Z2833,Z3877⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4900,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R Z1195 u85 85),(R (R Z5982 u21 21) u85 85),(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u34 Z2153 34),(R Z7166 u125 125),(R u34 Z2153 34),(R u34 Z2153 34)⟩,(R u48 (R u32 Z3280 32) 48)⟩,⟨⟨Z378,Z5128,Z378,Z378⟩,⟨(R u96 Z1450 96),Z6272,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u48 Z2363 48),(R (R (R Z7433 u21 21) u85 85) u125 125),(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3489⟩,⟨⟨Z657,Z5336,Z657,Z657⟩,⟨(R u96 Z1649 96),Z6616,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2673,(R (R (R Z7675 u21 21) u85 85) u122 122),Z2673,Z2673⟩,Z3760⟩,⟨⟨Z921,Z5724,Z921,Z921⟩,⟨(R u34 Z1943 34),(R (R Z6868 u105 105) u125 125),(R u34 Z1943 34),(R u34 Z1943 34)⟩,Z2887,Z4085⟩⟩,⟨⟨⟨Z263,Z4984,Z263,Z263⟩,⟨(R u96 Z1235 96),Z6040,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2224,(R (R (R Z7215 u21 21) u74 74) u85 85),Z2224,Z2224⟩,Z3327⟩,⟨⟨(R (R Z481 u2 2) u9 9),Z5167,(R (R Z481 u2 2) u9 9),(R (R Z481 u2 2) u9 9)⟩,⟨(R u32 Z1532 32),Z6352,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2408 48),(R Z7538 u125 125),(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3534⟩,⟨⟨Z705,Z5409,Z705,Z705⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),(R Z6698 u125 125),(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨Z2743,(R Z7792 u123 123),Z2743,Z2743⟩,Z3813⟩,⟨⟨Z989,Z5764,Z989,Z989⟩,⟨Z1992,(R Z6964 u105 105),Z1992,Z1992⟩,(R (R Z3023 u51 51) u57 57),Z4449⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z4693,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1035,Z5830,Z1035,Z1035⟩,⟨Z2028,Z7063,Z2028,Z2028⟩,(R Z3127 u57 57)⟩,⟨⟨Z302,Z5061,Z302,Z302⟩,⟨Z1333,Z6146,Z1333,Z1333⟩,⟨(R u112 Z2285 112),Z7323,(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3394⟩,⟨⟨(R Z564 u67 67),Z5242,(R Z564 u67 67),(R Z564 u67 67)⟩,⟨(R u32 Z1578 32),(R (R (R Z6466 u21 21) u85 85) u105 105),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2472 112),(R Z7603 u123 123),(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3639⟩,⟨⟨Z749,Z5547,Z749,Z749⟩,⟨(R Z1865 u98 98),Z6770,(R Z1865 u98 98),(R Z1865 u98 98)⟩,Z2791,Z3861⟩⟩,⟨⟨⟨Z186,Z4792,Z186,Z186⟩,⟨(R Z1143 u85 85),Z5872,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨(R u112 Z2073 112),(R Z7143 u123 123),(R u112 Z2073 112),(R u112 Z2073 112)⟩,Z3224⟩,⟨⟨(R Z349 u67 67),Z5091,(R Z349 u67 67),(R Z349 u67 67)⟩,⟨Z1403,(R Z6216 u74 74),Z1403,Z1403⟩,⟨(R Z2345 u125 125),(R Z7386 u123 123),(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3437⟩,⟨⟨Z627,Z5284,Z627,Z627⟩,⟨(R u32 Z1628 32),(R Z6576 u105 105),(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u57 57),(R (R Z7662 u21 21) u85 85),(R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u57 57),(R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u57 57)⟩,Z3677⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5652,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1901,(R (R Z6824 u21 21) u85 85),Z1901,Z1901⟩,(R Z2838 u115 115),Z3881⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4911,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1199,Z5998,Z1199,Z1199⟩,⟨(R (R (R Z2184 u74 74) u98 98) u105 105),(R Z7180 u74 74),(R (R (R Z2184 u74 74) u98 98) u105 105),(R (R (R Z2184 u74 74) u98 98) u105 105)⟩,(R u112 (R u96 Z3306 96) 112)⟩,⟨⟨Z386,Z5140,Z386,Z386⟩,⟨Z1466,(R Z6288 u123 123),Z1466,Z1466⟩,⟨(R u112 Z2377 112),(R (R Z7489 u21 21) u85 85),(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3498⟩,⟨⟨Z666,Z5368,Z666,Z666⟩,⟨(R u96 Z1654 96),(R Z6632 u105 105),(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R (R Z2677 u114 114) u115 115),(R (R (R Z7679 u21 21) u85 85) u122 122),(R (R Z2677 u114 114) u115 115),(R (R Z2677 u114 114) u115 115)⟩,Z3764⟩,⟨⟨(R (R Z933 u81 81) u114 114),Z5732,(R (R Z933 u81 81) u114 114),(R (R Z933 u81 81) u114 114)⟩,⟨Z1958,(R Z6879 u123 123),Z1958,Z1958⟩,Z2958,Z4109⟩⟩,⟨⟨⟨Z276,Z5012,Z276,Z276⟩,⟨(R u96 Z1242 96),Z6084,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R (R Z2238 u105 105) u123 123),(R (R (R (R Z7231 u21 21) u74 74) u85 85) u105 105),(R (R Z2238 u105 105) u123 123),(R (R Z2238 u105 105) u123 123)⟩,Z3335⟩,⟨⟨Z518,Z5184,Z518,Z518⟩,⟨(R u96 Z1546 96),Z6380,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2428 112),(R Z7544 u123 123),(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3566⟩,⟨⟨(R Z720 u74 74),Z5422,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R (R (R Z1814 u67 67) u97 97) u115 115),Z6732,(R (R (R Z1814 u67 67) u97 97) u115 115),(R (R (R Z1814 u67 67) u97 97) u115 115)⟩,⟨Z2750,(R Z7814 u125 125),Z2750,Z2750⟩,Z3823⟩,⟨⟨Z1005,Z5771,Z1005,Z1005⟩,⟨Z2002,(R (R Z6976 u21 21) u85 85),Z2002,Z2002⟩,Z3067,Z4501⟩⟩⟩,⟨⟨⟨⟨Z158,Z4721,Z158,Z158⟩,⟨Z1095,Z5841,Z1095,Z1095⟩,⟨(R u48 Z2044 48),(R (R Z7095 u21 21) u85 85),(R u48 Z2044 48),(R u48 Z2044 48)⟩,Z3175⟩,⟨⟨Z310,Z5065,Z310,Z310⟩,⟨Z1360,(R Z6162 u123 123),Z1360,Z1360⟩,⟨Z2308,(R (R Z7335 u21 21) u85 85),Z2308,Z2308⟩,Z3412⟩,⟨⟨Z590,Z5259,Z590,Z590⟩,⟨(R u32 Z1582 32),(R (R Z6472 u21 21) u85 85),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2476 112),(R (R Z7616 u105 105) u123 123),(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3645⟩,⟨⟨Z764,Z5566,Z764,Z764⟩,⟨Z1871,(R (R Z6781 u21 21) u85 85),Z1871,Z1871⟩,Z2801,Z3866⟩⟩,⟨⟨⟨(R Z190 u67 67),Z4821,(R Z190 u67 67),(R Z190 u67 67)⟩,⟨Z1167,(R Z5943 u122 122),Z1167,Z1167⟩,⟨(R (R Z2105 u9 9) u33 33),(R Z7152 u105 105),(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,Z3235⟩,⟨⟨Z354,Z5105,Z354,Z354⟩,⟨(R u32 Z1426 32),Z6238,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u48 Z2349 48),(R (R Z7425 u21 21) u85 85),(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3452⟩,⟨⟨Z638,Z5304,Z638,Z638⟩,⟨(R u32 Z1640 32),Z6588,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨Z2647,(R (R (R Z7666 u21 21) u85 85) u125 125),Z2647,Z2647⟩,Z3699⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5692,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R Z1920 u97 97) u117 117),(R (R (R Z6828 u21 21) u85 85) u125 125),(R (R Z1920 u97 97) u117 117),(R (R Z1920 u97 97) u117 117)⟩,Z2864,Z3886⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4931,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u32 Z1210 32),Z6012,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R (R (R Z2188 u74 74) u98 98) u122 122),(R (R Z7186 u74 74) u123 123),(R (R (R Z2188 u74 74) u98 98) u122 122),(R (R (R Z2188 u74 74) u98 98) u122 122)⟩,Z3318⟩,⟨⟨(R u65 Z443 65),Z5145,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u89 Z1504 89),(R (R Z6304 u21 21) u85 85),(R u89 Z1504 89),(R u89 Z1504 89)⟩,⟨(R u112 Z2388 112),(R (R (R Z7505 u21 21) u85 85) u105 105),(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3506⟩,⟨⟨Z670,Z5377,Z670,Z670⟩,⟨(R u96 Z1658 96),(R (R Z6648 u105 105) u123 123),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u49 Z2686 49),(R (R (R Z7683 u21 21) u85 85) u123 123),(R u49 Z2686 49),(R u49 Z2686 49)⟩,Z3771⟩,⟨⟨(R (R Z959 u3 3) u51 51),Z5744,(R (R Z959 u3 3) u51 51),(R (R Z959 u3 3) u51 51)⟩,⟨Z1970,Z6895,Z1970,Z1970⟩,(R (R Z2970 u50 50) u57 57),Z4173⟩⟩,⟨⟨⟨Z287,Z5030,Z287,Z287⟩,⟨(R u89 Z1281 89),(R Z6104 u74 74),(R u89 Z1281 89),(R u89 Z1281 89)⟩,⟨(R u48 Z2248 48),(R (R (R (R Z7235 u21 21) u74 74) u85 85) u122 122),(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3351⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z5192,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u96 Z1556 96),(R (R Z6402 u21 21) u85 85),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2432 112),(R (R Z7565 u122 122) u125 125),(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3613⟩,⟨⟨Z735,Z5476,Z735,Z735⟩,⟨(R u34 Z1819 34),Z6744,(R u34 Z1819 34),(R u34 Z1819 34)⟩,⟨(R Z2759 u50 50),(R (R (R Z7830 u105 105) u122 122) u123 123),(R Z2759 u50 50),(R Z2759 u50 50)⟩,Z3831⟩,⟨⟨Z1017,Z5785,Z1017,Z1017⟩,⟨Z2014,(R (R (R Z6980 u21 21) u85 85) u123 123),Z2014,Z2014⟩,(R (R Z3100 u122 122) u123 123),Z4565⟩⟩⟩,⟨⟨⟨⟨(R (R Z164 u2 2) u3 3),Z4751,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨Z1133,Z5858,Z1133,Z1133⟩,⟨(R u48 Z2050 48),(R (R Z7112 u21 21) u85 85),(R u48 Z2050 48),(R u48 Z2050 48)⟩,Z3184⟩,⟨⟨(R Z326 u3 3),Z5069,(R Z326 u3 3),(R Z326 u3 3)⟩,⟨(R Z1381 u25 25),(R (R (R Z6185 u21 21) u74 74) u85 85),(R Z1381 u25 25),(R Z1381 u25 25)⟩,⟨Z2313,(R (R (R Z7340 u21 21) u85 85) u122 122),Z2313,Z2313⟩,Z3422⟩,⟨⟨(R Z613 u74 74),Z5263,(R Z613 u74 74),(R Z613 u74 74)⟩,⟨(R u96 Z1602 96),(R (R (R Z6482 u21 21) u85 85) u122 122),(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2480 112),(R (R Z7654 u21 21) u85 85),(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3658⟩,⟨⟨Z773,Z5581,Z773,Z773⟩,⟨Z1881,(R (R Z6806 u21 21) u85 85),Z1881,Z1881⟩,(R Z2813 u51 51),Z3873⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4861,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1181,(R Z5962 u74 74),Z1181,Z1181⟩,⟨(R u34 Z2144 34),(R (R Z7156 u105 105) u123 123),(R u34 Z2144 34),(R u34 Z2144 34)⟩,(R (R Z3260 u123 123) u125 125)⟩,⟨⟨Z365,Z5114,Z365,Z365⟩,⟨(R u96 Z1440 96),Z6260,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u48 Z2359 48),(R (R Z7429 u21 21) u85 85),(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z3462⟩,⟨⟨Z647,Z5309,Z647,Z647⟩,⟨(R u96 Z1645 96),(R Z6600 u125 125),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R (R Z2651 u50 50) u51 51),(R (R (R (R Z7670 u21 21) u85 85) u105 105) u122 122),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,Z3706⟩,⟨⟨(R (R Z906 u2 2) u50 50),Z5712,(R (R Z906 u2 2) u50 50),(R (R Z906 u2 2) u50 50)⟩,⟨(R u34 Z1930 34),(R Z6854 u123 123),(R u34 Z1930 34),(R u34 Z1930 34)⟩,Z2869,Z4049⟩⟩,⟨⟨⟨Z256,Z4956,Z256,Z256⟩,⟨(R u32 Z1219 32),(R Z6026 u125 125),(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2204,(R (R (R Z7203 u21 21) u74 74) u85 85),Z2204,Z2204⟩,Z3322⟩,⟨⟨Z472,Z5152,Z472,Z472⟩,⟨(R u32 Z1522 32),(R Z6338 u122 122),(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u48 Z2403 48),(R (R (R Z7509 u21 21) u85 85) u122 122),(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3527⟩,⟨⟨Z680,Z5381,Z680,Z680⟩,⟨(R (R u34 (R (R Z1737 u2 2) u33 33) 34) u50 50),(R Z6670 u125 125),(R (R u34 (R (R Z1737 u2 2) u33 33) 34) u50 50),(R (R u34 (R (R Z1737 u2 2) u33 33) 34) u50 50)⟩,⟨(R u49 Z2698 49),(R (R (R (R Z7687 u21 21) u85 85) u123 123) u125 125),(R u49 Z2698 49),(R u49 Z2698 49)⟩,Z3799⟩,⟨⟨(R (R Z984 u81 81) u115 115),Z5757,(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,⟨(R Z1976 u98 98),(R (R Z6934 u21 21) u85 85),(R Z1976 u98 98),(R Z1976 u98 98)⟩,Z3009,Z4237⟩⟩,⟨⟨⟨Z292,Z5046,Z292,Z292⟩,⟨(R u121 (R u89 Z1290 89) 121),Z6118,(R u121 (R u89 Z1290 89) 121),(R u121 (R u89 Z1290 89) 121)⟩,⟨(R u48 Z2260 48),(R (R (R Z7276 u74 74) u105 105) u123 123),(R u48 Z2260 48),(R u48 Z2260 48)⟩,Z3368⟩,⟨⟨Z545,Z5211,Z545,Z545⟩,⟨(R u96 Z1560 96),(R Z6422 u105 105),(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2436 112),(R (R (R Z7571 u21 21) u85 85) u105 105),(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3617⟩,⟨⟨Z739,Z5505,Z739,Z739⟩,⟨Z1828,(R (R (R Z6752 u21 21) u74 74) u85 85),Z1828,Z1828⟩,Z2780,Z3848⟩,⟨⟨Z1022,Z5801,Z1022,Z1022⟩,⟨Z2018,(R (R Z7046 u74 74) u105 105),Z2018,Z2018⟩,Z3107,Z4653⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25610 ok25610)
