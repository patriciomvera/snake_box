import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1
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
private def s14250 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1107994368172539974) (lf 57349) (lf 57349)) (lf 630789) (lf 3440961) (lf 74774978379784)) (node (lf 9346855575561) (lf 135804250415315) (lf 3383707) (lf 134151425605646)) (node (lf 86441664369572614550798358) (lf 1974445) (lf 9371783745845017919518) (lf 945838393307840534)) (node (lf 135802102669463) (lf 1056881) (lf 17248976946) (lf 108862657904710))) (node (node (lf 1155205) (lf 14027399305) (lf 3391821) (lf 675616913275142156)) (node (lf 14295441541) (lf 67626341195803) (lf 9371783738148436525072) (lf 78073513459726)) (node (lf 1324083581899038726) (lf 139104933028053) (lf 9372080996614564446262) (lf 108856349081626)) (node (lf 4228341787) (lf 3482023) (lf 630578719588712456) (lf 135250937069686))) (node (node (lf 40134926082057) (lf 114912858267791) (lf 3211631) (lf 945832893064986636)) (node (lf 963857191877664914) (lf 8389369885) (lf 9150296715071022415900) (lf 90170020413462)) (node (lf 11611185293) (lf 136356019486902) (lf 141296774234126) (lf 134153706717210)) (node (lf 4094074909) (lf 3293467) (lf 7748308125674411048968) (lf 8187887654))) (node (node (lf 1155085) (lf 117661972979858) (lf 3449251) (lf 675618011981463566)) (node (lf 50031738707979) (lf 2105567) (lf 8043699236229295472668) (lf 945838390623223830)) (node (lf 1378133375302656018) (lf 1711438235534573628) (lf 17247977498) (lf 108862657576998)) (node (lf 1564857) (lf 3260715) (lf 945846090828759048) (lf 134154512121906)))) (node (node (node (node (lf 155655) (lf 8188182602) (lf 155655) (lf 155655)) (lf 1468216364308684806) (lf 3547567) (lf 134149546000392)) (node (lf 7674638256168252850316) (lf 135804116164807) (lf 5829873768000938803216) (lf 78070291939342)) (node (lf 270365) (lf 16980517037) (lf 9298140884738121613342) (lf 1108019658819026966)) (node (lf 135252279746710) (lf 2105585) (lf 141300532625478) (lf 115459727441994))) (node (node (lf 1543577607) (lf 1486237360156401674) (lf 3277139) (lf 891789696731136012)) (node (lf 954862087519223940) (lf 67626072629275) (lf 5829873772398985314328) (lf 82465922433046)) (node (lf 1333096279248805896) (lf 138555110105300) (lf 9371900854828492554298) (lf 16374874138)) (node (lf 8254873627) (lf 3244301) (lf 5534662808028219293704) (lf 7382384678))) (node (node (lf 1138699) (lf 7583965261) (lf 3342703) (lf 76970780409868)) (node (lf 10330573028833030774792) (lf 8523604059) (lf 8043537106642709839900) (lf 1107975678353915926)) (node (lf 7449468967) (lf 1693423836756377656) (lf 1157560354231730198) (lf 16375169050)) (node (lf 8389107741) (lf 3490077) (lf 74769341038600) (lf 16375463974))) (node (node (lf 81000834017446539126980612) (lf 14564368595) (lf 3219847) (lf 1098960781980123150)) (node (lf 85232590957989897410068490) (lf 2105561) (lf 9298140883638609985564) (lf 82471559774230)) (node (lf 169328817668149) (lf 1153060609204125884) (lf 141300533067846) (lf 16375906342)) (node (lf 2105533) (lf 3195187) (lf 90169081282568) (lf 8188182578)))) (node (node (node (node (lf 9799024772) (lf 134154512449618) (lf 9799024772) (lf 9799024772)) (lf 13826064583) (lf 3293511) (lf 1098993766926794760)) (node (lf 5570224147) (lf 5973385241) (lf 8043492064049366286352) (lf 78073513164814)) (node (lf 1319069) (lf 69826572574799) (lf 9298140892434703007788) (lf 11006263322)) (node (lf 3825639465) (lf 3227907) (lf 141303753916526) (lf 11006853194))) (node (node (lf 2617368583) (lf 12249052440094493458444) (lf 3539291) (lf 90169349128204)) (node (lf 30238650343447) (lf 14765744338) (lf 8043492068447412797464) (lf 945838390623027222)) (node (lf 828759099802157192) (lf 1135043461982617780) (lf 9371927876426256826426) (lf 4966465562)) (node (lf 12752224443) (lf 3293455) (lf 7305550239107557474312) (lf 945864778902454310))) (node (node (lf 5033271307) (lf 16174948553) (lf 3506545) (lf 1098987170125365260)) (node (lf 50029859676187) (lf 14967070935) (lf 8043591149838238384156) (lf 82468338450454)) (node (lf 3288719405) (lf 68727731871803) (lf 10805133338) (lf 1108000964973576218)) (node (lf 8523341883) (lf 3211559) (lf 945830694041632776) (lf 16375562278))) (node (node (lf 7527046286980976582794) (lf 1761367) (lf 3342715) (lf 78068681228302)) (node (lf 10478164982626875817996) (lf 16712081577) (lf 8043555122140730982430) (lf 891795197779296278)) (node (lf 1499191) (lf 115457138711704186634616894) (lf 11006910574) (lf 11006459954)) (node (lf 2105521) (lf 3326259) (lf 74774172975112) (lf 134153706750022)))) (node (node (node (lf 106501) (lf 4899528713) (lf 3244363) (lf 1107960283043577864)) (node (lf 1237139) (lf 14564368585) (lf 7822257235954015617040) (lf 1107963581577969678)) (node (lf 98967590600869) (lf 1648386740299874350) (lf 9297996782744185028662) (lf 11006754842)) (node (lf 16711622809) (lf 3318163) (lf 17248977018) (lf 16375906414))) (node (node (lf 4765048839) (lf 61028197556295) (lf 3473761) (lf 134151425589260)) (node (lf 47830836371463) (lf 6241869853) (lf 6862900449926877265948) (lf 82471559577622)) (node (lf 163831125229578) (lf 1684415537855774774) (lf 88519813840904) (lf 135247849472026)) (node (lf 4094124077) (lf 3293463) (lf 675614713446580232) (lf 115454224449574))) (node (node (lf 221195) (lf 1522263958689046546) (lf 3277175) (lf 945832894944395276)) (node (lf 32437673615371) (lf 17114587351) (lf 8855274910680699322396) (lf 1107967979624382486)) (node (lf 16174686353) (lf 1702428837122097210) (lf 10805428250) (lf 8188182554)) (node (lf 8523341855) (lf 3326247) (lf 90169080594440) (lf 108859839004722))) (node (node (lf 113809185431691) (lf 65426781003799) (lf 3441021) (lf 891802895702867982)) (node (lf 1302559) (lf 16107765928) (lf 8043618172535514284062) (lf 1107967979624677398)) (node (lf 30239992635415) (lf 140754602934462) (lf 17247387686) (lf 135250937036850)) (node (lf 696393) (lf 3391803) (lf 74771757154312) (lf 945864781586907206))))) (node (node (node (node (node (lf 90117) (lf 115456103563338) (lf 90117) (lf 90117)) (lf 696325) (lf 3473729) (lf 1098987169856929800)) (node (lf 82209907429036952849072140) (lf 119311441649815) (lf 3441023) (lf 1107975677817045006)) (node (lf 86441664369572614550765582) (lf 2072749) (lf 8043699237328807100446) (lf 134150485819414)) (node (lf 104465954168982) (lf 2105599) (lf 141303753916466) (lf 134153707487302))) (node (node (lf 11074117765) (lf 972891882211819656) (lf 3457357) (lf 9076473701182937939980)) (node (lf 14295670941) (lf 67626072694859) (lf 8043681215233716191248) (lf 1098993767329447950)) (node (lf 1324087979945549830) (lf 139104933028021) (lf 8043681238323460374586) (lf 4966367258)) (node (lf 3959840795) (lf 3514795) (lf 7748263089678137262088) (lf 108856349179942))) (node (node (lf 900812294115631236) (lf 122609439662223) (lf 3244399) (lf 134149814140940)) (node (lf 963870386017198226) (lf 14832853205) (lf 9297870667660967264284) (lf 945846091768283158)) (node (lf 846773498580074636) (lf 139654554370230) (lf 141296774529038) (lf 108859839004698)) (node (lf 8389107765) (lf 3375389) (lf 1098960781577469960) (lf 134154512121894))) (node (node (lf 24740957921293) (lf 119860996235410) (lf 3473785) (lf 675618012786769934)) (node (lf 85232590831888008332066826) (lf 1826977) (lf 8043735265026314502172) (lf 82470754467862)) (node (lf 1378133375436873746) (lf 1711438235534327868) (lf 11006165025) (lf 11006459942)) (node (lf 1564833) (lf 3309867) (lf 90169081184264) (lf 115456908869682)))) (node (node (node (node (lf 1161938600137375748) (lf 16375562314) (lf 1161938600137375748) (lf 1161938600137375748)) (lf 1468220762355195910) (lf 3293509) (lf 1107960283043282952)) (node (lf 1204243) (lf 118211661586583) (lf 6862891436130552741904) (lf 945833992576614414)) (node (lf 270361) (lf 16174915757) (lf 9371927861033094037534) (lf 134150485917718)) (node (lf 135252682399894) (lf 3162371) (lf 141301337702474) (lf 11006754890))) (node (node (lf 2617319431) (lf 1486237360290619402) (lf 3293523) (lf 134149814042636)) (node (lf 954862087519273092) (lf 104576584825608357357961242) (lf 6862891440528599253016) (lf 82466727739414)) (node (lf 11879653541) (lf 138555110105268) (lf 8855419042361449857082) (lf 135247849373722)) (node (lf 94905178124558541550665754) (lf 3293453) (lf 738668413341253640) (lf 16374972454))) (node (node (lf 1006739467) (lf 5436448785) (lf 3408241) (lf 945832893065084940)) (node (lf 10268893321) (lf 6376087583) (lf 6862963500321660567580) (lf 90170020806678)) (node (lf 7449468943) (lf 16712130805) (lf 11007172634) (lf 135247849668634)) (node (lf 4228341815) (lf 3359007) (lf 74770146344968) (lf 135247849963558))) (node (node (lf 81000834017453136196747268) (lf 134705007206611) (lf 3244411) (lf 9076473702282449567758)) (node (lf 1286173) (lf 2105553) (lf 9371927859933582409756) (lf 891795196973989910)) (node (lf 134702859460773) (lf 2089087) (lf 11006459937) (lf 135250937036838)) (node (lf 1515681) (lf 3227955) (lf 74770146443272) (lf 135256305745970)))) (node (node (node (lf 1089541) (lf 14362935495) (lf 3342663) (lf 9076743914961557405704)) (node (lf 3422773267) (lf 5973286937) (lf 6862963493724590800912) (lf 78070292037646)) (node (lf 1319065) (lf 69826572574767) (lf 8043618184630142189620) (lf 108862657576986)) (node (lf 3825639449) (lf 3260675) (lf 17247977582) (lf 115459727671378))) (node (node (lf 4764852231) (lf 120960239378572) (lf 3318163) (lf 891802895568650252)) (node (lf 30238650327059) (lf 14899962066) (lf 8043618169236979400728) (lf 82470754271254)) (node (lf 163831125229612) (lf 2023543) (lf 10805583898) (lf 115454224252954)) (node (lf 1540283) (lf 3490065) (lf 1098956383530893320) (lf 134153706717222))) (node (node (lf 1812062219) (lf 16174948497) (lf 3539313) (lf 945832893065281548)) (node (lf 50031738724379) (lf 14967070927) (lf 9371765730346996776988) (lf 945838390623125526)) (node (lf 3288703017) (lf 69827243499579) (lf 17247584282) (lf 115456908869658)) (node (lf 4228309039) (lf 3227943) (lf 74774172876808) (lf 135248118464550))) (node (node (lf 7527046286980976582788) (lf 65426915254343) (lf 3375485) (lf 78073513066510)) (node (lf 10478164998020239958042) (lf 16711753897) (lf 6862999530218191224862) (lf 945838390623420438)) (node (lf 31339772796967) (lf 115457138711701987074490430) (lf 17248977060) (lf 115459727441970)) (node (lf 9445588753034933305504) (lf 3375413) (lf 134149545705480) (lf 1107994367903744070)))) (node (node (node (lf 9463472261) (lf 114912455614601) (lf 3260747) (lf 134149546393608)) (node (lf 1728659) (lf 16711884953) (lf 8043618164838932889616) (lf 1098987170259582990)) (node (lf 94569275629700) (lf 1974385) (lf 9371783759039157452854) (lf 135250937036826)) (node (lf 4094124059) (lf 3326211) (lf 5239505895649074839560) (lf 135250937036910))) (node (node (lf 1122313) (lf 43435743043599) (lf 3490145) (lf 90169349718028)) (node (lf 47832447049751) (lf 6241820749) (lf 7526983236581629083676) (lf 90170020118550)) (node (lf 1417261) (lf 140204444672183) (lf 88520081489932) (lf 8187691034)) (node (lf 4094124061) (lf 3490073) (lf 675614714251886600) (lf 7382581286))) (node (node (lf 5033385995) (lf 1522266157712302098) (lf 3309943) (lf 945832895749701644)) (node (lf 50029859659787) (lf 17114587343) (lf 9150422815860589019164) (lf 82471559675926)) (node (lf 32439284441139) (lf 1702429936633724986) (lf 17247879194) (lf 16375562266)) (node (lf 17114325175) (lf 3424553) (lf 90169080692744) (lf 7382581298))) (node (node (lf 113810124955787) (lf 65426780905495) (lf 3473789) (lf 90169483542542)) (node (lf 17044242358287) (lf 16644636840) (lf 8855274911780210950174) (lf 945838392502534166)) (node (lf 65424633258023) (lf 1056895) (lf 17247879206) (lf 11006853170)) (node (lf 598021) (lf 3350935) (lf 74774173073416) (lf 134153707044934))))) (node (node (node (node (node (lf 155653) (lf 134154512121930) (lf 155653) (lf 155653)) (lf 1459212463857270788) (lf 3506497) (lf 891787501197901832)) (node (lf 82209907429036952849055752) (lf 122609976631495) (lf 3539327) (lf 90169483935758)) (node (lf 1318945) (lf 1679533) (lf 8855419026968287068190) (lf 1107967979624972310)) (node (lf 135252682408119) (lf 2105597) (lf 17247977522) (lf 1107994370991112262))) (node (node (lf 1351813) (lf 1486237360290627659) (lf 3195219) (lf 675616918106980364)) (node (lf 954862087519273106) (lf 50033349713947) (lf 9371864802941729341456) (lf 134149948948494)) (node (lf 1324087980348203014) (lf 136905641074869) (lf 8043699252721969889338) (lf 115454224154650)) (node (lf 8254873651) (lf 3547567) (lf 1098955284019249160) (lf 4966465574))) (node (node (lf 900812294652502148) (lf 122059751022790) (lf 3285391) (lf 1107962482066243596)) (node (lf 963870386419851410) (lf 14832853149) (lf 9371657643955939688476) (lf 90170020708374)) (node (lf 4228243495) (lf 2039929) (lf 141297310810134) (lf 115454224449562)) (node (lf 4094009373) (lf 3391773) (lf 9076473698983914684424) (lf 1108000964973576230))) (node (node (lf 42333143965709) (lf 119861130453138) (lf 3506553) (lf 675618014397382670)) (node (lf 85232590957989897477251090) (lf 2105565) (lf 8855419025868775440412) (lf 134150485327894)) (node (lf 1482805) (lf 16980549853) (lf 17248321574) (lf 115459727441958)) (node (lf 2105535) (lf 3326251) (lf 134151425556488) (lf 16375463986)))) (node (node (node (node (lf 1138821) (lf 135248118464586) (lf 1138821) (lf 1138821)) (lf 1468220762757849094) (lf 3211591) (lf 74774978576392)) (node (lf 1812127763) (lf 135804116164759) (lf 8043483056850111528976) (lf 134149948358670)) (node (lf 270353) (lf 16980222125) (lf 8043618178033072422952) (lf 1107967979893473302)) (node (lf 3825655861) (lf 3195139) (lf 17247879242) (lf 16375906378))) (node (node (lf 4764803079) (lf 1679437) (lf 3342675) (lf 76974001438732)) (node (lf 1237015) (lf 122060556427474) (lf 8043483061248158040088) (lf 891795194289274902)) (node (lf 12416524453) (lf 136355885252788) (lf 9150566947541339553850) (lf 8187592730)) (node (lf 12752224443) (lf 3211535) (lf 639585916427550728) (lf 135247849472038))) (node (node (lf 1812045835) (lf 7583965201) (lf 3457393) (lf 134149814239244)) (node (lf 7969822190145161576584) (lf 8523604055) (lf 8043555121041219354652) (lf 82466727837718)) (node (lf 61026049777679) (lf 69827377979483) (lf 10804936730) (lf 8187887642)) (node (lf 4228341807) (lf 3408159) (lf 891787497707880456) (lf 8188182566))) (node (node (lf 95117487743115) (lf 14832804051) (lf 3277179) (lf 675618017618608142)) (node (lf 33537051025421) (lf 9445732885817342951584) (lf 8043537107742221467678) (lf 1098987170796453910)) (node (lf 16443154597) (lf 69827243729007) (lf 11006910538) (lf 11006853158)) (node (lf 2105529) (lf 3277107) (lf 74771757056008) (lf 16375562290)))) (node (node (node (lf 872488965) (lf 14362984647) (lf 3162443) (lf 945830696726446088)) (node (lf 5570256915) (lf 8120901657) (lf 6862999522521609830416) (lf 78072707956750)) (node (lf 1319057) (lf 69826438094895) (lf 7822257256844736544822) (lf 11006459930)) (node (lf 3825541145) (lf 3285391) (lf 141303754948726) (lf 1108000968060878930))) (node (node (lf 2617434119) (lf 1695823) (lf 3408225) (lf 90169349324812)) (node (lf 47830836371475) (lf 6241869901) (lf 6198817663272125448220) (lf 134150485131286)) (node (lf 163830319906826) (lf 69826975031351) (lf 88519813742600) (lf 7382384666)) (node (lf 1556667) (lf 3211543) (lf 675614712641273864) (lf 1107994367903711270))) (node (node (lf 122891) (lf 1728595) (lf 3211639) (lf 134149814435852)) (node (lf 32437673615379) (lf 17114587355) (lf 7527109337371195686940) (lf 82470754369558)) (node (lf 3288702993) (lf 1702429936701104186) (lf 115459526115354) (lf 16375463962)) (node (lf 4228309023) (lf 3260711) (lf 1107960283042889736) (lf 108859033698354))) (node (node (lf 1171471) (lf 65426781003847) (lf 3391869) (lf 90169483247630)) (node (lf 10478164998020239958028) (lf 16644964552) (lf 8043591150937750011934) (lf 82470754664470)) (node (lf 31339772796951) (lf 140754603131102) (lf 11007172730) (lf 11006754866)) (node (lf 630857) (lf 3391797) (lf 1107960283042988040) (lf 108859839037510)))) (node (node (node (lf 1122437) (lf 14564270279) (lf 3293515) (lf 639588115450806284)) (node (lf 14161207443) (lf 1794139) (lf 8855274904083629555728) (lf 78072708153358)) (node (lf 98967322140804) (lf 1657395039200477232) (lf 8855355989767643299894) (lf 11006853146)) (node (lf 67624059232283) (lf 3350935) (lf 738667313829609480) (lf 11006853230))) (node (node (lf 22541666230281) (lf 61028197556239) (lf 3514795) (lf 891789696731234316)) (node (lf 84023517546408279781031942) (lf 8389369941) (lf 8043492070646436053020) (lf 90170020216854)) (node (lf 1351112876781576204) (lf 139654621749462) (lf 134151224262668) (lf 108856617779226)) (node (lf 8389107771) (lf 3244315) (lf 7305586267904576503816) (lf 16375169062))) (node (node (lf 614411) (lf 1522266157846519826) (lf 3408249) (lf 134149814829068)) (node (lf 50031738740763) (lf 106390194915959185433296928) (lf 9297996768450533867548) (lf 891795194289471510)) (node (lf 11289668611578937106450) (lf 2072701) (lf 16375881754) (lf 135248118464538)) (node (lf 96718788214909369626001440) (lf 3195179) (lf 891802895300214792) (lf 16375169074))) (node (node (lf 927828394321764490) (lf 103367511432038939215151126) (lf 3506557) (lf 945846091231412238)) (node (lf 52228882915351) (lf 2072817) (lf 9150422816960100646942) (lf 1098993767866318870)) (node (lf 65424633258007) (lf 1056893) (lf 141303753916454) (lf 108862657609798)) (node (lf 696397) (lf 3375425) (lf 134149545803784) (lf 1108019662040252486))))) (node (node (node (node (node (lf 90119) (lf 16375464010) (lf 90119) (lf 90119)) (lf 1630279) (lf 3522881) (lf 945830694042025992)) (node (lf 79724190736521) (lf 135804653068499) (lf 6862873421732043227152) (lf 78068681326606)) (node (lf 270367) (lf 16980517069) (lf 9150566932148176764958) (lf 82471560265750)) (node (lf 1107989974287310998) (lf 2105593) (lf 141300532330566) (lf 108862658003014))) (node (node (lf 1006706695) (lf 1486230763086635018) (lf 3227987) (lf 76969169600524)) (node (lf 954862087250788484) (lf 67626072694811) (lf 9372080975723843518480) (lf 90170020020246)) (node (lf 1384489) (lf 139104664330421) (lf 8043735281518988918842) (lf 7382286362)) (node (lf 67623924949019) (lf 3178765) (lf 630578722809937928) (lf 115454224252966))) (node (node (lf 900812294652559497) (lf 122059751022734) (lf 3309935) (lf 76974001537036)) (node (lf 10330573028833030774806) (lf 16980353237) (lf 6862945485923151052828) (lf 134151425671190)) (node (lf 3154436111) (lf 13872528070710259286072) (lf 141297310908438) (lf 7382581274)) (node (lf 8389107757) (lf 3473693) (lf 675614719083724808) (lf 115456908869670))) (node (node (lf 42334217707533) (lf 1744981) (lf 3187075) (lf 675618016813301774)) (node (lf 85232590957988797898440714) (lf 1810593) (lf 9150566931048665137180) (lf 1107967979624480790)) (node (lf 1387141674337476658) (lf 16980549821) (lf 11006910514) (lf 11006754854)) (node (lf 1548449) (lf 3457325) (lf 1107975677414391816) (lf 135247849963570)))) (node (node (node (node (lf 1204357) (lf 134154512351314) (lf 1204357) (lf 1204357)) (lf 117661570236615) (lf 3260743) (lf 945830695921139720)) (node (lf 3422740499) (lf 135804116066455) (lf 6862900443329807499280) (lf 1107963581577871374)) (node (lf 1319071) (lf 138554572898476) (lf 8043618180232095678508) (lf 11006165018)) (node (lf 3825655849) (lf 3219847) (lf 16375881802) (lf 135250937036874))) (node (node (lf 1543626759) (lf 5167996941) (lf 3424599) (lf 90169349029900)) (node (lf 17044108140563) (lf 14899970267) (lf 6862900447727854010392) (lf 82468338352150)) (node (lf 11342749833) (lf 138554908508340) (lf 9298140900131284402234) (lf 108856349179930)) (node (lf 12752224443) (lf 3244303) (lf 639585917232857096) (lf 8187691046))) (node (node (lf 106507) (lf 14027448521) (lf 3482023) (lf 76974001635340)) (node (lf 32437673631771) (lf 8523603999) (lf 9297933718055750565916) (lf 891795194289373206)) (node (lf 12752126127) (lf 69827377979451) (lf 17247387674) (lf 134154512121882)) (node (lf 4228341791) (lf 3522847) (lf 74771756957704) (lf 135256305745958))) (node (node (lf 7527046280383705464964) (lf 16443416787) (lf 3309947) (lf 78067875921934)) (node (lf 51129237069837) (lf 16712081609) (lf 6862963501421172195358) (lf 9076689879462610255894)) (node (lf 1098981675520925860) (lf 69827243728991) (lf 11006754849) (lf 108862657577010)) (node (lf 1450145) (lf 3309875) (lf 945830694041731080) (lf 135248118464562)))) (node (node (node (lf 73733) (lf 1646665) (lf 3195211) (lf 134149546295304)) (node (lf 5570453523) (lf 14564384981) (lf 7527109330774125920272) (lf 134149948456974)) (node (lf 810742502202318980) (lf 1648379043718479918) (lf 8043618185729653817398) (lf 115459727441946)) (node (lf 8120639513) (lf 3293443) (lf 16375881850) (lf 115459727769682))) (node (node (lf 4764917767) (lf 52232104534087) (lf 3440993) (lf 90169349619724)) (node (lf 30238650327047) (lf 8389369947) (lf 6346391615862070296604) (lf 1107967979624284182)) (node (lf 163831125213194) (lf 1684412239320891446) (lf 1107974028146950152) (lf 16374972442)) (node (lf 4094124085) (lf 3277079) (lf 738672811387830280) (lf 108859839004710))) (node (node (lf 5033287691) (lf 50033618231379) (lf 3252619) (lf 76974001831948)) (node (lf 50029859659795) (lf 14967070879) (lf 8043618171436002656284) (lf 134150485229590)) (node (lf 7583703057) (lf 13946306041455445753914) (lf 141301337702426) (lf 135247849963546)) (node (lf 8523341879) (lf 3309863) (lf 74774978183176) (lf 134153706717234))) (node (node (lf 81605370723245044522893318) (lf 47834326425623) (lf 3416479) (lf 90169483345934)) (node (lf 990895282853224588) (lf 16644964520) (lf 7527109338470707314718) (lf 134150485524502)) (node (lf 34638307680279) (lf 1153061708849987774) (lf 17248321658) (lf 16375906354)) (node (lf 5167980549) (lf 3424565) (lf 74774978281480) (lf 1098993771087544390)))) (node (node (node (lf 11074084997) (lf 13490512009) (lf 3342667) (lf 675616912469835788)) (node (lf 12147957907) (lf 67626206978075) (lf 9297996761853464100880) (lf 134149948653582)) (node (lf 98967590576260) (lf 1974449) (lf 9371927874227233570870) (lf 3355754522)) (node (lf 4228341811) (lf 3449251) (lf 630578717978099720) (lf 16375906426))) (node (node (lf 40133852274697) (lf 61028197523471) (lf 3539297) (lf 76970780311564)) (node (lf 819742003801809042) (lf 8389369933) (lf 8855148809891132719132) (lf 891802896239738902)) (node (lf 12684992677) (lf 139654621749430) (lf 88520082276364) (lf 945864778902454298)) (node (lf 4094074925) (lf 3277083) (lf 675614715862499336) (lf 135247849668646))) (node (node (lf 9597722763) (lf 120410953392339) (lf 3424633) (lf 738672811790483470)) (node (lf 50031738707987) (lf 1827037) (lf 9371783744745506291740) (lf 82468338548758)) (node (lf 1378131176279400466) (lf 1711438235534573660) (lf 10805526554) (lf 11006263334)) (node (lf 1564861) (lf 3244331) (lf 90169080889352) (lf 8187887666))) (node (node (lf 927837190414786698) (lf 119311441748167) (lf 3359103) (lf 90169483837454)) (node (lf 52231030431771) (lf 1974477) (lf 9297996769550045495326) (lf 9076743922658138800150)) (node (lf 65424633159703) (lf 1056889) (lf 17247879218) (lf 945864784405479494)) (node (lf 5704884229) (lf 3408193) (lf 1107960283043086344) (lf 134153707143238))))))
set_option maxRecDepth 524288 in
private def p14250 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xfc420f442f854a205a155c1070555108e1be847481930dfc06443fb821221d21a4c37f069103ce08480f281e30424078437186f60dc21b0c37d06c102160868084818f042c063436386fa0d8a1afc37d06bd0e361fd838c87e30fec1f843c188660f021dcc43307710eae21983aa8843113c211440588c210ba1fcc47708410efe23b83f8875311141df439b88ae0ea216ec43705b90e2e21a82dc83bb10140ee400b8716002a1c6c39b00150e161c6800a8203041c0804103820e040a163c385058d020e086808288030e0423e40f7822203da044c11501110de61c1837886ef0e0c1bb437587060dd21b4c38506d10f6e0ee840108c20f6a21fc16307da04da203c1dd05ba10fc20343fd87fa0772204c1dd0812101a2c8c16302720fb643f83ec80df017c043806e8b1b08ac43e825c87ff014c1ff43c980720f22226c09704b110e612682dd0872113c226847c883b0d6c43d841c8a83140411c854087270e4c0054587854e096a2bfc2a704b9156e43c8124876310cc1d84553854e205a1c8c39100151166222845888db111423645018aa614042c44347828e0d1a106c20d104a0f722a9c23d047e161a280c23b0b19134e28084d30aad140615382a30aa506be17282e1055d06160f281ed030a07a42c9857b0b2215fc0bd81af0ab6069c28048338072215c409444388ae110a2c2c83b045515e602d8561855208aa2a3c125072f002c1cb83d68a1700e4285454586da115c221831888d30174432445f8a8e151422f817d0af10f961f2835b07f611c2206c00b081a11a41c6454f88d2222a2a3c45f02f605fc2a3451986da0c62220c4690881144611a822a8a1721840924501870a028c28b834d0a3113ae02e883289bf143c1a78510899721c409b4431812a096a1ffc08d01f600bc1d7c077001620e41d743cf903e04ca163c327058e0da2055c3cb08e50296055800f01490af60e1837d02a2132c1ff82bc855704041558431079d0f66012811c857b0df415e836284c7026c137826287930f6409142338466087c0f681f1079110f617582e904450ece21e83b28107055c1268082879304c41e443ff88160ffa262c50109d6137c06e84c48a03142c28080d10a61100e20181a9034616121d2c3a5079d100e2b081a50a9d0c76201831c8a17034c067850a8b1706a409b40f583920b0408480f48747042416081c90746162a1a3c14b0af503260cb8347019211941ddc43d0775162e0e480f48903026c1304431874a10c21e5c481079511561f4846908a916061c383830b01160e1c38383067d1606147833c8afb0f5441f815e8187032c04c80c28ae704bc08e406d80da0042290c2a31121119e16e8349110e10da22fc58308ce15f21cfc1dd08020e7c22f83488a3f05b4012811e87430e8422644d38552162a23ec157049a0c7223ac1c905820d241b1845d081711dc23a43c987120e1c17b430f8866102a119c38707120bd2051c0a3099e0e0c0f481e50791028e1c3838501460cac2b9416f87120e1417582e503e207a40a18233061d028e1c3838503da07a4051832902dd028e1c283830a420b9417081e903ca028c26981b1055e146c28f80d306a215821e4c1ad0a3616640d2858087470f241d1847d06c5224e02b822691230694423c097108d217e12e8429801610a4222839287b30f6442f820a911f0a2c10a488d8546096a267c387070a05b419542c587060b6c17640f7858a03da265c1d3031a07720e3c1c7037a06e426741c78996071c26e488b881a082a444c3ff03b9221644281dc887f0e9421f4887873e117a21dc3a308760b72198c2f3066122161fe847f890211fa1dac4690769220e3cb82a50f210fd623b83f4910303a421383bd88ae0ef22bac5750aee07ca1fbc46107ed21fe22283e09067089c4198136819b044c06643ad875a11a420b487d8832109a43dc43308dd21d60e4887490f301dc1e98457075d0dce1bd82cd06e50e3e206838f082e089a43bc37b06e521d61be82c103ba03d41ff83c588ee0f12201c1dd089a113c2014395800a000c07483bf072a106c1154873884e11ae22b846a90e320cc41a43e790e204d209ec3c707420f9c09e4871906e0f72437c3d5076f11141db485790ae0822208c433082121b6115886b906604e2434c055028e04e21cec39d07c9219e1f1839980160e5e1cc839690cb08ac4198828814302841044863873a0f62430c3d9041a217e1ce841290bb11a41d643d187a2049242dc28b0189216601c8389070e0bd417b8217024e08240908857882210cc1eb4855881a11a4212441988ae1062429c17b02c521460b0884504b510ae219842a909f1114214484d8072048a425c1490269212604c8010908f09740b18845885610cc1f748438062053409243d187a20e3c1f4816290830094054454987d211a401a83d10245119e0bc8548874f119c1d3483f888a0fb241ec2291077002c20c883988ae0e4203fc08700be01fa41bc81d024120d602e822890670f8c418c433083920be02d822a905b08e4115820d0143209420b407b85d60b8404e828b04c2085406180c5048e01ec05080109057017c008482980b204e2413c3e302712096234840c87bf115c1ef482382922064410c125103f0f7440ec46907a1206e11c820c903301640a48138902f025412e481582920492409c0390249) (q (ReplayFast.packedGroup 6 0x2bc14884c5097a073c2588105033a0d3c0d3832309a2064c44483f502cd00f601f8063069600f2020c10f022213940678504807b043c08880af05c6078c1bb84c50962045408982f105de011c04282ad007a01042514085821e044426480cf09d900fe03180af021e044414884c5007e14ac1a582fe807f043c27c8111015e0a4426282cf06f6075408a849b022612cc26b810502ae0934200845108a60ecc076850d05e6148c01f8293010a03bc21d40ed807a065404280ed08110bfe08a849b022612cc17882ef0a1a0b1e023803d055b14e429b836d0a690a4617181e306f109261a58062828702bc0a1852c83bb02bc08781110559018e2cb81e705ce0da405782e3022a043c08881e30b1e0de415481a9098a135c24d852f03920b041b1847b07421004295830105fe137c00680630a7905be02d82a50a01050e087811109cd03c61178228815f0b8c0f18379015d02c61448264815f157407880af02de050c17f83010162143a0b7c4070abd050e298852b0aa215641898311035903ce1b6833881e3157c0f581e703de078c1dd40b182760454088800d0a76019c03184d4815f079c173855f022a125c0ee836906a203c42a6811503ba043c08881eb03ce07bc0f18113034a123c24984870916128424a82cb061a0c2415c81d903820cec24e83c301e6092413180af01620f1c2aa816f08420a8c11840f183ce0b9c08781110abe045424b81dd06d20d44299810503de044c163854d034a123c249848709161264165830d06120ae4148833b093a09240b6838b02860f1403080f0892f157c08a849b080f06942a6435186a2152a1ddc5510546098c2aa435183ce0b9c2af811503ba0da41a6c13b0a3d0cee24b8353094907760ee8351069a12820eec49f06a6129a07fc08f073103f6097811a818f0d2c17b408381fa09340ab840703ba03bc1d983bb010603ec06340fd82ae03fc07e81dd0776031a0eac10f09f204440ec81d5098a145c17181e306760dda190c32306420292257c10f022213f406884da85d7043c08882ea8957043c08881130956034425744e789ce033c2834509819e0b0428444b1821e044408984b1019e12b21a7c10f02220d4c1a782ac89ff043c088834d05d70bac27f45658292215a2b0c05b034e0aa42b0836d083911f602a847c8a87052c18b454180a6024c1c64501812e217a278c059071913be01c838c873708f40a6839a849f084c127821483e307c409c44dd8afe0a9c44044d3803620aa267c25b10e60d6225bc279108d11a6208820888bf0d2c19543c381e604041e583c2887b01c40b1407d846a01f2201c0230282047a16ec21f04210aee12582bb05b90a6604a8586852f0a6414b821287cb09dc12c43b185b60de21d6c23d04550e6e11583ad00ed0e26154835a870f10b412c438380aa0e321a3c179011e0e5c09142ed813a0a3413041f3851e08520efc02f10ba0ed403b844f017901ee03d82ec836b01ec0f941b38366077c0da42f580660822156c2ad0a110bae06884dc826711dc09942e9896e13c406984ee85cb05e401a83d085c3144410a42ad8a5e033c2744245834a1642119c2a9035211a2037c01b00dd0896412820883e30ec403b41ed80b60e6a0f4c05d10d6012a0f2c02b10cd06be4188834835b01744364187812e21420a7c127113501ee03d81f103ca053a0c2c0fb00ed060e1f2813881470534018812080f701ec2bb807b099e166203dc07b035e060c0c2407f88160e2a03dc07b030608942ca407b80fe0ccc1b681870146117c03d81ac830f0b9417081ed03ca061c0d6809d05160abc13241ad83d207940d6838305ca0b84156840309a614c2112c4cf046601fa0c1c1ed00fe160c0f285810305012e02e8226802b012c00a416f809e10fa098c235044901fe0b781310b1215ec1748543070e0e2417a82eb05c2091403f843c85d314041744131826205ba174c34710b105be1c3838905ee0bd417582e9044604bc0b74131870e0e2417b82f505d60b84122843d025e15040a481310ad115061c4838705ea0bdc21e812f0ac904c61c3838905ee07c40f68859026201fc2a048af809e04d2456c2c3055d22ae20682089153085c17c48578126215a2dec02b006a16f2453c239044d2296004882083c3046c08e813b02ca078242bc1a310ad227604b889c903705c440d48a390ce04da450c17d011e058a23bc13b08ed155e0b6811c8aab155c2aa81f2822f049c08b489f80560e6244ec17b02bd226e0b2811c913311641ea4887910e0d2244bc035024521c6048827902fe21c244ac0231055222e097821f05f11116049844490ff005c2ec4073802e00a41c84071907e0e4a006c073001a01c21f6c08d0719078609b818b87da05820c4c18b03c2062243dc0930346214a155c2cb0555206e0b2815e871f08e41c7881a90f321f412d43b187620f8a43ac42904b121c601a80bc90cb05fc01a812490c300b42dc485782f6164241cc147006204922c9c8210269153e01c820a803b032c00e804488fb051c09a4477824e046a23ac39907de057a08bc165022d118601b820a88af08ac227c271046a08521cdc2a50422084c11a8271045621f4217408180520e6200ac027010200541c8839b00d110ce04b805d086511160d18161026e10de0b2813b023d10d62a7838488670a940d1822b02c6) (ReplayFast.packedGroup 6 0x57a1b5c7dd02da147c0a48369823a04ec09383e686c3052409ac13508ee04821afc0990d9504c60458163108e0fbc1388831026208521a9c34b06790cfe02c833e86a30fbc067434f81321bea1a4c2a90451011609783d9013e011208bc059022d0d1e0d2872c868720fc1f180ce85bf0d0419e82df04290cfe039839307be20fc067433b87be0fc4067432786ba05941974323806a0c8a192c34d00c90c8e0d1817910450c8601a81790a8d045e1cc8116848708f4121431d80b2206401a8866843b00c410e431390ce21a2188c0990b7d0c3604c86d082bb05e423a411787de0f8c1eb800f0116068c0f5815d0276045c091430b81f6068c064424382960ffa120c243048201ea125c24b02c50c26152842d083e0c1e2178271042a08d4417421d8732087205dc0e90176058a17fc3a901d10bc610f81ec85df10ac22d42eb83462062174c14907a10b7e0ed83b082ab016c0aa42d581321aaa164c09901361b4a163c0990d510b0604d8724857f069409c41eb80b207aa14fc09b053d0aee04d87448573026435742b38136026436142b181321b02156c037081a0672050c0a1044d0a8600c8634853f026435841f183e20d0a149c04d07190a460ce885502850a0e0268398849b15f4091424b81d20f041f74249806e1aea118c037047e052c07d80c8843b0f8c23e41f186d60c620f7c0990d7907ae0d1813683bb026435341d981321b320eac0990e05074604c86c4838f00b410c82088383026437241bd81321b1a0ddc3f108e10346152805b01a1067613b8460832f0b4c4564045801e087c022419581d6039a07fc03701fd064e422825882cf0dac19f4157854a10c20aac2a50451050e04883e4822b06a440c4113843a0a0c109411180b60fb2087c21f04250436152805b1079042e1478212820b017409b40ef834e0a9c42340ed834e0a9c0c340d3812200dc13b84f1070d0346214825a819f01642224067821a019a064c05503e102be01a8346814b016442b408580b21592041c09509b901fe08580c880cb0174265406380720482023c2b305be0ac2020c0230282046a01fc2d506f100f61608362801b018c01f8047001a00f40e281c10392143c289852f064e0c3429381fd0a4900f601f810f001a13e408880af052213140ec803d0286044c2598197052a045424d837f020a01042878155073d010601f800d020a02bc08784f9022a126c0238113096600f40a1837f032e044414884c503b20a54041852b059e0c2418581dd0a4a0b041b1824b00fd0036023803d007e050c05784b1052a065c006842303b90036057803f020a00f40a18047037612c40cb8115021e033c2488111052213140e8808500820c1c1848503001a01940d4853e810b0dfc033c157049a0c72023c03d007e050c1bf8063015e045408781050222044c26b848d095a12f414a8197052213141678047037206f40db84cd09d21344186832709c2138c44382ba808f019c0878111007e12f40578291098a0b3c26b81cf007a050c08984ad032e0a5408a848d06fe0414042815502ae011c266804103ba0c2c1b084e10816092c15f838a810b0dfc082839e80cf043c08880af007e0a4426284d7097a073c01e8143022612b40cb829506fe04140ce834f073e011e0888115091a135c057815502ae13341848040807f02bc171810f0222078c01f804706a6019a023c0af007e034c087811302220374254803d0982065c14a837f022a1224171810503c6011c25d824b056a0d24232843b0592019e1bc84c4808f043c0898111095213040cb82950692044408a810f09121174231840b074202142618307080212fa01fc03d015e045408884ab095e0a540cb803f0916011c03384d506921174231840b0742100426c830705d6021615b835e80cf043c08884b90596045424584ab032e0a541bf810504960ad42334047821e044401f84b90596045424580af095600f42578197052a0dfc082829f008e13541258466808f02bc14f810f022200fc25c82cb022a122c255803d095e0a541bf8105008e1174232840b0876093426c830706160bac0e38362808f02bc255803d095e065c14a8348807f02bc255803d095e065c14a837f022a043c08280d10572123c01f82eb008e0aa4150806709ee0c1c21c84fa80cf092c032838b07f208c2023c10f022a123c05781110692118c1d0840109f60c1c184800d09ee0ba4033853e807f02bc255803d095e065c14a8422807b018c05781eb021e04440f381ef03c6044c01e80470956021406882b90522131401f82eb09fe07241af847907ee03b4052816d0ae903b6087832509e6064c0b44085815e011c087811102260a442628321021e044425c81d90596045424584ab02260bac27f82b706be11cc23d847f07420dc4199840109b20bc417782c7098d011e0578115021e044408980d301ba12242548291098a0d4c16481d1007e130c0de836108e611ec23f83a106e20ccc20084bf05e20bbc16384b4807f044c0888320807b018c05782e3022a043c08881e3007e12c401e8041070209241bb84c503a203bc24681570802011c229844b081603b40de81b7010a13a2077c381015e12c408a810f020a033c0dd849102ae1004229844b0812102c0c984f506460774284836281db04140888361081213a40c9808586461342023c10f0222))) (q (ReplayFast.packedGroup 6 0xac43d94311907e11b40b0832706b10c360be84b6860f01642c542e1825e010216fc2a7054a1fd2039c25500e5036e01a80db07310b660a0851e83830a94417407380e6070403f82d900b21f6c00782df0ee20dac3d242df806a1e9216cc07300fe1cc2088c2d906e901ce03f81c1001e017408881ed00e60c2410f85fb0bb60e741f883b3022a1802164c34b05bd044604587350e6e1cec088873904f21c7c0bf82e082230cac3884073854a022c00b802900e6044420c842d060d070603f81ef00fe076403f82d500b207041cf80450352026404585bb0a3e005c015813b11450aee0dd835a822f049c454407f8592045c03f830d05761c5c191879285770b240be82bb02fa003c0458059034621ec21f83e90276207408d8127112d0aee1648117008a1744188805d05750d3e201804102ca049c2a4815e8623003c0458017010202bc1f78376861b045c3b282c9022e0b04022833f0bdd01fe164811700fe022c3ca8407061a0ac400b80450c250c3608b807f0f890b2608b807f08020b2414f8085069d036e13c83b9085621c406d825c856301640d1843c822f0c3408b807f056205e4188827906f203bc1e1879086f30c3403f81170562022c38e84310e310c46158871b06461e6a158c1dd077605ec1e182b081bb09e40be83930a020edc41f80bd01ba2282186c311061a045c03f876b02fa09e4077876c86230c3408b807f06210c5e18d831686231c6c0be82790e321c740d280f308aa2282186c11707d90bbe04c86b8852b0e5c42141df903a210a0eac17b1085053e07d81de82470e4c41f8377015d045e0a7829500fe048c0ea800f04f20c34226820302f200d408b808b0e9a10c43a341d5808a0752091c295029e01fc0bc800f05de09e4186842f02450c360bc83e482470174091852106f10bbe0bc83c302f200d4045875705d21d72170c2a301e60bbc12e4295829e0a54391833f008a17b214ac14f00fe0a54170817d07850b8615281a30f9e05b428f84030276108c322429580ba01142e4801700521114396414f80fe053c15c83c7061a016402281230621053e0a7805b054a07b414a82e102f60f0e15281a30866113c42342e1854a0fe40d1809902da147c201813b0846187a0a7c3c3058e0174210812382f6003c045801700560e641eb83ef029e048a14ac3c5052a00ac00b843a852b087c04c85c483ab1d2c19f860a83a301740d2843c813f05242a34081802e020203fc1d100fe022c04f87970eca10c43c9409f83a201fc04f8017008a022c2f786150862183a098c0fb01d1027e04f807f0262068c0e8808b0f260c743b24131813e068c02c807f03a2022c195843d0f85027e03f874f00fe0cac38b407f83aa027c100801700320744023807e81730a9443c815480ff01fc02280b902f20c8c3c581310f3901fe0d981a300fe0cac2f183230bb1027e0e881d5013e022c02c81a3087a011405cc2f10ec5027e0458059034602e421e809f0656176204fc2e1089501fe19986090bca169415281ed0082100c179809f0a5a12cc14a807e8173022c0d18059087a003c05c83e307de033c3b440b980b20f042158399017200a430d444b83460164045833f01760a9c3c8443d806a05e421e430386060cba05dc02900e60e4c28083bd107e02ea170c2a500b60b8205bc163016e03a209cc14b02711116151843b81160e3421d41d583a2075400b844483ab07440ea8445888a112c04584310b920114387444b86f21c72222c08b0ba61d1c3ac810f05ba0a8c02e8271046a163221dc501083e115a218c03508610b86014808b05c110c60bc82e885c31404039827108320b820eac1d103aa0744014808b062a05e4174808b0e8e10a602e81a508790c5604587230e4e0694151805d00e60f7c20c846b06290ba60d282e883ab00a4045874d0eb201741cc83d70e5a05e440a41d183a210a4159801701320752214c1d1002e10a404c80170032000c04582030862069c15384398532133c213837d07460ef4073443186be01142e3442983ba108602283b088130a8c0d281ac83a302640e8422b829208ca0f2c05d0455074620481d10d861c0404586f30df601740d2814902720f8c1cc802b03ab01142e041d18812079421081a703a20754363800f01160e2c01580450b850746045832b0562074402d81ed029204e410f83e3113e16da211c22f00c91086365832b0e150c4e01881a500aa0c4a0f2c4090d72022c0ee82b9070e01140a4805d034a0ec40f2813888130264204440d804e17da204c6bb0dae0cae0b6851f06960c0c195431582720d6c18a822a8173016415381a90aa602e4074440781361d421a7c09b069d100604d80990dfd0ffe04c86da87f3026436b43f781321c1a1fac0990d69087602a821c85ff014c01780fb05fe0e4a1f6c0990d750f9e04c86e287cb1094216881d07e2225c0a7c14f11390a0e00c8282878f026437c43c581321b621e1c0990d6d0eee04c86c88767033c2f5433f802e00a4007808b067d0d461f18350876302642da434387260e641a1419384f2064c45043a580ae014430e43a1874a12121cfc0990dd10e2e02c813582920e641eb83e302690e1e04c86b2822f022c08b437f86960cb21bdc17f10850da60b683690a3d07ce11a81f28677109c19d842c82630a8c0d2813086f301142eb4377829e) (q (ReplayFast.packedGroup 6 0xa5c03d40ab877e06aa01ec0ab007904e602a8138852708ec17a4291829222ba13dc23d045e224a13cc0250aad09d62028482828705c40a141dd842a093c0ee425d859a09720e4c04b00ba20ea0ccc26f090100f60e4803c819b066414d80cc84bb0cd41b84259856e0d8a129c097012a1cc2126c097012a1cda120c239029206b2118c05d0b25087e00b80190b39067e0cf82cf0346069408083a106e1042e10f810a8453025c0b0420b8416193c0d1862c841706a40d2862683f31d243a782a30eb507be169821483cf223c1458196824b0174027863e817b00d4092886f0179060e1b681a90292060a060c099019603020cbc261032e0992036c01b01fa04bc022806d0087087c02141e384320a42006c00d0481077600682c480f7003403d41b5801a06d20ecc1490379074611c8578838b0a8c11441c39062229a07ec01f01f9062e154818a837b0e6441341bb834608c20c9c19310d106c60a380a4814308e4050407180e205820cec47d0327207c41c400d85c60b9c157800c8317023417f400d801a079c0f181b082ef219c183415d811e05720b7c45704b9057e0d481a50e2105660ac87f905521cfa0acc2a505461d0a071c2a501c50226129808882ab068c0c581ea827b02541cc41218292048208dc11f02360594093824c8263014c046813081eb03d438e871705461c5207ac88305520a9c3c440f18f3a1c64154878a81db1f3439382a90f750396362879b04f61e0206ec4410a3102260ac808881b7014407840d9885e21f40aa40d3812203d205cc0950171019e1c080668177015c1cd404d828e0b92023c09701a6013400c8017012e080c10080b901b202ec07280468177013400c8017012e080c10080b90176036632a878d008204bc30440bb81ba05da026c04d012e03b409e80bb02fa036402c81a3087e04ec28f80da827b03b40dd827902fa036407787b681db013407680dd0696025c0ce816f027a057c15885f682bf04bc10f82fa827b0ac43b640dd812e0372076c04d012e064c16f80ed0fe9013609e809702be1e343de880b01c2069c0268654827b025c19340e182f20d3a06ec2a701d9036e1e18762808f005c00980ad0312011c09e816d0ed5011e0bc81a304aa06cc0238517054e0a9440640d984f2025c01a80db01ba0fbc45080d901c20ed421288168177025c0de805903461efc15280bb05e217d20dec097056106ee3da80970fe6016c21e81a71001036604b803510e2036406e419d85621f020b7c34b00b6025c014808102de03441f7827104ce0d0440d837e82bf025c0af82b10fa1057e152805b012e069c21e80bb05e217ca076c0ed04ce057a0c9c2a500b6025c0c9826706fe05940ae87b702bf069c0af415d806a05720c9c09701da034401a87b682ef005c3c8860d02eb05b40b3c12f07b103b61a581a7054e025c14c80ed084e10b40b2846b07e2117c0b1835d02e2059c1ab404d8032013421e40b7809a02dc1494169802e17a20afc37f06d605941ae816103760d62031c31700c5056e0bd8838822f00e412c88550415018e01c8825103a082408b806281eb05d401b827702d221d2072c1a30325033e197832902ca0d140af8455066d01ce0728073019e0bba039c0e5019e1cec07280cf0e3a01cc007808b01ea0f5c1f7815b0e5901ce07280cf00e61d0a072c0e5002e033c007817703ba0ec41fa812f0aad05de07280170032033c039820303f60a4438985cd05c218a20adc17902be058c0b2815b023a050e093884c8267050c0b2816107d20fac40e83df026604820a1c11d023e049c09d83cf024104f63b585730be9039606780e5027a0b540d2838705720a8c11c81ad02920b1a09ec0e5019e09dc07a845b027a1c4439b832b0e721c7c0bf80f30e6904f607280f507de033c04581a502c605840bc8165062a003c38785730b9103d6208842b033a07e40a140e5819e01cc39080e50e5e022c0e8873c81cb026435640cf819e04f40bb801901ea0d7c16c80e482ef05dc09e80cf06be0ffc007808b00720e2c1fb4177827a033c03980990de104f609e808b01a7034c0bac20303f60a42069c05901a605a60fc82ac827b033c039800f0fb21e1c3ff833f02da15cc30240f581321892072c0990e15033e18680cf01ea06a402c82a701160394007808b03de076401c838b07cd03d60d48059054e022c13b80370aa6109c21683bd07be11ac14980e710520c1c1ac8151038a04f407a40e58032080c21c40cf861a05dc0ba80e5034e0a9c007808b07da0cec12d855304ce09d41e2831107c2033c1f5846b06b20d741b540e5861a05dc0ba8059054e069c01c808b01ca096c133820306220e4a072c1a7084e10b41de846b07e20a4c1ac835b02c2058c1be81c30746075c0b9816901ce03941f98053059e0f2c0814177861a05d41fc8039037a0164153800f01160cec12d8203068505d602c81a7054e022c13b8037102e2244280842702ea05dc00c83bd07be11ac0738829060e0d640a883fa85270064149430d80e606a4045830d0faa026436e87a3054e0c7440c83e30856080c12d430d813206a4039808b06ee0ecc186800300320e7c1bc43b38d7e1bac367808506561bba186c2a701160c34158876106561ed21cfc43102f21e041a6843e86f31d8416c863c86ef1fec37684310f650dae1a58328864f) (ReplayFast.packedGroup 6 0x1dec3ba86bd06da05fc11e814d05de0a5405a82d081eb03d400a80cb0cfe1a1412e865e81eb005402b80cb030205e407a418185ee1b1207ac08f01e902ee11e814d03020752059c2970176105c05981de83bb032c3638777002a1a040bc808f00ae03d614a82c50f3a069c07a413185120854127813083171ba4046873a82630b6c12340a7834a0b4a022c025014d005600a804501961b3404986a8808b023c046871e802b01140c5805d002a010c34385eb0f5e1b34013888f071a08d438f841f0af10116056801505d21c7a00ac18b002a010c06582ce802b005406586db0cc2069416586d4802b062c02182bf00ba0e6400a8261008a0d44337404580ba0e4c1d4838d083e01140768243068e0b2a022c131052e1c9a021c0450085005605682cf03ba05f42148691015a0b3c012801483bb1f4c0ee87ca802b017421484750bee0594201811f002a191a17dc22f058d010e00f804300210aae0d182aa85a300c42ad41ef85a207ba05fc099017d038e04a80e2858700941b442bb80b20aea157c017055d04060d382a90d761d9c080876a8527024c0b5418b83160a4c0b580930516043c44782350cea1db42ec82a9004e0b0a0c5c29302d6068c33a876d03161aea17bc6cb0d92197c0d2823d01b907760d2805d011e0774214817d0d1d0a4e06586770d7a1dec149871085d31a1c36687af052706a40c5414380b60254149401d8072229c050838f082e085c138881d0039008602f8020803b00740a180c2838308e40e04293871a107c0e040df847a224a06bc093011a198a06ac411052501de0a380df10ba01dc06a80d70359037e1ee841701be21a2062c1710189037e06f81e48123025c04886bc85c7025c38842d782f209dc28542d580aa00c40a383ae859701540ee42c9810a1b2215cc0470d7d076604980590346076215bc27101f2030212bc0310b5502a604a826704ae02a2147c02b0b610a1e01882d480430084424415584c605540cc40ab82f602aa140c05d04d70524166415584e20552129c2cb0b090056117813b002907ce20e81e482d703d4387412b85120b2207ac16b0256095403680f503e61c4c38e815f04821c620f9c71d0e221c640a4825d081207cc353416b8e2e01b438e8719029205ac389823900c60f74096871082d71c6438e80cb02d61a9a110c0211055084e0a4823900c5078e0b28228836b0a3404e82e280c71104031412b8e3604ac036870f036a1c720edc83b01b506d6388817b012e01740af859102921c62095c71b0e1e01b438b871d0e320524095816b0d4e032c3898813047206062a283d282d70974388412b82f61c42063c2b70425022613880c280f300c4172406d818e1c540b3816d0e91010e00f812f05ba01b4445804300f20222063c7490e2a1cc412985cf0e46088404b802b06960a04135873d0432078c08b86af04e20d4c1a081db030205ac09581b5063e031a135c34b050e088404b826a850f05c40bc8341051e1aba140c26705ed094e110874b0e62094c39185cf02f600ac135c74705d21d32110c749044206643a2422385ae0302110c7230e9209c438a87310e8a0ae43a5828d0d5e05e41a5828705020c2c111812f05fa0bec135822085fb0ae43a5871505ef05b41bf42238e7a173c1118219024e0f2215cc71504e21cc43a2830b0e7a09bc0bd82b902ea173a15cc21905720f24207812708b20cdc1a282f705fa0ca214ac03105290ade15b821086171cc43a2874d0e8e032c357825d0e450b2e227885e856f09fc00642b585b60dd2155c1a5028e19ca10dc1a3068d07760a581bc80f7086c03d41cf8a32113c0794195813a216a0c9c1dd067904061b682b68153065405440cf84d60d9406740ab8062015c0a382311072064c2ad81b907ae073c418839903ca012c16582b502020aac1e6809701550c1e04b858c85ff025402c81bc85eb006400b859a809b0694047804c85df05fc432889906710b9e3b887150f12011c36042e580ae0e62171c03f04c90836019823f041a04e216fc17b034a064a16ac055028e20dc1c242d3847a052c0d6414f811a052c09c814f07b90616039877280a706a406e402f80a600bc0c242cf859e0afe01a82be859f0b3c330802b0b510b3e018802f059d09460a58250859f009c2dc42bf805e00a42d64251805e0c2a098c1a3026107c60b881f0825b017415f403f86960d4c1a081db007d04ae0b5812d025606d2111c34b018e0bec1288222859b023c19042b1811a0ac2083c2cd020d060e02c8182821b025408640d1812a0342071c05b01c50b1e02d834884bb023c21840bb806202ea0ebc1d704b9092e049824a81c3023c07042c5811e10f20b5c16b06ce117a161c05d0b090aee04981a303790886110807a82ab0a7441640cf82fa023c067410981260552083c335020e0422107c289041d0ae610c854e856f0aec450414f80a6053a06ec139029603741ee42af805a086411c88aa855b099c4204291802e00642dc82910c3d0a6e0b6884085230b8435d427d84fa024c04786b284fb1b8c046873484eb048440f829082130cd408441e7811a0c72084c1d706e5041e13a827c819702740f340bf819602fa071c109020e038a066c201040602e2053c16d04de0cb406680a6852f015c1d640c581f209c40624261801e06ae144826504c2085412782d30586)))) (q (q (ReplayFast.packedGroup 6 0x12e02187788007002c00186df0d9a1b8c374814d0d55000e029800b00061f7c3ed814910ca0f4c1ef811500d9000e0058053006a05fc0c480030fd2012c2fd80170e6a06cc13e81a9055213c428b841f03de22b416381fd0a29012e021877480070174001800b00a600d40bf814910ca08c41eb83d307aa04ec418844308b2012c0e78053029221941eb800b0c02062c040404b821e0b74138823501e6012c116822f00de193a029c00b0f52002c033802900a617aa033c00b0f4a1ebc02980b50e3e02340d484f108e201ea029c0430ebd002e076800b00a61c1437c81490e1a04b41f183e1106220fc38681a50df21adc04982a902c2036c0b2862308061b22029c00b01da02cc3ab82b1002e1e6c0218618807b01740d2812d114a1642005c00301da002c088817b031201d408d81b300a61acc383827d034621ec052851b07de0fac0a2836f078211ac01e82a90de900f6125810301ce00f41ac405382f6021435c81a506da146a005c0ed006a023c0bd811b001601b40d182b1010a10fc009809f0f15002e076800b00a6010c03387550c2e005c1584053816e1e62005c0ed02360624033800b00a603ec022c09b0089019e08d826b002605ec0a480c7016d002e01a808f02f60574162800b059a02bc0b281b7074e07340938191019e038408c820b02760c04182822f00d2019c28e40cf834605aa029c10f00a609c406740ed81da1cac36c87bf011e01743e982a9034a001432281330bea0204080802306a104ce3df8043020103b607686d502221b4436d836d0d52068c0d9807b0ac20aa423782350a6220c410a825f058e07f429440ed822205f40c4821b0366146c07687bb06da1f02076c21b11420fbc418808f00ba0204076836d0bee010c3b640ed8be203b4099411182220ad410a411b80ba016403640c7811e00d408d813b046102de0b58323059102ce191825d0eb901ee1b6838880a70a1413f800300f6031a002c08d01b6106c20f83a9107e02da001c0050006014c065866480a7001400186930d421a74002800304ba1a22002c1830006001406586de800b000c0298043033a00c40a381b1035600140098017016617e20d8c0530086000c30687df002e06ae15d806c8307000c0298043033a00c402a81470356005c0d887df03061cc20d8c055009a09ac40441ab8c1a01342fc419d8006067406586d0833b014c00187c10f4a023c02185ed002e009c0a787ba832f005c00c85a0832b006431d41938352079a0c1c08d035206f20a7c1a50595014e04d816b000606ac0a78183042a08d43c5878f0cf6014c3c8418385161b020a7c1ab00061e2c3b8878f0346053c33d4181802e177a0a7c17d029d053615481828267144416e40fb802e178a020c09b035500560a381328007000c144810f01f6000c144809b090209b41348197041e064c179804100060054144819481f700540018289002e06642f2409f8276046a001c1810006005404f828b03320532001c0fb0086000a059c1a50265000e00a809f051602cc00b81990bfa005c00185d705be17520cac199002e00642d240b381f60054009809f016a02cc00b85c906a220c40ce857881f7060407d4003828e00140018001034616440b8819501f203240cec235111d060604f828b021d03ee00a816b10fe03ec091c0170bb503ee00b81b10bcd027e07d8043013e048c00a80170b51048e07d804301f6027c00a81230302005c2d7418181c20bd20a6c0170b65048e00b85ac81f7027c00a800502d619d433b86850d06069c429820107de20c416340a3802e16aa04fc0150146027c07d8043002e16ea07dc0a30086027c051801501f6048c00b85c48247004c002800102f6046c09d819c81f7027c1488014813f028c021809e8163005c2ff409f8146027c058809b008a17f207ac0170032167a05ac0170bd5027e0518043013e028c00a80b501c2035e00b80190b4d02d6026809f8146027c02180b3802a005c2fb409f8146010c04f80b10be9027e00a800302fa027c2e480b1802e0052051c0a30d7a1aec36582df0d91028e05187750ef61de411e805302d5028e00a80a30f3a08f4128816a8147000c0b580fb034e0aa404f839502fa08f43cd409f81f6069c154824a802b0054065809f014603d433440158196028c00a809f016a198c333866b0cda05ec02182cf02922084096409f80ba028c0598695013e098400a8035015a02d405d80b1073102ee1eb83e306c102ce02e809f016a023c00a817904c200d4091409f815a028c04f808f0163035c338409f802a028c01a80b10d321a540bf805d013d02c602e82cd05560b12051c0a301ea02cc06586e50166028c06580bb0e16026c0d280b1053a0b4a05dc0b301961c0a051c0cb0166005405a80bb0dce1ba4371823d029a146422384491062218c0518127008209ec31040bb816602d400a80bb0257147c0b6826f060502ee381870b01761c22059c12b002a060407a81d5011602c414e80b30fc9075601882e5088e015c14481470fca08f40f88294823b02bc093811d02ca05720c0c057016a00540c08031028e0b0a0c0c015025606040468736830300c417283d70fd60dec3f24131843a11dc143412b802a00c404782e507ae05e441c40f5851203d205ac0b50256077207ac13106a502d607a8677002a03d402b80cb0ef2) (q (ReplayFast.packedGroup 6 0x352056c019002e168a024c049002102ae027801909dd028e04b825a81130cec0ab407d8056005c09a40798072084c11c805d082e089c05d81f508d1015e00c804f0269005604981a3002900ee05d8734806300c401d404d854620d201dc039051d009e013803b0cfa000c0264041819a010201dc0270076013600086788077009c33d80270d0a19d402e82a30cee012c04b80a30076094a013c027009a000403e877e804f015c00087610ec61db402a8563054601e43af804b034a21fc2ec802701120e4c45181bd08520fbc237884f04520d6415e888c80f3025438740578002015c3c0878700621dbc04b814f034a21a41f1883108561df404b82a3106a07fc446407583fa223202bc05700ea012c0c0407580ae042c3c8803100aa051c0814057809601d4085805680eb048c0b481a500f1015e02b8031071a107c03a82a3052e0c4c3ba40758f3a01d43bd407982d2033c07d4075847a051c02b803105960a0403c807505aa111c0cf8318808f1c3c02386ba809b000c00087610002000c3c3800304aa02ac3c2878303321dbc146804d015102ae00182df0edd02a636180030d7d029e11f81c6813b08642e84091875220fc4278097034e0a9c2a980c302c5023e13880ee811b0a64054855280ff000c03f408780021e02042c0590126219c0f5407d80f61dca03bc0010efd019e11c8086807700ec12b4063813a03b201dc027005619d2005c14900560bfa000c001013600040058001030a0004039801d0e2e0c8c3b2401d80e60aca005c0730f250006000879d003a1dd4005867f0f1608ec01d879b0ece069402681470d8a03cc0d6403b8cfe1e7416f87668017000400580390ecd002e000879d0eea1e2c02e800b06660a4c01d84d30c6e00641c6841f01e2036a01dc56f0ae203ec2f1805d034a10a41c68399037a074c209847107c60fbc0e3813702c208dc0a8818d037e0ff4444847f081621dc1ad825906a9002e000879d0eea1e2c3cd800b09a618dc00c8293085205ec3b3400b80021e6c3ba878b00ba081c07d85e30432002c00085e3043203ec00e877504aa0a4c056878b00ba1e740d28429071a10d42388273020e03c41ad400b8d8a03940478434800300ec00580cb0002017400e80850232019c048814b0472018c0d2820103d1018e03e86ca8017000401d801d0016031c02e81550d0202dc0af879e801702b411c800b01da0a740f28417104a071c2d585e9014e176a005c00b024621fc05180170bd20b7c2f3400b818e017411c811900c60554340814b0015018e02e86850ef61e843b68077015500ee000801d0076023405884d300ba018c08c801902aa18e2031c16b00c6024c35e408d8166017404282af0201021602e81550eee023c3634013802620ac10f403b803a02342698001047205ac01d877b04561d7a01dc16b0472021401d823302921da40da876a8077065401d4085810a021c3b6408d811a0002048c1550eed023602e8239011a05ac0af81d10552090420b8825038e1762046c5e9005a0864050822f004218ea043c36d0552037a000c0010d821dc43c8825d0ec501f638e81bb0ef5019e32f86850cee097433a4063811a023c388400180c6000400b85df0542134c0b5867b016e068c3b840638ee205ac3b1803903b100ee3b680390eda076438e401d803a00ec3c9876700c6033438c40638072034201dc78b003b007401d878900ba08e436187730eca05240bc8281016a20cc1eb81f7038500ee00e809100ce00ec02e82390162045406982910292018c1008417114d00ee3b8803b0092015402786c104ee1d8c33d8635029205e405e808705ae03e403e403b81a61b0200ec03b00ce1dcc38b80590f1208e43b2803902920bac00e82bb07ba07dc112403b807608e402e810b02d6070415284170836107c40e844107520e7407180e7034610cc18380c3818a03a201dc0670216046c3b8816b034600ec000876302920f440b881fb0406030c13881168077019c01d80390ec502de11f814b01920adc106403b8ad615b401d8391070a0f7c40e8763029202d4090884b037a072c0b98153025206e41ed4067816e1e4c07d80670bc600b4068c7190083010406840b780ce05ac02e81110bc2176c05b85d88223005c11c802d055e050c08841198472045602e88ab03ea0722033c7890bbe05ac08d802d002e04f41f1876300ce1dc2088c0930ee5042e04a82e28207057c0de409181221dcc04786c28203176c2f485d904ba16da079c29d01db0a3413240e780ba08e42b3875f0072052412080b502420454425882d0632066c0d0818f02a622140eb40df835207ca067c2a305a5032e01980370cbd031e01980390ce902de0d182a5048102d60a48812816700b401b85b6816300e412440a5847e150a04fc63309a61772044c02705c901ee025800302d617843b280170006012c2f0802b057605243c9407580620e5c0ad40698032076a00ac0310029012e025804302d5012e025806900861dc2037c171011101a6025806900ea01bc021804b0006042c1734075810a010c3c5406f80861e3a034c04b00861d8a033c2eb0f15014e06f8031106202ea025c2f100860b7411a80030eca1e4c0a482330f2d01060fe810c807b052401e400381960104001400b846605aa001c00300161fbc37387ad0fce012c05881930e71) (ReplayFast.packedGroup 6 0x1c04a801105e208842fb8309003201e400b838280231edc02080330022017c00c400f800e008c021800f105601e2008c007005a00442fb400f801e006402585f70f5e005c00187c70e5a1504026400f800e22543b6400780e6026c030806f05821d94045800f034601640f08351000e019c01e80ff025e005c2f7406f80c2005403f807680cf01fc030c7a7002a1dca01ec77f007300543d840078132001a00ec02b04a5001e00e80150d5200e4030801d002a003c045801b0522016c0d180070079018635e80150d9900e603980390093012400a80a880731b8400186dc800f00e40038207001e022c01b86cd016204bc02ac1a303c101361848052808b1ecc16c8760806f013401b8860805f01c43d14025906210ac0b740098f921da4029805d004a1f0c00187b3001200643e8809b005e0abc2f984d30e52190c154806700d21f3c01b80450dad00be39480930f55009603980250fa2014c1518009003220ac321872901b620c41a887aa801300bc00487c3012a1ca2004c0030f6608fc01780090fa2018409c83dd104a11040538209014a17cc10b831b025e0be2017c14b00aa1f4403787c300061ecc019823f00c206f409c80dd002e0f743e785f310ba0114394802f0dad01be0a587d100a608f420487aa80c306a439440538ec6006e029863f00361ef2029c2d90f79006e030812500a61ee40ba80730bda1f0428f801b027604dc3d283e307c2025c040808d0da100c604a803080d701ac07c80bf018205c4047406b810601bc12540538ec604ac3de401b834a1e92008c01b002100663488689004e01f4029868b00e60a8c042861d074a006411780db082a106c1d3884f02da147c09d806b0d0e03ac15680a2810b0b6403e405180a201a203ec68d002a1a02029c68d0256009a024c6d10d760a4436786d70db6017402580030da6025c0d2807d045e187c0118053059e012203ec2a3064901e6206869080e3005403880030ee601cc01382210c6200643b8804b045e176c015810d0e2101c600a80650edd01b601380170032027a032c0150001015e00a816a80a701fc415404d807216f2024c1a5007b01c421b88a2807708bc050403181220e4a00ac01505c2005401d8053006203f43f687dd0c9a1cdc09d822f017500c601882e1002900c601d8003004a00c401e80530ca21bb400c8048807b00ec0018031002a011402987ff0fe21ff40bd803d0ff500c601d8053002a009407e8167027605940848030808b018c176828d044622b200ac03b002a0114001804d0fae00ec00a8045009a009405a4015802a00ec010804d0006014c3eb803b002a00840128053016a013600a803b00060134010804500ae03843764057807600540268021008a009407086f700f21c0a026c03b009a014e28f8263016e04fc07b404d823600ec0018025009a1d04301809300fa1fea026c11b004a00e4018809306a20e6441880d704020b1c0cb403180da01e43aa4015802a00ec001812b0fae00ec09580150d2e005402a803b000600c40a382c3004a014c3ee4015807604ac01d8003004a013402b8741002a1a6a02bc02500f21a9403c80150ea9013634f8025002a01b2024c04f023900ee024851f028200ec02680490a3e04ec02b80650c9608bc05d873280cb012401d804d00ae147c09d805d034a04dc1ee881d04f2049c0b68167015a02bc03285a30056048432c406582da059c28f813b00ba04dc1f18831061e0eac11780db017613ac035829f046a03ac4208267040a085c04e821102b1015e01d80490a3e04ec0b6865b00321f8c0b38615005602143a9403b809a01240b681670a3e04ec012808900ca03d402e803b0c4e167c015805680770a8c02e822f01b602ec41885cb005600ea032c2a300ba069404b8065026e0f8c215807481130124026816d02ce035c044864f0c0208bc015810d0e750226024816d02ce01340128097011201742eb807d0eb10136024804d0ca609e4093851f027605b40b38607005609d4401404d8092147c09d816d02ce065c059804d0c9217e402780aa809b01cc0d2802500da0d4419d83c1009902ce0b68167004a195c3ef860d009e025c03e8808811b0244036404d823602340364049809a1f8402480e10dfa00943a7801500421a8a026c0bd018601242018165009a0094039824d0e6e03143eb804b105602cc2fe40c580720102026c2a3034a025c0b0818707de20c40fe804c818701cc05e8049004a100c0b287dd034a08a41f583df10d220ac34f40bd9022202c01287ed0eb602260448351054a07f40d740bb83520aa403240ab805601b402bc09502ed012602480570fda1f5c3f087dd0c9a0a8c025805d0032036c2fe841f005609341c64057809200e43f087dd00821cda024c02500ae012440287f70096184405580930e9d02ae02e807d101d012604b804900ba02ac32e86510546012c2d2802b002e094a055c097004a08bc05581a505460134032841b027620fc0f1811e815700943ff804b0c361d6c015828306a101260398097004a1fc432a804b00920064304802b07320d440364057804a015c4028079101d015e01c802500ae010431580390082025c055822f083e07e441a4057812e00e432a8057100d02de04d826f053502d63f280790fb902ce00b81310d2d014e02e80390d2e1f9402980bb03ea))) (q (ReplayFast.packedGroup 4 0x1c4002877e802f001c3b04011800e1df2007c633000f001c00780150c79003e0178015001a0054029800f001208bc15181a50649003e0018038800f00540224005802a009c00d87130bba0ae402c802b002e001a001c037002200c4002800f00c60a3401f80030f05003e0088003001e00c401d87610f0e1e14319817b009e09140a48086801f004401880050042009a002c00f0006004400c8053003e1c8400181a30c7a001415487b6803f00440018045003300540088003005a000c00a80110efa01740078019010d0046032801f0011003e008800f0d81007e09580008023010400a805d052200f401d86d50232004400f812f00aa1aa2020c001007b0954024403b852600de0958015001100ce038875e8063000c0174007800e00c2016c00700d900a600380908047001c1104013800e004a00dc00709a5006613580708023081c01b400f802a006a006c76d001200643e6876d00a600443db800d001e191a006c053045e1f3400887b700061f1c00b8009004600a436d800d0e59008e00187c7021a1cb2008c05d043200b401d86470eda0b64004400d8022191c152809500b601a400687b7005a1db400cc1750bed00360088647045e036413880b904ce0a9404a805b00d2043c089807903da08543b6800d02da09e41b283308023) (q (ReplayFast.packedGroup 3 0x14c00681a50009001e00a871f002a003404a81a9000b00141a68104800300cc00080530006009c3b280470e1e01643b6802908360bec011862e800b01741f18831085601d40e240018002000c038807b00ed000600380010009001e02b80710346009c003804b0bbe004c005878a800f01c400381a300ad001e0008005004e012c0098057054a001c0008005009601740388097003a178a003c2a500ba01c404b8819004a0f8a002c0070ec2001c3c380030022001c038877f000a003c02781a50546005c01a802b0d7e17740358712802f000c0038005001e00443bf82a300e2025c0284005800e1e1c0018007002e) (ReplayFast.packedGroup 1 0x4001801500a6002400282d90a3e190409d822f001a02ec3924005802a014c0038097002a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok14250 : (runProg 6 (evenMask 217) (s14250,get4 s14250 0) p14250).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1.H2 := by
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
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z641 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1647 := (m.upC 31 1 [30, 63] (by decide))
  have Z1650 := (m.upC 31 1 [29, 15] (by decide))
  have Z1651 := (m.upC 31 1 [29, 63] (by decide))
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1654 := (m.upC 31 1 [27, 63] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1656 := (m.upC 31 1 [23, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2479 := (m.upC 47 1 [45, 63] (by decide))
  have Z2480 := (m.upC 47 1 [45, 15] (by decide))
  have Z2482 := (m.upC 47 1 [43, 63] (by decide))
  have Z2484 := (m.upC 47 1 [39, 63] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3128 := (m.lowC 60 0 [61, 62, 56, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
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
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6359 := (m.poolC false [17, 24] [63] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 36] [15] 0 0 (by decide))
  have Z6371 := (m.poolC false [17, 36] [63] 0 0 (by decide))
  have Z6385 := (m.poolC false [17, 54] [15] 0 0 (by decide))
  have Z6387 := (m.poolC false [17, 54] [63] 0 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 60] [15] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  intro h21 h34 h50 h67 h74 h77 h83 h85 h89 h98 h115 h116 h117 h118
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u51 := (R u50 (R u49 Z2490 49) 50)
  have u53 := (R u50 (R u49 Z2491 49) 50)
  have u57 := (R u50 (R u49 Z2492 49) 50)
  have u33 := (R u50 (R u49 Z2493 49) 50)
  have u17 := (R u50 (R u49 Z2494 49) 50)
  have u114 := (R u117 (R u113 Z2507 113) 117)
  have u121 := (R u117 (R u113 Z2515 113) 117)
  have u97 := (R u117 (R u113 Z2516 113) 117)
  have u81 := (R u117 (R u113 Z2517 113) 117)
  have u52 := (R u50 (R u49 (R u34 Z2525 34) 49) 50)
  have u54 := (R u50 (R u49 (R u34 Z2528 34) 49) 50)
  have u58 := (R u50 (R u49 (R u34 Z2530 34) 49) 50)
  have u18 := (R u50 (R u49 (R u34 Z2532 34) 49) 50)
  have u119 := (R u118 (R u117 (R u113 Z2708 113) 117) 118)
  have u125 := (R u118 (R u117 (R u113 Z2712 113) 117) 118)
  have u101 := (R u118 (R u117 (R u113 Z2713 113) 117) 118)
  have good : Claims4 f s14250 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z7796 u125 125),(R u1 Z3 1),(R u1 Z3 1)⟩,(R u50 (R u34 Z1731 34) 50),Z3616,(R (R Z6838 u89 89) u125 125)⟩,⟨Z354,Z2218,Z3881,(R (R Z7092 u18 18) u58 58)⟩,⟨Z747,(R u118 (R u117 Z2764 117) 118),Z5267,(R Z7382 u125 125)⟩,⟨Z1396,(R u48 (R u32 Z3284 32) 48),(R (R Z6524 u58 58) u89 89),(R (R Z7535 u18 18) u119 119)⟩⟩,⟨⟨(R u74 (R u65 Z66 65) 74),(R u116 Z1863 116),Z3672,(R Z6921 u89 89)⟩,⟨(R u74 Z500 74),Z2311,Z4858,(R (R Z7151 u101 101) u125 125)⟩,⟨(R (R Z959 u17 17) u51 51),Z2984,Z5707,(R (R Z7414 u77 77) u83 83)⟩,⟨(R u21 Z1480 21),Z3335,(R Z6723 u101 101),(R (R Z7566 u18 18) u125 125)⟩⟩,⟨⟨Z161,Z2010,Z3820,(R Z6964 u83 83)⟩,⟨(R Z560 u67 67),(R u48 Z2364 48),Z5070,(R (R Z7312 u18 18) u101 101)⟩,⟨(R u118 Z1140 118),(R (R Z3049 u115 115) u121 121),(R Z6140 u101 101),(R (R Z7458 u58 58) u77 77)⟩,⟨(R u32 Z1531 32),Z3447,Z6772,(R (R (R Z7611 u83 83) u101 101) u125 125)⟩⟩,⟨⟨Z247,(R (R Z2133 u97 97) u121 121),Z3861,(R Z7055 u83 83)⟩,⟨Z638,(R u112 Z2475 112),Z5160,(R Z7346 u89 89)⟩,⟨(R (R Z1279 u17 17) u57 57),(R (R Z3180 u54 54) u58 58),(R (R Z6348 u77 77) u125 125),(R (R Z7492 u18 18) u83 83)⟩,⟨(R u96 Z1644 96),Z3522,(R Z6799 u18 18),(R (R Z7715 u58 58) u89 89)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R (R Z7814 u101 101) u119 119) u125 125),(R u1 Z9 1),(R u1 Z9 1)⟩,(R (R Z1788 u33 33) u51 51),Z3620,(R (R Z6860 u58 58) u101 101)⟩,⟨Z403,Z2229,Z4751,(R (R Z7099 u83 83) u101 101)⟩,⟨(R u48 (R u32 Z793 32) 48),(R u118 Z2775 118),Z5305,(R Z7395 u58 58)⟩,⟨(R (R Z1410 u83 83) u89 89),(R u112 (R u96 Z3310 96) 112),(R Z6588 u119 119),(R (R Z7539 u18 18) u101 101)⟩⟩,⟨⟨(R u1 Z90 1),(R (R Z1896 u33 33) u53 53),Z3703,(R Z6937 u77 77)⟩,⟨(R u74 Z510 74),Z2315,Z4904,(R (R Z7294 u77 77) u83 83)⟩,⟨(R (R Z1015 u18 18) u52 52),(R (R Z2993 u114 114) u121 121),Z5737,(R (R (R Z7420 u58 58) u77 77) u83 83)⟩,⟨(R u21 Z1486 21),Z3375,Z6732,(R (R (R Z7584 u83 83) u89 89) u119 119)⟩⟩,⟨⟨Z194,(R u48 Z2044 48),Z3825,(R (R Z6984 u89 89) u101 101)⟩,⟨(R Z591 u10 10),(R u48 Z2404 48),Z5083,(R Z7318 u18 18)⟩,⟨(R u21 Z1161 21),(R (R Z3078 u52 52) u58 58),Z6288,(R (R (R Z7465 u58 58) u77 77) u101 101)⟩,⟨(R u32 Z1535 32),Z3456,(R (R Z6780 u77 77) u83 83),(R (R (R Z7627 u58 58) u83 83) u119 119)⟩⟩,⟨⟨Z270,(R u74 Z2166 74),Z3868,(R Z7065 u58 58)⟩,⟨Z644,(R u112 Z2482 112),Z5185,(R (R Z7352 u89 89) u125 125)⟩,⟨(R (R (R Z1333 u10 10) u18 18) u58 58),(R Z3207 u125 125),(R Z6368 u18 18),(R (R (R Z7498 u18 18) u58 58) u83 83)⟩,⟨(R u96 Z1651 96),Z3555,(R (R Z6805 u18 18) u125 125),(R (R (R Z7729 u89 89) u119 119) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u81 81) u97 97),(R (R Z7831 u58 58) u125 125),(R (R (R (R u65 Z34 65) u67 67) u81 81) u97 97),(R (R (R (R u65 Z34 65) u67 67) u81 81) u97 97)⟩,(R (R (R Z1814 u67 67) u97 97) u115 115),Z3649,(R Z6866 u58 58)⟩,⟨(R u1 Z421 1),(R u48 Z2255 48),Z4779,(R (R Z7106 u83 83) u125 125)⟩,⟨(R u112 (R u96 Z819 96) 112),Z2795,Z5501,(R (R (R Z7400 u18 18) u77 77) u89 89)⟩,⟨(R u32 Z1424 32),Z3321,(R Z6696 u119 119),(R (R (R Z7545 u18 18) u101 101) u125 125)⟩⟩,⟨⟨(R u1 Z100 1),(R Z1948 u54 54),Z3741,(R (R Z6948 u18 18) u89 89)⟩,⟨Z518,(R (R (R Z2346 u77 77) u101 101) u125 125),Z4932,(R Z7300 u77 77)⟩,⟨(R Z1036 u83 83),(R Z2998 u114 114),Z5746,(R (R (R Z7436 u77 77) u89 89) u101 101)⟩,⟨(R (R (R Z1516 u77 77) u85 85) u125 125),Z3388,Z6739,(R Z7598 u83 83)⟩⟩,⟨⟨(R u1 Z201 1),(R u112 Z2073 112),Z3831,(R Z7006 u58 58)⟩,⟨Z622,(R u112 Z2428 112),Z5122,(R (R Z7324 u83 83) u101 101)⟩,⟨(R u32 Z1203 32),Z3115,(R (R Z6318 u77 77) u101 101),(R Z7472 u77 77)⟩,⟨(R u32 Z1576 32),Z3500,(R Z6786 u77 77),(R (R (R Z7631 u58 58) u83 83) u125 125)⟩⟩,⟨⟨Z297,Z2189,Z3872,(R (R Z7071 u77 77) u89 89)⟩,⟨(R Z693 u10 10),(R u116 Z2672 116),Z5217,(R Z7369 u125 125)⟩,⟨Z1360,Z3234,(R (R Z6387 u18 18) u119 119),(R (R (R Z7514 u18 18) u89 89) u101 101)⟩,⟨(R u96 Z1656 96),Z3561,(R (R Z6814 u83 83) u119 119),(R (R Z7773 u58 58) u101 101)⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z42 1) 34),(R u34 Z1822 34),Z3665,(R Z6879 u119 119)⟩,⟨(R u74 (R u65 Z434 65) 74),(R u112 Z2279 112),Z4852,(R Z7126 u89 89)⟩,⟨(R (R Z931 u81 81) u114 114),(R (R Z2813 u51 51) u53 53),Z5661,(R (R (R Z7407 u18 18) u77 77) u119 119)⟩,⟨(R u96 Z1458 96),Z3326,(R (R Z6708 u58 58) u125 125),(R (R (R Z7561 u18 18) u58 58) u119 119)⟩⟩,⟨⟨(R u1 Z104 1),Z1989,Z3761,(R (R Z6956 u18 18) u58 58)⟩,⟨Z530,(R u48 Z2352 48),Z5062,(R (R Z7306 u77 77) u125 125)⟩,⟨(R (R u21 (R Z1068 u17 17) 21) u53 53),(R (R Z3025 u51 51) u57 57),(R Z6026 u125 125),(R (R Z7442 u77 77) u89 89)⟩,⟨(R u32 Z1521 32),Z3428,(R Z6766 u83 83),(R (R Z7605 u83 83) u101 101)⟩⟩,⟨⟨(R u21 (R u1 Z211 1) 21),(R (R Z2107 u33 33) u57 57),Z3855,(R Z7018 u119 119)⟩,⟨Z632,(R u112 Z2433 112),Z5144,(R Z7330 u83 83)⟩,⟨(R u96 Z1247 96),(R (R Z3130 u53 53) u57 57),(R (R Z6334 u77 77) u119 119),(R (R (R Z7485 u77 77) u119 119) u125 125)⟩,⟨(R u32 Z1582 32),Z3506,(R (R Z6793 u18 18) u83 83),(R (R Z7704 u89 89) u125 125)⟩⟩,⟨⟨Z330,Z2205,Z3876,(R Z7086 u18 18)⟩,⟨Z724,(R u116 (R (R Z2677 u114 114) u115 115) 116),Z5263,(R Z7375 u101 101)⟩,⟨Z1374,(R (R Z3261 u119 119) u125 125),(R (R Z6408 u83 83) u89 89),(R (R Z7520 u18 18) u89 89)⟩,⟨(R u50 (R u34 Z1726 34) 50),Z3591,(R (R Z6831 u89 89) u101 101),(R Z7781 u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z7799 u101 101) u119 119),(R u1 Z4 1),(R u1 Z4 1)⟩,(R u50 (R u34 Z1732 34) 50),Z3617,(R Z6853 u58 58)⟩,⟨Z377,Z2224,Z3883,(R Z7093 u18 18)⟩,⟨Z749,(R u118 (R u117 Z2769 117) 118),Z5280,(R (R Z7392 u58 58) u119 119)⟩,⟨(R (R Z1407 u83 83) u89 89),(R u112 (R u96 Z3300 96) 112),(R Z6528 u89 89),(R (R Z7536 u18 18) u58 58)⟩⟩,⟨⟨(R u65 Z67 65),(R Z1866 u98 98),Z3675,Z6930⟩,⟨(R u74 Z504 74),Z2312,Z4863,(R Z7155 u58 58)⟩,⟨(R (R Z960 u17 17) u51 51),Z2985,Z5712,(R (R (R Z7415 u77 77) u83 83) u101 101)⟩,⟨(R u21 Z1483 21),Z3337,Z6724,(R (R Z7579 u83 83) u89 89)⟩⟩,⟨⟨(R Z190 u67 67),Z2021,Z3821,(R (R Z6968 u58 58) u83 83)⟩,⟨(R Z562 u67 67),(R u112 Z2375 112),Z5071,(R Z7313 u18 18)⟩,⟨(R Z1142 u85 85),(R (R Z3051 u115 115) u121 121),(R Z6156 u119 119),(R (R Z7460 u77 77) u125 125)⟩,⟨(R u32 Z1532 32),Z3451,(R Z6776 u58 58),(R (R Z7615 u58 58) u83 83)⟩⟩,⟨⟨Z261,(R (R Z2134 u97 97) u121 121),Z3862,(R Z7057 u89 89)⟩,⟨Z640,(R u112 Z2476 112),Z5173,(R (R Z7349 u89 89) u119 119)⟩,⟨(R (R Z1280 u17 17) u57 57),(R (R Z3184 u54 54) u58 58),(R (R Z6349 u18 18) u83 83),(R (R (R Z7493 u18 18) u83 83) u101 101)⟩,⟨(R u96 Z1646 96),Z3524,(R (R Z6802 u18 18) u119 119),(R (R Z7717 u89 89) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R Z7816 u58 58) u101 101) u125 125),(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,(R (R Z1789 u33 33) u51 51),Z3639,(R Z6861 u101 101)⟩,⟨Z406,Z2230,Z4757,(R Z7100 u83 83)⟩,⟨(R u48 (R u32 Z796 32) 48),(R u118 Z2776 118),Z5306,(R (R Z7396 u58 58) u125 125)⟩,⟨(R (R Z1412 u83 83) u89 89),Z3317,(R Z6604 u101 101),(R (R (R Z7542 u18 18) u101 101) u119 119)⟩⟩,⟨⟨(R u1 Z91 1),(R (R Z1897 u33 33) u53 53),Z3704,(R (R Z6943 u58 58) u77 77)⟩,⟨(R u74 Z511 74),Z2318,Z4910,(R (R Z7296 u77 77) u89 89)⟩,⟨(R u116 Z1028 116),(R (R Z2994 u114 114) u121 121),Z5743,(R (R Z7421 u77 77) u83 83)⟩,⟨Z1489,Z3378,(R Z6734 u18 18),(R (R (R Z7585 u58 58) u83 83) u89 89)⟩⟩,⟨⟨(R u1 Z195 1),(R u48 Z2045 48),Z3827,(R Z6985 u89 89)⟩,⟨(R u74 Z593 74),(R u48 Z2405 48),Z5091,(R (R Z7319 u18 18) u125 125)⟩,⟨(R u21 Z1164 21),(R u116 Z3080 116),(R (R Z6294 u18 18) u77 77),(R (R Z7466 u77 77) u101 101)⟩,⟨(R u32 Z1573 32),Z3460,(R (R Z6782 u77 77) u89 89),(R (R Z7628 u83 83) u119 119)⟩⟩,⟨⟨Z272,Z2168,Z3869,Z7066⟩,⟨Z671,(R u112 Z2484 112),Z5186,(R Z7366 u119 119)⟩,⟨Z1351,Z3211,(R (R Z6369 u18 18) u101 101),(R (R Z7499 u18 18) u83 83)⟩,⟨(R u96 Z1653 96),Z3557,(R (R Z6807 u83 83) u89 89),(R (R Z7730 u58 58) u89 89)⟩⟩⟩,⟨⟨⟨Z35,(R (R (R Z1815 u67 67) u97 97) u115 115),Z3651,Z6867⟩,⟨(R u1 Z423 1),(R u48 Z2260 48),Z4802,(R (R Z7120 u89 89) u101 101)⟩,⟨(R u112 (R u96 Z822 96) 112),Z2796,Z5603,(R (R Z7402 u18 18) u77 77)⟩,⟨(R u32 Z1425 32),Z3323,(R (R Z6700 u119 119) u125 125),(R (R Z7548 u18 18) u119 119)⟩⟩,⟨⟨(R u1 Z101 1),(R (R Z1972 u98 98) u101 101),Z3756,(R Z6950 u18 18)⟩,⟨Z524,(R (R (R Z2347 u77 77) u101 101) u125 125),Z5007,(R (R Z7303 u77 77) u119 119)⟩,⟨(R (R u21 (R Z1064 u17 17) 21) u53 53),Z2999,(R Z5895 u77 77),(R (R Z7437 u77 77) u89 89)⟩,⟨(R (R (R (R Z1517 u77 77) u85 85) u89 89) u125 125),Z3397,(R Z6745 u58 58),(R (R Z7602 u58 58) u83 83)⟩⟩,⟨⟨(R u1 Z205 1),(R u112 Z2076 112),Z3832,(R Z7009 u101 101)⟩,⟨Z628,(R u112 Z2429 112),Z5137,(R Z7325 u83 83)⟩,⟨(R u32 Z1212 32),Z3121,(R (R Z6320 u77 77) u101 101),(R (R Z7473 u77 77) u125 125)⟩,⟨(R u32 Z1577 32),Z3501,(R (R Z6789 u77 77) u119 119),(R (R Z7632 u83 83) u125 125)⟩⟩,⟨⟨Z299,Z2197,Z3873,(R (R Z7081 u77 77) u125 125)⟩,⟨(R Z694 u10 10),(R u116 Z2674 116),Z5236,(R Z7370 u101 101)⟩,⟨Z1362,Z3236,(R (R Z6392 u18 18) u58 58),(R (R Z7515 u18 18) u89 89)⟩,⟨(R u96 Z1658 96),Z3563,(R (R Z6815 u58 58) u83 83),(R Z7774 u101 101)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z1851,Z3666,(R (R Z6882 u58 58) u125 125)⟩,⟨(R u74 (R u65 Z441 65) 74),(R u112 Z2287 112),Z4854,(R Z7142 u58 58)⟩,⟨(R (R Z932 u81 81) u114 114),Z2840,Z5662,(R (R Z7409 u18 18) u77 77)⟩,⟨(R u21 Z1474 21),Z3327,Z6713,(R (R Z7562 u18 18) u119 119)⟩⟩,⟨⟨Z141,Z1990,Z3762,(R (R Z6958 u18 18) u125 125)⟩,⟨Z531,(R u48 Z2359 48),Z5064,(R (R Z7307 u18 18) u83 83)⟩,⟨Z1095,Z3032,(R Z6042 u77 77),(R (R (R Z7443 u77 77) u89 89) u125 125)⟩,⟨(R u32 Z1522 32),Z3437,(R Z6768 u89 89),(R (R (R Z7608 u83 83) u101 101) u119 119)⟩⟩,⟨⟨(R u1 Z212 1),(R (R Z2108 u33 33) u57 57),Z3856,(R Z7021 u125 125)⟩,⟨Z633,(R u112 Z2435 112),Z5145,(R (R Z7331 u83 83) u125 125)⟩,⟨Z1255,(R (R Z3131 u53 53) u57 57),(R (R Z6336 u77 77) u119 119),(R (R (R Z7487 u58 58) u77 77) u125 125)⟩,⟨(R u96 Z1605 96),Z3510,(R (R Z6795 u18 18) u89 89),(R (R (R Z7708 u89 89) u101 101) u119 119)⟩⟩,⟨⟨Z341,Z2209,Z3877,(R (R Z7087 u18 18) u101 101)⟩,⟨Z735,(R u116 (R (R Z2678 u114 114) u115 115) 116),Z5264,(R Z7379 u119 119)⟩,⟨Z1375,(R u48 (R u32 Z3274 32) 48),(R (R Z6436 u83 83) u119 119),(R (R (R Z7521 u18 18) u89 89) u125 125)⟩,⟨(R u50 (R u34 Z1728 34) 50),Z3613,(R (R Z6835 u89 89) u119 119),(R (R Z7791 u58 58) u119 119)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z7800 u58 58) u101 101),(R u1 Z5 1),(R u1 Z5 1)⟩,(R u34 (R Z1734 u33 33) 34),Z3618,(R Z6855 u125 125)⟩,⟨Z379,Z2226,Z3886,(R (R Z7094 u18 18) u125 125)⟩,⟨Z777,(R u118 (R u117 Z2770 117) 118),Z5303,(R Z7393 u119 119)⟩,⟨(R (R Z1408 u83 83) u89 89),(R u112 (R u96 Z3306 96) 112),(R (R Z6532 u89 89) u125 125),(R Z7537 u18 18)⟩⟩,⟨⟨(R u74 (R u65 Z69 65) 74),(R (R Z1892 u33 33) u53 53),Z3699,(R Z6931 u125 125)⟩,⟨(R u74 Z508 74),Z2313,Z4875,(R (R Z7167 u58 58) u119 119)⟩,⟨(R (R Z962 u17 17) u51 51),Z2988,Z5720,(R (R Z7416 u77 77) u83 83)⟩,⟨(R u21 Z1484 21),Z3339,(R Z6728 u58 58),(R (R (R Z7580 u83 83) u89 89) u101 101)⟩⟩,⟨⟨(R Z191 u67 67),(R (R Z2024 u101 101) u119 119),Z3823,(R Z6969 u83 83)⟩,⟨(R Z564 u67 67),(R u112 Z2378 112),Z5072,(R (R Z7316 u18 18) u119 119)⟩,⟨(R u21 Z1159 21),Z3052,(R Z6244 u83 83),(R (R Z7461 u77 77) u101 101)⟩,⟨(R u32 Z1533 32),Z3452,Z6777,(R Z7616 u83 83)⟩⟩,⟨⟨Z262,(R (R Z2135 u97 97) u121 121),Z3863,(R Z7060 u101 101)⟩,⟨Z641,(R u112 Z2479 112),Z5183,(R (R Z7350 u58 58) u89 89)⟩,⟨Z1307,(R u118 Z3201 118),(R (R Z6352 u18 18) u83 83),(R (R Z7494 u18 18) u83 83)⟩,⟨(R u96 Z1647 96),Z3525,(R (R Z6803 u18 18) u58 58),(R (R (R Z7727 u58 58) u89 89) u119 119)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z7817 u101 101) u125 125),(R u65 Z20 65),(R u65 Z20 65)⟩,(R (R Z1791 u33 33) u51 51),Z3644,(R (R Z6862 u101 101) u125 125)⟩,⟨(R u1 Z417 1),Z2231,Z4763,(R (R Z7104 u58 58) u83 83)⟩,⟨(R u48 (R u32 Z797 32) 48),(R u118 Z2780 118),Z5368,(R Z7397 u125 125)⟩,⟨(R u32 Z1414 32),Z3319,(R (R Z6616 u101 101) u119 119),(R (R (R Z7543 u18 18) u58 58) u101 101)⟩⟩,⟨⟨(R u1 Z92 1),Z1924,Z3706,(R (R Z6945 u77 77) u125 125)⟩,⟨Z512,(R (R Z2342 u101 101) u125 125),Z4916,(R Z7298 u77 77)⟩,⟨(R u116 Z1030 116),(R (R Z2996 u114 114) u121 121),Z5744,(R (R (R Z7422 u77 77) u83 83) u125 125)⟩,⟨(R (R (R Z1514 u85 85) u89 89) u125 125),Z3384,(R Z6735 u83 83),(R (R Z7586 u83 83) u89 89)⟩⟩,⟨⟨(R u1 Z199 1),(R u48 Z2050 48),Z3829,(R (R Z6989 u58 58) u89 89)⟩,⟨Z616,(R u48 Z2407 48),Z5097,(R (R Z7321 u83 83) u89 89)⟩,⟨Z1167,Z3108,(R (R Z6306 u77 77) u89 89),(R (R (R Z7467 u77 77) u101 101) u125 125)⟩,⟨(R u32 Z1574 32),Z3462,(R Z6784 u77 77),(R (R (R Z7629 u83 83) u119 119) u125 125)⟩⟩,⟨⟨Z276,(R u74 Z2169 74),Z3870,(R Z7067 u125 125)⟩,⟨Z679,(R u112 Z2487 112),Z5203,(R Z7367 u58 58)⟩,⟨(R u74 Z1353 74),Z3222,(R (R Z6371 u18 18) u101 101),(R (R (R Z7500 u18 18) u83 83) u125 125)⟩,⟨(R u96 Z1654 96),Z3559,(R (R Z6810 u83 83) u101 101),(R (R (R Z7731 u58 58) u89 89) u125 125)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z1817 u67 67) u97 97) u115 115),Z3661,(R Z6868 u125 125)⟩,⟨(R u1 Z424 1),(R u48 Z2261 48),Z4827,(R (R Z7124 u89 89) u119 119)⟩,⟨(R u112 (R u96 Z823 96) 112),Z2807,Z5656,(R (R (R Z7403 u18 18) u77 77) u101 101)⟩,⟨(R u32 Z1430 32),Z3324,(R Z6704 u58 58),(R Z7550 u18 18)⟩⟩,⟨⟨(R u1 Z102 1),Z1977,Z3759,(R (R Z6951 u18 18) u101 101)⟩,⟨Z525,(R u48 Z2350 48),Z5057,(R (R Z7304 u58 58) u77 77)⟩,⟨(R (R u21 (R Z1065 u17 17) 21) u53 53),Z3018,(R Z6014 u119 119),(R (R (R Z7440 u77 77) u89 89) u119 119)⟩,⟨(R (R (R (R Z1518 u77 77) u85 85) u89 89) u125 125),Z3424,(R Z6764 u77 77),(R Z7603 u83 83)⟩⟩,⟨⟨(R u21 (R u1 Z206 1) 21),Z2083,Z3852,(R (R Z7013 u58 58) u101 101)⟩,⟨Z630,(R u112 Z2430 112),Z5139,(R (R Z7328 u83 83) u119 119)⟩,⟨(R u32 Z1215 32),(R (R Z3127 u53 53) u57 57),(R Z6322 u77 77),(R (R (R Z7483 u58 58) u77 77) u119 119)⟩,⟨(R u32 Z1578 32),Z3503,(R Z6791 u77 77),(R (R Z7701 u89 89) u119 119)⟩⟩,⟨⟨Z300,Z2203,Z3874,(R (R Z7082 u18 18) u83 83)⟩,⟨(R Z697 u10 10),(R u116 (R (R Z2675 u114 114) u115 115) 116),Z5242,(R (R Z7373 u101 101) u119 119)⟩,⟨Z1363,(R (R Z3258 u119 119) u125 125),(R (R Z6398 u18 18) u125 125),(R (R (R Z7518 u18 18) u89 89) u119 119)⟩,⟨(R u50 (R u34 Z1724 34) 50),Z3564,(R Z6816 u83 83),(R (R Z7775 u101 101) u125 125)⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),(R u116 Z1852 116),Z3668,(R Z6888 u83 83)⟩,⟨(R u65 Z447 65),Z2295,Z4855,(R (R Z7148 u101 101) u119 119)⟩,⟨(R (R Z933 u81 81) u114 114),(R (R Z2866 u52 52) u54 54),Z5676,(R (R (R Z7410 u18 18) u77 77) u125 125)⟩,⟨Z1476,Z3328,(R Z6717 u18 18),(R (R (R Z7563 u18 18) u119 119) u125 125)⟩⟩,⟨⟨Z158,Z1993,Z3763,(R Z6962 u83 83)⟩,⟨Z538,(R u48 Z2360 48),Z5068,(R (R Z7309 u18 18) u89 89)⟩,⟨(R (R Z1121 u18 18) u54 54),(R (R Z3046 u115 115) u121 121),(R Z6090 u58 58),(R (R Z7453 u77 77) u101 101)⟩,⟨(R u32 Z1523 32),Z3445,Z6770,(R (R (R Z7609 u58 58) u83 83) u101 101)⟩⟩,⟨⟨(R u21 (R u1 Z213 1) 21),(R (R Z2109 u33 33) u57 57),Z3859,(R (R Z7035 u58 58) u125 125)⟩,⟨Z634,(R u48 Z2471 48),Z5146,(R Z7344 u89 89)⟩,⟨(R Z1275 u17 17),Z3158,(R (R Z6338 u58 58) u77 77),(R (R Z7488 u77 77) u125 125)⟩,⟨(R u32 Z1642 32),Z3519,(R Z6797 u18 18),(R (R (R Z7709 u58 58) u89 89) u101 101)⟩⟩,⟨⟨(R Z348 u67 67),Z2212,Z3878,(R Z7088 u18 18)⟩,⟨Z737,(R u118 (R u117 Z2762 117) 118),Z5265,(R Z7380 u58 58)⟩,⟨Z1376,(R u48 (R u32 Z3280 32) 48),(R Z6444 u83 83),(R (R Z7531 u18 18) u101 101)⟩,⟨(R u50 (R u34 Z1729 34) 50),Z3614,(R (R Z6836 u58 58) u89 89),(R Z7794 u58 58)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R (R Z7812 u58 58) u101 101) u119 119),(R u1 Z8 1),(R u1 Z8 1)⟩,Z1765,Z3619,(R Z6856 u101 101)⟩,⟨Z380,Z2227,Z4740,(R (R Z7096 u83 83) u89 89)⟩,⟨(R u48 (R u32 Z787 32) 48),(R u118 Z2774 118),Z5304,(R (R Z7394 u119 119) u125 125)⟩,⟨(R Z1409 u89 89),(R u112 (R u96 Z3309 96) 112),(R Z6572 u101 101),(R (R Z7538 u18 18) u125 125)⟩⟩,⟨⟨(R u1 Z89 1),(R (R Z1894 u33 33) u53 53),Z3701,(R (R Z6935 u77 77) u89 89)⟩,⟨(R u74 Z509 74),Z2314,Z4903,(R (R Z7293 u18 18) u77 77)⟩,⟨Z989,Z2991,Z5733,(R (R (R Z7419 u77 77) u83 83) u119 119)⟩,⟨Z1485,Z3372,(R Z6730 u125 125),(R (R Z7581 u83 83) u89 89)⟩⟩,⟨⟨(R Z192 u67 67),(R (R Z2027 u101 101) u119 119),Z3824,(R (R Z6970 u83 83) u125 125)⟩,⟨(R Z588 u10 10),(R u112 Z2386 112),Z5077,(R (R Z7317 u18 18) u58 58)⟩,⟨(R u21 Z1160 21),(R Z3075 u58 58),(R Z6252 u89 89),(R (R (R Z7464 u77 77) u101 101) u119 119)⟩,⟨(R u32 Z1534 32),Z3455,(R Z6778 u125 125),(R (R Z7617 u83 83) u125 125)⟩⟩,⟨⟨Z263,Z2136,Z3866,(R Z7064 u119 119)⟩,⟨Z643,(R u112 Z2480 112),Z5184,(R Z7351 u89 89)⟩,⟨(R (R Z1330 u10 10) u58 58),(R u118 Z3202 118),(R (R Z6359 u18 18) u89 89),(R (R (R Z7497 u18 18) u83 83) u119 119)⟩,⟨(R u96 Z1650 96),Z3531,(R Z6804 u18 18),(R (R Z7728 u89 89) u119 119)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z7827 u58 58) u119 119),(R u65 Z21 65),(R u65 Z21 65)⟩,(R (R Z1812 u97 97) u115 115),Z3647,(R Z6865 u119 119)⟩,⟨(R u1 Z420 1),Z2235,Z4773,(R Z7105 u83 83)⟩,⟨(R u112 (R u96 Z813 96) 112),(R u118 (R Z2786 u114 114) 118),Z5459,(R (R (R Z7398 u18 18) u77 77) u83 83)⟩,⟨(R u32 Z1418 32),Z3320,(R (R Z6618 u58 58) u101 101),(R (R Z7544 u18 18) u101 101)⟩⟩,⟨⟨(R u1 Z99 1),(R u34 Z1931 34),Z3719,(R (R Z6946 u18 18) u83 83)⟩,⟨Z513,(R (R (R Z2345 u77 77) u101 101) u125 125),Z4926,(R (R Z7299 u77 77) u101 101)⟩,⟨(R u116 Z1031 116),(R (R Z2997 u114 114) u121 121),Z5745,(R (R Z7435 u77 77) u89 89)⟩,⟨(R (R (R Z1515 u77 77) u89 89) u125 125),Z3385,(R Z6737 u89 89),(R (R (R Z7587 u83 83) u89 89) u125 125)⟩⟩,⟨⟨(R u21 (R u1 Z200 1) 21),(R u112 Z2061 112),Z3830,(R (R Z6991 u89 89) u125 125)⟩,⟨Z621,(R u48 Z2411 48),Z5100,(R Z7323 u83 83)⟩,⟨(R (R (R Z1196 u83 83) u85 85) u119 119),Z3109,(R (R Z6308 u77 77) u89 89),(R (R Z7471 u58 58) u77 77)⟩,⟨(R u32 Z1575 32),Z3467,(R (R Z6785 u77 77) u101 101),(R (R Z7630 u58 58) u83 83)⟩⟩,⟨⟨Z296,(R u74 Z2172 74),Z3871,(R (R Z7069 u77 77) u83 83)⟩,⟨Z680,(R u116 Z2671 116),Z5211,Z7368⟩,⟨(R Z1355 u89 89),Z3223,(R (R Z6385 u18 18) u119 119),(R (R Z7513 u18 18) u89 89)⟩,⟨(R u96 Z1655 96),Z3560,(R Z6811 u83 83),(R (R Z7732 u89 89) u125 125)⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z39 1) 34),Z1818,Z3663,(R (R Z6878 u58 58) u119 119)⟩,⟨(R u1 Z426 1),(R u112 Z2269 112),Z4850,(R (R Z7125 u58 58) u89 89)⟩,⟨(R Z930 u81 81),(R (R Z2810 u51 51) u53 53),Z5658,(R (R Z7404 u18 18) u77 77)⟩,⟨(R u32 Z1432 32),Z3325,(R (R Z6706 u58 58) u125 125),(R (R Z7551 u18 18) u125 125)⟩⟩,⟨⟨(R u1 Z103 1),Z1988,Z3760,(R (R Z6955 u18 18) u119 119)⟩,⟨Z529,(R u48 Z2351 48),Z5058,(R Z7305 u77 77)⟩,⟨(R (R u21 (R Z1067 u17 17) 21) u53 53),(R (R Z3023 u51 51) u57 57),Z6022,(R (R (R Z7441 u58 58) u77 77) u89 89)⟩,⟨(R u32 Z1520 32),Z3427,(R Z6765 u18 18),(R (R Z7604 u83 83) u125 125)⟩⟩,⟨⟨(R u1 Z207 1),Z2084,Z3854,(R (R Z7015 u101 101) u125 125)⟩,⟨Z631,(R u112 Z2431 112),Z5143,(R (R Z7329 u58 58) u83 83)⟩,⟨(R u32 Z1221 32),(R Z3128 u57 57),(R Z6324 u77 77),(R (R Z7484 u77 77) u119 119)⟩,⟨(R u32 Z1579 32),Z3505,(R (R Z6792 u77 77) u125 125),(R (R Z7702 u58 58) u89 89)⟩⟩,⟨⟨Z326,Z2204,Z3875,(R (R Z7084 u18 18) u89 89)⟩,⟨(R Z721 u77 77),(R u116 (R (R Z2676 u114 114) u115 115) 116),Z5259,(R (R Z7374 u58 58) u101 101)⟩,⟨Z1372,(R Z3260 u125 125),(R (R Z6400 u18 18) u125 125),(R (R (R Z7519 u18 18) u58 58) u89 89)⟩,⟨(R u34 Z1725 34),Z3566,(R (R Z6817 u83 83) u125 125),(R Z7779 u58 58)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u116 Z1854 116),Z3670,(R Z6919 u83 83)⟩,⟨(R u74 Z488 74),Z2305,Z4857,(R (R Z7149 u58 58) u101 101)⟩,⟨(R (R Z934 u81 81) u114 114),(R u118 (R u116 Z2879 116) 118),Z5701,(R (R (R Z7412 u77 77) u83 83) u89 89)⟩,⟨(R u21 Z1477 21),Z3333,(R Z6720 u89 89),(R (R (R Z7565 u18 18) u58 58) u125 125)⟩⟩,⟨⟨Z159,Z1996,Z3764,(R (R Z6963 u83 83) u101 101)⟩,⟨(R Z559 u67 67),(R u48 Z2362 48),Z5069,(R Z7311 u18 18)⟩,⟨(R u118 Z1139 118),(R (R Z3047 u115 115) u121 121),(R Z6098 u125 125),(R Z7454 u77 77)⟩,⟨(R u32 Z1530 32),Z3446,(R Z6771 u101 101),(R (R Z7610 u83 83) u101 101)⟩⟩,⟨⟨(R u65 Z221 65),Z2110,Z3860,(R Z7054 u18 18)⟩,⟨Z637,(R u112 Z2472 112),Z5147,(R (R Z7345 u89 89) u101 101)⟩,⟨(R (R Z1278 u17 17) u57 57),(R (R Z3179 u54 54) u58 58),(R (R Z6346 u77 77) u125 125),(R (R (R Z7490 u18 18) u83 83) u89 89)⟩,⟨(R u96 Z1643 96),Z3521,(R (R Z6798 u18 18) u101 101),(R (R (R Z7711 u89 89) u101 101) u125 125)⟩⟩,⟨⟨(R Z349 u67 67),Z2217,Z3880,(R (R Z7091 u18 18) u119 119)⟩,⟨Z740,(R u118 (R u117 Z2763 117) 118),Z5266,Z7381⟩,⟨Z1380,(R u48 (R u32 Z3283 32) 48),(R (R Z6520 u89 89) u119 119),(R Z7532 u18 18)⟩,⟨(R u34 Z1730 34),Z3615,(R Z6837 u89 89),(R (R Z7795 u58 58) u125 125)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p14250 ok14250)
