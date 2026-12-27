import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1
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
private def s24741 : Store4 := (node (node (node (node (node (node (lf 1138823) (lf 734173610880778264) (lf 1138823) (lf 1138823)) (node (lf 11142112670088899674126) (lf 8855148809891132719132) (lf 11142112670088899674126) (lf 11142112670088899674126)) (node (lf 14027448463) (lf 93467615510536) (lf 14027448463) (lf 14027448463)) (lf 140204444672231)) (node (node (lf 1215997190170869775) (lf 963864889196724268) (lf 1215997190170869775) (lf 1215997190170869775)) (node (lf 135252279746726) (lf 7600869298665473605672) (lf 135252279746726) (lf 135252279746726)) (node (lf 16577650887) (lf 6272631653468280750094) (lf 16577650887) (lf 16577650887)) (lf 17114816703)) (node (node (lf 101715094446217) (lf 1144031964036055126) (lf 101715094446217) (lf 101715094446217)) (node (lf 4228243487) (lf 7822347324439237607470) (lf 4228243487) (lf 4228243487)) (node (lf 14967070927) (lf 11006148630) (lf 14967070927) (lf 14967070927)) (lf 3424553)) (node (node (lf 100617059377319) (lf 9150296712871999160344) (lf 100617059377319) (lf 100617059377319)) (node (lf 4899528773) (lf 2105366) (lf 4899528773) (lf 4899528773)) (node (lf 8255266891) (lf 108863060230186) (lf 8255266891) (lf 8255266891)) (lf 3473761))) (node (node (node (lf 1188989886728896521) (lf 774708756574732316) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 3288719405) (lf 7600869292068403839004) (lf 3288719405) (lf 3288719405)) (node (lf 7583965261) (lf 9395421196) (lf 7583965261) (lf 7583965261)) (lf 136905775325369)) (node (node (lf 9346855575561) (lf 918833290969448500) (lf 9346855575561) (lf 9346855575561)) (node (lf 16711622839) (lf 9371864816135868874792) (lf 16711622839) (lf 16711622839)) (node (lf 14564384921) (lf 7453250295785603809294) (lf 14564384921) (lf 14564384921)) (lf 3449251)) (node (node (lf 1286173) (lf 7822104113566684741648) (lf 1286173) (lf 1286173)) (node (lf 466977) (lf 7600977391653600460852) (lf 466977) (lf 466977)) (node (lf 729121) (lf 16509747222) (lf 729121) (lf 729121)) (lf 3391797)) (node (node (lf 92919941079177) (lf 7379472332187444281368) (lf 92919941079177) (lf 92919941079177)) (node (lf 972891882211803272) (lf 882796790993436705) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 16175128783) (lf 137452242026566) (lf 16175128783) (lf 16175128783)) (lf 3408241))) (node (node (node (lf 11476770955) (lf 810737553727979550) (lf 11476770955) (lf 11476770955)) (node (lf 11879653521) (lf 7527046288075924013086) (lf 11879653521) (lf 11879653521)) (node (lf 1753300) (lf 134149814779916) (lf 1753300) (lf 1753300)) (lf 114248065300118170422165562)) (node (node (lf 221207) (lf 1135007172595253302) (lf 221207) (lf 221207)) (node (lf 137451705696443) (lf 7527082324569524437036) (lf 137451705696443) (lf 137451705696443)) (node (lf 1126021967399051466) (lf 9076897040647423164430) (lf 1126021967399051466) (lf 1126021967399051466)) (lf 3457297)) (node (node (lf 86441664369572614550765582) (lf 7822131135164449013776) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 46734412161093) (lf 9371900854828492554298) (lf 46734412161093) (lf 46734412161093)) (node (lf 1892581) (lf 1125993373518610458) (lf 1892581) (lf 1892581)) (lf 3293509)) (node (node (lf 1342130966965370923) (lf 7527082313574408159256) (lf 1342130966965370923) (lf 1342130966965370923)) (node (lf 42336231399437) (lf 639585915622244360) (lf 42336231399437) (lf 42336231399437)) (lf 7986913395) (lf 3277179))) (node (node (node (lf 112710479093899) (lf 837761900606865448) (lf 112710479093899) (lf 112710479093899)) (node (lf 846777897163456660) (lf 7896161313535881281566) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 14295802005) (lf 9529638926) (lf 14295802005) (lf 14295802005)) (lf 16980599029)) (node (node (lf 116560313385109) (lf 1135017068199903304) (lf 116560313385109) (lf 116560313385109)) (node (lf 12685107357) (lf 7896161321232462676012) (lf 12685107357) (lf 12685107357)) (node (lf 14832804045) (lf 108861583835156) (lf 14832804045) (lf 14832804045)) (lf 3359007)) (node (node (lf 1400995) (lf 5829873772398985314328) (lf 1400995) (lf 1400995)) (node (lf 1468220762757857351) (lf 76968028717068) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 6912794663) (lf 134151425392676) (lf 6912794663) (lf 6912794663)) (lf 3440973)) (node (node (lf 97318390292621) (lf 7896125281440327368728) (lf 97318390292621) (lf 97318390292621)) (node (lf 14027432077) (lf 747672307484508168) (lf 14027432077) (lf 14027432077)) (lf 136905641074869) (lf 734172510832263184)))) (node (node (node (node (lf 9597689991) (lf 810737553325326360) (lf 9597689991) (lf 9597689991)) (node (lf 11879702699) (lf 7527028272577902870556) (lf 11879702699) (lf 11879702699)) (node (lf 14966972619) (lf 111059801817096) (lf 14966972619) (lf 14966972619)) (lf 140204310323415)) (node (node (lf 113809185431691) (lf 819750800632234030) (lf 113809185431691) (lf 113809185431691)) (node (lf 3825655861) (lf 7527091329569755938856) (lf 3825655861) (lf 3825655861)) (node (lf 5973401685) (lf 9002749776382260445198) (lf 5973401685) (lf 5973401685)) (lf 1056895)) (node (node (lf 972878685320454280) (lf 1135043456478969976) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 12819325103) (lf 7822239241346715402292) (lf 12819325103) (lf 12819325103)) (node (lf 17114587351) (lf 882796790993436694) (lf 17114587351) (lf 17114587351)) (lf 3244331)) (node (node (lf 8486322021408760414342) (lf 6420223625954293252120) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 5436416009) (lf 90162369667098) (lf 5436416009) (lf 5436416009)) (node (lf 16175112397) (lf 137450362978346) (lf 16175112397) (lf 16175112397)) (lf 3162467))) (node (node (node (lf 92919001325703) (lf 837759151358033948) (lf 92919001325703) (lf 92919001325703)) (node (lf 3288702993) (lf 7822239228152575868956) (lf 3288702993) (lf 3288702993)) (node (lf 14027448525) (lf 891789696731136012) (lf 14027448525) (lf 14027448525)) (lf 9445854497302812229816)) (node (node (lf 79724190736521) (lf 981883685752750132) (lf 79724190736521) (lf 79724190736521)) (node (lf 12416524441) (lf 8043735271623384268840) (lf 12416524441) (lf 12416524441)) (node (lf 16711885001) (lf 108861181181966) (lf 16711885001) (lf 16711885001)) (lf 3178761)) (node (node (lf 103914386137229) (lf 9150269686876188377104) (lf 103914386137229) (lf 103914386137229)) (node (lf 96718788214909369626001440) (lf 7822347327737772490804) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 1827033) (lf 1126034055449444374) (lf 1827033) (lf 1827033)) (lf 3391803)) (node (node (lf 101716168319113) (lf 7895981166252251250712) (lf 101716168319113) (lf 101716168319113)) (node (lf 1486237360290627659) (lf 13288128545) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 16174932143) (lf 135256305746036) (lf 16174932143) (lf 16174932143)) (lf 3506545))) (node (node (node (lf 13624500363) (lf 918823944785068062) (lf 13624500363) (lf 13624500363)) (node (lf 31339638464533) (lf 7822203200455068467230) (lf 31339638464533) (lf 31339638464533)) (node (lf 64327672045637) (lf 666610811921399822) (lf 64327672045637) (lf 64327672045637)) (lf 139105067032763)) (node (node (lf 5704687637) (lf 927843788759089210) (lf 5704687637) (lf 5704687637)) (node (lf 4094124085) (lf 7527109346167288709164) (lf 4094124085) (lf 4094124085)) (node (lf 8389369947) (lf 1125981278890541076) (lf 8389369947) (lf 8389369947)) (lf 3375385)) (node (node (lf 999903581619609742) (lf 7379481334988652527632) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 178126521466949) (lf 7896161336625625464904) (lf 178126521466949) (lf 178126521466949)) (node (lf 2007269) (lf 16375513114) (lf 2007269) (lf 2007269)) (lf 3227975)) (node (node (lf 837764100167843978) (lf 9150395792063801491480) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 12249052440094493409292) (lf 78074452492296) (lf 12249052440094493409292) (lf 12249052440094493409292)) (lf 66528306159669) (lf 3441021))) (node (node (node (lf 112711552868493) (lf 954855490918711336) (lf 112711552868493) (lf 112711552868493)) (node (lf 1098981675319459988) (lf 7600833269868454576168) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 9003002018649834291348) (lf 1107963581577740302) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 16980549853)) (node (node (lf 30238650343447) (lf 954876381639639118) (lf 30238650343447) (lf 30238650343447)) (node (lf 16980091061) (lf 7379508373079091216430) (lf 16980091061) (lf 16980091061)) (node (lf 14832738461) (lf 137448886583316) (lf 14832738461) (lf 14832738461)) (lf 3178789)) (node (node (lf 160532187643941) (lf 7895909108658213191704) (lf 160532187643941) (lf 160532187643941)) (node (lf 118211393167559) (lf 882782497342234636) (lf 118211393167559) (lf 118211393167559)) (node (lf 16577781959) (lf 9002893903664964468772) (lf 16577781959) (lf 16577781959)) (lf 3539279)) (node (node (lf 11611234469) (lf 9371873814539030609944) (lf 11611234469) (lf 11611234469)) (node (lf 8117504253868195217548) (lf 1107960283042856968) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 1135043461982617780) (lf 783715955024183312)))) (node (node (node (node (lf 13355835527) (lf 954852741401444376) (lf 13355835527) (lf 13355835527)) (node (lf 11745452199) (lf 7822194192156302082076) (lf 11745452199) (lf 11745452199)) (node (lf 13893165199) (lf 7453367386077380771848) (lf 13893165199) (lf 13893165199)) (lf 1117028512710705334)) (node (node (lf 96217938911371) (lf 927837191689322542) (lf 96217938911371) (lf 96217938911371)) (node (lf 3825639465) (lf 7600959370658021179432) (lf 3825639465) (lf 3825639465)) (node (lf 8120901717) (lf 91268994875406) (lf 8120901717) (lf 8120901717)) (lf 2105599)) (node (node (lf 3959660571) (lf 6198790635077291409424) (lf 3959660571) (lf 3959660571)) (node (lf 12819292319) (lf 7600896326860307644468) (lf 12819292319) (lf 12819292319)) (node (lf 17114587295) (lf 891806189405683734) (lf 17114587295) (lf 17114587295)) (lf 3391789)) (node (node (lf 22542605918217) (lf 7527028270378879615000) (lf 22542605918217) (lf 22542605918217)) (node (lf 110514274869385) (lf 2105370) (lf 110514274869385) (lf 110514274869385)) (node (lf 16174915757) (lf 108864805060676) (lf 16174915757) (lf 16174915757)) (lf 3309923))) (node (node (node (lf 110512261177481) (lf 954852741669879836) (lf 110512261177481) (lf 110512261177481)) (node (lf 7583703057) (lf 7896134290838605381660) (lf 7583703057) (lf 7583703057)) (node (lf 14027432137) (lf 1125976880844062732) (lf 14027432137) (lf 14027432137)) (lf 69827377979499)) (node (node (lf 97316510998665) (lf 837769597188259894) (lf 97316510998665) (lf 97316510998665)) (node (lf 1531963) (lf 9372062974519473537064) (lf 1531963) (lf 1531963)) (node (lf 67626072629275) (lf 137448483930126) (lf 67626072629275) (lf 67626072629275)) (lf 3178765)) (node (node (lf 990879889489035404) (lf 7895909104260166680592) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 1548473) (lf 9150539922645040398388) (lf 1548473) (lf 1548473)) (node (lf 1777873) (lf 765703198936973338) (lf 1777873) (lf 1777873)) (lf 3440961)) (node (node (lf 828755251310133384) (lf 6862972505321892069400) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 120410416455883) (lf 891820483057057825) (lf 120410416455883) (lf 120410416455883)) (node (lf 131956832059566) (lf 9224263857341322543172) (lf 131956832059566) (lf 131956832059566)) (lf 3211639))) (node (node (node (lf 42333143965709) (lf 1080953531370700830) (lf 42333143965709) (lf 42333143965709)) (node (lf 64324987297813) (lf 7527082316872943042590) (lf 64324987297813) (lf 64324987297813)) (node (lf 102762974726248130400518164) (lf 81373390077966) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 1144052860663316666)) (node (node (lf 46732801187861) (lf 1080966176089964602) (lf 46732801187861) (lf 46732801187861)) (node (lf 4094074925) (lf 7600959372857044434988) (lf 4094074925) (lf 4094074925)) (node (lf 6241820701) (lf 90169885884436) (lf 6241820701) (lf 6241820701)) (lf 3490073)) (node (node (lf 270361) (lf 9297996761853464100880) (lf 270361) (lf 270361)) (node (lf 116561924391109) (lf 9371900865823608832078) (lf 116561924391109) (lf 116561924391109)) (node (lf 16443547813) (lf 91270471270436) (lf 16443547813) (lf 16443547813)) (lf 3424585)) (node (node (lf 33538124898341) (lf 7822239225953552613400) (lf 33538124898341) (lf 33538124898341)) (node (lf 121509793849541) (lf 9002650693891923230728) (lf 121509793849541) (lf 121509793849541)) (lf 66528305913909) (lf 3359103))) (node (node (node (lf 918828891648401546) (lf 1116985077504344104) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 65424633159703) (lf 7379481348182792060968) (lf 65424633159703) (lf 65424633159703)) (node (lf 12618104422856315822150) (lf 9529671694) (lf 12618104422856315822150) (lf 12618104422856315822150)) (lf 14093889002893577470014)) (node (node (lf 5838725143) (lf 1144027565989544014) (lf 5838725143) (lf 5838725143)) (node (lf 1564735) (lf 9371756733043346669614) (lf 1564735) (lf 1564735)) (node (lf 6376087583) (lf 9224263830953043476500) (lf 6376087583) (lf 6376087583)) (lf 3309861)) (node (node (lf 1026915284316102818) (lf 6641539518842936737816) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 1035945575865450695) (lf 738668406630522894) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 8121098313) (lf 108862791794726) (lf 8121098313) (lf 8121098313)) (lf 3490133)) (node (node (lf 11879686309) (lf 9371909843336049639448) (lf 11879686309) (lf 11879686309)) (node (lf 43435743043599) (lf 1098953083653931016) (lf 43435743043599) (lf 43435743043599)) (lf 69827109511255) (lf 900809545336029200)))) (node (node (node (node (lf 22541666230281) (lf 1134996726496591896) (lf 22541666230281) (lf 22541666230281)) (node (lf 11745419407) (lf 7895990175650529263644) (lf 11745419407) (lf 11745419407)) (node (lf 5436465229) (lf 9076707886164538376200) (lf 5436465229) (lf 5436465229)) (lf 66528440393817)) (node (node (lf 7600842263877932630150) (lf 1116988376039227438) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 8120639513) (lf 7600977385056530694184) (lf 8120639513) (lf 8120639513)) (node (lf 8120901657) (lf 9076545759876487626766) (lf 8120901657) (lf 8120901657)) (lf 3219847)) (node (node (lf 6107160603) (lf 6862873421732043227152) (lf 6107160603) (lf 6107160603)) (node (lf 17114325151) (lf 7600959377255090946100) (lf 17114325151) (lf 17114325151)) (node (lf 1056861) (lf 13153894422) (lf 1056861) (lf 1056861)) (lf 3359023)) (node (node (lf 2751766537) (lf 9371702677753190219800) (lf 2751766537) (lf 2751766537)) (node (lf 972891882211819716) (lf 747687700647411745) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 131956697825452) (lf 137452107808836) (lf 131956697825452) (lf 131956697825452)) (lf 3260777))) (node (node (node (lf 900812294115631238) (lf 1134996726765027356) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 16174686383) (lf 6641584558137745408030) (lf 16174686383) (lf 16174686383)) (node (lf 14027399313) (lf 93467883945996) (lf 14027399313) (lf 14027399313)) (lf 68727731871803)) (node (node (lf 7674638256168252850312) (lf 963870386754863158) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 138001394393259) (lf 7600842279266732589100) (lf 138001394393259) (lf 138001394393259)) (node (lf 14967070923) (lf 9224263827654508593166) (lf 14967070923) (lf 14967070923)) (lf 3293455)) (node (node (lf 1302559) (lf 6641539514444890226704) (lf 1302559) (lf 1302559)) (node (lf 1515681) (lf 9371909858729212428340) (lf 1515681) (lf 1515681)) (node (lf 876647) (lf 1098969576328445978) (lf 876647) (lf 876647)) (lf 3547567)) (node (node (lf 32438747504683) (lf 7822203197156533583896) (lf 32438747504683) (lf 32438747504683)) (node (lf 119860593516682) (lf 1126010965704917025) (lf 119860593516682) (lf 119860593516682)) (node (lf 1657395039200477232) (lf 9224281872839343685702) (lf 1657395039200477232) (lf 1657395039200477232)) (lf 3449251))) (node (node (node (lf 1207006484530167821) (lf 774711505823563816) (lf 1207006484530167821) (lf 1207006484530167821)) (node (lf 101716973625493) (lf 9150395795362336374814) (lf 101716973625493) (lf 101716973625493)) (node (lf 14832804037) (lf 9076464695083194810382) (lf 14832804037) (lf 14832804037)) (lf 14020102025499227619420)) (node (node (lf 117110136348821) (lf 954873083104755784) (lf 117110136348821) (lf 117110136348821)) (node (lf 8389107757) (lf 7822338316140471222316) (lf 8389107757) (lf 8389107757)) (node (lf 14832853205) (lf 7231871355800711905300) (lf 14832853205) (lf 14832853205)) (lf 3391773)) (node (node (lf 1319065) (lf 7822320286348798918672) (lf 1319065) (lf 1319065)) (node (lf 1630279) (lf 738665108095639560) (lf 1630279) (lf 1630279)) (node (lf 843847) (lf 7305676355290286866468) (lf 843847) (lf 843847)) (lf 3244363)) (node (node (lf 11068316686594672508964) (lf 7822320290746845429784) (lf 11068316686594672508964) (lf 11068316686594672508964)) (node (lf 121509793849485) (lf 6124985639985762959368) (lf 121509793849485) (lf 121509793849485)) (lf 13724918087124272185396) (lf 3473791))) (node (node (node (lf 25840603766799) (lf 819749701120606252) (lf 25840603766799) (lf 25840603766799)) (node (lf 135802505322663) (lf 7895990182247599030312) (lf 135802505322663) (lf 135802505322663)) (node (lf 16577667287) (lf 1098956382188814350) (lf 16577667287) (lf 16577667287)) (lf 17114816759)) (node (node (lf 1253401) (lf 981902377450422358) (lf 1253401) (lf 1253401)) (node (lf 8523341883) (lf 7600959373956556062766) (lf 8523341883) (lf 8523341883)) (node (lf 8523604047) (lf 91262015455254) (lf 8523604047) (lf 8523604047)) (lf 3227943)) (node (node (lf 30239724216359) (lf 7600770210677578252312) (lf 30239724216359) (lf 30239724216359)) (node (lf 1035945575865442438) (lf 891801246435426318) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 1621361844068073544) (lf 137450094542886) (lf 1621361844068073544) (lf 1621361844068073544)) (lf 3318163)) (node (node (lf 12684992653) (lf 7379409283991684235292) (lf 12684992653) (lf 12684992653)) (node (lf 114912858300615) (lf 7305649318299359805448) (lf 114912858300615) (lf 114912858300615)) (lf 69826975031351) (lf 963859940119330832))))) (node (node (node (node (node (lf 1335431) (lf 756694357796782104) (lf 1335431) (lf 1335431)) (node (lf 11142112670088899641358) (lf 9150296715071022415900) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 122609439695047) (lf 7305676339897124077576) (lf 122609439695047) (lf 122609439695047)) (lf 140204444672215)) (node (node (lf 1216014783430770703) (lf 1080958479508570156) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 1107989974287311014) (lf 7822230227550390878248) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 135804653068487) (lf 90169483231246) (lf 135804653068487) (lf 135804653068487)) (lf 17114783967)) (node (node (lf 119307280490633) (lf 1117012565295038554) (lf 119307280490633) (lf 119307280490633)) (node (lf 8523341871) (lf 7896161322331974303790) (lf 8523341871) (lf 8523341871)) (node (lf 17114587355) (lf 1098968476816801814) (lf 17114587355) (lf 17114587355)) (lf 3457321)) (node (node (lf 6715398561535624495238) (lf 9297870665461944008728) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 40136939708425) (lf 107756703195158) (lf 40136939708425) (lf 40136939708425)) (node (lf 8255266859) (lf 111062083518506) (lf 8255266859) (lf 8255266859)) (lf 3490145))) (node (node (node (lf 1188989886728962057) (lf 783715955829489692) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 3288719401) (lf 7822230220953321111580) (lf 3288719401) (lf 3288719401)) (node (lf 7583965257) (lf 891789696731103244) (lf 7583965257) (lf 7583965257)) (lf 136905641107641)) (node (node (lf 82209907429036952849072140) (lf 927840490224205876) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 12416622761) (lf 7896134297435675148328) (lf 12416622761) (lf 12416622761)) (node (lf 14564368585) (lf 9002776797980024717326) (lf 14564368585) (lf 14564368585)) (lf 3482023)) (node (node (lf 85837127663781805736280084) (lf 7895891089861657165840) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1056825) (lf 7822338320538517733428) (lf 1056825) (lf 1056825)) (node (lf 663585) (lf 16778215446) (lf 663585) (lf 663585)) (lf 3424565)) (node (node (lf 97318121824393) (lf 7527046284777389129752) (lf 97318121824393) (lf 97318121824393)) (node (lf 1663051) (lf 1098969576328445985) (lf 1663051) (lf 1663051)) (node (lf 16175128751) (lf 134153975529546) (lf 16175128751) (lf 16175128751)) (lf 3441009))) (node (node (node (lf 13624254603) (lf 819744752982736926) (lf 13624254603) (lf 13624254603)) (node (lf 16174686377) (lf 7822194193255813709854) (lf 16174686377) (lf 16174686377)) (node (lf 1786068) (lf 135249326424076) (lf 1786068) (lf 1786068)) (lf 114248139087094465260372026)) (node (node (lf 1220629) (lf 1144014371850010678) (lf 1220629) (lf 1220629)) (node (lf 137451571470506) (lf 7600869300864496861228) (lf 137451571470506) (lf 137451571470506)) (node (lf 1810525) (lf 9224470993237368012814) (lf 1810525) (lf 1810525)) (lf 3490065)) (node (node (lf 104464343359630) (lf 8043492064049366286352) (lf 104464343359630) (lf 104464343359630)) (node (lf 1459212463857270853) (lf 7822338331533634011208) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 1876131) (lf 13153894426) (lf 1876131) (lf 1876131)) (lf 3342661)) (node (node (lf 96218878664843) (lf 7600869289869380583448) (lf 96218878664843) (lf 96218878664843)) (node (lf 44535388872717) (lf 6051171642093026263048) (lf 44535388872717) (lf 44535388872717)) (lf 8255348851) (lf 3375485))) (node (node (node (lf 112711552835723) (lf 900812295390167080) (lf 112711552835723) (lf 112711552835723)) (node (lf 1098981675520925860) (lf 9298122870339612098590) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 16443416725) (lf 882783596853772302) (lf 16443416725) (lf 16443416725)) (lf 139105067245757)) (node (node (lf 116560313417877) (lf 1144024267454660680) (lf 116560313417877) (lf 116560313417877)) (node (lf 16980091067) (lf 9371900847131911159852) (lf 16980091067) (lf 16980091067)) (node (lf 16980353237) (lf 111060607123476) (lf 16980353237) (lf 16980353237)) (lf 3440927)) (node (node (lf 1351717) (lf 6198808653873847435288) (lf 1351717) (lf 1351717)) (node (lf 1468229558850879559) (lf 76968028749836) (lf 1468229558850879559) (lf 1468229558850879559)) (node (lf 2023655) (lf 135250937036836) (lf 2023655) (lf 2023655)) (lf 3457357)) (node (node (lf 11879686315) (lf 9371864807339775852568) (lf 11879686315) (lf 11879686315)) (node (lf 14832738501) (lf 9126985736) (lf 14832738501) (lf 14832738501)) (lf 139104664330421) (lf 734173610343907344)))) (node (node (node (node (lf 11208302727) (lf 819744752580083736) (lf 11208302727) (lf 11208302727)) (node (lf 11879702695) (lf 7895963154052764991516) (lf 11879702695) (lf 11879702695)) (node (lf 122609439694991) (lf 134149546344456) (lf 122609439694991) (lf 122609439694991)) (lf 140204310192311)) (node (node (lf 96217938927759) (lf 837765199141748782) (lf 96217938927759) (lf 96217938927759)) (node (lf 3825655849) (lf 7822239234749645635624) (lf 3825655849) (lf 3825655849)) (node (lf 5973401673) (lf 9076536752677232869390) (lf 5973401673) (lf 5973401673)) (lf 1056893)) (node (node (lf 7969822190145161560200) (lf 1144050655733727352) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 12819325087) (lf 7896026217641687826484) (lf 12819325087) (lf 12819325087)) (node (lf 14967038111) (lf 909818389160312854) (lf 14967038111) (lf 14967038111)) (lf 3309867)) (node (node (lf 8486322024707295297670) (lf 6641584554839210524696) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 99135164195684672269221896) (lf 270362) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16175112365) (lf 9224254835848416624682) (lf 16175112365) (lf 16175112365)) (lf 3195235))) (node (node (node (lf 110511187370119) (lf 900809546141335580) (lf 110511187370119) (lf 110511187370119)) (node (lf 7583703085) (lf 7896026204447548293148) (lf 7583703085) (lf 7583703085)) (node (lf 14027448521) (lf 909804095509053452) (lf 14027448521) (lf 14027448521)) (lf 1153058410315055288)) (node (node (lf 114908697059469) (lf 1116991674574110772) (lf 114908697059469) (lf 114908697059469)) (node (lf 16711622825) (lf 9371900844932887904296) (lf 16711622825) (lf 16711622825)) (node (lf 14564270233) (lf 111060204470286) (lf 14564270233) (lf 14564270233)) (lf 3211529)) (node (node (lf 121506572181645) (lf 9297843639466133225488) (lf 121506572181645) (lf 121506572181645)) (node (lf 1564861) (lf 7896134304032744914996) (lf 1564861) (lf 1564861)) (node (lf 1827025) (lf 1126035154961088534) (lf 1827025) (lf 1827025)) (lf 3350935)) (node (node (lf 6789194545579406164104) (lf 9371720692151699734552) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1486246156383649867) (lf 13288611910) (lf 1486246156383649867) (lf 1486246156383649867)) (node (lf 17114456239) (lf 137455329034356) (lf 17114456239) (lf 17114456239)) (lf 3178869))) (node (node (node (lf 909820592747806859) (lf 927831144039825438) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 64325255864357) (lf 6715425577628246376478) (lf 64325255864357) (lf 64325255864357)) (node (lf 64327135043605) (lf 6051198666989325418510) (lf 64327135043605) (lf 64327135043605)) (lf 140204578660539)) (node (node (lf 29139004497941) (lf 954865386523361338) (lf 29139004497941) (lf 29139004497941)) (node (lf 4094124077) (lf 7600896322462261133356) (lf 4094124077) (lf 4094124077)) (node (lf 6241869853) (lf 747678904554307604) (lf 6241869853) (lf 6241869853)) (lf 3408153)) (node (node (lf 1318945) (lf 7822203192758487072784) (lf 1318945) (lf 1318945)) (node (lf 117111747322053) (lf 9371900862525073948744) (lf 117111747322053) (lf 117111747322053)) (node (lf 1876165) (lf 16509747226) (lf 1876165) (lf 1876165)) (lf 3260743)) (node (node (lf 837765199679471754) (lf 9371756720948718764056) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 114912724082885) (lf 7231763262812585050120) (lf 114912724082885) (lf 114912724082885)) (lf 64329148440629) (lf 3473789))) (node (node (node (lf 112711552966797) (lf 963862690173468712) (lf 112711552966797) (lf 112711552966797)) (node (lf 1499191) (lf 7822194198753371848744) (lf 1499191) (lf 1499191)) (node (lf 1761367) (lf 1125977980355657742) (lf 1761367) (lf 1761367)) (lf 16980549821)) (node (node (lf 47830836387863) (lf 963883580894396494) (lf 47830836387863) (lf 47830836387863)) (node (lf 12684992669) (lf 7527082325669036064814) (lf 12684992669) (lf 12684992669)) (node (lf 16980353181) (lf 7305793440084505690132) (lf 16980353181) (lf 16980353181)) (lf 3195173)) (node (node (lf 160532187676709) (lf 6198817661073102192664) (lf 160532187676709) (lf 160532187676709)) (node (lf 127008023060679) (lf 1125976880844120076) (lf 127008023060679) (lf 127008023060679)) (node (lf 16577781927) (lf 9224254832549881741348) (lf 16577781927) (lf 16577781927)) (lf 3375445)) (node (node (lf 103915460059277) (lf 7896161310237346398232) (lf 103915460059277) (lf 103915460059277)) (node (lf 1695823) (lf 747672307484540936) (lf 1695823) (lf 1695823)) (lf 1117027413064843444) (lf 810737552788455440)))) (node (node (node (node (lf 13356032135) (lf 963859940656201752) (lf 13356032135) (lf 13356032135)) (node (lf 12819226795) (lf 7895981168451274506268) (lf 12819226795) (lf 12819226795)) (node (lf 14966972559) (lf 7453376393276635529224) (lf 14966972559) (lf 14966972559)) (lf 1144050110474928310)) (node (node (lf 113811198828687) (lf 954858789453594670) (lf 113811198828687) (lf 113811198828687)) (node (lf 3825639449) (lf 7822320299542938452008) (lf 3825639449) (lf 3825639449)) (node (lf 5973385241) (lf 7305658328797149446158) (lf 5973385241) (lf 5973385241)) (lf 2105597)) (node (node (lf 6107144219) (lf 6346364587667236257808) (lf 6107144219) (lf 6107144219)) (node (lf 17114325175) (lf 7822257255745224917044) (lf 17114325175) (lf 17114325175)) (node (lf 778329) (lf 909820588183601174) (lf 778329) (lf 778329)) (lf 3440941)) (node (node (lf 2751782949) (lf 7600815246673852039192) (lf 2751782949) (lf 2751782949)) (node (lf 114912455614601) (lf 107756703195162) (lf 114912455614601) (lf 114912455614601)) (node (lf 16980222125) (lf 111063828348996) (lf 16980222125) (lf 16980222125)) (lf 3342691))) (node (node (node (lf 110512261243017) (lf 963859940924637212) (lf 110512261243017) (lf 110512261243017)) (node (lf 11879702701) (lf 7896161312436369653788) (lf 11879702701) (lf 11879702701)) (node (lf 16174948557) (lf 90169349013516) (lf 16174948557) (lf 16174948557)) (lf 69827377979483)) (node (node (lf 114908697043081) (lf 900819991971561526) (lf 114908697043081) (lf 114908697043081)) (node (lf 67624059232299) (lf 6641611587432091074604) (lf 67624059232299) (lf 67624059232299)) (node (lf 14832853195) (lf 7453376396575170412558) (lf 14832853195) (lf 14832853195)) (lf 3293453)) (node (node (lf 990895282853224596) (lf 6198817656675055681552) (lf 990895282853224596) (lf 990895282853224596)) (node (lf 1548465) (lf 9298113875234985246772) (lf 1548465) (lf 1548465)) (node (lf 1777825) (lf 11140382746) (lf 1777825) (lf 1777825)) (lf 3473729)) (node (node (lf 828759099802173576) (lf 7379481339386699038744) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 119860593524939) (lf 891820487016497220) (lf 119860593524939) (lf 119860593524939)) (node (lf 139654084542638) (lf 9076897070334237114436) (lf 139654084542638) (lf 139654084542638)) (lf 3252619))) (node (node (node (lf 42334217707533) (lf 1116982328389730334) (lf 42334217707533) (lf 42334217707533)) (node (lf 11363464596172608667668) (lf 7822230222052832739358) (lf 11363464596172608667668) (lf 11363464596172608667668)) (node (lf 14564368581) (lf 7305577264003856629774) (lf 14564368581) (lf 14564368581)) (lf 138555311210682)) (node (node (lf 99516339658901) (lf 1116994973108994106) (lf 99516339658901) (lf 99516339658901)) (node (lf 4094074909) (lf 7822320301741961707564) (lf 4094074909) (lf 4094074909)) (node (lf 8389369933) (lf 7231862348601457147924) (lf 8389369933) (lf 8389369933)) (lf 3522841)) (node (node (lf 270353) (lf 9371783738148436525072) (lf 270353) (lf 270353)) (node (lf 125358017413317) (lf 9298122900026426048596) (lf 125358017413317) (lf 125358017413317)) (node (lf 15369543845) (lf 7231871364596804927524) (lf 15369543845) (lf 15369543845)) (lf 3457353)) (node (node (lf 24741897609229) (lf 9371765728147973521432) (lf 24741897609229) (lf 24741897609229)) (node (lf 13758980293) (lf 9076437670186895654920) (lf 13758980293) (lf 13758980293)) (lf 68727329169461) (lf 3383707))) (node (node (node (lf 918828892453707914) (lf 1134999476013858856) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 11437512784544570728470) (lf 7527055300772736909352) (lf 11437512784544570728470) (lf 11437512784544570728470)) (node (lf 12617996333166656798742) (lf 882783596853805070) (lf 12617996333166656798742) (lf 12617996333166656798742)) (lf 115457138711704186634616894)) (node (node (lf 5838921751) (lf 963886879429279828) (lf 5838921751) (lf 5838921751)) (node (lf 4228341815) (lf 7822239238048180518958) (lf 4228341815) (lf 4228341815)) (node (lf 6376054863) (lf 9076897043945958047764) (lf 6376054863) (lf 6376054863)) (lf 3326245)) (node (node (lf 1026919682362613922) (lf 6862900447727854010392) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 963883583378350214) (lf 738678859104550926) (lf 963883583378350214) (lf 963883583378350214)) (node (lf 8121098281) (lf 111061815083046) (lf 8121098281) (lf 8121098281)) (lf 3539285)) (node (node (lf 11879686285) (lf 6198817663272125448220) (lf 11879686285) (lf 11879686285)) (node (lf 52232104501263) (lf 1107960283042889736) (lf 52232104501263) (lf 52232104501263)) (lf 69827109511223) (lf 918823943845543952)))) (node (node (node (node (lf 40133852274697) (lf 1144003925751349272) (lf 40133852274697) (lf 40133852274697)) (node (lf 12819226767) (lf 6862999529118679597084) (lf 12819226767) (lf 12819226767)) (node (lf 5436465225) (lf 78074720927756) (lf 5436465225) (lf 5436465225)) (lf 66528440393785)) (node (node (lf 7600842271574581174410) (lf 819754099167117364) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 12416639157) (lf 7822338313941447966760) (lf 12416639157) (lf 12416639157)) (node (lf 14564384981) (lf 9224119712466432475150) (lf 14564384981) (lf 14564384981)) (lf 3252619)) (node (node (lf 50031738740763) (lf 7379382255796850196496) (lf 50031738740763) (lf 50031738740763)) (node (lf 516129) (lf 7822320306140008218676) (lf 516129) (lf 516129)) (node (lf 761889) (lf 13288128534) (lf 761889) (lf 761889)) (lf 3457327)) (node (node (lf 89462576903014139050622984) (lf 6420241640352802766872) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 936859236700815496) (lf 882795691481792545) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 138554572898476) (lf 111063962566726) (lf 138554572898476) (lf 138554572898476)) (lf 3309929))) (node (node (node (lf 900812294652502150) (lf 756694358199435294) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 11879686313) (lf 7379454321087469649950) (lf 11879686313) (lf 11879686313)) (node (lf 16174948497) (lf 107761535320076) (lf 16174948497) (lf 16174948497)) (lf 69827243696187)) (node (node (lf 7674638256168252833928) (lf 981884785264377910) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 138001528610987) (lf 7822203208151649861676) (lf 138001528610987) (lf 138001528610987)) (node (lf 16846151899) (lf 9002920913168100835342) (lf 16846151899) (lf 16846151899)) (lf 3375377)) (node (node (lf 17044242358287) (lf 6862900443329807499280) (lf 17044242358287) (lf 17044242358287)) (node (lf 1450145) (lf 9371846809433940754486) (lf 1450145) (lf 1450145)) (node (lf 942183) (lf 1107976775717404698) (lf 942183) (lf 942183)) (lf 3178821)) (node (node (lf 58827026571307) (lf 9371729699350954491928) (lf 58827026571307) (lf 58827026571307)) (node (lf 1679437) (lf 1126034055449444385) (lf 1679437) (lf 1679437)) (lf 1974481) (lf 3187075))) (node (node (node (lf 86321394720907) (lf 783718705078321192) (lf 86321394720907) (lf 86321394720907)) (node (lf 103915996881045) (lf 7379535385880762466334) (lf 103915996881045) (lf 103915996881045)) (node (lf 16443482325) (lf 9224038647673139658766) (lf 16443482325) (lf 16443482325)) (lf 114852675792889672658288700)) (node (node (lf 98966516727957) (lf 963880282359513160) (lf 98966516727957) (lf 98966516727957)) (node (lf 8389107741) (lf 9371864818334892130348) (lf 8389107741) (lf 8389107741)) (node (lf 14832853197) (lf 9002758786880050085908) (lf 14832853197) (lf 14832853197)) (lf 3473693)) (node (node (lf 1319057) (lf 9371846788543219826704) (lf 1319057) (lf 1319057)) (node (lf 47834058006599) (lf 747672307484598280) (lf 47834058006599) (lf 47834058006599)) (node (lf 843815) (lf 107763145932836) (lf 843815) (lf 843815)) (lf 3293515)) (node (node (lf 11068316686594672508940) (lf 7896107267041817853976) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 13758980237) (lf 81372987424776) (lf 13758980237) (lf 13758980237)) (lf 13724936101522781667380) (lf 3506559))) (node (node (node (lf 43432789811215) (lf 900814494413422636) (lf 43432789811215) (lf 43432789811215)) (node (lf 104465954168998) (lf 9371729708147047514152) (lf 104465954168998) (lf 104465954168998)) (node (lf 135804250415303) (lf 1107963581577773070) (lf 135804250415303) (lf 135804250415303)) (lf 140204578889951)) (node (node (lf 84628054252200188107210772) (lf 1080981569252753494) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 4228309039) (lf 7822320302841473335342) (lf 4228309039) (lf 4228309039)) (node (lf 6375989279) (lf 213014) (lf 6375989279) (lf 6375989279)) (lf 3260711)) (node (node (lf 1324114368627277863) (lf 7895918115857467949080) (lf 1324114368627277863) (lf 1324114368627277863)) (node (lf 1646665) (lf 1098966829294845966) (lf 1646665) (lf 1646665)) (node (lf 1621361844068073512) (lf 7305793449980110340134) (lf 1621361844068073512) (lf 1621361844068073512)) (lf 3375457)) (node (node (lf 6936768500368374268044) (lf 7526983236581629083676) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 14027448523) (lf 9076536749378697986056) (lf 14027448523) (lf 14027448523)) (lf 113039213253971786519593046) (lf 1080953530431176720))))) (node (node (node (node (node (lf 1335435) (lf 774708756306296856) (lf 1335435) (lf 1335435)) (node (lf 97318524510375) (lf 9371657643955939688476) (lf 97318524510375) (lf 97318524510375)) (node (lf 13893198023) (lf 107761266884616) (lf 13893198023) (lf 13893198023)) (lf 140204444672183)) (node (node (lf 87420906365067) (lf 1116987276527599660) (lf 87420906365067) (lf 87420906365067)) (node (lf 135252682399910) (lf 7896017203845363302440) (lf 135252682399910) (lf 135252682399910)) (node (lf 1108007568621101254) (lf 7305649321597894688782) (lf 1108007568621101254) (lf 1108007568621101254)) (lf 17114783935)) (node (node (lf 972865490711117960) (lf 1135026963804553306) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 8523341855) (lf 9371900848231422787630) (lf 8523341855) (lf 8523341855)) (node (lf 14967070879) (lf 765703198936973334) (lf 14967070879) (lf 14967070879)) (lf 3162411)) (node (node (lf 8486322024707362447522) (lf 9371657641756916432920) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 4899528713) (lf 108856349040662) (lf 4899528713) (lf 4899528713)) (node (lf 7181262891) (lf 134151828045866) (lf 7181262891) (lf 7181262891)) (lf 3514795))) (node (node (node (lf 84122371432583) (lf 810737553593761820) (lf 84122371432583) (lf 84122371432583)) (node (lf 7583703087) (lf 8043591149838238384156) (lf 7583703087) (lf 7583703087)) (node (lf 5436416017) (lf 747674506507796492) (lf 5436416017) (lf 5436416017)) (lf 1153058410315284696)) (node (node (lf 82209907429036952849072136) (lf 954862087988478004) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 12416622745) (lf 9371873823335123632168) (lf 12416622745) (lf 12416622745)) (node (lf 16711885013) (lf 9224137726864941989902) (lf 16711885013) (lf 16711885013)) (lf 3514795)) (node (node (lf 85837127663781805736280076) (lf 8043465042451602014224) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 401441) (lf 7896125296833490157620) (lf 401441) (lf 401441)) (node (lf 106390194915959185433296928) (lf 891820483057057814) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3473717)) (node (node (lf 101716168335497) (lf 7600833261072361553944) (lf 101716168335497) (lf 101716168335497)) (node (lf 50033081294923) (lf 11408850977) (lf 50033081294923) (lf 50033081294923)) (node (lf 17114734799) (lf 135253487173706) (lf 17114734799) (lf 17114734799)) (lf 3457393))) (node (node (node (lf 11476787339) (lf 837759151492251678) (lf 11476787339) (lf 11476787339)) (node (lf 16174686353) (lf 7379481342685233922078) (lf 16174686353) (lf 16174686353)) (node (lf 1786070) (lf 137448349712396) (lf 1786070) (lf 1786070)) (lf 140204713140443)) (node (node (lf 3557007381) (lf 900822190994817082) (lf 3557007381) (lf 3557007381)) (node (lf 137451705688234) (lf 7822230229749414133804) (lf 137451705688234) (lf 137451705688234)) (node (lf 6241869909) (lf 747678904554274836) (lf 6241869909) (lf 6241869909)) (lf 3522833)) (node (node (lf 122056529404046) (lf 9297870661063897497616) (lf 122056529404046) (lf 122056529404046)) (node (lf 178125984563269) (lf 9371864833728054919240) (lf 178125984563269) (lf 178125984563269)) (node (lf 1892515) (lf 13288128538) (lf 1892515) (lf 1892515)) (lf 3162439)) (node (node (lf 837765199746654370) (lf 7822230218754297856024) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 12249052440094493458500) (lf 6124958618387998687240) (lf 12249052440094493458500) (lf 12249052440094493458500)) (lf 8255365235) (lf 3391869))) (node (node (node (lf 95118293082253) (lf 918826693899681832) (lf 95118293082253) (lf 95118293082253)) (node (lf 1098981675520925844) (lf 7379472340983537303592) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 134704738771093) (lf 891790796242731022) (lf 134704738771093) (lf 134704738771093)) (lf 16980599005)) (node (node (lf 2080579607) (lf 954875282128011340) (lf 2080579607) (lf 2080579607)) (node (lf 12685058221) (lf 9298122878036193493036) (lf 12685058221) (lf 12685058221)) (node (lf 14832803997) (lf 134150351650836) (lf 14832803997) (lf 14832803997)) (lf 3490079)) (node (node (lf 29140078370853) (lf 6346382606463792283672) (lf 29140078370853) (lf 29140078370853)) (node (lf 1468229559387750471) (lf 9395511308) (lf 1468229559387750471) (lf 1468229559387750471)) (node (lf 1892551) (lf 137449960325156) (lf 1892551) (lf 1892551)) (lf 3457359)) (node (node (lf 103915460059301) (lf 7822347312344609701912) (lf 103915460059301) (lf 103915460059301)) (node (lf 13758931085) (lf 882780298318888968) (lf 13758931085) (lf 13758931085)) (lf 1135043461982748884) (lf 756694357259911184)))) (node (node (node (node (lf 13355786375) (lf 837759151089598488) (lf 13355786375) (lf 13355786375)) (node (lf 105015105904807) (lf 6641602571436743295004) (lf 105015105904807) (lf 105015105904807)) (node (lf 13893197967) (lf 135249057988616) (lf 13893197967) (lf 13893197967)) (lf 1144050661371723990)) (node (node (lf 113810124972175) (lf 900815593925050414) (lf 113810124972175) (lf 113810124972175)) (node (lf 3825655833) (lf 9371765736944066543656) (lf 3825655833) (lf 3825655833)) (node (lf 5973401625) (lf 9224110705267177717774) (lf 5973401625) (lf 5973401625)) (lf 1056889)) (node (node (lf 32437673631771) (lf 5756068777307456864272) (lf 32437673631771) (lf 32437673631771)) (node (lf 17114325179) (lf 7379535397975390371892) (lf 17114325179) (lf 17114325179)) (node (lf 17114587343) (lf 1125991174495322134) (lf 17114587343) (lf 17114587343)) (lf 3326251)) (node (node (lf 1384489) (lf 6715371531134182948888) (lf 1384489) (lf 1384489)) (node (lf 114912455614661) (lf 1318938) (lf 114912455614661) (lf 114912455614661)) (node (lf 16980517069) (lf 7453376411968333201450) (lf 16980517069) (lf 16980517069)) (lf 3228003))) (node (node (node (lf 92919001391241) (lf 918823944650850332) (lf 92919001391241) (lf 92919001391241)) (node (lf 3288670225) (lf 7822257242551085383708) (lf 3288670225) (lf 3288670225)) (node (lf 16174948559) (lf 1098955282677186572) (lf 16174948559) (lf 16174948559)) (lf 1153058410180837560)) (node (node (lf 97316511015049) (lf 1135006073083625524) (lf 97316511015049) (lf 97316511015049)) (node (lf 16711622809) (lf 9298122875837170237480) (lf 16711622809) (lf 16711622809)) (node (lf 16711884953) (lf 134149948997646) (lf 16711884953) (lf 16711884953)) (lf 3293449)) (node (node (lf 121508719730837) (lf 5829873768000938803216) (lf 121508719730837) (lf 121508719730837)) (node (lf 1564857) (lf 9371873829932193398836) (lf 1564857) (lf 1564857)) (node (lf 1810649) (lf 11006148634) (lf 1810649) (lf 1810649)) (lf 3375425)) (node (node (lf 828759099802173604) (lf 6641611576436974796824) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 1486246157188956235) (lf 13556596769) (lf 1486246157188956235) (lf 1486246157188956235)) (node (lf 139654084739278) (lf 137455463252086) (lf 139654084739278) (lf 139654084739278)) (lf 3277173))) (node (node (node (lf 1155085) (lf 954852741804097566) (lf 1155085) (lf 1155085)) (node (lf 33538661720085) (lf 6862999530218191224862) (lf 33538661720085) (lf 33538661720085)) (node (lf 12544308438262711230484) (lf 6124985643284297842702) (lf 12544308438262711230484) (lf 12544308438262711230484)) (lf 139654890217690)) (node (node (lf 46731190542357) (lf 963872585778118714) (lf 46731190542357) (lf 46731190542357)) (node (lf 4094124061) (lf 7822257251347178405932) (lf 4094124061) (lf 4094124061)) (node (lf 6241820749) (lf 9932324884) (lf 6241820749) (lf 6241820749)) (lf 3424537)) (node (node (lf 270367) (lf 7379508356586416799760) (lf 270367) (lf 270367)) (node (lf 125908377247941) (lf 9298122893429356281928) (lf 125908377247941) (lf 125908377247941)) (node (lf 1876133) (lf 16778215450) (lf 1876133) (lf 1876133)) (lf 3293511)) (node (node (lf 1417261) (lf 7379517368183718068248) (lf 1417261) (lf 1417261)) (node (lf 14027432139) (lf 7305550239107557474312) (lf 14027432139) (lf 14027432139)) (lf 68727597867093) (lf 3506557))) (node (node (node (lf 774704907479523466) (lf 981877088682983464) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 65424767508519) (lf 7895981175048344272936) (lf 65424767508519) (lf 65424767508519)) (node (lf 48934106488855) (lf 747675606019424270) (lf 48934106488855) (lf 48934106488855)) (lf 9445872513900345000124)) (node (node (lf 47832447000599) (lf 1117005968225271886) (lf 47832447000599) (lf 47832447000599)) (node (lf 16980091053) (lf 7600869301964008489006) (lf 16980091053) (lf 16980091053)) (node (lf 1826911) (lf 9002893894868871446548) (lf 1826911) (lf 1826911)) (lf 3227941)) (node (node (lf 810742502202319010) (lf 6346391613663047041048) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 118210990497927) (lf 725160913396727822) (lf 118210990497927) (lf 118210990497927)) (node (lf 15503777959) (lf 93469628776486) (lf 15503777959) (lf 15503777959)) (lf 3391829)) (node (node (lf 12684992683) (lf 9371900836136794882072) (lf 12684992683) (lf 12684992683)) (node (lf 44535523139655) (lf 9127018504) (lf 44535523139655) (lf 44535523139655)) (lf 1135041811574325428) (lf 819744752043212816)))) (node (node (node (node (lf 891803995215036551) (lf 981874339165716504) (lf 891803995215036551) (lf 891803995215036551)) (node (lf 11745452175) (lf 6641611578635998052380) (lf 11745452175) (lf 11745452175)) (node (lf 8191291231262545068174) (lf 9224263824355973709832) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 2039929)) (node (node (lf 6420178585566483398790) (lf 963865988708352046) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 8120639541) (lf 9150485872852442087464) (lf 8120639541) (lf 8120639541)) (node (lf 8120901705) (lf 7453232281387094294542) (lf 8120901705) (lf 8120901705)) (lf 2105593)) (node (node (lf 50031738724379) (lf 6420151563962208682000) (lf 50031738724379) (lf 50031738724379)) (node (lf 12819226783) (lf 8043618184630142189620) (lf 12819226783) (lf 12819226783)) (node (lf 778273) (lf 1098971775351734294) (lf 778273) (lf 778273)) (lf 3457325)) (node (node (lf 3288670247) (lf 7822176175558769311768) (lf 3288670247) (lf 3288670247)) (node (lf 114912455598217) (lf 108856349040666) (lf 114912455598217) (lf 114912455598217)) (node (lf 138554573095116) (lf 134153572876356) (lf 138554573095116) (lf 138554573095116)) (lf 3178857))) (node (node (node (lf 756688309946753158) (lf 981874339434151964) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 11879702697) (lf 9298122869240100470812) (lf 11879702697) (lf 11879702697)) (node (lf 14027432081) (lf 91268860657676) (lf 14027432081) (lf 14027432081)) (lf 69827377979451)) (node (node (lf 7674566190327676371080) (lf 927841589735833654) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 67623924883483) (lf 7379481350381815316524) (lf 67623924883483) (lf 67623924883483)) (node (lf 16846135515) (lf 9002902898769591320590) (lf 16846135515) (lf 16846135515)) (lf 3211535)) (node (node (lf 990895282853224588) (lf 6346391609265000529936) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 1548449) (lf 9371900851529957670964) (lf 1548449) (lf 1548449)) (node (lf 1712289) (lf 882796790993436698) (lf 1712289) (lf 1712289)) (lf 3506497)) (node (node (lf 828759099802157192) (lf 7527055291976643887128) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 113263389532298) (lf 1107993268392067105) (lf 113263389532298) (lf 113263389532298)) (node (lf 139653413453998) (lf 9224471022924181962820) (lf 139653413453998) (lf 139653413453998)) (lf 3277175))) (node (node (node (lf 42334217805837) (lf 1134996726899245086) (lf 42334217805837) (lf 42334217805837)) (node (lf 11363716799950966136852) (lf 7896017198347805163550) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 16443449557) (lf 7453151216593801478158) (lf 16443449557) (lf 16443449557)) (lf 139654822838458)) (node (node (lf 117108525703317) (lf 1135009371618508858) (lf 117108525703317) (lf 117108525703317)) (node (lf 8389107765) (lf 9371846803936382615596) (lf 8389107765) (lf 8389107765)) (node (lf 6241755165) (lf 9002749779680795328532) (lf 6241755165) (lf 6241755165)) (lf 3293467)) (node (node (lf 1319071) (lf 7527172381168909221904) (lf 1319071) (lf 1319071)) (node (lf 125358554284229) (lf 9371909876321398472788) (lf 125358554284229) (lf 125358554284229)) (node (lf 1892455) (lf 7305658340891777351716) (lf 1892455) (lf 1892455)) (lf 3162443)) (node (node (lf 33538124898317) (lf 7527172385566955733016) (lf 33538124898317) (lf 33538124898317)) (node (lf 112713566560397) (lf 666607513386516488) (lf 112713566560397) (lf 112713566560397)) (lf 13724936103172250681428) (lf 3408255))) (node (node (node (lf 918828892453732493) (lf 1144006675268616232) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 93696104730989123407757334) (lf 7600842277067709333544) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 12618104422856315822102) (lf 891790796242763790) (lf 12618104422856315822102) (lf 12618104422856315822102)) (lf 14093889002893577273406)) (node (node (lf 47832447049751) (lf 1117009266760155220) (lf 47832447049751) (lf 47832447049751)) (node (lf 4228341807) (lf 7822257252446690033710) (lf 4228341807) (lf 4228341807)) (node (lf 8523604055) (lf 9224470996535902896148) (lf 8523604055) (lf 8523604055)) (lf 3162407)) (node (node (lf 1026919682631049378) (lf 7379409281792660979736) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 1035941177416278150) (lf 10805690382) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 7583899689) (lf 134151559610406) (lf 7583899689) (lf 7583899689)) (lf 3359063)) (node (node (lf 12684992677) (lf 6641539521041959993372) (lf 12684992677) (lf 12684992677)) (node (lf 12322848423588720623630) (lf 90169080578056) (lf 12322848423588720623630) (lf 12322848423588720623630)) (lf 66528440148023) (lf 927831143100301328)))) (node (node (node (node (lf 40134926016521) (lf 734173611149213724) (lf 40134926016521) (lf 40134926016521)) (node (lf 7010555477762724118670) (lf 7379508363183486566428) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 5436465169) (lf 666609712409772044) (lf 5436465169) (lf 5436465169)) (lf 113643749955258445950812216)) (node (node (lf 7600842271574581174406) (lf 837768497676632116) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 12416639145) (lf 7896125290236420390952) (lf 12416639145) (lf 12416639145)) (node (lf 14564384969) (lf 93468018163726) (lf 14564384969) (lf 14564384969)) (lf 3318163)) (node (node (lf 6107389979) (lf 7526956208386795044880) (lf 6107389979) (lf 6107389979)) (node (lf 499745) (lf 7896107282434980642868) (lf 499745) (lf 499745)) (node (lf 729169) (lf 13556596758) (lf 729169) (lf 729169)) (lf 3506479)) (node (node (lf 97318121824421) (lf 6641602569237720039448) (lf 97318121824421) (lf 97318121824421)) (node (lf 972888033719779464) (lf 882795695575695396) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 138553767592108) (lf 134153707094086) (lf 138553767592108) (lf 138553767592108)) (lf 3342697))) (node (node (node (lf 900812294652559497) (lf 774708756708950046) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 11879686289) (lf 7527028273677414498334) (lf 11879686289) (lf 11879686289)) (node (lf 14698602709) (lf 108861046964236) (lf 14698602709) (lf 14698602709)) (lf 69827243499579)) (node (node (lf 188437) (lf 1080963977066709046) (lf 188437) (lf 188437)) (node (lf 104466222637226) (lf 9371729710346070769708) (lf 104466222637226) (lf 104466222637226)) (node (lf 138003676356811) (lf 9076707889463073259534) (lf 138003676356811) (lf 138003676356811)) (lf 3408145)) (node (node (lf 86441664369572614550798358) (lf 7379409277394614468624) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 9445588753034933305504) (lf 7896161326730020814902) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 942187) (lf 1125991174495322138) (lf 942187) (lf 942187)) (lf 3195205)) (node (node (lf 1342130966160048171) (lf 6715425574329711493144) (lf 1342130966160048171) (lf 1342130966160048171)) (node (lf 44535388921925) (lf 76974940848136) (lf 44535388921925) (lf 44535388921925)) (lf 1974449) (lf 3219847))) (node (node (node (lf 95117487743115) (lf 810740302842593320) (lf 95117487743115) (lf 95117487743115)) (node (lf 134702859460757) (lf 7527109338470707314718) (lf 134702859460757) (lf 134702859460757)) (node (lf 14832803989) (lf 738668406630432782) (lf 14832803989) (lf 14832803989)) (lf 14020102025499227422780)) (node (node (lf 116558702772373) (lf 1080973872671359048) (lf 116558702772373) (lf 116558702772373)) (node (lf 12685107381) (lf 7822347323339725979692) (lf 12685107381) (lf 12685107381)) (node (lf 16980353243) (lf 93468420816916) (lf 16980353243) (lf 16980353243)) (lf 3490077)) (node (node (lf 1351843) (lf 9298122862643030704144) (lf 1351843) (lf 1351843)) (node (lf 56630687948871) (lf 891801246032773128) (lf 56630687948871) (lf 56630687948871)) (node (lf 7986798663) (lf 108862657576996) (lf 7986798663) (lf 7986798663)) (lf 3342667)) (node (node (lf 11068316686594672459788) (lf 9371846792941266337816) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 14027432133) (lf 7231790284410349322248) (lf 14027432133) (lf 14027432133)) (lf 139104933028053) (lf 3539327))) (node (node (node (lf 43433863553039) (lf 918828892922937388) (lf 43433863553039) (lf 43433863553039)) (node (lf 1107989974287311014) (lf 7379508369780556333096) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 14967038151) (lf 1125977980355690510) (lf 14967038151) (lf 14967038151)) (lf 140204578889919)) (node (node (lf 84628054252200188107210760) (lf 1117010366271782998) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 4228309023) (lf 9371846805035894243374) (lf 4228309023) (lf 4228309023)) (node (lf 8523603999) (lf 747687700647411734) (lf 8523603999) (lf 8523603999)) (lf 3309863)) (node (node (lf 1324114369164148775) (lf 8043492068447412797464) (lf 1324114369164148775) (lf 1324114369164148775)) (node (lf 44535120453701) (lf 90162369667094) (lf 44535120453701) (lf 44535120453701)) (node (lf 1621357445350228008) (lf 9224254833649393369126) (lf 1621357445350228008) (lf 1621357445350228008)) (lf 3408225)) (node (node (lf 1433647) (lf 7600770212876601507868) (lf 1433647) (lf 1433647)) (node (lf 114912858300559) (lf 91268592222216) (lf 114912858300559) (lf 114912858300559)) (lf 113038991888536552793096246) (lf 1134996725959720976))))) (node (node (node (node (node (lf 10872766598) (lf 783715955561054232) (lf 10872766598) (lf 10872766598)) (node (lf 97318524510351) (lf 6641584557038233780252) (lf 97318524510351) (lf 97318524510351)) (node (lf 113813078204559) (lf 108860778528776) (lf 113813078204559) (lf 113813078204559)) (lf 136905775308983)) (node (node (lf 96216999387275) (lf 810743601377476654) (lf 96216999387275) (lf 96216999387275)) (node (lf 1515577) (lf 9371756729744811786280) (lf 1515577) (lf 1515577)) (node (lf 1777753) (lf 7453223274187839537166) (lf 1777753) (lf 1777753)) (lf 9445881521099733975230)) (node (node (lf 972878685320454292) (lf 1117024659922944112) (lf 972878685320454292) (lf 972878685320454292)) (node (lf 12819325111) (lf 7527091336166825705524) (lf 12819325111) (lf 12819325111)) (node (lf 14967038159) (lf 11140382742) (lf 14967038159) (lf 14967038159)) (lf 3195179)) (node (node (lf 8486285992611741450374) (lf 6346436649659320827928) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 4899512329) (lf 111055640731670) (lf 4899512329) (lf 4899512329)) (node (lf 16980517093) (lf 135251339690026) (lf 16980517093) (lf 16980517093)) (lf 3539297))) (node (node (node (lf 92918464454791) (lf 819744752848519196) (lf 92918464454791) (lf 92918464454791)) (node (lf 3288703017) (lf 9371756723147742019612) (lf 3288703017) (lf 3288703017)) (node (lf 7583965201) (lf 9395453964) (lf 7583965201) (lf 7583965201)) (lf 1153058410315284664)) (node (node (lf 82209907429036952849055752) (lf 963869287243235380) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 16711622837) (lf 7896161319033439420456) (lf 16711622837) (lf 16711622837)) (node (lf 14564368537) (lf 107761669537806) (lf 14564368537) (lf 14564368537)) (lf 3547567)) (node (node (lf 85837127663781805736230924) (lf 8855121781696298680336) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1056817) (lf 9371864822732938641460) (lf 1056817) (lf 1056817)) (node (lf 1827037) (lf 1108019656671526934) (lf 1827037) (lf 1827037)) (lf 3359031)) (node (node (lf 97318121808009) (lf 7822194189957278826520) (lf 97318121808009) (lf 97318121808009)) (node (lf 58829174317131) (lf 13153894433) (lf 58829174317131) (lf 58829174317131)) (node (lf 17114734767) (lf 137452510462026) (lf 17114734767) (lf 17114734767)) (lf 3482023))) (node (node (node (lf 13624270987) (lf 900809546275553310) (lf 13624270987) (lf 13624270987)) (node (lf 1482805) (lf 7527055295275178770462) (lf 1482805) (lf 1482805)) (node (lf 1744981) (lf 666610811652964366) (lf 1744981) (lf 1744981)) (lf 140204713140411)) (node (node (lf 5704491029) (lf 918836589504331834) (lf 5704491029) (lf 5704491029)) (node (lf 1548349) (lf 9371756731943835041836) (lf 1548349) (lf 1548349)) (node (lf 6241869901) (lf 9932292116) (lf 6241869901) (lf 6241869901)) (lf 3277079)) (node (node (lf 122058542678175) (lf 7379472327789397770256) (lf 122058542678175) (lf 122058542678175)) (node (lf 178126521434181) (lf 9371873840927309676616) (lf 178126521434181) (lf 178126521434181)) (node (lf 15436906658) (lf 13556596762) (lf 15436906658) (lf 15436906658)) (lf 3211591)) (node (node (lf 783720904639398026) (lf 7896017195049270280216) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 12249052440094493458444) (lf 6272532570977943535624) (lf 12249052440094493458444) (lf 12249052440094493458444)) (lf 2007157) (lf 3416479))) (node (node (node (lf 112710479126669) (lf 927833893154439208) (lf 112710479126669) (lf 112710479126669)) (node (lf 1098979476296204436) (lf 7527046293573482151976) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 121510330671253) (lf 909805195020648462) (lf 121510330671253) (lf 121510330671253)) (lf 16980598973)) (node (node (lf 5838675991) (lf 1135019267223158860) (lf 5838675991) (lf 5838675991)) (node (lf 12685058205) (lf 9371909854331165917228) (lf 12685058205) (lf 12685058205)) (node (lf 16980353229) (lf 135249863294996) (lf 16980353229) (lf 16980353229)) (lf 3522847)) (node (node (lf 160531650773029) (lf 6420169582758764707864) (lf 160531650773029) (lf 160531650773029)) (node (lf 1468229559387799623) (lf 9396297740) (lf 1468229559387799623) (lf 1468229559387799623)) (node (lf 1892519) (lf 7305793448880598712356) (lf 1892519) (lf 1892519)) (lf 3490127)) (node (node (lf 95119232770189) (lf 7896134288639582126104) (lf 95119232770189) (lf 95119232770189)) (node (lf 14832738445) (lf 891787497707847688) (lf 14832738445) (lf 14832738445)) (lf 1135043461982748852) (lf 774708755769425936)))) (node (node (node (node (lf 11208351879) (lf 900809545872900120) (lf 11208351879) (lf 11208351879)) (node (lf 96218744414351) (lf 7527046286976412385308) (lf 96218744414351) (lf 96218744414351)) (node (lf 14966972615) (lf 137448081276936) (lf 14966972615) (lf 14966972615)) (lf 1144050661371723958)) (node (node (lf 113811198713999) (lf 918829992434565166) (lf 113811198713999) (lf 113811198713999)) (node (lf 8120639543) (lf 7527172394363048755240) (lf 8120639543) (lf 8120639543)) (node (lf 5973385289) (lf 6272640660667535507470) (lf 5973385289) (lf 5973385289)) (lf 1056881)) (node (node (lf 50029859676187) (lf 5829855753602429288464) (lf 50029859676187) (lf 50029859676187)) (node (lf 12819292335) (lf 7527109350565335220276) (lf 12819292335) (lf 12819292335)) (node (lf 14966972575) (lf 11408850966) (lf 14966972575) (lf 14966972575)) (lf 3375405)) (node (node (lf 26940786663461) (lf 7379454317788934766616) (lf 26940786663461) (lf 26940786663461)) (node (lf 119310502125765) (lf 1056794) (lf 119310502125765) (lf 119310502125765)) (node (lf 16980517037) (lf 9224263843047671382058) (lf 16980517037) (lf 16980517037)) (lf 3260771))) (node (node (node (lf 110511187435657) (lf 927831143905607708) (lf 110511187435657) (lf 110511187435657)) (node (lf 7583703081) (lf 7896107269240841109532) (lf 7583703081) (lf 7583703081)) (node (lf 14027448465) (lf 1107962482066145292) (lf 14027448465) (lf 14027448465)) (lf 2056315)) (node (node (lf 114908697059465) (lf 1144013272338382900) (lf 114908697059465) (lf 114908697059465)) (node (lf 9150418326558640242840) (lf 9371909852132142661672) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 1794139) (lf 135249460641806) (lf 1794139) (lf 1794139)) (lf 3326217)) (node (node (lf 846764701413179532) (lf 7822122127965194256400) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 1564849) (lf 8855392017465150701620) (lf 1564849) (lf 1564849)) (node (lf 1810641) (lf 1125990074983677978) (lf 1810641) (lf 1810641)) (lf 3408193)) (node (node (lf 792726454291169416) (lf 6715398552731947221016) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 1486246157188972619) (lf 13557047370) (lf 1486246157188972619) (lf 1486246157188972619)) (node (lf 139654084739246) (lf 9076689904751377694788) (lf 139654084739246) (lf 139654084739246)) (lf 3342709))) (node (node (node (lf 24740957921293) (lf 963859941058854942) (lf 24740957921293) (lf 24740957921293)) (node (lf 64325524299813) (lf 7379508364282998194206) (lf 64325524299813) (lf 64325524299813)) (node (lf 12544308438262509764628) (lf 6272559595874242691086) (lf 12544308438262509764628) (lf 12544308438262509764628)) (lf 139654890217658)) (node (node (lf 46732801155093) (lf 981886984287633466) (lf 46732801155093) (lf 46732801155093)) (node (lf 8389107771) (lf 7527172396562072010796) (lf 8389107771) (lf 8389107771)) (node (lf 8389369941) (lf 6125057704176870785044) (lf 8389369941) (lf 8389369941)) (lf 3473689)) (node (node (lf 270365) (lf 7822230214356251344912) (lf 270365) (lf 270365)) (node (lf 1026937276964864197) (lf 7896161339924160348238) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 16443547845) (lf 1126008766681628698) (lf 16443547845) (lf 16443547845)) (lf 3342663)) (node (node (lf 26941055131685) (lf 7527091320773662916632) (lf 26941055131685) (lf 26941055131685)) (node (lf 114912724082829) (lf 7453124191697502322696) (lf 114912724082829) (lf 114912724082829)) (lf 68727597867061) (lf 3539325))) (node (node (node (lf 918820095555379338) (lf 1080956280485314600) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 65425170161703) (lf 6715398561528040243240) (lf 65425170161703) (lf 65425170161703)) (node (lf 65426780905495) (lf 765690004797341710) (lf 65426780905495) (lf 65426780905495)) (lf 2089087)) (node (node (lf 3691241495) (lf 1135020366734786638) (lf 3691241495) (lf 3691241495)) (node (lf 16980091037) (lf 7822230230848925761582) (lf 16980091037) (lf 16980091037)) (node (lf 6376087631) (lf 9002902902068126203924) (lf 6376087631) (lf 6376087631)) (lf 3260709)) (node (node (lf 8412526040113757855906) (lf 6420178589958019465240) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 118211393151111) (lf 88520215674894) (lf 118211393151111) (lf 118211393151111)) (node (lf 8121016361) (lf 107763280150566) (lf 8121016361) (lf 8121016361)) (lf 3424597)) (node (node (lf 11611234445) (lf 9298122867041077215256) (lf 11611234445) (lf 11611234445)) (node (lf 44535523106831) (lf 891787497707880456) (lf 44535523106831) (lf 44535523106831)) (lf 2023543) (lf 837759150552727568)))) (node (node (node (node (lf 1122313) (lf 1080953530968047640) (lf 1122313) (lf 1122313)) (node (lf 12819226791) (lf 7822203199355556839452) (lf 12819226791) (lf 12819226791)) (node (lf 1712209) (lf 9002920909869565952008) (lf 1712209) (lf 1712209)) (lf 8121147509)) (node (node (lf 7600770206283894702214) (lf 1080959579020197934) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 3825541145) (lf 9371846801737359360040) (lf 3825541145) (lf 3825541145)) (node (lf 5973286937) (lf 9002758783581515202574) (lf 5973286937) (lf 5973286937)) (lf 3187075)) (node (node (lf 3959676955) (lf 6641512492847125954576) (lf 3959676955) (lf 3959676955)) (node (lf 17114325167) (lf 7527172400960118521908) (lf 17114325167) (lf 17114325167)) (node (lf 761945) (lf 1125993373518610454) (lf 761945) (lf 761945)) (lf 3506477)) (node (node (lf 2751782921) (lf 7895963151853741735960) (lf 2751782921) (lf 2751782921)) (node (lf 119310502109321) (lf 111055640731674) (lf 119310502109321) (lf 119310502109321)) (node (lf 138554573095084) (lf 135253084520516) (lf 138554573095084) (lf 138554573095084)) (lf 3211625))) (node (node (node (lf 900803498022609030) (lf 1116982328255512604) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 11879702673) (lf 9371909845535072895004) (lf 11879702673) (lf 11879702673)) (node (lf 16174948553) (lf 9224119711366920847372) (lf 16174948553) (lf 16174948553)) (lf 68727732068411)) (node (node (lf 7674638256168252850316) (lf 954863187500105782) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 11585104751533025091610) (lf 7527055302971760164908) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 138003542139083) (lf 9076689875064563744782) (lf 138003542139083) (lf 138003542139083)) (lf 3244303)) (node (node (lf 8117414157133615890572) (lf 6420178585559972954128) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1515697) (lf 9150548929844295155764) (lf 1515697) (lf 1515697)) (node (lf 9445732885817342951584) (lf 891803990382395418) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3522881)) (node (node (lf 1400875) (lf 7600842268271616311320) (lf 1400875) (lf 1400875)) (node (lf 119860459298954) (lf 1098989367538040865) (lf 119860459298954) (lf 119860459298954)) (node (lf 1974385) (lf 9224480030123436720196) (lf 1974385) (lf 1974385)) (lf 3424633))) (node (node (node (lf 1207006484530069517) (lf 1144003926154002462) (lf 1207006484530069517) (lf 1207006484530069517)) (node (lf 93091568025198314593222676) (lf 8043591150937750011934) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 14564368533) (lf 9002677718788222386190) (lf 14564368533) (lf 14564368533)) (lf 2072701)) (node (node (lf 117110136316053) (lf 1144016570873266234) (lf 117110136316053) (lf 117110136316053)) (node (lf 4094009373) (lf 7600977387255553949740) (lf 4094009373) (lf 4094009373)) (node (lf 8389369885) (lf 91269397528596) (lf 8389369885) (lf 8389369885)) (lf 3375389)) (node (node (lf 1319069) (lf 7600959357463881646096) (lf 1319069) (lf 1319069)) (node (lf 125358554316997) (lf 9372081014206750490710) (lf 125358554316997) (lf 125358554316997)) (node (lf 974951) (lf 93469494558756) (lf 974951) (lf 974951)) (lf 3195211)) (node (node (lf 26941055082509) (lf 7600959361861928157208) (lf 26941055082509) (lf 26941055082509)) (node (lf 14832738507) (lf 6051198663690790535176) (lf 14832738507) (lf 14832738507)) (lf 13724936103172250681396) (lf 3441023))) (node (node (node (lf 1171471) (lf 810742501865848876) (lf 1171471) (lf 1171471)) (node (lf 135802102669479) (lf 7822203205952626606120) (lf 135802102669479) (lf 135802102669479)) (node (lf 14564384967) (lf 909805195020681230) (lf 14564384967) (lf 14564384967)) (lf 14093889002893308837950)) (node (node (lf 10256777044239291973655) (lf 1135023665269669972) (lf 10256777044239291973655) (lf 10256777044239291973655)) (node (lf 4228341791) (lf 7527172397661583638574) (lf 4228341791) (lf 4228341791)) (node (lf 6376054815) (lf 9224480003735157653524) (lf 6376054815) (lf 6376054815)) (lf 3211559)) (node (node (lf 1368103) (lf 7526983234382605828120) (lf 1368103) (lf 1368103)) (node (lf 1035945575462789254) (lf 882783596853862414) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 8120770601) (lf 135251071254566) (lf 8120770601) (lf 8120770601)) (lf 3424599)) (node (node (lf 11611185293) (lf 6862900449926877265948) (lf 11611185293) (lf 11611185293)) (node (lf 12322848423588720590862) (lf 7231862342004387381256) (lf 12322848423588720590862) (lf 12322848423588720590862)) (lf 65428660084791) (lf 954852740864573456)))) (node (node (node (node (lf 40134926082057) (lf 756694358065217564) (lf 40134926082057) (lf 40134926082057)) (node (lf 1450033) (lf 7527082315773431414812) (lf 1450033) (lf 1450033)) (node (lf 5436448841) (lf 81373255860236) (lf 5436448841) (lf 5436448841)) (lf 136905775554745)) (node (node (lf 7600842271574514024582) (lf 900818892459933748) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 12416639129) (lf 8043699242826365239336) (lf 12416639129) (lf 12416639129)) (node (lf 16711885015) (lf 7305676343195658960910) (lf 16711885015) (lf 16711885015)) (lf 3350935)) (node (node (lf 10404369013426501156891) (lf 7600743184681767469072) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 466993) (lf 9371846808334429126708) (lf 466993) (lf 466993)) (node (lf 1056857) (lf 16375513110) (lf 1056857) (lf 1056857)) (lf 3522863)) (node (node (lf 101716168335525) (lf 6862963498122637312024) (lf 101716168335525) (lf 101716168335525)) (node (lf 972891882211819656) (lf 1098968476816801825) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 17114734823) (lf 135253218738246) (lf 17114734823) (lf 17114734823)) (lf 3285391))) (node (node (node (lf 9597722763) (lf 783715955963707422) (lf 9597722763) (lf 9597722763)) (node (lf 16174686381) (lf 7379472335485979164702) (lf 16174686381) (lf 16174686381)) (node (lf 14631485652) (lf 111060070252556) (lf 14631485652) (lf 14631485652)) (lf 67627683373115)) (node (node (lf 221205) (lf 1116992774085738550) (lf 221205) (lf 221205)) (node (lf 1126004373065261226) (lf 7379508371979579588652) (lf 1126004373065261226) (lf 1126004373065261226)) (node (lf 16846119115) (lf 9224281842053018107918) (lf 16846119115) (lf 16846119115)) (lf 3440913)) (node (node (lf 86441664369572614550798350) (lf 7526983229984559317008) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 1613893) (lf 9371900852629469298742) (lf 1613893) (lf 1613893)) (node (lf 194621209395302) (lf 11408850970) (lf 194621209395302) (lf 194621209395302)) (lf 3260741)) (node (node (lf 1342130966965354539) (lf 7379508360984463310872) (lf 1342130966965354539) (lf 1342130966965354539)) (node (lf 51132458688581) (lf 639585915353808904) (lf 51132458688581) (lf 51132458688581)) (lf 16174948529) (lf 3244411))) (node (node (node (lf 95118293049483) (lf 819747502097350696) (lf 95118293049483) (lf 95118293049483)) (node (lf 134702322458773) (lf 7822257243650597011486) (lf 134702322458773) (lf 134702322458773)) (node (lf 16443416773) (lf 765690004797308942) (lf 16443416773) (lf 16443416773)) (lf 14020102025498824769596)) (node (node (lf 954862087519273109) (lf 1117002669690388552) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 12685107373) (lf 9371873825534146887724) (lf 12685107373) (lf 12685107373)) (node (lf 14832853149) (lf 107762072190996) (lf 14832853149) (lf 14832853149)) (lf 3522845)) (node (node (lf 1368227) (lf 9372080975723843518480) (lf 1368227) (lf 1368227)) (node (lf 12027736550504854519879) (lf 666609719321985036) (lf 12027736550504854519879) (lf 12027736550504854519879)) (node (lf 7986798631) (lf 111061680865316) (lf 7986798631) (lf 7986798631)) (lf 3391821)) (node (node (lf 97318390292645) (lf 7600977376260437671960) (lf 97318390292645) (lf 97318390292645)) (node (lf 114912724033677) (lf 738665108095549448) (lf 114912724033677) (lf 114912724033677)) (lf 139104933028021) (lf 734170311808974864))) (node (node (node (lf 43433863667727) (lf 954857689941966892) (lf 43433863667727) (lf 43433863667727)) (node (lf 135252682408119) (lf 7527082322370501181480) (lf 135252682408119) (lf 135252682408119)) (node (lf 16577716439) (lf 6125057700878335901710) (lf 16577716439) (lf 16577716439)) (lf 17114816735)) (node (node (lf 84628054252200188107194376) (lf 1135024764781297750) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 8523341879) (lf 7822338317239982850094) (lf 8523341879) (lf 8523341879)) (node (lf 14967070935) (lf 765702099425329174) (lf 14967070935) (lf 14967070935)) (lf 3326247)) (node (node (lf 1324114369164197927) (lf 8855148807692109463576) (lf 1324114369164197927) (lf 1324114369164197927)) (node (lf 48933166964805) (lf 1318934) (lf 48933166964805) (lf 48933166964805)) (node (lf 1621361843396739112) (lf 107763548586026) (lf 1621361843396739112) (lf 1621361843396739112)) (lf 3440993)) (node (node (lf 25841409253391) (lf 7895918118056491204636) (lf 25841409253391) (lf 25841409253391)) (node (lf 14027448519) (lf 9224119709167897591816) (lf 14027448519) (lf 14027448519)) (lf 113039213249465437307715638) (lf 734172511369134104))))))
set_option maxRecDepth 524288 in
private def p24741 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x7260b081c8839705840e541c782c2071a343c6910d0d19b6349866c9dc70104771439d82b60e7275cc1591d7138ae1758e2a9ddf01241dc47018f721c02717c5b707d616c239bc3290a4a38bc39b472d8e5a0ca2776c3290e721cda775c565082200441bc4ee9807e02a40384ee7832605f2772c0a9012939d622383468fa7058473a47198fa61c6274fc7470dd51ba637481668f131e2429f4dcd82c2011474f469d8d3a0ebc2578dcd08893b8e0b081ef039137362358dcc9bbf377c1d74ee182c2083c007818a9dbf0e04730ce6106c53b7672f83449db7011404f4ed987020d0a35cc7790d713b262b08ec89daf0e043a28dd906853b5623783669da7185c2fe47c1832e05f23dac79f0f691e4e3cf87c08e9b1e4c3a64ed1801a001a728c16b0dd314fc72886e89d9f36f439e4ecd8e760d226e3c58109620eba3dfc6431b8e1efa765c70906cd1d063bc83810e820d123c7c78f0a7d37c66f8817c9d9337d40bf4ec78f2614fa3c5c78b0a7d3b1623583669d870e041a24dcb8a7e372c1b14ec1829e033414b80fe9d7f08f405b4ebd820203821cec43b048a02e21cdc39b0a620e7271bc4291c6d3aee21884db0a6d1b9e21c80b6844b08942dc45e38bc6138c336413782ae04da32ec2db0cb91326264868b09e20534167863902360bdc373865c9d730a7c7514eb78a960d4a75ac49d0a0e10ac29b4e458682107c1e446c18a4a1b040a0472f85aa1a2c1108e450e5e3aa2759c11b1d6318e46a64eaf891e0d041c54ead891a03ac07d4127829e0b5c02781269d570cd4199843500ce02ea754c68b099e174c32f4ea784a23382752c46308853a8e25081068dff158437f817c9d43152c1aa4e9f841e072a736ce6d068d3a7602080069d371ea4361c7850d853a661188427014537fe2a88dfe8d4b135c3528e868dbb1e1436e472f8f8a1cba74bc1fd0b651b9e3e7813f0d4f1a9c3734e95856a06fa749c5650b591a9635286dc8db312440a78299019a03fc36c81228d4b1a943e6865e9d23011c00347038f4e1c0a73fc1511cfd1cc619480fd0e621b363dc86cc9d1f1cc41944e2d9c5a0ca2746c15101fe029c35fc6cd0f721afa3b8c6a50ee11c9e3e987268da31e143684e8b8a9a165a733c0471ccd3a260ae80069d0f0b6c0934e8588d6110272ec5cf1cb91b06370877a8d471a8c36046e18fa61b82729ce530edd1ac604480068d2f1d5434b86b100b13a0e02480069d03152c1ab4e7f81fe1b6409347b18f7a1ec2391c72304a939f602180069cf705742a881729cf303642f24e778692396672c81689ceb01146e846c58d4e1b12739c00b000d39c66e5853e8e43095c39086ca9b8314fc6e083aa9cdf0d14736ce5902cd39ae2a485e68db31b643e386ca8f4b1a8c3d247538f4e1d4a013c027000d39a604380069ccf003c0034e658ac2398e1b28e61868e397e6ec87449cbb0b5432f47c58f8e1f126e2cdc5037d396e386817c9cb31bc472bc7790e8139562b685468e471c8c729c7b90f911b4e35386d28e7714fc39d8e518f761e22727c045000d39362b185ac9be715941bc4ddb8782376a354c7bb0d511bfe37f8df306c9392e128816a9c931a4428685369c8f137c09a4e4585f60a241944a8d951a049a714c5251c521142720c5251c8219ca721c5250cee39063e8877a9c7b055c26f8e3c9c7f055c170830706792ac61878ab09b770cdc1968dba9c7b140429b4e318856140471c8e310a6e0ec425183569c770d2c27083e89c73136426d83569c6f0ec420a4e358e5e0ca2718c42b1c6214da711ce23065138ce0ae815f035538c61c784149c5f1a9c3c34ab1830209ea3dbc6890d1a2ac2350c6a10f6d2a3629286d90f8e1df2537ca8d060629ba716c72f0e231f1c3884e2b82ae13a403581349c531df43b6c7c70ed91e0e35287830a49389e29484149c4b0a242fc83290cee388e39687d18fa61f42390c7c70e41388612b83290e421f1c3974e1f895218aa70ec9830b9e260270dc7b90e4538661728262828705540a14e178d0216ba70ac3070579384e0ae8259033e05ca6f2cde5037d38462a585469c1f1384234410982b212ac0844e0d82b20422705c1550616050a37bc53f0dee05ea3d9c5650a8d1be62b185468d6f1be43d986b69c1319e42b186128cef1a2433b4e0786521e943d387329c0b118422147a18ebe1f1c3d04e038f661efa700c5510a8d1dd63e987749bff097c0ba46c78f3e1b1a3a6c5c30a7d1c263bc874c8d371a6c3844dfd83fe07026fdc17b02d21c366f586f48d3f1a7c3864df98b0a0ebc6f281c09bef1a7c37f4df58dfe0d9c6f9c69f0e9d1ad63de86b49bcf379c29f47598f661d62379c69f0de51c166f587049be314fc37bc6f70f7a1e2a6f7c3d30b2937b60c9816897230e041b14b81972203045c04deb8f761ba26f4c69d075937066e087589bcf1e443ad83ae9bb70eb46ed83449bcb1c2c3adc7790eb51a763ad853f0d3a1e426f1c03f0022001a6f0c3671bbf1d1c3ab4ddd875a0d246edc7551bb31eec39d4dd7831a05ea34cc7070d321bdc0bd4dd584e205f26e9c03f1ba300240034dcf807e001a6e6c53f06ce372e3c587478f7a1d1a384c709037d370e29f8dc3038137263d987089b8f1a6c3c6c78d0a7d371629f8dc38e1237063d9878c9b7f1c1c6dec7bd0ded36ee0af81610439) (q (ReplayFast.packedGroup 6 0x5f27f1c5ad011e16ba795c6071e553f8624f862a9fbf0aac3164fdd85e60a2471a4fdb845616e27eac5091fa93f6604e8fd78a160c440a34fd58626182c3434fd387a60ed27e8c24501753f3e25681069f9b12b43164a0793162a0c0668a069f9712fc2214fc984223df27e3c041038e0c240e44fc589be13942214fc389b613842214f2d8a5a04ac22e80e301ba0a947064ebb80860f641da4b8197023cb225dcb8109753ad65c08eba9c7f2e0475a4e31970238c271ecb811c7914de5c08e3e867b2e0429b42c597020cf2161c2b5199909a6161832b0589099e134833104cd3f060f181c69f7f2e040e381870316078c14e833c9f7b0eec7ddc3eb0769396672c83469d2f3a5c0de4e4189fa0c147204fb989fa0c1439b4e99824a3a6436dc6a30db53bf62ab87910f6215fc77e85fc9f6f065c0bd4e9d82c23a727dace030c813ece15a81c09f6315840bd4ed58aba3b527d7c5c50a7d3eb602080709b830f046e04fab802606227d4ce57068d3e9e2ac83629ecf0e047b34fa5831a07f47b646ff83221bfa7d1c543000d3e8602481ca9f3f010c1ea83b49f3b11842204f9b80260dda7ccc1e702e13e5e18286749f2b1e1c3c44f938a963e1a7c8c19302f53e3e0d081709f1b09440b44e4b83a6392a7c5c70d02f53e262a485469f033e042cd4f8782c2151a6e5c3811b9517ee30b85fa9f0b11a42204f838e120d8a7c0c1cd02cd3b4e2e08ed29eff00341bb4f7d83de01040e34f6982ba3da2382c705037d3dee39d83469ef317fc3da878e9eef155c79c4f759cb6059a7b9c78b0f2215fa7b8c1a11ed939be1c08e6e9edf010c1ed83b49edb002c0c346e983a61ba26dfcdbf02f53b761c08edc9ed7397c1b14edd9dba0d8a7b4c54d0a8d3d9e2ac8dca9ecb0a84315431f82a61dfc3be86a30d9a029418f80fe9ec7000405b80b5048200ea7b0c131026a0b9c0704f5f894e12842204f5d89ca0b8409a4f5b89b213027acc01303153d5e01982a902153d56251849b06e13d4e30b857a9ea31f1471a4dd783fe375a7a7c11500b13d3603e80a49e970c2c15e4f4988d63d1e22384409e8b155c30b86550ca619bc32b85fb0baa11ac7a1c447087d3d061388c609e7f03046844f3d85ba0af279dc56506e9385e10b8e169e73185c2bf45d78c2e175a6ebc78d0f1637246de81bd039a375c0b84f37894e041a639c78d0a7e1d6438486ec8df71ed437d4bc198e60e0c5e04f3587062f22799c5b70af93cc62b3854687570fc41d54e239c4619d2797c46b0bfd3c261388f089e5b110c220847709753c3e1ff8f0e98c703046314f2b854218a2794c3af1e4f12bc22147c788b6110a376c3f10f8d1a6e34d86ec850b22e4140c285065a0a023e3c7c706c53c962a280069e471e3429f87591cae0eb4790c4af08863c7e22383489d83117c1aa4d0383fa3b0266acd03017a335278ec45d08852a361bd8a8c9e37030469a44bb896a12ec29b4f19893a110278bc45908853c5622f84409d9714fc1f88eca9e271c241b24f1185921cda787c38d06e93c360c881669e1709c40bf4f098abe05fa783c4af075d36fe6df81bc84df07fc0bf426d84de09b439b4e719ce20d92782c49f0c513c0e3c681ff1b9206f2780ce250ce93bfe1c283649dfb09ac77dc18d03113be60d0816c9def185c2ec4ef5853a09fa779c4350171096e12d81749de313ac17781369d8319bc2da4a8d951a0dd2757cb9b0e6d3ab60cc81669d0f08640c347058e0a059a72ec1fd0b6e16c2722c69f02ce06f40c681fd030d38de30b878b0f6217f2712c7830fb5380613585fc9563154c1ab4a8d87d60eaa3e3c3ab06f60eec1a947bd82ba38023ddc3f106cd1ee62dc87a50efd1eb617f8e248f57053c54646a5829e1a923d3c29d15611b6626886d88f3f124c76042258d1e08923cbc41f1d5d1e160a88eac8ef31334722465d8d1619723b3c68d1cb91ce60a78e86824b053c0924123829e048a339c6890ce519d634486748ce31a24338461d8d1a1872053c153014d028e0a980a281ff054407f40fb82a203ea07ec15101f9196e345865a8cbf1a2c32f46598d1619622dcc68f0b711c7e39c871e8dbf1ce436f472b8f0a1d9a372c7850dc91abe39586ae8dab1de436a46b38ef21aca356c7790d591d963d387648ec71e9c3b1471b8f4e1c6a38ac7a70e291dde3dc87768edf1ee43b747518f721d423afc7c70ebd1ca63e387288f2b1e7c3d647918f7a1e5a355c7bd0d551e1e3dd87aa8f031eec3ca453f8f2214fa292c7870a491dfe3c085248efb1dfc292477b8efa149239ac77b0a490ca639a83288e671ccc194413d829a04f209fc14d027d02960a980a4828305340a04e1f8a0238da349c56102fd178e34985e28d2b1a5470f4ebf82b63afa373c15b0dcd3a8e0ac8ea29d530b547544e9982a63a62723c1571c8d38ee2188e3a8177056c05d40b582b602d205cc15b017104ce0ab8132816f056c05b413182ae04c2097c157025d04d60ab8134828f05540a341c582c20712348c5850759042e0ac810a820b0564082410782b2041a0c1c15f0305061e0af81868c5b1a54316418982be06220c5c15f031506160af81848c571a5431546298d2a18a2313c6950c4d189634a862482e305740b8417382ba05ca0b6c15d02d905be0ae816e82eb05740ba414582aa05120a4c1550291) (ReplayFast.packedGroup 6 0x437c223844b195643842c090cb0082314465881eb1d3a03841628101002943860c986f6a1bf0e047c890dd9d9e0d1a349c5610e7a395c3a38dbd0a7e42cc349858108d609ac7048c8ca1b7111c86cc44108d639c263bcc67018231da86bc585219143562c085851949434e2358e08a1a307f47c850cf8ab243261c08f7a9d7743245ba8ebb195143268648c91217e15847b78dcb87d6372a866c193070239626e5cc9d1962160c6e54b919ede0fac5c850cb82b2055c06f8b6ca19342fc80550c785c6166a805c3db1dc63df484b8309058107ae0f5900aa18b0fac0fe85b487b30f6419e50c398ca030463a50c19d6a0ee284bc33305be0b84246c0430a86425c1da848d00e942fe25f895ea17b383408490bb89420dc285cd0b90b0641b465c50b9993e41b62028f6e9d77010c2a0840509020dc41da8ebb077210c483641e183c208240e3506d8ac641b285bc55d2161400611090009dfb170477e4fb98d123ee23d6c6890f590a660a882988f73054c3dc4e718ab239c2720c14d1c81427e179909e84eb0a2c13a4fdd85923f722ebc5c10bad3d4e2ab8f529def170477b45fb8aae17ea352c2db0d493a6e1188e9aa153157485450838ac63e22832c29d20c93e462ad8f909da7155c769506b89ae41aa0d8c00f210506be0d88337035d40de0f49036a09b010c82650b5853e041a803d00720593fe60228ff8a01f08448074e178ace385a859c56106c9197626b865c8e73135c39c50a18a9a4282035c2eb00d505560238154a04f15b4813409d8a9a02727cdc56d1f353f361568fcc9e57127c7954fd188763f427e7c2ad1f9d410618690409eaf12ac7ab4dff82ba37fa858c3811fcb3f942bf50af870e0d1a856c38121121bf46de87091cae1e2c1b183a7068542ae21780b6a11b01241db4e5582be395274dc42701463a6c84650a988de0d92853c4dd0cd94296119821ca14705441498e34a003080480081daa14307dc0b8509f85920a24399509d846a0c3c0c0821c8e4f0cdc1998260891b10bc05c80b7000e01cc0068e1e84eb0c0c24680ed0bf205e407e82750e4e1b2284dc56907311cc607f84510eda1b2a14cc49905321cc284cc1e9038928960868a24a12f010c1db4efd8c2e3bf284ac6790ca9424e2c685aca0f7011483d509189021112847c40d07713b262f98ec8a11b08c42dc47b98462109c3dc495f80860f6c1db495388be110a4a8c9510c7218cc4a9495192a218f44af508b8db6029a737c1931cdd3e5e27e8f968e5b180c31542738e5a1c9c13944758efa1ddc23a50898ac205f2843c4df026542160e98166a09741dc82549f9829e054c0a6892d005e27e2738c3811ce12d6e0cc819316b5420e1078186a103142c0a35039807602e2035c06b207141fe11e80baa0fb0f4c1db507b842a072a83ccdf31d6a3cea83bc37708560de283ac2ed046607ea839c3b708520ee2838c6610ca5178e3c886ea87cb07dc2a6809d07ca16642f1859ca06f153481b4fef88523f0c2228fef088541be29c8345074e0d8a836c4b909020cf47aa84408a6b19e472645338ace08442d8433982b6056419c803682ab056c0aa8011080e025a19cc00d0a66056c29a815907320ce401e4f8b83223e2c786470d8e1a059a6f2c0030df11b5e34885851bc90cee091813d0dc21b5a19cc339067606d400581aca0d70b6c32d4b5d870e0e045ae506985460a6c0c45059870e185c1a390590afd02760fb81748137026c000809ca0cf00d401d84391d7d419614d90638a9a05ca830c03b006a127421c833c8d7f1afc052505f877a0efc3be4f798b823de282ec4a309360dda82dc56d00261304280847d06f107c60fa81f10589416672b879aa0af011c20383b49d0f003c2b38e86a0ab15ac2a35053881a0ed2828c49f0c49413e3548020a09b0f6c0fb8070a0970e841bb5049863214440a4502380163be414d9022a08f071c00081870a8205c2822c5cf1a3d08360e481cb03ca077c10682c49f33079c7cc504383d215342cc4fc785420b127ccc1c703923f1c7cc50418a06192c3434fa1861e0c1c7d0450d8a1a0c4c3434eb589fe3ad281dc29f04f53e660f38f99206240ec0ba503d83fa071a81bc0010392071c0b88175206e0b7481e503b85ba40ea81fc5650b6140f6184903b846a0b1281cc4e9026d40de0ba82a302e140d60d48172a0670e1c1a2503183ce3e6415181749fe7004c7f9502f81420082814c1a1205140b600785670432062a815c4e1067940a60b882e502e5409e0098378a04b01241da50239f1e06842a08188a04300b4085501f8c1e184c80ec49f0c59406e3578742a0330e0c1a24f598ada3d6280bc5010a0e1112803c045041e003c2b390071b99405625f8444a027072c16f81c6a02308440e3500f8ace16d275ac49d1d6940361508f890c59402e15c81c8a01309dc1625007830e3ffe0e38307053a3ffa802c3110a160522801c3110a1e0522800c7190e1d3ffe11d82df05893ff622583469ff7056c0ac800b034200d27fcc15b02aa083c04a4ab18aba0d922f1c2e90b1a178c5584ff78b2e166417484e70cd93fd62ac83810afa0d8c384879a9fe715b41ba43978a9611841ab83550882110c1cb84ff1d693fc628581449fdf126c7f6c50706793fae2b186790c193fa625f83b69fcf0c2c28281469fcb36f43a383650bea))) (q (ReplayFast.packedGroup 6 0x1d41ce800b207206344e3c1691bd631bc3c449bd9b961a0463089c713922c2c52580eb1379272613f829d163a272451c8a4f0aee29624e4c0eb139226fc2bb898a963b2c7459b857715092c2628281448d0b0cfc21e84ff0d0a12142968487093a127c2508b1b166227140a8868d087a2ca420d85411fe23e04529862f09f62c248208649166a16b45998f970b121f6c59184d30f052c2663080e91612372c340827f053a15dc5414dcb8a8216b42c3864e86732d7419f83390882136485c8529094a3fac2604a558a8216f410585b08d0b140452a433996ba03dc6418e2d1f9211e427f843d14aa372c3428339096a09a2342c3e10b76393429a8685057e07e48634dcb88f213fc21e833f1626372c29784df073205145118b1b14a604341c08c749b97295419c85bb0a6a130252ac4150b7610bc5978e9b129d271e8708a5501d2271a5aec0f70ade257c7b78fc9097e372c6544339867e0e6419e833916ba2c6a785ccbb1e1639c2873cc53188e39c2870c0f501da25c2865c315029115be07b8fe90ade434424090caa1b3117409580e2a1af0ffc2dd903e82b305640ab80daa1a3004c2a08441204e41dc222845d20ba140471e833d02b2036a2b7c0f71fd215bc865c557195d15be2408f9b06f6320c71683471cb21cfc3ca856f1959431611b80b89c5b38b465650b98882111426c846896eb11f45ba833ca16f1d0c1a4509788f240f63d0833ca02731840608c709fd315646544f85885e16c25b7c0bd16dd3e06260852909fe3e127bfc21120253de62ac8557196d07ce0fc81f305893ce600980430e393c2e2c28fc91945319e633858518bd2db65b6871c9df716a42cd4ee782d215be2b785d89c5b09446284c6f98de32aa65ec6790c1d329677d81688e3b10141dc907907690dbe02185430882038c003847d08ee04ac1b7871d067931368688f7c972332f42fe8c668bab0e0c1a341eb9c5a076a080c4d909c20eda07bccad190607ac2ea810101ee2e44626844718c211042358c69832617f2626c61b088e150464b8c930896313422080e3088611f423b812b067a13041ff83e10b7616c42d683172082191477190a50b352e4663480c118f517566568101190632bc6488c610abe09c45c887430f3a1ebc1a483bb0326185c0be8f530baa1bd42db86571bd63e025c8cdf71dcd2dee25286248df716141d746c78b6e166a2fec55f04e205f437d8ed283d703dc08081eb20da17f230dc44716f6112c865461988ee11022fec447196a112c629844101c2110c25084b9090907ae07b810103d617f430c906d16f2010c363861b0e7732941db461b96f21e8402184b3097212fc19e90b908ae186a363c0430886110425984b9097e121425090b901c2186e1ed81e11dc607bc84b8133091918662af80431d9a0eec1da8405218517f68368cb683d741b464940f79906040430c84470d8e17f430d80f7197643642c28ca31efa07f40c983810e7503de2238e850896111c1ac81eb01ee110422184ff1721311e62a8585189d2e466238b91090903de1ac8441088613fc24284a101c231542c0858501ee1c6e1c090b283d7112c2b0844706b214fc0f5870921660e0c38d8edf88823b3e76784428c370d6430d45fd995a111c74285fc9dab1abc3ce45fd86b2186c2b08f6f07d60d9c3a287810bf92e4625080e08f43010c1fd871d879e0ed207bc74b0e9e1ed46fb80f68e37311c5df810301c1186e2238cc10896186c62c46c7888e0d6464b844b189a186e7bc84408c333244657819307020d1c39e8791216d17fe1f58ede8bfb15840c983811e7103de2b0854104e23c2c2fe85ff02fa07f418186190c3619bc0c8818f040216d438e871b07d61b443ec8ed501fe3e5c3a586c701ed0d0e0e6903c832b322c30b838118fe157c0ca8c87068e322c2a0873d1cae1d1c3c8853f15620d8c2bc858508d60fac2db8c810b5a3b8c8208444832b0e041d18b910e8a37643c08787068615fc2bc85d5032a10842dc84d30f420f1a7bcc0e108861284767c4ff09093aee25f8fe9194b3fbc1dc41eb84e2157c2a0853f1d8e3de43848df70cde0d9c8628f0a82033aec08081eb21ae150c2a08c911d9e32a47bf848121c216042c28ca51c123fac872d00d21c7129422050e18ab6150429f8e57068e42bc1bd8377001a2f2286fc4d906793dfe65081930ab612047bf873d0e86395c6de86f30a7e3e440dd81669eff15041a390af06f63dfc5e74ecf9efa07bc65481fd0902436c7678f90a1b701040f0854106920d1c1dd837b06ee0dc400683ff01723eb27e3c541215e0d1c86d8bc483d731fc6438c850ab612047a381eb1902161429f8e5721bd07ae240855b16e601040f08f7d042607ac86f8c8d1cae160429f41eb808238240f58fc71fd5437e2a090af068e2f0c86dc37b1efd435e2238ca909021102080cebb0202325c65d8c890ac2064c1c0873b03fa3df4651858518ef436c864473b8ac21bdc7d886fd0e12395c83741019d76324408090d70e7631dc86f8c6f8b0a31bc0608c5ea1bf1584763878b0de61e44856c193070240060b48e6d8ba215fa39dc5610e7643242c281930702437c86690ad1cda093c17d90008e77158465081930702437c736834703761cea86bcc8719021614738846b1e8e158486b4101992215841ac804103c23df40fe82131906) (q (ReplayFast.packedGroup 6 0x1e242c2838717a22f1c77b81ef21b612045e94685848e156c64b8557193212047e387430e7e1bcc3ca8ee6891b017407b82470a8231fc6448b7307f241b46438685178600342b780630082123464085850f121e1c77b8c8b09021834220844506f241dc26c8e48929f0e1c5e74685832e0e1c857873d0d561e44010861b9d3615f21fcc55b18fd0ce60218339067a0fe41da456f8a863b42201c4030671055e0368ef300e503de02e80f71fd2055c861433584c60b9c06e41578ade111c2208fc902ae1a142b78447088211ac2218fc902ae27d4000854120d2099c50d8263066a0b9c0fc861b09760f844a7461b8c3614fc52c8f1294370004250849d01ba016c01b49f582ae3f242b784470882150c003800b21861a162358c6f0d091236153862c82af099c7e4856f088e110422184ff08d6091c2a1804307b63dbc24684b3097e001c1f590a700161a4c06e815713ea28940e68a1b06ce321464f8cb90b06394250dc7450e8e37ac0b58a1a944b166c1ce80709437320464685830f1527d684b8f788d270a942ff4685867e14fc384836507062f040608bbe8bff1284706456fa18615bc02080430ab22c2a2b7c2470a8615bc642800700162f341c385fe8adf15bc2ac8fc91615186e86a8cbf0b0632822ffc1991cb117660ab815b00d915be8618f6f07d6150c2ac800700163cd4730448d87b60ccc17381f909190f6624d846883c31ab4378419585ba098a07bc05d048e06540f083d9190a324c65980f7032605a43758deb1b7a1e242c28c4d193d0f666488447088211ac1238c8303260e040b48e9f21650dbe0a68fb886bf04ac06e41e1888e110422184ff08d6091c25984bf03c20d7c6498cb906de064c0b486eb1bd636f43c48f910b0607f47be8c9e86df2de42af9097196d0d7e223844108d6110c25f81e1048e3dbc07b83eb06be0d9c3a28deb1bd90d7e7b783eb19360e041af87470f16160c8058c8e841731f40608c6a83c332146468e710b06402c640419580ba091c0ca8c85192632d41058cb301ee064c73b816907761bbc6f587950f123bdc2ec85810b0a32dc30a8cb9193e056402081ef1dc6078414d853700e5082e5bc8c93048e010c75d8cb901ee064c0b48deb0f12160c8058c9e832b0174123820b032a4334648419598fe32246438561032a0e04864858519023df40fe8693068d082e7b780f70bfd082610482c482b3150465e40f78ab2156c649405d8a8603dc02e84470c360564009820b21b211041b780630886038c003847d20b6018402f833d0a820ffc2dd85ad0c8a166a105c3d90416004c223844108863f242358481095e15bc34280bf18ad1a162a0844b18aa311c2ab878b1bd20d0477e420b8026010c7d141598c36111c0ac80e301c204ac0948fcd0d0a110422184ff0942130419e820b09091a16223815901c2038c7b7895f088212843d08e3c82b3111c0ac86850882110c23589f51e1605642238441088627d4235844b1f92439a4fac6850c363dbc25984bf1c7e0f647e482691c5a286c2258cc313ea328a50dcc5b189e27d61c082b516191a1665a844b18a515be660844b18b10f66624844b18f10f3e18382c486730f3c1ec421783163bd40c341599912112c625405d81ee15042b783390026017486c90d102b23a74031848108fa0cf41f08c83042e1a145ae81290b16253e0598074842f056486c801300c6434423e833d0a86001c021848108d63a7410b843d195e31bc1f080130a821e3c29f8ec70f2a1ed472b86f3068e42bc1bd8375085a10bc4a78075039a059c0c685771c0206224a7c3e10a86001c094805f01aa166c4a7866d1e8a2f4210bc01300c64344240815921b211f419e80e301c204a4009854113ea3d640c482a9046a085c16249f5853e09fc18790d6929f0e4c01b405d81ee0ce4009833f0a823f246418e2d00c642e402e84810c1e2d7419881f905c609fc7ac8189031a396473b837b07763bec1ba460f860e2cda2c5c32b06660cc413f81b50311017619c80f70026183c64180631c5a01745b640638a822c7202ec33f217212047f8862500ba018c21e84e518e2162c4a789f5022a295a4a7c11b1449162e50d8b15021e2932031c44316262cc452984df0b15017685c84810c4a3fc423e846908862c4c5988a5309820174031858b9446043463c861718f5018e030813306560cc4333827f0c9e166c2d38f5880bb018c2c5805f00ba2c8c5978a23129e0b3426a810d1d312db619c80f700263e8a5aec2bd1c2a2cde1848f5896670b840994b098c922c2258ec47720ba1102584c2e30cd9183e07b83390086004c5b68b6f1e710ce62b780f70672183c5844b0b98de4322307c60f0882115c222815921b212e481e460f8c1e10f44af8b099f9231bc29f8e57068e29661c08ca88c1f056486c80e301c2110c0948fcd094213fc242833d0f421304105c5410b7619e470b85af0c1e082c8044a55896237a2527c3b920e63fb2342c1f903de385415e830903150ce619c86850889292e2a0821703160c4c2da4a398a4e14a423449c98a5e14c4234468581ee2d7434249bd8cf21932342c46b1f92318405e90e68b1315042d685870c990ce65ae80f70ade320c19c8e2d067e1a1422090b90a6214a425184a7094a105452a8fc91c5a15047ad8b09137a41042da85ad042e16242c582bd05c2) (ReplayFast.packedGroup 6 0x25462c7857312fd1c9618783070395070e5d287251f32070c195832f1f420c3c18383130396010402289511e2642ac2d949518186148428d831d029e054c0a6892d01a603547238135127225044a184e909d6254449f89450ca22ee42e98b6b07821144729865a8387052c5d28f99053e053c0a9814d1f1e00047dc892d1f9a070c17582c50476061a7e6c72502a63e640a6814f1f7224b40698041053e3f347ec8ef904f53f660a9814d0e4a3e6449a814f125a034c49c829f1fb207141708537026a090c626c4e918993f660a681531f7624ca7e6c153029a24d449c87a71f8f24cc7dec16d1f7705945becb7d01822e227dcc001053e00b413d8211030d3ece5b180c116c1061e13d827f0ad6061a7d4c23d046e071a7d1c1cb039208dc17582c49f330c443e981429f1f39cc81d4725853e3cdc3924f1388763c4a70eceb90262137c21f41df83be069e0d381708e4b3ae4220430185d60b1411d83008bff0b8470a4301847a00d2147c2eb00be04ba12ac151029a38744b84225853e17fa0bec29f1c1903260c9855b070239547fa83631cc210843a2874f1bd61e046fb81690afe05f40bd82d1051e174406482550e4a1e94112413f860204fa1e7c29b079d3e062de8ff69ef31ab472b8023068e03e47bac44701c1084e06d80e109ca04d206bc0d7020d082610982089e17136c1d884c0833b06747854b6d812a2db404c4183801e060a7b8c511028d3dae27581349e8b13ac7be81349e7313a409a4f3581a604ca792c50f011a0512789c245016d3c2e0ef8205208d3bfe220854f1d393bd625486249de7136424d84ff06793b9e68280c11a613a7674e8354875b0f041d64ee1862209f276ec5090ca93b162ac83649d3b0d5c75a84429d2b140c2224e83913e228c1ad88a69cf70d541a9849b205539de0af8d6c9ce7057c739434383223c341a1817a9ccf097c73d4cc18ab6330237fc3830dfd0176026805c9cb3155c82c47ad89ea1eb2107c565041d39562ac8edc8f731a3c3dc4e418d123902651c549194539460af90548313002c0c445fb8b8217ea352c68b0d491f062ad87c09c7b160c74a40f78ace03da700c5831f6537ce803800f1ff10556008804702a9377e25590ba8d871b0c0514dcd854a098a6e5c1611d0536fe1088567030d2f06009856d178136e62a48e549b1f0b7c15e4d8d82c23e2268bc6610c99330e1c38199205d055679281549983064c7ba4cbf83d237fa65dc4051be506c60078ff90361176602085d8836301140d844078a0e184a0aac047080e00440aa4cb582be399a659c6610b39328e33081ef0b3932861c08a59152b1c2472b8a94993f195c0e6859c993315ac7c34c9789361842649c3811f522962647c7c50cbd32366468db90b0a363a646c5830b02363225bcdf7096d322e330859497831044775821917820dd424e90d7074132262c285811a2d321e14e827c990b00ec01b8241035930c60f783db0b3130ae33085ec8fbb07a480846d798561604618425b8782074c36b415586ea05541bc41e583ca096a0c4cffb03111a9e33b81410d4e1f720aac155080e430482b4c8184be37fc0b981cd031a36fa0c4d0291ee206847c7818902e608cc1879069058931be6c385c51b1131ae65885c31959316e62d8d208bb33e640f385d898cf17b42f28c5d854e3f8262dc5c51a45316665785c51961315e6bc85c51aed31566a58c538b8a3532627c2511ded3136275859a989709c46734c478b823692246c3e109191dce2a48d848dbf1b7c3b94a8d8de2395c3ad8a8d0689295e2078378896f064c52b44038a92367219cc403097a12dc19c420f9dd6104410c902d1d0e2f041078fd897833bac2088219205a3a1c7ec803106e9100e1dc8403076d2e46187821c96f30a843164b758616051a5b9c3f11bbe1eea5b7c55916392db6287814696bb0fac7624b3783264212386c1930e1a3e4258ecb1d0f112cc609782e105d60722597c0350dce00ea585c55916152c766ec8ec2949b0e0c5264b1587763eec1b14b0b87021d3c3a18a9586c63ef47614a5983261bc437e8a5782ce0d0c7c84a5383160a740c3420f848228920d8c541041e3b840d88fff1b9929367b59018944b061c0c5829d0369286e0cb8d5093eb064c7c649c7841e3df24a7c19920011cfe1c183628d8f1bcc7c643e78ab23bfa1b6c3831cc1056e18a814681ef08440c5407580da01c4274813280bb150402e824701ee0db4009906900c6099c0ad848104c6162c19582e705d207e413f8f590312063464186c7088e0374016807507c20f9c5ba46c79cb239dc1bd83bb1df63fca0adc01300c6091c19f85411f36409c220844520ee412c1bd844708ba035c280833d02b62dcc01a818d1cb112361f3833c87f314047ad436d81ee0174123906d091a111c220844308d6120423b84af0c4a0fe4342836d032605a43758deb1b7a1e243638585195e313463385fd19451b1e5c88cba86db1a1464b8c951932185c1b68041191e16143c48e511bd21e043c381cd07760d042eb85790cae1b1a1b6c5430ade001c0d78bc506da06641c38a948d0b156c2ab8c9887f331fc64483f9190e322c62e85fd04e2065c7698bc30f6a00343c78e9d0b0a3202246c05d01ee41b4123848d0d0a324439f856f0082064c4e3473f832639640b4894f0de21bbc6f58e570f2a)))) (q (q (ReplayFast.packedGroup 6 0x9ea044c153029a0222058c4e909ca01d40158025001200c40a9814d010202263f18006810307340a6802d005e05b41a88089010202c41a08849000d02c642680068103211c0034075805600940a6815110023742030c801000d00ae012803102a2052c0a9814d007e00ac030890f015a021c4b781b912e60b841e7809280c300ac0e68025008e00fc018814d053e018405680af010e00b4017853700b601d4058812f02620b9c272816d06a20204044834114b606e452240b1804a0184043829f007e00b400481870656391c78e813481132da40e98b9a8103297c0dc8a4880eb291c0dc8a5c80c305340a98025005600fc03082e105de2514173817f029a054c018893b037224dc49c8321063a030c06a87a7128224cc2e98ea902ca1f2470d825680c3148428d8321063a054c0a6812f026a030c06980d509d213ac49c8941127e25142e98ea90f92386c3b7825708a205941a08933006624f2015c025007e00c40a88153029a00ac487893505d6078a015c025008e00fc01881b702a2052c0a680ad011200ac1758e2b051e07ec723813520ca15342758537058a0c4c328806112f225dc4be898312e618e40404061805a034c0b9402b804a02bc023803f02a205344b6802f0056016e274813107d20354750402b829a0094023803f1482016c060802a80b72d8c5cb83c11d6e2e4a015cb61170e0f0475b8b82804b00c40a681c900560184016802f00ea034c06a816d004a016c0588a3f14860c941a8825514810c9621a806b066602da058cb7d03a63eca012c14d00560724030802500ea17a401680d302da001c4208fbb107501d60e48061004a00ac018807500b602c4192829f0a6e053435b81b90e4b211400346b7829a17a641e8006864b018403a81c9004a016c05883250b370a7c0a5814d058a0c3c2cd43258392018403a80b100b600940a6832b064a166e41f8006864b00c40db859a80eb04bc09883330a5e02da030c1c900c201d40bfc13109ca387203ac06102a60534015893503920a7c01881b701a6035403a909d126e06e449d82e10a6e04d419284e9127d01d60a6815312723f1c49a406182a6053401589350fc607240bf893f00c201d40698939000e00a47e3407582a605340bf893f00c213a40158935006206dc03a8b3306560ccc49d81b9126e166e739821c82ff054c0a68031036e05fc2ff893a864b054c0a68941077600cc0d1893d06a20d045bb81ff174105fe01583bb00e200040a9814d126a072401881b7037224dc84e8933007212ac85a80d31f7a24e2015c1c9053e00c41758e2b02fe078c02f802b0a5a04ac083402b82a6053449f87e3026603540038941005624f41a8825586822e9a0f1c1b702a605340978e47026a030c06980d5128613ac49c8941128a078c70a893a83c7174c28d8321063a18e4391865a839305440a9814d121e07240bfc2eb00ca05fc29781348393054c0a68151121e00c40db8523064a0c8418d85150296005c4b681c912e606e44b7909d061e08dc10e896b02ee078c16282e712e205940cd87011df22e243eb87a3056a19d47ed8bbb1309078e0a6815112da0a6c8118fbb12e1072601881b70bfd070e17082bc82ff019475f40938e4a04ba035c0671e7100c65d281c300d60104022809302fe05340a88153121e3c4c00080311ec614bc21a813505d60bbc2cd4031829a05440a9890f1e2600c437390670666313409a417f81262e9403580450082012400081c302a2054c18890490292149c29585050a1e3d8409a8f5d06660bbc05b892b0ca200dc492891f123218e471d8bb9074a2472049cba500d6011402081c302a2053c0a9814d12c22434188904902923c4c295850f016e08dc2d94081874a2ee2035c0810622070c5d2814b02fe3b8c0e581c9046607b416282a1053609540f182131c8e05440a989251252245c0358137123a423429384e509d605242f489210126174448f83a5176d09561888151029e054c48681e3811609520bfcba5038605440a7814b02a605fc0f681ef03c60f3c3b386b712191d9e59887259eba038235bc08106222e940bf81ef0fa6095675f81db8a5605220bfcba501020c440e3817f03b6022c103c3110285076e0e18ba50a360c9418e8151029e052c0a9890d12260b8429b83cf05420a7448b8929122205940ec87150f961d9c2b9892b124e13ac2c68fad026905fe10381428103070c5d2815102a6053448787251f5202040a881c3029e05344b082e102a6243c5d2814b0a6e0f3c150829d12e226044b5817f12da07a40ed85770ae6064c4ba897f0dce163c74382551eba17a45d141db82a205344c0814f12c215cc4bf858f04aa3d742f48b9e82ff05440a7814d12c20b8428d8325063a05940ec87150f961d9c7b58982810305440e1814f029a25841708153121e2e941928321063a052c1358017009a02a405880651efa14dc1e7896d03fa0a744b8809d03b625ac38981650e022dc40cd855b02fe1adc040472592a2054c0e1814d02a2243c0a58ba5029e258439281cb1f460a8414e896b029a05444c085731777169c4bf4b6b88c603824a8c153038605340a8890f02962e940a789610e4a25cc4c28ee303923e8c150829d130225ac5b58951029a0544150829b1306095431a8e6b17752dae0a8814f029a25841758b6b1c8e19425b5c151029a) (q (ReplayFast.packedGroup 6 0x21a249ec12101c6150c2f68ce48ec3048449e876104a222b44128943017e25024a1c0c3024222942e680cd11563f3c4044941824222b40af84d9115224fc329889d0c7234f249fc16104d2150c27084d90c9a0c3415e82df0b391d86090854302be1d846ba493d8242057c66b80e302be117466b476188b617b2090cfc30ec204842a1859c9277311415a8c269273137c22149318dba048a3e3c07910451d8626e87c686bf013c028887c82430d7c334812086bf0b94498815d02c2099c70c8337054a0d7c0fd452f803a029a090c9311e4e048429784e909b620d2297c15d05ca24c42a185e5054e098406185c71272130c0028357102a04ac03780dd106220b42978761105504860ae82e51262150c2f282a704c2030c2e389390986001409080dd1276241447b84db1c72239c40a806f0a5e23843b0c48f06821de4228876f0ec114be297852d005e0e8240ac54302ba058440a493b8d4a24e61728161009a05740fd823f066e098c33489378a8624d67e18594902b165411f81fa824b000c0028161102a206416d865f0f9a1b740928115057a0202481c1611206242439c86dd0f9a19743178639057e234a3e3c15d1e3a1f1c133493182ba116c22e82668e4f0574393492d86163cf2495c19716b124a6199833704c9249e2308206924b15b481390771243140419e491f800a1eca0b8c55902e106960d181a50589247627582ef026524665fa8915981609445ed43f988820fe422249138cd217b2488c45f040d243e19882a30425081e1038440921b15846fa8fb09093065c72c4207840e3a72104c20704111f661038e7a815b081c05647d3840e293a3d3c2071dfd1cee103873a8f47081c77943cf840e0f3a246c20709190ce610383388ecf081c75d471d840e1c720f9c20703e51d2e1039078841b081c10641f1840e07c2386c207206d1ade10390608d63081c75a469b840e3fba1cbc207072d1a461038fbe8cef081c5c044bb840e12ea303c2071c7d18161038e308bff081c724433d840e0cf2162c207058917a6103854106f2140483b844100c6437a2edc047211d166e034907e83030b4477641598a8219e40ac81810b5d148e2a48cb28a43011c829451583a61a6c842443f87e23e0a1b9c6350bb50c961e0869086431bc4786407583d201d218ecdeb1f190c6e0c8816886271d2c3da8ed286030f4c75b428f8aae38da141c5671ed106f62c281bc84f715947b4425783fe1c3212ac01f1241081e5bf80c11719078e0ff8fb083b7057c79841c9855606d611d81b282ff002474841718702398a0a5c3c11bb9050e27f8442825f011c04f41078c563f8487140d78316002c0da40d3894e035a058ce81073102be15a8d2c815b126c271833c81270a9406981068123191c343408588520fa42738596804b00941888fd7028e00c62828444804b02140048025029e054c0a6892d103a39a4018408986b60fda018c14d029e00940188085001227e40a9892d005a27cc04989fd011202441408a050c0a15dc5014093829e053440e81530d6224b2048c025029e05340188153125a00b44f9808513f201dc14f85230636145404482810bde19dc3ec876507ee0d6c04989fe810b02148018085006200940a78153029a24b44fc881d005a27cc2ba85771402280c2d084ad201902160188025040e27e4042814f029a009401881530122081c4ff802d13e60a7c049c5771406181c7f04091925a4014498408588d602140188025029e053410389f913fa0d6c5c280c1172902262b38f6c810b00c414f8025001a0dcc1bc902706f615a477089f880630544012814f029a2584018820680eb15340b84031804a053c0a8814d12c2054c486808500121ffc0034025804a0c44057807505ce052c14d82c5006202b40a48527026900c601881b7004a17fc18882e702960a6c16280b102a2054c0448301006a08d40e44089801609ea03ac0b1004a00c40a8815302fe01d4049815f025e0b840ed80890392024400340898112076c097833100ea009418881428113076c09782e1012601d40bf80b1004a00c40a8815303020724042808883b704bc170833302fe01d405880af004a0c4401881b702a2054c0f1909d0392076c05b41e3816202bc597412f816202bc097409381260094188827a812701d40bf80b1015e0094018833706620a74597809303c504be109812e83c700d4045808502a202260408089000d072648a8913037224620bfc14b006206dc0128311015e02c4175817f04f6002c18041878a8216520bfc33720ca07ea058c025015e0c447eb81470a4e141405881308287022c0c340af804a0c44057829f028605b60af827a8287009418881431ba605220a1c025015e14a4282850b216a02c606a843e815f01d40a88153015e02a401f87df000d02be1038024811320140dc8806810320340034075804a0c44004814280c30bac0fd405b847a07ea015c307050500960a9814d004a0024015805b00ea01840548095126a07f411982eb0b35018601881b7004a0024015805b00ea01840a6812f05d617a2030c14d01a617a404482eb047a0194016906303f5016e0158025001205440a681cd00b6018417380d31e6a04bc2748ee880b700ac012800900b602a4044405b80560094004803100ea0a7c0588131026a035404480af005e020402d8cb50656) (ReplayFast.packedGroup 6 0x124c26682bf0ff61fbc347822f12a30bcc78849438a8624de21883a10696081a49ac7eb02be05740b081fb12c21f9a41cc829054e0ab45b589130c460aac15388390bba251442e8869019e2f6a41cc5430bda117c49a8431086e1652414c9430a8a000c1ba833b12260aac41484c90fca20d600d8974905f064c5ec482b97f20e045fb48299226057415588630fe225445fa47f18032007c3f8433b854e0ab45b589130c46000c2a282ab055a24dc1ba89430676203c26488028d4b142432644c992e225cc4a8433b8a8a000c3118913126e0dd430f815d02c20aac15382a1055a0cc419b832d12da07ec032804d00d225f415f833b0bba3b7a19dc9371286151400183750b8e029c2a185ed0b2a10ec1ce833d00ee0cec3d18505120a1324352889f1d0622b2352c0cb198d13262a2800306ea20ac41788ac86771114285833b10721a944148835099220724bec0a70a8619842ca843b067a12ec33f864c92db0a9c15589130c4624dc2a2800306ea250c4b6885d113e25e600f894492a3057c4a8496d92da218c4bbc97312eb30141c08c0692e70e141c38d9092e305745fa83851ab925b60af815d128a007c43d896182ca286a4a2c15f128a25460c98bfc928b05745fa4937814e10e449b839e9287150c7604941821a33ea49fc85f003e22ca352c0cb0d4922b64568939003e301a49cc85f01da21aa482c905117203a4427490581d603b442148ad9a4a0e1c5f3482f905620cc1ad882e9063033c0658830907322a442084c911390cee46088ad1032241442a88d51072132c17e80e9059a0434065833a9227188c00182ab055a00d401d8439122624e422f83989277023c6dd4939814e000c01d8035087224de22d833c926b029c19e845b0731244e31180a7055a000c155803b006a10e4481c1430679139e19884e7086212a419e82a11dea19b433d86130b1a141c2d648f5954e133454e48378486057c0ae88368c3b057c64344a789ee13f44804295890e129c25688b7117e174414a861c8ec3057c14046bd9a4203046a5463988ae11022e9c42d0679149e11a821c89cb1514849864c89c7029c001854506ee3cec283845d87fe0cf20a1c1430881116e001854508fa295a092c4a31e3104860ff8e9a822b034406787fe8217057c0ae8ccf19a62f5c1c3819710c5031e43788710ae2218a053c0c709c6150c27080a702161672053c0c709b2029c0ae8161022a0484092812b1aad049606380050202029c0ae8d5e8243031c26c84e30ca6029c22d4115814e0574696410b818e138c26c8124818f1d840ae81211272038c2a185ed014e335408580c7014e058422184b504d202bc46a85d3119502be0ae80ae8217029c0ae81611aad031e4a8810b018e24e408a8943096a031c22141158242029c0ae889d022a12d4057c0af08b705746b241158242227441288ad014e05744548653022a18e469740c782421364272893f113a209445680c71151112e1288c1e825712c415a88ce814f04ac22e812b014e042c0b08cdd04a2116c6c2412b814e042c0b0812b089612466c2825119b9112e0908543122504ae09085430255042e09085430922042c095c0e3025604b427484eb102a1672085c1210922150c22589130215112e0908491114a150c0b082070a4e112c66e452782c235fa248c1210a86138427184e509b21244092859c892322a441288ad02c2227432981150c723502085c1611b09029e7e289510a86029c27084d90b3a042c092c1611289042e09081250922254405384d9115222b444e80c78ca62502053c49112a20494063815f02ba0584053823b021625840fd410b824222942a185ed115a14b4293804d091a23d47ef810a814f048409288a50a8612444a885ed115a031c2968877014e3f7c0e9810b901222ac06685cd0d49029e0908125018e038c7ab889f0a5a0aa4085802d0fd6109400b88a50a8612444a885ed115a0b6c26188771fbe074c0e788ab014e173464786bc85bf05740b082df03f504964a88125126d23d6154800500e601bc11d802d1c650496063815f02ba090c0928837855206b2092c0c70486057c0ae81ad092204944a888190196048406d80c70a860cc415589090bce339424c80cb05260b4c261854302be05742e888f709c2167440a804d1cfe005c0d74125818e090c24889510242150c0af815d035a0cb419882ab0552179c06d812519ca173c2e988f509c213642ce883712050496261854304a2032c068881109c213642ce8125106f013440a4491818e24d449d849109c20484412883912da090c2a1815f000a05740b081ad035e0cb415582a90b3a20dc2f380db102a173c03780a9043a38b441181ff1ae9124641c824302422094296854302be05742f688311fbe3aa441b87c9052a124436681ad035e0aa400b87ff12df033c07f493b926a0014273858f00e6208433281d3128624ec414496d8486057c0ae8961866206b249ac54312a224d2063c0c712a3138c3b0c4dd0885031e3b0893f018d251616f89430c9a0c3415e494382c209a23b0c0c709b21d84329819310e6207c430886d1283045475843f588320e941fa493d84a20ad444e40c78ec2031c0c98868818f031c49e812101c6058422184b504d233a416188d50ba62272063c93d0242094441280c7114924f63b08121127a064c42e881f01a2))) (q (ReplayFast.packedGroup 6 0x2dae11382d106511dd632d8e5308990ce60218338879f0b741e747358e6a1dd42394b698a0210a419e4b638aa606225b0c4a5192d2d7e195833304392d662b1893696630e0458ac3f106c5297e7be8c310b523dba52ec443088212cc23c833c811f023c8624a5b8aae170430b8f7294af074c0de4a55853609f41958262949f160452a4a478ada3eaa522c60507a6148234cc6991bf9290e27480dc8f7315641c087b8948301243b34a3f897e381219ac33501c1286e72d8168940b16c438e8e929407280429f469d87e21a72500c7091cae0d944fcc46b1e8e0d1a4f9c3f11ca92616199833704c51ee637e86f50e121ab472b878106c63b140108023068a0d1c2bf857d09e6126426687b893071e2c5b78747162925be3c586f70d561d1c1c2896f06c526067a48ed28bd317a4222497d870225f4761497f9ec203724bece5f1d8925c625080dc92df01f4010496d8a02387c1a8842b082a110425986068cdf16d41bc866f1e5d258618c8f7092a3247409984df0ca1250e1718f6a85830b7418382c0824f049c027908a92733da40fd49378cf216ba044c41b011117fe24e83690bfd24d67a28268923f0b041348309038d1c7618b86868d7f165483a8598864f15942a3891f00061c72191c30705890c7e18f8323064e1afc07f48ad88c6110241cc4f908361e0a414c48f068238a23fec5dd0c591fc62c385468f571f6c33a46c18bba18a227dc4fb0d811e9e27084310679166e21a859a8d4f12b41568628884310842dc408989e60222048c30d01211a46149896e8d0703ac07e466d88fe1112321c2dd0c670c241624623878239520e5c2110396159c07b83070d2118860b48347048e3dd2302cfd30a9641f430283008c07114c19e45ff88560e7a277c45f0f4d139e05f8cd08383190c68181c0890712a4203c42b06790cee4a282bf8fe21ff43ef427384e6101c4a282bf0676029c001854505560a84156803b09523bd419e868308fe184a15fc407055a0aac15f8003006a10e401d4407905209ca15fc94504e70cec15f82730c490d2e28485ac84e709cc155800305420ab424f84a9007613ba15fc273054e0aac42e82ad10060cec001815d02c20a841438331066e188415f8407085e10ac2168429082e00d43f2886310de20e448c8497046207ec061804d1d190afe31082ab0676029c0018161055a0cc419685ff0c0600ec21c833d069619ec28185110cda0afc436883b10e63acc430434b8c42029c2ff82ad00060aac301803b08720cf443382a710ba200c150885f067600142a288750c26120c28584ff073220ec1dc886d01d234741d2886509ce0d2c439864d01c221a431980cf1991180e2ff862104e60aac05382a1055a13bc30186230cbf11fc19e4623887639322ffc2ab0c4209cc05380030a86151415082ad006a13bc3018e4d0bfe142c19e8433086e0d4c1ba897510c517fe3f28003006a219c401885f000a20ec04b80e900f62efa277c80312722f8a139c2ab055a200c0a882a710ba0a8442f828706620cb427789350bfe17bc3118439086e1f9443782310d1e393430189390cbe218417982c904e5197e0b082bc8c47200c49a80030a8615141ba886300361f9421a835312e517fe311833b0c4913be311833b0c4a0ab415082ab0c46029c19e84ed002e200c42f83370bde13bc24186030a160e7c43a883b10c60bfc074801b0fca02e403b86a689df029c19e85451d2a184a203c0a7067a15142ff840709dd188e00b82ab055a200c00185430a8a0a8424f84a9094a218c1bb8355070a22b2277c80310be029c19e85ff0a1e141c43a890510d617e4690433b814e0aac15686230676197c40184ef0f5624d6217842b12271f9430fc01b10c513be15582ad0cbe200c277833b1226187c31180a7054224dc19e8417085e24d4215849710c524de401885f0a1e141c482886b0bf22fa249ac65f05561f94153885d055a200c19d854302ba05841438331066e10b4214886f046220e40fd8595009a177474680cf10d120e62a18598906b057c0ae882917be064c5f044ef8676188c27780a70f57405c19e44ef92260ab41558623067613bc217842b0f561fc44a244ef814e150c40188750bfe10bc21583ff08521f94431835310690cee30f854305560a9c196833b09da197c43384f909e613bc43a886b10da1a1c322843d0bd920a60af815d07911ff600e880e86770cec3d547f7832e333a3d5c2ad0556200c32fc913083b057c0ae89450793066450d433b8676244c31185c702ba058415582a7055a0a1c19883371052197c42e88670fca10743fb81fb10b20b4411487fd10ca014c3d585dd07911eae42e80a701c221a409b8493019e133440f8b5f0f551ff605380030a8a10c419e83a1073e0d2c1bc88690d62142c284849310da20ec43a84c506dd1fde155865f10ce0cec3f2841d1052244c31185430fee24dc43247f7809a0aac3f282a710ba0a8442f81511226188c2e3800502c20a1c198832d077601c41e485dd0cc2163c43482bf10de124c26688610d1e08c44a843c98776150c2ca83c910e5197e41c88290676244c31185c70a86001415382a1050e0cc419b832d00321fb43f587f5126a01344a187f300e210643fb85dd0ffa16541e4c2d509a610dc32f83a10f960cfc3b183c88fef1fac0a8854302c217b43fb86610b1e) (q (ReplayFast.packedGroup 6 0x2240ff81d88303123c156841f068213345cd8d67173a06044e989e905420d6c7f089f083030c0c537873709da13e44f3849f0909006615585410ac6177c136858f02de02c4538858d069e159c2b285a30b3e168406882ad0aaa195c30a8019002e0c44148824b030226cc4d089d913ba275c4ea82d102ca133427c841903362e64012825283370c0c34482ad04aa1cdc380848703363d94129c1791399092e1138223156906060a882ad0bbe29c400b8311052206045a18acf168a2bdc1c582d10d9a09520c0c151055a177c538801706220a44129838b0d9a060457c8b4715a20b4412a418187161b4c266849302a210640c083c715f906061c586cf0e06124c0a8829103020f1c56a81650496066c2e381790c4e0a8459d43c78d1213e42924253807a2b4c129831f809a02dc004803a83030544369831f07162d2c569830303010e2e2498690863f1a2428f869116950c4658d89bf15d22c7c55f8b19162e124c0a8829704460c0c344841909f2133429287370da60b5c16580ff143a2c34061820389d62cca00cc203163626fc5748b1f157e2c6458b849302a20a5c11183030d12106427c84cd1c861dec29287370efe1e0c3af86c505961d943ed86750b8a00644a68fd1073a013403b83c707ea0e9c7da878c8033088c00c8f4c840716dc101838b063e089c188431f95a6251c56a8ab515a22b3c24980cf003201f420c84f9099a0c7a188c2d102ca0fdc1888bfb17f215e43cd87091d0a2ac2188c1510522007400c83110926256c4a4895712aa11243448303083213e439b43f797ee065c6a9438b9fa20e7402680770716089c129438b82a20a445698ad5156a2b445678493019e1a24181841909f213343be8e430ef61dfc3c186cd0ebe1d943ed80fb078e0fdc33a83a721521c245d2425385220b440b281dd0e2e1c4c38a8e1b07162d2c067825287170544344873306062bec57b8af90926133420c84f90f05080e14889b3134227744eb89d504460c0c16881650d120e2c48d8fd1073a013403b81dd0e1e1c4438c8e351256080a1c5c41904460a440a9807d00a61b0c5b5424b85220b440b2824a86230a4400c80cf12b625244a3868906060b440b28e2085f720bc5eb42938522278c4d189b506062daa136c56314e20cdc7f0844084ab1a241818e8e8497033c390869081a316f406841d78d12388a068c563055a29c415580b1131e177c2aa85410b6e16842c6858f0b3e168c2b28567069e05bc068849f05f6075c5558a77150629ac553822105a21eb454582a1020d075e1568a7105f623d42ef861503ae29fc53989911532299c5508a9d0526033c110841b05a21a241818a6f0f5a3a3c2688a890d9a2824150878505de28f4124c3110589075e20f84cd0492075c5578a6d14f22a145518689060613e412a41d7899a107c12581d706b629a45528a7515020b44110829314dd075e1a08d671b5e35ec5d9857b0f3a1bcc6fb81d6849713cc27a8aa483af13341a0841f14921dfc0b3875302d20b440eb838b04da1f02124c4cd0682107c4c58993130e26644c4899709f20884168868906060d6c3be87371ace1dbc124824b08a10bee0a88993132a26444cb834106b62ec2068c2ad14e223d42ef862b0c4a3d9419882870b8e19a419e8a65083e0bec068814d02a2146c4b5898d132a26642858341176a265a17dc6890a322aac54389990682033c39883851765034620f84ed11ea0bec26688291492030c0268137140e033c068896285f713b417d8aab14ee2a0c53582d10442131439b48f5891e125c4ca44c5899a131454584ff0f5a23d2532c4ed05f62a6c53f8a7313222a645338a891542123c0a8841b04420b443d686890e6e2a7427f84c48163158c53884a90b1a159405842ab8ac6177c2a082430b1e159c155498f931e1634547498f8ac60ab44c78a711526124c0a885df099a16842c7859f0b462992538c5dd16f5177e15385df0c4d0ab625682ad0c550aae1558175035929965328a91152e29c453e898f09f21064344830304ab0884149825494df1a2418184f50e6d0bee53782ff05f629ea126c41f091e1334414824d0e6d2aa616881651d5d2926266848f0efe1d8c3bc49599aa60e046aa425585a21cda00ec01d04aa256200ec01d003227624a5c03d15f629dc4dc8af31492252c00e80e917ce0e045f24a9f955605e459f44c5898a131c2668aa8898b2a7c2628a9a9863007c07f4bb589ea1a2417f85f9176a390a615c2a70bbe098a339c3050ce52fa635884ff07be1f625f0c5091a2d11fe23f853517bf10cc19e47af9bc20ea2363c2511dee064c36387ae97b30f2c19e4bbf87023ff25ddc54918552ee62ad819314352ede7f590830df22e7c7044ba78a02141404f4ba58aba3eba0e4c25f1bfe399c0e485ea97470e048544b9f8a86150479590e4972f011c3b34b95888a110c5c9c47d171b116419e4b898b823e5477b41278452049a5c3ccbb0aca00041b887a707692e161c08e6497071a04327473189261cc25c0c42b0872025a1cfc5470ad20e7a1d7c38113f21c6a1b0c38320de0d841d7846b095e3d0c1a3445d881e1172047c42f011d2dfe27f84c096fb15347b783db03ee4134206839d0b31099613f832b04c92dde2988e2696e315a4240844508821ca61bc90770a02136482e833c856f0b247ee8729056d) (ReplayFast.packedGroup 6 0x28da068c0cd13b626a44918997009e109429740b196a603f45aa8ae1154e2c0c4f58a330d160b6414b83031ea21972035c2a71a2e41c418682dd01a100be29185490cc2165c21985e517760a9c0588487005e345c33f862b067a18040538546805f02c428b8513090e2eec12e80c30a46152433085970866179415385c70c5e136c19e85030a0a13fc0178b5314c22d5432c87c30fa218ac2f78672805f10cc24384db067a12f427f850516d2147428b82a70b8e18bc2478493005e19643e487cb0f9a1dbc35186dd089e0cfc1f4804d0e72049c79a806b135225ec4f3892300f608a40514127906628bc2a3909b0d2900be1538b4d15ca23fc4f78695073e3cd40178017146a049c4ae40b1818609b429185490cc2165c21985e504ee136c058833c855713442678a34852711343b587710fa21f3432c8a631f2e2d5a13cc5490cc2167c2cb4277977609742a486610b2e17941538d1720e20c34068426d84da19fc68b426d8a52152433085e517760a9c2e3862f09fe0954841862a84ab23cc47f888105b2133c3ba42538ad212041b8424f89fe121429684c0849b0e0c859424b84f209dc1624249897e0eca069c2a501a5080e1c085591305009e021815d2142009c82642018a9a17620f5c0bf19f1077615d82c483b3097c07141b980223cea0cdc55f1ba90606004803f01522db20bcc6a91bd6376401180f90c4105be60f80bd1841056e04b815b013105961ad807b196d035e06b81ac81fb054c0a7892e81bf094468f40d18b7a0b1205dc2e9185502c624f84408033006405890e3016209cc3fe8440816309cc053849f0ffa240a044c0cb019a229201ec24303590096139810680331fc42a085630bbe29c415580b101a209b42d0858d0b1e167c2d185650ace0d3c0b78019004a054414b8497003e022401e80bb15822b1c5628ac3083e13340ea83c7009a1b4c3cf80ff0336283205dc5df14e202ec00f8497052e054406f80fd0d120c0c0b28ad915ba107c27c81790e6e0b4c1648a1104062b320bcc4d5123a28420b2c68902a20e2c368832905a60b240b28a0f04062b220b2c0cf06821334398824f19a503f656d8ae30682033c66c819319a5037e24b815114e2177c15680c301be03fc36486cb0d9e1b3436987d10ebe1db43a980fd15b62b7c5718341099a1e5c228835b0b8e414457340fd8606095416480fd02ca2b24565841f099a0f1a0b2c16515ae1de4026894282cb0bbc12540fd85de2b741258acc807b02242ef8a710176007c24b829702a203f40b282d112b220ac0bc803d037209540c086cd018603fa0dcca71153e2d441508fe10c4e2d54335835b058a0c1c0e28b41037235620c0c2d102a21a24181825521461b3438880ff03ba0764065804d03723bc45168a2905c60a8419140fd803e125c14b815114e2177c15680fd16462cd4594841f0d120c0c27c818103d61cdc16b891d144507ae26184d514462ccc7788b13009a0b2c0dc81ea83031a240a880c301be03fc17786c90da21f441948675059618bc49a8b1281fb007c24b829702a229c42ef82ad01fa1b2436586cf0d9a1b4c3e8875f0eda1d4c0c080c301be0bbc100830304aa0b2c1248b21161e092e27c86750c5e24d2124c41f099a1de41e3804d12862c42100cb27165a0d04266879708a20d6c2e39051167106061008b270ef201540c0420184aa0b5c16581810ef2287c1018b0e81fb007c24b829702a229c42ef879f01fe030c0c080fd165a2c84344841f1492092c27a8b2a81fb125c07e815114e2177c10082ef049609340ea8b2501da1a0c5838a5105420922126c41b164e2ce41a084f306b62ecc524424b893e3b3a0eac41b03a9080620d8a1f144e075634484f9149106060268ef11442289c50f83030d1213341a0841f09f20f1c3be877f0e6e1c7c3a8876303aa1e5c1e283f1040102262ef8a710176007c24b829702a202240c08af115de2bac5768689083e133427c877d14921b34026805501fe28540cdc0c31de1060600f8497052e0544538816505a220ac01e8aff160a2c0420f868909f2060407f80c30196285c17784eb026e01340ee87111c6a0be45998af483031a2416881650d961b44366871116d61df40ee82f909aa013457a8943142d00f6156803d05a205941c586cb0e220c7c0ee4089892e054404440bb803e125c0a882270446022655d8ab715722acc55e838b083e133436983c6804b0ab401282270446266a012ca710bbe0ab401289b9135a26ec4da899b136e123c1488689083e0d0426684f91552060452482ff05f201544d789b112ce0a8429b402594e2177c156802503362d6c05d8165134602244d340bb938a02ec4e0419b87ee0e1c41540bb883e0d041fb8181011205944e589c30d1213e4524804d00a602ec48b4089899a107c247899d135626941488689060613e4126824f0e6d009653885df055a00944ce89a3134e26ac4d28291083e123c1a084cd0d120c0c27c818114921cdc02682d3059225944a1899e804b29c42ef82ad004a27144e589c113860d04344841f09f2022452481819736064c5d04089863e00f2012c2ad05220b440b2895902f2066c0c089ed13a227943448303054200947768e351fc21da4388808913d5066e0bc816505a20a4415689e313be273c3448303054200941498e351fc21cac38889e10113))))) (q (q (q (ReplayFast.packedGroup 6 0x49603d88890fda0c5c11b821c804b00947af8019014e03f633f833c804b03f400c80a70a8a0494012867b067a2d84220416d8006057c0ae8c84824b024c07e812702be05742a2861102da04940d7885f10e217d4690412581fa024c093815f1a0e151407e86110126049c6908223088a049425d422381fa088c0498127000600642a1815f02ba00ec01b8241035a0a8c22284410c8a12ec22385e70c72347c3638cc68447024c093815d1a0105b607e8093024e000c0c688350076006405381251d2a0cf2093c127120a200207ec0fd003104f641f80eb100d03be0af815d032e066463f4093803219e4317816d01de23f400c82230c8a024c466884f022e33ea049c8cd11fe0b3c0af82811172213c2a180e910261a9c2568fcf0b8e030c09e88f30bda133c049865b10661f34086893081df057c14088b901de05b400c8261045e191413b422f8c2a057c14088b90a8623fc11788a70bce173c13c422f91fe213c0af8281117203a44098615119a150c069822f11e6179441985cd021a3522130c61501de05b4466884f0032088c3228261045e2504419426191fe18542a18293114d08be2a1815d05ce098473c82628447057c1408277117103be427816d119a0bdc00c800302ba058419b833104e623f4142881301de229c14d82a3120a21ac1118295059a0b2c419888103f6019401a88348447088c11788950b4e23ea14ac68d0532005c41a40ef8032057c0778247050a204c13988fd02da00642a185451172241430882770c8a23fc149c5e720890a1613988fd02da00642a1815f0a8a0a7c15288b90c22229c13b864511fe179c2e78d1f04f335d41388da884ef2334427815f11f2046c6a58cfb04e234ca0b6c0190c96111207ec15f01df19e4140402f91ae17c4469401981fa0064077802f02d908a61ee8352805f11bc0af828104ea11041368cfb094a09cc31488ad005d05b607780fd02da00640af8281045209d41368107088909d62f885f5118509b648585f9117d08a60af82811a36070c09388c30be20ab445f40ef81fa00640778901014e000c0af8545050222e42f981c311fa0ddc1bc840f0905070e0af8d1b04e235c2083c0030a8a0ddc254810681df4054077413d8186171c2ee85e101aa23fc453883305120b54391906a81df240407e801901de057c14088b90be6438c47e40ef81fa00640af8229050222e4077815f1e823242077c161045204f407e855d01de3474687858516e612bc0ca865481df00640af8281117203bc0b6413d803205b444a8901060a129c053815f0c5e070c03f807911d61fe4217833d1f2e14043ed88f90dca046409e80ef050908a60b6801900ee070e4808305094e057c3178281117203bc0a086e50f5504ee15180b081fb05b400c8d2101de03f2087c43b0b5903f600c8d4b003205b407e8d210452129c31788c30ce61f5c35088b9024e04ec657826d104e043c45d8649038623046cf84d708da390420b8f5f097509b60538003000a05841708f35026a0af444d832d06120a547728e0c845322e4093864f116211046a5810d104e035448e41c3800615141bb84ab020d06560af816106122d7c15e416d8032215c427815f0502210c2fc80f31a41041e05380030a8a41dc49083788057057c01540fd8ec200662a2860d04e6184c00c830f02d900662a281070c1a03f42a28937085a0062083c5450c26041c18785b4820f1514306827302da184a07ec5450c1a09cc309864f060e05b2076c161038502c60ae8194803f100419e401d8b8e18bc3308bbb0a921794153801f05ca08a42c8823f058a0bc412e826d05760c3468b830b079e041c280842d0b421ef42a380b112723a0400180a7009a0cf424184ad093e035c06e803b06ee019400e88b310c6236c40780ed1069007613c82770faa03f4434894b11e622dc408801d04e909e6264887484ef19d47cb84f5109d03f63e2875f01fa1de44734107803e08a42a48bbb05ca19842f282a7047e0b1412e810683ab151c49c886510ce21a44318875009a0752136c6611705097618b83090c9d041e2a486610bca08a45dd801f05ca0a9c11f82c50d0216d42b1810684ab002409742458ca6140c3274239829a054c49942299776152433085e50452317422042298cc215245dd801f05ca17941538229058a19f4327864316b108a600f823316b104e617d81990fed049e09c846b120a03d440540fd899e1962068c4db09fe0cf2035c4a9073100be05f8cc6803f3a1429185490cc2165c21985e517760a9c017806b09b6007c19e85030c9e0b7405885450df218aa00fc5490cc2165c2f28bbb0b8e18bc24384ad093e007c17382dd0c9e167c2a388f304aa204c0668832803f2eec2a486610bca165c017806b054e007c058c7bd04c1007e2a486610bca127c25484ad090e148c26d859717760a9c2e3862f04f2193c599801f058a16841e78643061602c45a98b5515c22c0c5a489eb14662d3c59e8a6105b6088426b80d081630aac14980b1146a28dc5178969142628645188a2b13fe0b6411080d188360a341b740b1829e03344ed89f113de279c344865910721f3200fc21f048608e412280b1055603445a68ae513de2ab44ae8a35052e007c02782d7019a39fa068c68b0cb21f243e587cf0ede1a8c22680d112d2284c5058a1902a20b6414b8eed0606) (q (ReplayFast.packedGroup 6 0x2104425868f0c0e013c03e817d108502de0658153016e214441f88410d1e0bd4077c2910592381c2dc40cb8fc604343f040b7821a1f1a05ac8450fde01e4445408d81de2f22028c83b0fca216c432886f10ba218440f80790592043426a80511d3100e60018019014e151401c86070b61006e00c801b1fe1009619e84a1016e02d412086b68037006428580250035022e0ae816105da016a00dc01b011a151404585b48037006428580a70036128419e8003000a3fc4200815a8037006c0a380cb05ce029c06c8132819705740a3801b05ce032c196801d04c501c6002858f0b1a01c20a3c01b028e006448e814901c2032c18c843d0ca9051e00d82610032150c08a849b028e179c13981490e5a193a0a4c0a706160b7459941478032051c21e864d0ca60c6416e41478032126c053854302622ccc234865317d20d4a08ac003006e029c2a1815f02ba03842f6813306660cc40d582ac8037098400c850b0a86001400d806f00da045406d8147029217b42c8808901b608b20a4c019014e150c24d833d07be27242f3843d04e61cb43264147800a006c036859300dd0456002801b00da01bc2c981148177150c0ae80ba822b006428580a70a8605740a4865307c20cf43d1849f017703742f2826680370064053815d028e052400d826712fe02ec21e86528177006428580a702ba051c00d826712fe126c19e8261017616ec093811482930584496414784c2006406d81470292022400e822d80f608a6139901c8293036c13080190a16029c2a1849b067a006c114846880370064285801b039a07ea0a3c0db04c2006428580a70a86051c24d833d08660d4c21e84690292179c331827912c219520a4c019000a142c053849b067a10b421e80030bba194c32682d11c15051e00d80db01120b3a065d081003101ee001803702be0574029c2f90272031a00dc0190a16006c0a4832f028d013e053833d085200c413b83028037013c130807b0032142c43c8003006e006c17c8858803707ec3f3887b084a125c146801b0032029c0ae822d0196099c061897f1d1a126c029833d086615d444141fb8032029c2a18661003a148c2cb849b17bd0526027800304c200dc0af815d02c215140a4893905be036c19886670356193c0fd82a7057e244a0fdc019052a127c396404f8006098401b82d500f6057c0ae81610a8a18bc405880f0fbe1ffc02788050292202414482d303f624e416f83310cce20340d5881905e6200c345865d045a3d420fdc23b047e200c2ba8816829305840ae80190a16029c001800505ca09e40fd832f130a08cc393823f029200748388277013211945b4404f8fbe1ffc001803705f2200c15f804e860709cc31642cf82ba058460f8cd103a63372065c0db000600dc43d80cb00362f6a027c04f177909d619d811582be000c01b815d035e031a018c15f000600dc0ae85430a8a06bc00c81610b2a09dc2cc86671272261406d80c70272022401880ac81130454044882484c3006428580a70c0e000c002815b1fe2006203dcfd7003100c62a182291391006603d80a700620cf413a8019000a15142208639094a3fac167814712c22dd419583150b5e098432789510b6a163c2c680731e4a014c62142fb9b3a3a9c6ae42dd82c20af417082dd01b50be60af815d035d0bc633c827c85b7174467242d582a605443ef42d18b4e0262044c11501122022167c15f1dc100c60188018856f15142d642ad854e0aae15f87e50c3e200a153c15d1232251442e429782be05744b983c910c50a562a186610bcd045608a8831102109d6198816100320cb413a85050a220af432a427584ea0062149c0df198d0a16620844b186509d6196814680f716ec03d40d582ba373203dc07b04ea0062029c05301aa21f213cc1611e9509de2a18c8a84eb151429585af0b5a1004865426d9d3e059a130c26104da23f2130c275120217cc45c4127824e241c2ba88de824f15cc2bb88dc8197208443b80cb1009035602980d51041014e029804f024d014e3f0805310590596437885f10c22174347909e824f1fcc06ac35f00aa1f9a00dc7e700362012016c15f02ba090401681aa8127000c0af815d055200dc0d7407d85e60ada03dc52b0032009618c814680330094298801904e609843154033806620fc03e87e2806701fc03d87e88033006433c828504ee03542a28003004a41dc298809302be0a04093827905523834019802d052603d445987ed052a10b40b288b4852b22cc45f857111790a4e4298847052615c4428429382be057401e427982be0a0413c829310a615cc4288577086e211a149c0f5117e16ec2b988bc850b000c01280190a8600140ae8161045e10042d38097086a02ac35f427990be03d441d427781aa3484130c679003108be0018005012a10bc04f41c3886616c2092c4cf09a6239206ac5ef0a8a000c0129077012600640af8281202a111422086450c96111c092812708de03540e18d45108622c4086882681ab035484383311e6d04962f7815f024a17dc68381610abe343c68e8585045e0eec1ee8ecd1a3108be2a185bb0b29088e2a18429085a1652092c15f0502000c00288431162049445a85ab085e22243f6809500f23182092c84305ee057c0b0822318c201fc0924223908613dc001800500ee2e040a088b30dc6122c1ad877708e5) (ReplayFast.packedGroup 6 0xb1428385090072025618485b480b7023400c815d0a8a028c02d8335093602cc28385090072014c31985b480b7016c04680a3058a006402980030166019417785430076025401881151d561672059c0190a8a138c2428679203d014e02982e3007102ae1778050814709cc15740958032029c2a1849b08d2138c1a9843d0d3611fc242850909c9016e00c80a70a861a0402d8095093611a41a9843d0b1a193202dc22900b50256340832d011a151480f8681065a0cac00d8019014e18bc78281330129023600d8019014e05742a2862f1e56028c195832d0d020c3c183864f0b5e16d401c8655085a02343d18eb9210e0252051c019014602cc11280ab01c102ce001815f207600ea055c0190936028c0af817d01b610f41408161137a425417782bc81470064053854302be028c24d846906a610f434d847f0501028e00180191d7200ec05185431e5609ac235815f02ba0d54055885d10e2200c4348919019e17440858cdb19de1bfc67640ab80323ae4053815f02ba04e4044891d0266014419882f08147057c271847b050102562a18355000600ec0af815d011204e4085885d10c620ec43a87b710d2207c48a838911ea053427e8f9709a23892049c2bd0071023619e80ad09420cd2034c01902be05744c2829b14aa0f3c131860b05d2193a032c49b0942057406e8267011211ac0af847900c30254672404d893a10e419e4039803213fc76e40318032029c2a280390062181c24e8439067a14240308052806300c401c806500d2006405380030a860d4c02680b3012602340b6803b0546028c06d829507b1028e001808d009a00ec0b6829d02ba00e4151803100ca150c0598093003211ac0af854501ba17ac0448ce5197a02566738cd1198e31a466b408d806200e402680b301520064053854509420cf42838053011a163c2d840938032029c139849f0cbe3f82047c33d00df141c1a5404d82be05740d7803100720134047808d01560064053854500de3f8c284833d093e016a037c03100720194026806f103e053c047808d015601a411e80190a8605842a2858f0b4e07e432687a303a901be01c808f011a086c01880ab00ca0064053815f02ba01bc2c785a700a607cc326833d04e61e8c25080dd0176022409c406f806200e4055806500d20064053815f02ba15147f18509067a126c25080dd0272022413b8266809b00e4026803100720194034801b0032029c001815f000a0574117809f0a0e0cf424d849f0942037417c806f0272022405d82670b1e09da037c0dd0a860d4c40f88691006218c43280cd06822f741c2841119d5013611e8545073a3e1405c40398036000c002804d03fa025400c8039093a128401b85290a8614c43ec849f093605740b0854505f20aac049805b0b1e01bc2f285910b6a0dd41da80330cf22f1c5e68bcb17862f3c5e88bd30702064c2c28a5a8127006401c84a1093a000c01b82f90556127c00d8005009a07f404a815f178a00cc02d806f803200e42a1849f0942126c01880a7000a05742c785a50bca1644327806f01da2ccc196833480b7049c063404d8006006401c849d094200dc24f801b000a0be4049804d00b6049c2d480970119024e00c8039093a127c00184a1006e0be400d800507d6025c02d808d82be05842a290a504ba1a04030c58f0b59016e44688990aee216a026c86710b616a406340398072163c00d8019014e000c0af800502ba05842a2804d047606b419680930c0e016a026c04d0072163c00d8019014e000c0af800502c21514030801f214a16c42d789370c0e19142218a71024d007e04b8413003d018602680390b1e00640538545065a1a042d686610c0e18b4093404d8072163c018804d0036057c0ae816104721f94437823100c208cc330859310ca108474d87a500ee42946dd8b91061238640b2406190de109c118801b107618bc42d807901461aec3e886e100c2191c322886110da13c408d813e80c33e5c43a4039814e014c19e85bb00a600e4018405b812e42942d8405181da193a027c3ff090900e62a1848d0b2900c600d80a70006057c00281610a8a00c42c8859300a600e4027833d0446025c2d8825d2149013e01c80310b26013c2c880030032128401b849f04e900e60ae8161047a016c028806105ca00e2027c019093a013a045c7d907d1014e00c84ff0d4901460188593014e08f421a82df048a0cf2027c019014e10c435886a5067900e60ae80310b2200640af849b093e128424e80e30112014c001815d02c205b401b833100b500c60b0815d0036000c00280310b1e08fc40a82df00c20cac19882e50c9e169c01c8f130b4a027a01cc653048a006c0018005012a0064053815f02ba151421e801d01c600e413e85bb067a035c250849d165e0ab201cc0e3014e000c23c833d1d4610dc01b808905f20aac5ed403182c2057400c85430a8a1afc01885070b6100ce019884b0fea01e4448403182c215140ae85430b2a0bb449c8337011609dc00c80a700720cf4056849f094212740188335026d00e60ae816104ee15142a1859505da24e44c2823b043e0cbc00d80030d7e00140458095014e105c2988d8f026a00e4028808d016a02dc02787e30ff61fac0a682f70d1e03ba027c01b006600640538153009e01e444b88910c0e15d4446404f80360064053862f10a2))) (q (ReplayFast.packedGroup 6 0xe0476c8f491d89024e0cc8168811f1704147408d880a2e1a045c29b04c901ee0088e4e80e715245cf40719efe072a037c013124901b6007820e80d312943604065894a1ff2030c70d1b95016e2a58dee80a7159478740518a023c2a027c4110371013625187a6807b137458440398aa2320201bc5c11da63bdc2ab86171ea6175c2fd857f0846133c17f848f06ce1e2427c86311e0100c61028fc0805b057438680068037156c7db401980360064018852903f500ae0608d06803f03046304019803600c4291802b00360064053801e805700640538545011e14ac00d803103f5007e219833d01a22f8200dc01900a200ac00d85090cf200dc19b802c803700e40158051003600642a2806d0b6a141c00f40398056014400d8235006e01b401e801e806f00ac00d8019014e14243408679009900ae0ae802b0186099c0288019014e000c0af81610936128424e808900721a0402980370482013c10e80a90261013e018802b02ba030c133801909361284030801b00b6014c00b8089014e013c163813280c321dc40280cf10fd016e0a681511001014e17c8050809f00e433c80510d02187400c84a1093e057401580c304ce006c0278841113622ac404888705fa03a434682210531013e001801b0032128401c867900a21a0430e815d0056030c133849b0112127424f8487014e001448c80370ece11dc098891d0302019c02d8b77009e202c40c88110e5e201a027c0cf109a22dc46c88e9112623dc17e80e9083601fc09284fa8073057401580c304ce006424d84a10112029c0298132805700ac01c805300a2006c00c81610a8a013c036801f0a0e0232029c32b0155013e00c849d094200e4028800302be05742a281af009e16b40b68037127616ba027c15f00a2057400c80a7035e126c0158243035a0a8c75e8132807300ac028801b0032029c28486810cf200e419b833105520a8c034833d093603840994039803219e40288509005a128424e816d05f100b60538545067a013c032402b803200e4015864b005a126c221402b8032006c02880390056018401e801f093a127c038815f02ba014c19681ac80a7014400c801b007200f400f849d00c200ac24f807102be05740d6816106620af200fc0a7000600142a2833d003e02e40af816100a5007e200810f003d0186015803900a2006c00c80a70006057c00281610a8a1284154802d2042007c41b85af00a70c24293403d803215142838053012a024a015c051007204ec00c803d01b600ac016c0510036006405385090d0219e4037833c80570144154801900c200ac21e81610a8a19341718e15203d00ae0028003014e006c00c803d00a20aa4016801f00c205740b08545005610f432682e3057a065419780d680c3037407182a5016100f624d897080730064030806d094200e424d80dc80730064030806d093a1954327803900a200c421e803d000a1d9a036c039014e02dc19e403d8a86029c00285450a62127c23b803d00e6022c2c68fe300d901ce002807300f60014039815d04ce0b3c44282db10ed01ee167887e807b14c40af815d0a8a10542da85ad1b7600f2030c0190072029c00d80510d0219e4037833d093612840ae80dd08d6057c03040718482090c03d406f8a8a14c4034804f8b7e08d402785b080d314c4053804d8006057c0028161009a138c242406582be05740d6405b8d161a34484405180320574001801b00b6099c034805104c60ba405886530c9e19e403284a1065601bc4c280a702be00140b0804d0165019621e833480a3016c037815d04ce030c034898500360064053800302be00140b0832d050e09cc15280b50d6e0144026806500e2217c40580e5106901c60a6803105fa1074431885910e2200c24a868d01d203ec368807106520b6416588730c8e2182038c22b044221bc2d3885a80cb019441d404d8c0e1274026833d090a025c21b821d207d0196152880112f2211a028c00300b601bc0538019054a1adc00d806904e60a1c0ae8267018618bc028851300ca20ec4298857108620042f984f905fe19c442587d70c0e1b34618884680cb0a9427e80ca80a3000c02d806f014e006415286b7065a05744c2815f02c215140518077043a16bc2da839d085a0cf424d806500a201c47b040a38c5e016c034815d04ce030c1438273054a02ec051800300de029c00c86b706620cb40188161057a02dc19e8487093a031c065c8751186206c0748834818f05341828f9702821f5c36680c701d224fc07f40c79006201440682270596075a05dc05b054a006c034828702ba099c018862f107a20ec42b88431002089c17f815103ae0b6416582d710aa211440e864901b2110a051c6e30dca1b343ed8f971216230c40d80e9093203ea037c15d04ce00642a285070a1200e402985b501aa0c2416e405b8032029c0b0854500b6181c03785090072014c046c5b506120af2037c01900b6127405380310a860cf421884370b31016e02d85bd011a016c19b83330032029c2a2806f067a0064053815d0936128403283350265023602d8337011a14ac29880b280b7023400c805b0942028c1988053016502e62d7842d0b69028e04680a300b502de01885430a8a16ec2d684290b31028e00c84a109c6028c1968273016a024c24240b58a8a32f2049c1610125028e00c85450166) (q (ReplayFast.packedGroup 6 0x64053800302be05740b0854503aa116c1ba855b03260cf41bd83931ef606bc31f886c81e300640b0826902be35cc6cd80f1212234741408da504e222c2082c0650886111c222846b039608a400c816104d2057c082814302562e146b9414382be05845c28d6c820b057c5c28d3281e308a40b08d47056a360a034c1610b0616046c1406581e208a400c816104d2029c25784c10a06141427f852b0a52116c0a180651a8e360c6cd82b5119204144664065888e072c114801902c209a42c080651202233431d90cf03a901961148581088e13b429581cb01e200640b08269000600142a280690bde1834139806500d6033c117868b03f21c94462814d06b6122c238877720be3772117c01902c209a446a88e106b607520fcc229003205840ea863703f1033e46488f10c6a23ba034c447045200640b082690d7a033c46488f10c6a17e42f888ef116a23b41508068819f08a42e285810396057c0fc8ba91a8a35c45d5855f1bd23dec06083bd077e033a0fcc35d06b63dea0e5c0f1045200640b08269014e03f46a18d931afe232409584c109fe14ac294845b119a3644082c35b07322312078c019014e150c0ae80f10396357c11b84c109fe249c2948f150209072e07882290a860574493820708a6117c133810504621114117823d047622a4451863d074a22bc450850907ba072a082c15d04ce08a400c816104d2029c260850509fe041404080af1082229c40480eb19f60ad468740af815e08a40b0849101bf0ad411c82c2815f00640ae8161015e355a040c15d04ce000c002889d0e4a233404080eb198e037c68040f1846603c411b82290a860574493820712a611141178267047608f445488a30c7a0e9445788a10a12062c0fc423d845e08a400c816104d209446c2812b1a9108ee114801902c209a4467889d096208e61288d48846f08a400c816104d2150c0ae8d471b060ad4493895319c6099c11b8da281e308cc114801902c209a4053854302ba1304281850509fe249c103845b1e2a111c133823501e2351c6c18ce3127a368a11bc251113908d60ae82670032058413481d505f62272078c16101e234fc05f8cdc81e308a42c0815d04ce00640b0826902be03c415a82c31a6635242b085c304a21e24457878706e503c60ae82670006001439288cd113a03c414942338a860574696892709cd08c6114801902c209a40ae8d2d1aae04ac6af422f845200640b08269199a04ac66e422d9a9a08ae05f8ce884530064113cd4d0182348a112c56702be3e22111c60d16f2184a110c2ef1ed5087e52e84b9088502d61d983fb016907ee21b830080b7152c02d907d03f6166205cc3fd017107ee17690a681bb11847ce8351072207ec230847d06a20e341b4836b172a0cf426f80dc843b010c302421b89663c5a107c45901560cf40ca8444840b0ed41db83fb015507ee229838f06a107e6270860283e709a47f38eee83af114c05541d59b02351415a8da08397126c5c641b98a9e319c26e8952835b0e341aa41ab834a1164124840706a506961e88bd881a30f5c1e680d10fa5065627f85070765062e1ee83951d6d05f636f812282cb117c00e412d888e081a037c56d088201bc22241298ad64244240806f0881038e094891e81bb038c09680dc8153006c72e81508077156c01d408d815210142b28f5502fa00041dc84b9087a0232054c0a9080a15940c5852b032a3cec129800102ca0ed20cac52b015210142b284370b623a4c22084810e39062e0c58442815712e4055418b897212cc0c5418187ae06020c5c619067906061e6833c82fb10142b28375197611f421e804d076505962198a04829f366407ecd7f056a350a054c14f01520c9c2a584050aca0dd465d849d01fa3f2c707824882b7066448a40fd880a092485f80fc82a735fc65381ff1add05460cb855b0af905266008bc903fe2ff20a3cd070283030469940fd829e03f2096c2a5217903f609680fd080a32ec0a38693148625fa096c405001a32ec0a38fca81fb10142b281410662052407080e31bbe0b84177812d02a2383400683750e9610c407e865082a315942028ddf076a0ecc00084bd06ea0cf41c98e0c829310140a78148828305040a7c0010ecd05062b28141080a052665d8249028f15941ba847d0099050620280e101c6377c19c81351c8e13a41d9413f83fe006a09dc1d30de63912080c10109460cf2037c01300dd04e6138846f06261c6a09bc7811bd6155c1c38199129e3962085c5570c2e042c2bf41338b8a160476341318326156c0ff86f6824b07f478441159d3e0f9a087cc210182309a085c79b0f32395c3da8981068d03fe2e185830f11021e1b18e2f0af900ee0c98271143500d6000803b006a021c11b86e680e3012403840fb9faa14341bc40ef88d612bc5b940ed80321be2074cbb70cf214d423c85890b7612ea072c5410de21c2c8428fa514ad036e37886fd068503661e08a8d2109035e25080d081ab127c21a80d0819f13cc1ad848b0e6903361ed8520813701242ed8521081a41ec10a8fe7038e166c04d40cb834a3db2063c387205d02ee83983b707ae0cf205cc40b067902de1ea8520816b102419e40b38316294c512832f04fd02c637984b6815712cc19e40a9803215947c440a38b86293a04bc385032e15743c88fe480df136482e806e812b) (ReplayFast.packedGroup 6 0x161c21684bb0c9903a600180e881e31bf43848e5701e1055600180d709022eda06ecd391a76155c6a38d3d0b02037466582511712111c2a5820681bb03740aa41718abe3b1c3798d4913ea33320aac46102aa381206ec0dd08c238147e1844108fa130207cc0f912fd05b622f8f1512a606e45bf40d782be035a0b0c1910dd102a60548f1482bf000c708415d97d631b40018dd3021a30920aac24f088105362c08d4c81d7000c0754149848e3de20a2c7910abe35140c990b0827b0f04761412f8b0216146a0412b80061eca093c3c113e504361e08f2282030e0408540d79a96035c0808d32820f0eec1e08ca3184d04066a18d2d00a2157c6a28193070228043cd8f771a9103f63c587890e8e3764078c3af1a89035e6a58d431a6601446a38d2d1a92035c69f8585000617042af87891bd604c409b8b3701d731c45f68dd3184d035e00181931f0e33ec13885fd021611ac1c385e917da000476840d58b82352201bc1690dd61bbc6f587470f221ec43ca803681a33ddc2f18168815f000c2a340a9890211f423b854f08be06e40d6833c814f17242bf409f84b240d204cc455043d022623580648103003419e845d07263cea034c0031cf9019e1f580a880cb111c0b8405180063e22026d08907024372003c003000d00ce6f580fe805f312c66340258ac237d484440198a1e0512002cc5f1a220fc468940038032058413480a7000a15140328069004a07f4017800300660ed42d885b50866140c824833d02563d7c31c844108aa0202019c025000600bc034806500320584134815f000a05742808051040a11047af863908aa05141338081015e229c404884101d6341c68781ff18c1000e032840d005e01a40538019004a07f4019844100ca05540b08269000600141da80990256013421a88c51192233419e835b0c72115411a4033800600145d3402f804a07f40348065000600142a28033076200bc04f89610b6900be032806900660ec4012801909fe00bc21e81fd0a8605742a285b10b6a10cc06b821f0d0e0cac196806704c616342f24067804a019c034403380d2029c27f843d0a86081c0128065000a0ed43038033067a3d7c23b852101120be40b683310546019e070908700cd0226053800302be058435b82970291019e0448066819f34fc035c0c11a1d019e0af816119ba335c0ff8c50806700141fd83b4805f001424f8205014e13fc24f833d03fa15141d881c2804b0194002802f00660ed4012849f01a10096012801902c209a4017800500ca00cc1da88d301a201a4017801909fe058413480251116057c23c871d0502235c45885f30d7900ce00c816104d20094034802f014e13fc21e88cb0a86081c235888b00ca057c1f580510b56181c1fd88c711ae231419e821f068211dc24f8d6f1b22365c76488d2805f01a403280a7005e00cc28083fb21c60cf2019c069005e041c0328005076a00cc21883d300d500ce012801902c209a4464800500ca0ed44668069005e041c11488c506b635146c08e010e16395c22083bb088e12941a48d91079602aa017c01902c209a4012888b00d2019400288d3005e140c2d585a7076a2344220804d0ae22312017c01902c209a401288cd04521514306802f1a96361c70087071b7a057c6bb815d1f22358a012c0250066019c0028065076a04ac294852b000615141bc8229056e03c42c680030a8a0de400c816104d2035406740f187a60e6206ac1610032075406a8635045e23fa06ac90106b6238a033c03302c208a400c806900a2150c0328501014e1104080835301fa000c2a2872903aa05741fd833d0c72115413380af0702227a019c02500d201941148019014e150c0af816108d613fc21e820701fa00cc1f580510c0e04f41fd833d043e11dc24f81d5050216a41c0812711c622cc46f890d0be635da019c161003215140018069000a01941da86b106ea07541dd82290a8610f410380fd08d625f2012c06900ca08a400c8543000a058428180f1087a081c07e814d076a009438e847903010096002806500d203c40b08229014e140c2a1843d040e03f40a683b512c2000c097883f01aa34fc64e810d0066208c21a8067004903560b0822900d2029c00c85030a8603c421e820701fa1514001814d000a01941da86b106ea0754446838312c204bc44982b5056631c40198435004a035403380d71132208c36c8806829b029c00c843d00a216ac303813d911e224c1a0888c81e301a428180650452001409583b50b5603c40a682b5027a3d7c102413d912a04f467d4101800a10ac080414d82c234fc002806500d2140c09583b50b5603c408b883e825701a42208065076201340c081610032000c2a2806908821ca40ea815d0c72115413380af1d0503c6206904880d30194002873a80cb08a400c816104d2019403480f1029a0fe40e58d45025636020e5c4430936029c22e414d8032029c28084c081e301a400c80a71b36116c26080f080d301a40a1cd47020b030468e406980ca029c00c83f90c0e150c28384c10886126c19e842906a6111c23583eb045205342b083670e921d646e38b851a8501960e5822900d200640b0826900061514032823108860414078814d0286232446784b1074a3514463845b009a0dd20a6c22900320584134815f1a6604ac73b4143888a110c24d84470452)))) (q (q (ReplayFast.packedGroup 6 0x4dc00680a680c702f4671401988d63d1c2ea400d803e003409b817702ba0344095819100c606bc08c83f10ac20d641cd897315222c543a2874f0d5237dc010817b00f2006451d412b9812091460281198a96249a068c0c102ba00340b8812f0aca057c68c81b11a3e03446908481000503461c381911eee03440a4879a822b361c0cd8d0e822717046ca400d80c60034095815d0ac2044c02080c1048a296468c87090229044e1f885610182044c1cb8d188227030461083c1049212bc08c81130442110c7058f5d13fa1a6c4fd424987821ebc1d4846b0eaa11046ec8f1e825700340958062848b064c1f88561070203241368b1482570fc41224063826e0412006c12f001a018c0ae4081878242da031c2390256018c2f4847d0101091608b806a823b10b420a411783fe047435a8083022e04646fc411d8b0a1c1c3ab811d1bf909062a5834e823b047437d423fa03640ca110c4af023a046408986550ca6412411089f6826f08fc09b8d2c847f04dc11ec0c11a0104de5cb90bf026e08f463880eb184d08f609b8a411a7d08ee3798b0a846f413c3a24233832e031a111c38315290096138846f004904de85f813683571c2406d41218242008209bcb97148204dc0d58c63017e28fc62841ab826e06ac11180eb017e28fc60f4223817e28fc66e41ab9afe03ac61d419586f63e9a0b8c0c117c505b62b08ca0826f04dc80a8fcb08d6111c5c241698ac608ca004c009000d057605f80c1198d053625f84450886126c1e98195035505160c88dfa826f0234097c0c11a35049e0c080b4820f0d3422c80b481d7074c12b40dd808a08540e340a7814e158c03e40a780fa029c07580dd0ace34ec2e28d3c81bb351c03e80a701d603742c085671a790376075807d1a8e041c0ae80a702da03ac696807d0ace0372083c13702d103ae6a58d47014e053403e85411a8e029c696812f01d6249c62a810681d7350c62a80ea820f05b40b840a780fa088c01bc07d0ac601f46968565014e15045c78b8b1a96350c6a28927199a00dc09340a780fa351c0538d2d0aca08dc06a8d4b1a8a05141c0873d020e0d1211bcd2d0aca03ae2aa80ea8363118c00e40eb8326352c6a2814507021bac39e878b068a059c1d380c8814f01f46a38d2d036208dc07580a70ad634ca053c1b1047a34fc2aa85850a7e1d6c38487890f0e37ac0aa85411a8608ec4938d49014e392c66640eb9a7e158c075823d81aa08ee2a089111a8503ae2c281930aaa055409880ea846f04b403e41b18362088e2b38d32836304b469f856307020d640d880d51a96051439e8e75003906c62c283810aaa08d41f8819302aa03ae37480ea82d3159c2b28d36825b15946a240a78a82249c2aa812d040e1bb422380a702d2070c60e8c4f185905a66248c4f18f104b62a089270aaa2fc45f98bd504a204b45c4403784a2064c3638f49006d05762b38d3482ab161429f87090f121e043548199070a00843748b150c3504de1c085550a7e433c3848447162a110423583e70ace0572097c56500f902561e08094824f35242a789270445045611887ba821b045475640d581aa352a03ec15f00f9037e0298b930ced032e15c80ca811f1d64783407d80fa350c11b8d471a5a023c06f8d47025201446a283811a7e394429d8a01021a0fc41b18e610e92111c3ac81550885043629d8d4901262fb407280ea811f351c11b808f01bf326409481b0811f351c11b808f0ab2023c0de8c76811f04a46a2407d9a96350c6a3823700fa023c06f810d0b02353c7e48df30dae049c63e410d8aae351c629853f0e1235141c08b6f162a0f0463889c7184d037e62985571a8e04bc29f87090479023e6a3807d0aae023c0a68d47046e314c0098f87021a043c02081ef1dc615bc2c5891e811f351c11b807d1a5a155c629812f1d8e3534379878900de0434235847d08ee089469f810f011e09ac5238f59031a07f40b48dc3048e352406f90d9026e02045f6407d80fa352a053cc2f038631ea049c1990de21e6c0538092847312d478e407d846e351c03e8d43015e08e40d8cd45036231c41f88fc91caa0f040874239842208e203ecd431a8e01f40de823a847b35145d18cfa8477014406a85570f161d1c3c48d2d021a352409b8d45166203aa03ec2371a8e01f40dec5851a7d01f6037846b1a5a004c69f823903fa155c02880d50c5e3b1c6e186f30d3e06f40e7808f04d601f4652408f811e352211cc0af00de11f400980631eb202cc86b8a53010212ec13f8665047101f65c78b8b00f908e63078652846f035c69942359f4e39843a484470eb23ca2119cdbd0e8e19e48448fb104d607f47048b5d0b6908c62358f9c844703f466640a981521204848844108a63d6c281822281af057c06b40fd817a33ea06bc0d71a8503c66a485c31a99035e11880f101ae351c6c6822f1a9a160407e85c31a9103f62ad80fc846303c406b8d2d045e156c6a3812f00a235140c9838114021bc43cd853f1bda15fc2e48d48845f1204222844107f23d6c39482531eaa14ac00683a08007000c5db407b800601ea0bfc00302fd08a60018de283f3000c84141cb80061be20e1c0031ba506e60018dce809b064c2ad804d1772172c6f840f181e2350a0aac4af0df503c606b8d2d02aa000c0578679176e11e407481ad16b207f40788f90835b) (q (ReplayFast.packedGroup 6 0x17040288d60855b361c2e0877303b502ce00782190ace02ca085c2ad1b0e40b474381db056609ac0c68d7f0702042a156c2b103860abc2c28e87031a156415686e9021d0ab62ac85850f121e042b38d63044a057c6b082ad1ab50ac61588d87180240b474381db04d606341598d7f0706042e08587728567159c0af42b1855e0ac4159815518190ace1578e87031a1614007855d0dd206e408742b19ac6355c5fa855d0b0a159c0fd815f1ab506660088d5d001e066437481b918790abe65a8da50022366c1128da30ace40b4743815f04d606340808d9284d309a46d242ad87023dda040c13b01010aae2ac86e882b7059c0ad816a847708ec756410d83a6043203ec56700f90aa68198c02854b40cc60a40df8b06037a130c26105490a9e687813b18410a960928d828547343c2c18d228543074c71e429d8a9a07c42cc4299801601a214bc38113f23b1214ac38313050a4e3a7875d0e860d820fdc3831405075e1e08b6e80b713bc1e98fd320fa016c0fd81d7048217fc220429188c23a02044d01501123f2a01ec03d1dc5083e0248a4483030604102418b87a6152c0c5820f06ad019e1c28066807b3dbc1ed8f7d12be07bc01e8efa84373d7c4bf41a588c2381410d896d09723e7c812897f1ebe069204cc0430f421cec04c80aa851f02ac146c457043d0a260cb896e80cf019c7d3427b8702260a11ec23d1a5902e602380b903020ed20dfc55b04ad032e0e981be80a707fc700404b8a9a02740ba81e90095004e15d821101950046009801116e2014a08ac11519e507064e48442836317146da4179817e029a054c1931be1014e009807b00a615940548d071a1e156c0bc8d211a461714009808d1a3a16142b2841119f60ad425882891b8505e6057800d0a9a3402092c5850b06369a054c6bd011a098c02980130822159404680cf02f206c40088585015208c409241b19aee34cc6b98c571af2155c2c2827b1d8e0ad425887930d3e06c20bcc6bd011a050413181c100260044208858501aa04962af82710f1e3b1c3da8df7024a05e20e0c00d0aca02bc06081c08513340c3df40fb895e0eb2029c2890ada004c0088411205a014c10c80fb0b690a265e08012850f0f04527427b8aae1e3a134c5c51b4d004e13d8012845f08bc6a342638182351a117c0c11a1506be0d78ce28027004c04680a7011a04120dac46302d104ce2a98926823f05cc0da8174810b36cc2e18db680ab1704117403783d208040429042802709ec0098055001a340400980550746030401b41158b8633da06bc2690b82098a054c56500a101562b280510aca01541d180a880ab004c0bb80550d0a32bc6588c83032604cc6fb819b18c1015600981770746015468080c101ad0156118805500ff160411340558326156c1d1853f1d8e04c437b86d50eb61bcc6fb81fd02ce04547be81cd038a0ac4053810f044e293c25880551b8e01fc08f42819b0a170c6c4427d9ac2170c6b242699a56170c69342638b8a34a2117c5c519e9059605f8cd88253054469e40a9815208ba009c26302ca03f41298129002636e406ac6bd0b820354037c0c11a3d004e2b6806f08ee08e423e833d04d204a435e85570f1636e47b4856d00de04a435e846b00260e8c05380c104fa347a134c58508ba09a421b8533019d09fe66880bd1a0109f6134837b1df905960b2826284a70574666416584a6059213ccd190182350a13bc0c11a990596094856d0746029c0608d231a4216042e284b10aae1e346f38dc90eb2380c1f5816500d60ad40d8424d849a337a13acd9704e717146cc426d844a3652134cf9b1fe611dc22e42678a9a072a131c5651ed2098a132c9270129098e1d181c98032341a089c1131b2d014e05780530bd2072433b42618b0a16046c442538ada3da20b2c3a302ca0fac6e380a6846308c42e185c11b5908c66d485c51b5507ae0f58cc4841f114c107410788a6041a0aac55902a9016e1e9805a84530aa4487414d8a9605320e4c453172503f605f80fc838315446964027804e2df2006c163001906c62c181c082f3159433741698aa207220b2c0130aca03dc07d900e82a30304686413d8e0a074c087412198c202f462840e99a4202f467340df82763b1a04acd07017a335a03cc197070e006c0908150809f30ec0e18c04809b03a40e5400d801a04dc00cc0c1014d003609b80a7026e3474027800d0032343c2c280791842070c5f1815d009a046468c404d870a064c0d881791a3e1d140268a5b07ce09ac8698d2080f334742c281930ac22cdc03c86e90dd605a40d88d210b82347a00cc04f0ac2003402280951842070c5f1801901b6346438480df02b902560068045026e347402780b102ba1d3c3a18009012a2f8c68c80df84620f9a06cc0bf183d01e605f8b370de2395c6f586eb03261584671813d0b0a05a466f878919ce059403c404f84a6003468d8011032615940278eeb0822127423e80df1a32098468780d904523082130c21520f62dd476d425d987a070c603425783261ba2129c1371a3909460768d96849f02f45f1424d817a3462124cce1017a346a031c0631a3903662c280d8848b36f46f5834280f3170467240198ac2036c03c8e57003108866238da2835f30fc7258da283571c2472b8019049904ae1238f790df9034608280a680f315840d5824c801b) (ReplayFast.packedGroup 6 0x6d40148007214202740fb825902ee01e2003c00703f630240eb8bbc800f006c023800702ee06d401480ab1bca08c2055c1190036011c008853f052a25d454a405f8a42176c1e683d70156115c10d40399bfe3a940c381f51c8d006e2a6801b007240c406a403982ee06d400d8029023e17640f480751fee090c102401b8022046400d80390ac2364201cc01b005204640bb8d7f1b32329c0a98583007203e46ca401b8ab60044014812f003607546038da11952065c2c1805e803704bc0bb81b50052006c5e48cb118d6038a00dc177036a00a40ff801b1bae160c09f8c0e8037006c076412f82ee06d40088029023236046008c9d050236144b981970512098401381cb1872361c0f68232825b36742e18da081f3170c6eb40ed9816170c60740d584b208a40b940b59b5632b40298d4880fb16141e08697075901e67c081b280bf07fc34c40298a9a00a200dc07d003500a603c8177005203b406a40298472118c6ff8e6704be061c0b480e105d604d402f80291d1101e62a68011015e01e4097812c813f00446c0407980f212fc80a846b1f96115c2238239013e02d41dd8ed70e35027e08c827880f3153409e8011023201e42ec80f91b22366c61e83c1021a32a404f8c07047e08ca07cc23900f217640f28135030e068c0a1810d038a0fc465680ed013e0e040188caf01f22f220e2c5d90472079409a818701da027c3118c4118862ef41c1829301f31abc07c41a380f2176400881191b2630ec0868ca7013e30144bb81970389061e23181d8813f079404f81df04120aec84c410d808a00b203cc011023208740868d911b3616143c5853f03461aac6de87911cae1d6c110807904b904360bb80ed043e043410b821d021a02bc2c28ec70d3e39c458e8f6708d60eec1f58441088a115c25d85bb0b32061c0e686451d2d08861e08f210649085e0768da31b4a04e468e40f99092065c22380f9004504fe0cb87b9027d043610e817701da087c08c82511b2a364c2c2878b0f62043410b8ed2843b00446c0817701da087c10e8d851b0e04e4687421f88c622b412f85eb02d23af47f0421d823235fa10bc2711a31081611481b283bf07940ef809f0589080e09b800d1abd07862a580ec834b06946c141c5814208dc58a41a59bae32aa0d1cdd7195104561dd8e3d193e190204bcd9d1b52025c605405580aa0452072c0e5002502ce059801280db01b400941998a960f8c233835682e316146ab415d87e2379a0adc563015e056c10f8531079608120adc453069a081208ec4091ddd042e2b1815e811f115c4bf407d9bee00c2038c559070208d2009c013047900c63a1874f052d004e8098071002604ec0ad807d018208940188d1d07e2347c0cc8f66806301fc68e4013827615640188071002604ec03e822502b603041c08a0101be14fc04783eb07e2013411040df80fa030403585851a39004e2b380af001636fc10880f70026068c085811d038901c609d85590276159c018822502b60a64044800b00e2057469f8c271a9a03c406f415d82b604ec2b38031044a0a64044800b00e2030415182a7044e1d3468f408f870239847d384470e92110c0478d1c82b70acc13c406f81e20664037415781fa094a086c46f1a31041e6228583187103ee6d185c31b4d03be0e582308127093c5ed4033915a03bc7524031844a04ec049807d17da00c40198d4301f6353407885830ab207ea082c7a1051e1cea07dd0bf202a309c235810c8067024c6a4813b00fa00c40838d4d043a152c1e981cb0522309c6a58ccd1c96157401940e38b0607ea049c225003e038c018813b056603040b8810507e2161468f8279070615647b38a010125038e00f80310276038c06080fb217e010c68f8d190332089c2c1820281f700c407181710182346408781d31986078475640e3817e00c410e80e303a604ec0a683d30522056c6728ce91bd6156407f40e3983e016e1e98290806304ec0188bed1a7e01f402d8d430092069202dc05b00f900c600f822502ae01ac09d80e3018234745f180fb04f20e0c113815d096216046ed8031021d03ee0608d1d17c6084468f835904f2085c33c8b5902ba403c11c80fa842f0fc414986f307060fc435e855d140239843cd894e83db3b547bb415780d6012409d817102ae09e40d2d011039a08ea0ccc5c3044d055e1ac81a502b9016e520804900b5038e2b38f928063010401881ef1dc6038c0ab413d8aaa02ba01eca5f0a9200f209dc011024b04bc6a2410783b612fc0838fca823b07b4125410b8022085c70b8a4b202e047207dcb77202e174a040c5850ad60202072c0b3021603946f98d0f196a0062072c0b3001e0494072813d1d0e06340dc810f0b0a15ac04085851b3208946ca85c305550206040813b088e1d7407d8442827b03940928585001e356c0dc8c330782089413e8b6e824b003c7438cb5031a04946d38d5f037230fc28a82b5014d042e2b5821901da2d6433c85b5000611e40d640e5816615ac0af40b39be60abc00880b31aba36046cf85851d0e076c0c680e5002e09742ab86e90b82100a072c1db002202cc6cf8c07080617042ab82af002202cc6c08585033102ce08582ad0166070c085853d055e0e8c2b38e8703b6063405382b102be04f408781d301ca1acc3ad826d07823d3c1d6426d9b2e170413642b19ac6))) (q (q (ReplayFast.packedGroup 6 0x13c001804d0ace014c059404d809e000c60c85670506004c0368051015e40b47438c13182e152c135818d02023042001c2830ad6004c00880af01ca3234001804d205a3a1c33c8479035a01cc0ac40538a9a0622027cee7009e1614117404f9dce160c0278d3d17d6014c0c58d3480a702340448d36809f3b9c2c1804f00a6016c79f405380a62ffc0c58d7c80a705340b2404f809e3b9c044858302a1013e0468d7080871d0452c40338b0235e2017c40d04a9009e008801a803f2f9c0608bee80370494013856118ee00bc00d810d003e003404c8c550182316a00fc0430036158400380a70182013c00f80331a39013e05f812100b2338a021c02f00360434066800d008622b475284ff03863cb42604043801a07e411685c501d100be013810d003600bc0ab88ad1d4a12e4021810f009e03ac00f404f81d631c2021c00d008e002408781d30086013c607404383a6011c00485c50086352c6068e3d03561c2a021c479010900fe0fc8268805f00bc75284af0186171c01f80430285013e0d583208087074c6ed807d04b6052c1bf84d1059a04440be844c807f003462285c503f2310a017c02f001a33a42e281f919cd00be0b78b370de2395c3ad80bd0442347200dc10d0ac2009c033802f0036010c13d401b8ac200fc3c68dc9001a06dc030801b03a63c0c658805518e100fe0238561001a002414a8c0f18162ef40e9805517d900be013810d001a1584033853f0f1237ac017804f00ba369c0298cab007e002402b8c0880a715843c68dc900a6351a02ec027021a019c017804f0ac21e347018dc9001a06dc00380a700b2024c0308cb100ba028c25882b50229024e013810d005e158403387891bd614fc02780570386302c2b087890f0237ac85690ce810739b46f6404f8ac21e346e4800d009e369c61f81d31c7a351a027c0c30106013c087402f804e1584033853f1cae00bc6718bbf1b4500be0138067021a00bc2b0878b1b7a1e346e48093024207fc6fe809d04dd024e0138561038607ec08685610f1237ac48a8dec805f15843c48deb035e00bc041c5610f1636f43c68dc90a7e1d6c35c870903fe3c0c1f8815d162a0eac6fe826f03c6295c0e881cf0106131c278837f06fa0bcc1458b6716ca1cda017c5610f1237ac29f86b3012600bc02740938ac21e246f58007050a37b2033c10d001a01ba02cc3f1022d015e0c8838302920c6a027c5610f1237ac3c68dc90a7e1d6c35981d30dd237041e0805700b20eb40658f0d02d6063c1f680a50222132c16986db024500be0e983c100b203140b54027805e013c6538007047a0034098802704e603c2027c04f00ce001c098823c80cf001c11e800d09de152c077404f805e0464090402f80ce00bc2ad84ef1b22013c0038d5b001a09d406682571875013e0038d5b001a09d46c980071ab6024c0aa804e8127001c0df8d5a810b011c05c84b3017500be03380070ab600bc6cb81131ab63b1c6fb869f010a013c0c8819b1a3102160038d5b001a06dc0a780ca805f019c017817f010a02dc08c8007026e024a017c067010a00341188119000e00bc0e180a7037e0362017c067010a0034118855b1d8e1bcc3c581190152025c4fa802e812708c42ad809303221ba40b74085800e046413f4039810a00e40d8406781fe019c07c824d1d4a22b425c84b308f202e207fc067008e002403380470236041403380f9000e04dc6c88d991ab636546028cdf0ac203fc0c8831c8237019c07c8007026e04346c88027180a30ec2b08160821b001c11e40f9808e056a033c00700ce00340f08d5a80cf158c07c81f902be070c0338d931b22009c0aa8c0481f3158c00381f902be043c6ad8027037d019e0038d671ad235ac5fb855b0b86019a07ac051097e345c304901481e307e46cb40ed878239545b783f101c7160465840d787820fc452640b587e611d2055c4b9023902762c2878b0d6a057476583f10106046c07a8cfa811f072c673407f858a16f414e40679d8e019c3c440798a9a01e201cc5c7007101e616281f1034d01562c182b50b86371201cc5c1010900a602a80bd01ad001e0ab855b000d009e6cc85c31b29001e08c82790a9a001a00dcc451836014c6134007800e004401480390386006c100802700f231ac07d812d05020fc408b80f080f300a400380390402009c13081c3002201e401480070072080401382610036070c763878b0d3e1d1c03090a1031a069459881cb0702023a013c0270071018605a8d84807300e40148cbf00de018404e802900fe050a04ec029007232fc03080ab0f161e440148cbf03d201d40ba818d1fee16dc0e58f530d79018603080398022049401c802900de0274014800702fe098463b40ab9b56368c62082871a91027601c802900de027401c802903960a8c055858304ed02ae6c281391b0d02760678dd72025023e52d8cae80f332a46eb8d8080bf040c296808e8037097c04e40078ab6006c0868007003600a4130802700bd001e00d810d002200a408c8177036a001c6bf8d91180a36646ca85c300f2150407f8ec700cf1e2c3c08df70e8e019a03cc11902ee06d40038d95005236642e18d19180a00446c8878b0e8e072c6cb89732151001e2a68177036a004401480071b3a301c6d08d1b0b863b1c6fb81cb1b3e065c0cd400782ee06d401480ef02ee) (ReplayFast.packedGroup 6 0xa2011c017004a015c2778274802f04ec023801709de364c002804b002e0094006803e802f011c012804b001a03ec02680210de6005c3c8813b1b46064c1c0808300450136012804b001a011c6d38da31b26046467181930085012e02e8024803f007c01240478ab60092018c0310049007e00f8245002d010e2e1804280670fc40194025804a34cc012802a80870c7400f40418022346a00dc0070036355a007c00f002500f61598133000e025201dc133012900de0008d70804f158401b40018002009a00dc001003500de000815c80670004038402f800231ca016c0010d39008e00090ce80430004763401f80021e2200ec05b0129005e000878a802b12fc02a89bc800b000463b4003834205ca000c011000200546b880250002000c2c2809e8003000c2c28015003e00140608d310002005c1c18003003a0e9c1a2873d0d5614e43a38365000a039c011818d0ace3a1c7b48012800b005c0008383000600741d383450e7a1e441f5801f06b216141d180150a72341400285671d0e08640c68f330b61007600f8001002e0e0c0018585002a14e41b6873f088e1d146f5878100423224682801d0ace34547b4894f19fd008600f80c1037a000a00fc01f00a6000c1d180150391007e00f81e90402005c0018581074600540008539004a037461b80d7005d007e0f482010a9a005c19f800307460054012809503ca03541049099039608e415d805900fe16f41f480370b2e14ac0254017802e03941418017802a005c684811903d5005e00a8f1b0a96005413240038042007c00b82830005005e02680171a7e005c03540218042007c00b80de804315340ed801f803e0054699401f802a00aa00bc021003e005c012c05303d215340ba804f00a61c340ce83cf01ed007e01d801f009200540168cfc804300540b180531a0e058c029801f802a050200bcd73002b005c0608015000e029a00bc0170b0204340068d22802f005468e8263002b00040868539002a012406d801f0446005c68c80010a720054024810d01b6007c3848fd307d60e141b14017803e00540248001021a064407e80170a9604647e983eb004a023a00bc001021a064400a80490a72036c00f82230d5a023400b809b007a329c61d80a112e6008200fc08d003e092408c8d90803f00540008017013600f408685390092036c356808d0322007c63280c71845007e00a8001002e026c01e8049021a14e406d86ad011a06440608c75018e30a200ac08d021a003407e8015019e160c00f8e57006633c465c852102320eec0218db08067033c00f8583021a00340008539045a010411180470065007e000810d032214e400f4041821a0034067858300a100560bb8001002e023403b8015021a003406781ff008201a40e9810680bb001c6af404f84224262025c0910b6500ce2c18001032214e41c1820b03fe00cc09581448087000400b82a90b060a92020c0010a723e2a01dc03b00a500ce0ff817a805f32542c08c9a803f1bc437e8f0d037605ea001cb9700250006000801f0b02000c0088da08007007c00180330b020104016823d0002010c0178d990a7229641c0843e805f000c020802d005e0004071801e8087007c2c08001009d00ce000804b0066007e021804b003e35ca021c007005e08f4020801f000601740e381fd00222ebc5d68cab1b363e4437e86f50e1237ac3c0805f032614e4649838102ce0324021871b091213342be83f307de1e0c3d48fda80bb007c003800303de0734017823d008200445d78bad1956366c61f805d00bf364c08c806280bb02c43ce8a590e1233040c985390702324c737871b0afe0d8c24484cd078617d407980b4806302c40184041803e01042c0805d01a10106020801f0002369a020c01f0006017405380450082000429e8011188a368402f81190455017e0768d9880bb001c02580010066007c003822f0097007c000800300a61c346f982110fba03dc84c82c10095007e00f803d000500ee02487dc803f000c024801f0fba014a00fc01f17fa000c05580490302007c02f8094803f000c00f820f04f1007e0018049000e08f40b68003000e007c046823d009202ac0c0805d0a62040c22b828d01c2091c68d803b1b3d01760468248803f001c00180ab047a012452c87090302007c0b68c051fa601741f5819480bb0f4c2298240803f023400f402f80060114000802f0b020024607402f8006085401780dd039a011403d80531abe35cc6cd8d1d0326330405882710e9e1e746d2856300ba0e040858d9280bb14e4043402f8006000402e907b042a10340f9802e80bb026c0014001800229040014057800e04da000c05d00ae000c00081a900e9017602b800300ba07a484c82090cce3a2c2d18f6880bb000c02b82b9057601e4000c0570002001c5fe400180ae000c0ce800100ba0164106405d8002000c02b8331033e159c8088211030a079c14d829f0426055a000c00300ae000402e819f1b7d01760018057033a016484c82110005016615c81dc80af015c006823c80af000c02981c880ab07042218445147202b2029cdf30025000e001800700a600340b88003000e080c029c04d019d01460268d8b009f0464116404d8b06089a001c003009e013465a8012809b0a0c0274003809e000c2c28c01002201342c280e51b0101362b380528007)) (q (ReplayFast.packedGroup 4 0x362466e8c011b0a0644021400d8566005a001c013000e0034007800301c9004e006800f01ca055c00383e50a9611840cc8e1306aa04244bf400f801a00441418d5c80070f94001400d821a00ec6a84007800e152c493801304fe001c2a5800f001a0992009c03d000d003e1598007801e0a0c0078007028d003e11e8013001e0054006802b001a004469b80a71a7633e47e5846f00c90056006800f039212fc80a80f5002a19b423c8239024d004e007800d1add003e00480110026003c5cb80e51b3636446c08d5d03720062005c281000235e42e18d748007154c2778b630ad604cc10381a1001639cc00189290116034c5978035030500660b18011002e30f400780810165005e0048011006e3602004c009002e13bc00f40178012009c6ca801900520094011800d002e011c0fc82750059009e01480190066005a00cc019001200940148023001a011c65684ef194e07e462c80048033011400480290032008c68f84ef0062346200fc0191a3d00260128007002e0e8c05380230052006400680471a46170c258802718c2011400f800917c500a60208019804a001c00b83a30031008e0868024802f0094003823d002e01240118025008e02c401040238046009400b805700dd008e0fc8017009204ec0188017004a015c01180390232) (ReplayFast.packedGroup 3 0x4ec00080110012006c005800d1aee15740018d6f000e0012006c0010022002400d800b04ce3542003c0010022002400d800b1aa2153400381cb18ad002e14180e48003002c000800d000600246bf856100090036003800918de07e4140400b8ab2058c07280070012003462b81f900150036001816301ca00146b7400380120acc00a8d6d0566001c00a812909de35d42e18003001e062c6b9800d02c6152c009802f0042324434f81c3186a0a84053401580020464007818b0006058c004817919b9003e159800309de001c004800d0016003c5fe8d6d003a05546b940138566152c2ae81cb1aed003e08c85610002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24741 : (runProg 6 (evenMask 217) (s24741,get4 s24741 0) p24741).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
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
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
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
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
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
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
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
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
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
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1637 := (m.upC 31 0 [27, 15] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
  have Z1640 := (m.upC 31 0 [23, 63] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1650 := (m.upC 31 1 [29, 15] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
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
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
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
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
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
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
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
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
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
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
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
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2464 := (m.upC 47 0 [45, 15] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [39, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2904 := (m.upC 56 0 [58, 60, 48] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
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
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3107 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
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
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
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
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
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
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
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
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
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
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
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
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5973 := (m.poolC false [3, 17] [15] 0 0 (by decide))
  have Z5977 := (m.poolC false [3, 18] [15] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [63] 0 0 (by decide))
  have Z6037 := (m.poolC false [5, 10] [15] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 12] [15] 0 0 (by decide))
  have Z6057 := (m.poolC false [5, 24] [15] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 24] [63] 0 0 (by decide))
  have Z6061 := (m.poolC false [5, 33] [15] 0 0 (by decide))
  have Z6097 := (m.poolC false [5, 60] [15] 0 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6113 := (m.poolC false [6, 17] [15] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6129 := (m.poolC false [6, 33] [15] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6237 := (m.poolC false [10, 17] [15] 0 0 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6253 := (m.poolC false [10, 33] [15] 0 0 (by decide))
  have Z6257 := (m.poolC false [10, 34] [15] 0 0 (by decide))
  have Z6261 := (m.poolC false [10, 36] [15] 0 0 (by decide))
  have Z6293 := (m.poolC false [12, 17] [15] 0 0 (by decide))
  have Z6305 := (m.poolC false [12, 24] [15] 0 0 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6307 := (m.poolC false [12, 24] [63] 0 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6309 := (m.poolC false [12, 33] [15] 0 0 (by decide))
  have Z6313 := (m.poolC false [12, 34] [15] 0 0 (by decide))
  have Z6317 := (m.poolC false [12, 36] [15] 0 0 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6363 := (m.poolC false [17, 33] [63] 0 0 (by decide))
  have Z6389 := (m.poolC false [17, 57] [15] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 33] [15] 0 0 (by decide))
  have Z6437 := (m.poolC false [18, 57] [15] 0 0 (by decide))
  have Z6449 := (m.poolC false [20, 24] [15] 0 0 (by decide))
  have Z6493 := (m.poolC false [24, 33] [15] 0 0 (by decide))
  have Z6497 := (m.poolC false [24, 34] [15] 0 0 (by decide))
  have Z6499 := (m.poolC false [24, 34] [63] 0 0 (by decide))
  have Z6501 := (m.poolC false [24, 36] [15] 0 0 (by decide))
  have Z6503 := (m.poolC false [24, 36] [63] 0 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [63] 0 0 (by decide))
  have Z6561 := (m.poolC false [33, 58] [15] 0 0 (by decide))
  have Z6617 := (m.poolC false [36, 57] [15] 0 0 (by decide))
  have Z6625 := (m.poolC false [36, 60] [15] 0 0 (by decide))
  have Z6705 := (m.poolC false [57, 60] [15] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  intro h9 h25 h50 h52 h66 h75 h77 h89 h105 h116 h118 h119 h121
  have u9 := posOk (f:=f) (i:=9) ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mpr h9)
  have u25 := negOk (f:=f) (i:=25) (fun eq => h25 ((cell (p:=z) (x:=24) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u121 := negOk (f:=f) (i:=121) (fun eq => h121 ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u9 (R u1 Z5 1) 9)
  have u3 := (R u9 (R u1 Z9 1) 9)
  have u5 := (R u9 (R u1 Z12 1) 9)
  have u17 := (R u9 (R u1 Z15 1) 9)
  have u33 := (R u9 (R u1 Z16 1) 9)
  have u73 := (R u9 Z406 9)
  have u32 := Z1625
  have u96 := Z1626
  have u41 := (R u105 Z2083 105)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u117 := (R u119 (R u118 (R u113 Z2708 113) 118) 119)
  have u54 := (R u118 Z2734 118)
  have u55 := (R u119 Z2787 119)
  have u97 := (R u113 (R u105 (R u65 Z1705 65) 105) 113)
  have good : Claims4 f s24741 := ⟨⟨⟨⟨⟨⟨(R u65 Z24 65),Z4054,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1172 u55 55),Z5069,(R Z1172 u55 55),(R Z1172 u55 55)⟩,⟨(R u119 Z2013 119),(R (R Z6818 u25 25) u89 89),(R u119 Z2013 119),(R u119 Z2013 119)⟩,Z3030⟩,⟨⟨(R (R Z321 u3 3) u5 5),Z4346,(R (R Z321 u3 3) u5 5),(R (R Z321 u3 3) u5 5)⟩,⟨(R (R Z1410 u75 75) u89 89),Z5344,(R (R Z1410 u75 75) u89 89),(R (R Z1410 u75 75) u89 89)⟩,⟨(R u105 Z2229 105),Z7083,(R u105 Z2229 105),(R u105 Z2229 105)⟩,(R u119 Z3252 119)⟩,⟨⟨Z605,Z4690,Z605,Z605⟩,⟨(R u32 Z1580 32),Z5559,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2429 112),(R (R (R Z7309 u25 25) u75 75) u89 89),(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3510⟩,⟨⟨Z967,Z4934,Z967,Z967⟩,⟨(R u52 Z1821 52),(R (R (R Z6252 u25 25) u75 75) u89 89),(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨(R u49 Z2698 49),(R (R Z7634 u25 25) u89 89),(R u49 Z2698 49),(R u49 Z2698 49)⟩,Z3761⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z4130,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨(R u32 Z1203 32),Z5119,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u48 Z2044 48),(R (R (R Z6921 u25 25) u75 75) u89 89),(R u48 Z2044 48),(R u48 Z2044 48)⟩,Z3088⟩,⟨⟨Z354,Z4434,Z354,Z354⟩,⟨(R u96 Z1446 96),Z5389,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u112 Z2275 112),Z7110,(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3333⟩,⟨⟨Z671,Z4744,Z671,Z671⟩,⟨(R u32 Z1637 32),Z5617,(R u32 Z1637 32),(R u32 Z1637 32)⟩,⟨(R u48 Z2467 48),(R (R (R Z7351 u25 25) u75 75) u89 89),(R u48 Z2467 48),(R u48 Z2467 48)⟩,Z3564⟩,⟨⟨Z1018,Z4956,Z1018,Z1018⟩,⟨(R Z1870 u116 116),Z6409,(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨(R u119 Z2819 119),(R (R Z7704 u25 25) u89 89),(R u119 Z2819 119),(R u119 Z2819 119)⟩,Z3827⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4202,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u96 Z1244 96),Z5213,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R (R u105 (R (R Z2133 u73 73) u97 97) 105) u121 121),(R (R Z6989 u25 25) u89 89),(R (R u105 (R (R Z2133 u73 73) u97 97) 105) u121 121),(R (R u105 (R (R Z2133 u73 73) u97 97) 105) u121 121)⟩,Z3130⟩,⟨⟨(R u9 (R u1 Z417 1) 9),Z4506,(R u9 (R u1 Z417 1) 9),(R u9 (R u1 Z417 1) 9)⟩,⟨(R (R Z1515 u77 77) u89 89),Z5434,(R (R Z1515 u77 77) u89 89),(R (R Z1515 u77 77) u89 89)⟩,⟨(R Z2345 u77 77),Z7170,(R Z2345 u77 77),(R Z2345 u77 77)⟩,Z3395⟩,⟨⟨Z749,Z4777,Z749,Z749⟩,⟨Z1723,Z5737,Z1723,Z1723⟩,⟨(R u113 Z2506 113),(R Z7433 u77 77),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3639⟩,⟨⟨(R (R Z1068 u5 5) u17 17),Z4982,(R (R Z1068 u5 5) u17 17),(R (R Z1068 u5 5) u17 17)⟩,⟨Z1931,(R Z6733 u77 77),Z1931,Z1931⟩,(R u49 Z2895 49),Z3870⟩⟩,⟨⟨⟨Z282,Z4270,Z282,Z282⟩,⟨(R Z1354 u89 89),Z5292,(R Z1354 u89 89),(R Z1354 u89 89)⟩,⟨(R u105 Z2171 105),(R (R (R Z7057 u25 25) u75 75) u89 89),(R u105 Z2171 105),(R u105 Z2171 105)⟩,(R u118 Z3189 118)⟩,⟨⟨(R (R Z509 u66 66) u73 73),Z4582,(R (R Z509 u66 66) u73 73),(R (R Z509 u66 66) u73 73)⟩,⟨(R u96 Z1548 96),Z5488,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2385 112),(R (R Z7239 u25 25) u89 89),(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3460⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4904,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R (R Z1787 u3 3) u33 33),(R Z6037 u75 75),(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨(R u49 Z2591 49),(R (R Z7519 u25 25) u89 89),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3674⟩,⟨⟨Z1124,Z5023,Z1124,Z1124⟩,⟨(R u118 Z1966 118),(R Z6766 u75 75),(R u118 Z1966 118),(R u118 Z1966 118)⟩,Z2988,Z3978⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z4070,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u119 Z1178 119),Z5079,(R u119 Z1178 119),(R u119 Z1178 119)⟩,⟨(R u119 Z2017 119),(R (R Z6831 u25 25) u89 89),(R u119 Z2017 119),(R u119 Z2017 119)⟩,Z3042⟩,⟨⟨Z330,Z4374,Z330,Z330⟩,⟨(R u32 Z1414 32),Z5354,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u48 Z2243 48),Z7092,(R u48 Z2243 48),(R u48 Z2243 48)⟩,(R u48 (R u32 Z3274 32) 48)⟩,⟨⟨(R Z616 u75 75),Z4722,(R Z616 u75 75),(R Z616 u75 75)⟩,⟨(R u96 Z1600 96),Z5591,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2433 112),(R Z7322 u75 75),(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3521⟩,⟨⟨Z986,Z4938,Z986,Z986⟩,⟨(R u52 Z1837 52),(R Z6293 u77 77),(R u52 Z1837 52),(R u52 Z1837 52)⟩,⟨(R u118 Z2772 118),(R (R Z7642 u25 25) u89 89),(R u118 Z2772 118),(R u118 Z2772 118)⟩,Z3765⟩⟩,⟨⟨⟨Z175,Z4146,Z175,Z175⟩,⟨(R u32 Z1215 32),Z5131,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u112 Z2058 112),(R Z6937 u77 77),(R u112 Z2058 112),(R u112 Z2058 112)⟩,Z3101⟩,⟨⟨Z380,Z4450,Z380,Z380⟩,⟨(R u96 Z1456 96),Z5398,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u112 Z2285 112),(R (R Z7119 u25 25) u89 89),(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3351⟩,⟨⟨Z714,Z4748,Z714,Z714⟩,⟨(R u32 Z1642 32),Z5625,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2473 112),(R Z7396 u75 75),(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3591⟩,⟨⟨Z1029,Z4960,Z1029,Z1029⟩,⟨(R (R Z1893 u5 5) u33 33),(R (R Z6497 u25 25) u89 89),(R (R Z1893 u5 5) u33 33),(R (R Z1893 u5 5) u33 33)⟩,⟨(R u119 Z2823 119),(R (R Z7730 u25 25) u89 89),(R u119 Z2823 119),(R u119 Z2823 119)⟩,Z3831⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4218,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1321,Z5228,Z1321,Z1321⟩,⟨Z2153,(R Z7038 u77 77),Z2153,Z2153⟩,Z3141⟩,⟨⟨(R u9 Z469 9),Z4522,(R u9 Z469 9),(R u9 Z469 9)⟩,⟨(R u32 Z1520 32),Z5455,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u48 Z2351 48),(R Z7187 u75 75),(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3432⟩,⟨⟨(R Z774 u77 77),Z4816,(R Z774 u77 77),(R Z774 u77 77)⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z5768,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u118 (R u113 Z2553 113) 118),(R (R (R Z7441 u25 25) u77 77) u89 89),(R u118 (R u113 Z2553 113) 118),(R u118 (R u113 Z2553 113) 118)⟩,Z3645⟩,⟨⟨(R Z1093 u117 117),Z4988,(R Z1093 u117 117),(R Z1093 u117 117)⟩,⟨(R Z1950 u54 54),(R (R Z6737 u25 25) u89 89),(R Z1950 u54 54),(R Z1950 u54 54)⟩,Z2950,Z3876⟩⟩,⟨⟨⟨Z289,Z4286,Z289,Z289⟩,⟨(R Z1358 u89 89),Z5319,(R Z1358 u89 89),(R Z1358 u89 89)⟩,⟨Z2188,(R Z7066 u75 75),Z2188,Z2188⟩,(R u118 Z3201 118)⟩,⟨⟨Z518,Z4622,Z518,Z518⟩,⟨(R u96 Z1558 96),Z5511,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2389 112),(R (R Z7247 u25 25) u89 89),(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3488⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z4915,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨Z1796,Z6061,Z1796,Z1796⟩,⟨(R u113 Z2615 113),Z7528,(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3688⟩,⟨⟨(R u118 Z1128 118),Z5035,(R u118 Z1128 118),(R u118 Z1128 118)⟩,⟨Z1972,(R Z6777 u75 75),Z1972,Z1972⟩,(R Z2995 u121 121),Z3994⟩⟩⟩,⟨⟨⟨⟨(R u65 Z127 65),Z4094,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u119 Z1187 119),Z5095,(R u119 Z1187 119),(R u119 Z1187 119)⟩,⟨(R u119 Z2022 119),Z6840,(R u119 Z2022 119),(R u119 Z2022 119)⟩,(R Z3049 u121 121)⟩,⟨⟨Z340,Z4390,Z340,Z340⟩,⟨(R u32 Z1424 32),Z5374,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u48 Z2254 48),(R (R Z7096 u25 25) u89 89),(R u48 Z2254 48),(R u48 Z2254 48)⟩,(R u112 (R u96 Z3300 96) 112)⟩,⟨⟨(R u9 Z624 9),Z4735,(R u9 Z624 9),(R u9 Z624 9)⟩,⟨(R u96 Z1604 96),Z5600,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2437 112),(R Z7334 u75 75),(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3528⟩,⟨⟨Z992,Z4943,Z992,Z992⟩,⟨Z1848,(R (R (R Z6308 u25 25) u77 77) u89 89),Z1848,Z1848⟩,⟨(R u118 Z2776 118),(R (R Z7688 u25 25) u89 89),(R u118 Z2776 118),(R u118 Z2776 118)⟩,Z3773⟩⟩,⟨⟨⟨Z186,Z4162,Z186,Z186⟩,⟨(R u32 Z1221 32),Z5166,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u112 Z2067 112),(R Z6945 u77 77),(R u112 Z2067 112),(R u112 Z2067 112)⟩,Z3107⟩,⟨⟨Z391,Z4470,Z391,Z391⟩,⟨Z1466,Z5416,Z1466,Z1466⟩,⟨Z2315,(R (R Z7127 u25 25) u89 89),Z2315,Z2315⟩,Z3372⟩,⟨⟨(R Z719 u77 77),Z4762,(R Z719 u77 77),(R Z719 u77 77)⟩,⟨(R u96 Z1648 96),Z5635,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2481 112),(R Z7411 u77 77),(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3616⟩,⟨⟨(R Z1039 u116 116),Z4968,(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨Z1899,Z6533,Z1899,Z1899⟩,⟨(R u119 (R Z2836 u117 117) 119),Z7740,(R u119 (R Z2836 u117 117) 119),(R u119 (R Z2836 u117 117) 119)⟩,Z3852⟩⟩,⟨⟨⟨Z262,Z4238,Z262,Z262⟩,⟨Z1327,Z5238,Z1327,Z1327⟩,⟨Z2162,(R (R Z7042 u25 25) u89 89),Z2162,Z2162⟩,(R Z3154 u121 121)⟩,⟨⟨Z478,Z4538,Z478,Z478⟩,⟨(R u32 Z1530 32),Z5465,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u48 Z2361 48),(R (R Z7204 u25 25) u89 89),(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3437⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4857,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R (R Z1760 u66 66) u97 97),Z5822,(R (R Z1760 u66 66) u97 97),(R (R Z1760 u66 66) u97 97)⟩,⟨(R u113 Z2557 113),(R (R Z7490 u25 25) u89 89),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3654⟩,⟨⟨Z1100,Z4995,Z1100,Z1100⟩,⟨Z1955,Z6745,Z1955,Z1955⟩,Z2962,Z3880⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4302,(R Z296 u66 66),(R Z296 u66 66)⟩,⟨Z1380,Z5330,Z1380,Z1380⟩,⟨(R Z2210 u41 41),(R (R (R Z7071 u25 25) u77 77) u89 89),(R Z2210 u41 41),(R Z2210 u41 41)⟩,(R Z3233 u55 55)⟩,⟨⟨(R u9 Z525 9),Z4646,(R u9 Z525 9),(R u9 Z525 9)⟩,⟨Z1572,Z5520,Z1572,Z1572⟩,⟨(R u48 Z2405 48),Z7264,(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3495⟩,⟨⟨(R Z932 u66 66),Z4924,(R Z932 u66 66),(R Z932 u66 66)⟩,⟨(R Z1812 u97 97),Z6113,(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨(R u52 Z2645 52),(R (R Z7579 u25 25) u89 89),(R u52 Z2645 52),(R u52 Z2645 52)⟩,Z3713⟩,⟨⟨(R u118 Z1134 118),Z5046,(R u118 Z1134 118),(R u118 Z1134 118)⟩,⟨Z1990,(R Z6790 u77 77),Z1990,Z1990⟩,Z3005,Z4010⟩⟩⟩,⟨⟨⟨⟨Z158,Z4114,Z158,Z158⟩,⟨(R u119 Z1193 119),Z5109,(R u119 Z1193 119),(R u119 Z1193 119)⟩,⟨(R u48 Z2032 48),Z6861,(R u48 Z2032 48),(R u48 Z2032 48)⟩,Z3055⟩,⟨⟨Z349,Z4410,Z349,Z349⟩,⟨(R u32 Z1432 32),Z5382,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u48 Z2261 48),Z7105,(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3320⟩,⟨⟨(R u9 Z631 9),Z4740,(R u9 Z631 9),(R u9 Z631 9)⟩,⟨(R u96 Z1608 96),Z5609,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2463 48),(R (R (R Z7343 u25 25) u75 75) u89 89),(R u48 Z2463 48),(R u48 Z2463 48)⟩,Z3536⟩,⟨⟨(R u52 Z1005 52),Z4951,(R u52 Z1005 52),(R u52 Z1005 52)⟩,⟨(R Z1865 u116 116),Z6349,(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨(R u118 (R Z2783 u117 117) 118),(R (R Z7696 u25 25) u89 89),(R u118 (R Z2783 u117 117) 118),(R u118 (R Z2783 u117 117) 118)⟩,Z3797⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4182,(R Z190 u66 66),(R Z190 u66 66)⟩,⟨(R u96 Z1236 96),Z5195,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u112 Z2074 112),(R (R Z6971 u25 25) u89 89),(R u112 Z2074 112),(R u112 Z2074 112)⟩,Z3115⟩,⟨⟨Z404,Z4490,Z404,Z404⟩,⟨Z1501,Z5423,Z1501,Z1501⟩,⟨(R u105 Z2332 105),Z7144,(R u105 Z2332 105),(R u105 Z2332 105)⟩,Z3388⟩,⟨⟨Z724,Z4771,Z724,Z724⟩,⟨(R u96 Z1653 96),Z5642,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u49 Z2495 49),(R Z7420 u77 77),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3620⟩,⟨⟨Z1044,Z4972,Z1044,Z1044⟩,⟨(R (R Z1923 u97 97) u117 117),Z6625,(R (R Z1923 u97 97) u117 117),(R (R Z1923 u97 97) u117 117)⟩,⟨(R (R Z2864 u54 54) u55 55),Z7775,(R (R Z2864 u54 54) u55 55),(R (R Z2864 u54 54) u55 55)⟩,Z3861⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),Z4254,(R (R Z272 u2 2) u5 5),(R (R Z272 u2 2) u5 5)⟩,⟨Z1347,Z5244,Z1347,Z1347⟩,⟨(R u105 Z2167 105),Z7051,(R u105 Z2167 105),(R u105 Z2167 105)⟩,(R Z3179 u54 54)⟩,⟨⟨Z504,Z4562,Z504,Z504⟩,⟨(R u32 Z1534 32),Z5474,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u112 Z2375 112),Z7217,(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3452⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4861,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1765,Z5973,Z1765,Z1765⟩,⟨(R u52 (R u49 Z2578 49) 52),Z7503,(R u52 (R u49 Z2578 49) 52),(R u52 (R u49 Z2578 49) 52)⟩,Z3665⟩,⟨⟨(R Z1117 u54 54),Z5014,(R Z1117 u54 54),(R Z1117 u54 54)⟩,⟨Z1959,Z6751,Z1959,Z1959⟩,(R Z2970 u50 50),Z3884⟩⟩,⟨⟨⟨Z308,Z4322,Z308,Z308⟩,⟨Z1404,Z5334,Z1404,Z1404⟩,⟨(R u105 Z2218 105),(R Z7079 u77 77),(R u105 Z2218 105),(R u105 Z2218 105)⟩,(R u119 Z3248 119)⟩,⟨⟨Z565,Z4674,Z565,Z565⟩,⟨(R u32 Z1576 32),Z5543,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2409 48),(R (R Z7294 u75 75) u77 77),(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3501⟩,⟨⟨Z941,Z4929,Z941,Z941⟩,⟨(R Z1817 u97 97),Z6134,(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨(R u52 (R Z2649 u50 50) 52),(R (R Z7587 u25 25) u89 89),(R u52 (R Z2649 u50 50) 52),(R u52 (R Z2649 u50 50) 52)⟩,Z3756⟩,⟨⟨(R u118 Z1141 118),Z5063,(R u118 Z1141 118),(R u118 Z1141 118)⟩,⟨Z2004,Z6797,Z2004,Z2004⟩,Z3018,Z4026⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z4058,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1173 u55 55),Z5070,(R Z1173 u55 55),(R Z1173 u55 55)⟩,⟨Z2014,Z6820,Z2014,Z2014⟩,Z3031⟩,⟨⟨(R (R Z326 u3 3) u5 5),Z4354,(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨(R Z1411 u75 75),Z5345,(R Z1411 u75 75),(R Z1411 u75 75)⟩,⟨Z2232,(R (R Z7084 u25 25) u89 89),Z2232,Z2232⟩,(R u119 Z3254 119)⟩,⟨⟨Z606,Z4698,Z606,Z606⟩,⟨(R u32 Z1581 32),Z5566,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2430 112),(R Z7317 u75 75),(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3512⟩,⟨⟨Z983,Z4935,Z983,Z983⟩,⟨Z1822,(R Z6253 u75 75),Z1822,Z1822⟩,⟨(R u49 Z2699 49),(R (R Z7635 u25 25) u89 89),(R u49 Z2699 49),(R u49 Z2699 49)⟩,Z3762⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z4134,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨(R u32 Z1206 32),Z5120,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u48 Z2047 48),(R Z6923 u75 75),(R u48 Z2047 48),(R u48 Z2047 48)⟩,Z3094⟩,⟨⟨Z377,Z4438,Z377,Z377⟩,⟨(R u96 Z1450 96),Z5391,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u112 Z2279 112),Z7115,(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3335⟩,⟨⟨Z694,Z4745,Z694,Z694⟩,⟨(R u32 Z1638 32),Z5618,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u48 Z2469 48),(R (R (R Z7352 u25 25) u75 75) u89 89),(R u48 Z2469 48),(R u48 Z2469 48)⟩,Z3566⟩,⟨⟨Z1021,Z4957,Z1021,Z1021⟩,⟨Z1871,Z6437,Z1871,Z1871⟩,⟨(R u119 Z2820 119),(R (R Z7709 u25 25) u89 89),(R u119 Z2820 119),(R u119 Z2820 119)⟩,Z3828⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4206,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u96 Z1245 96),Z5215,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R (R u105 (R (R Z2134 u73 73) u97 97) 105) u121 121),(R (R Z6990 u25 25) u89 89),(R (R u105 (R (R Z2134 u73 73) u97 97) 105) u121 121),(R (R u105 (R (R Z2134 u73 73) u97 97) 105) u121 121)⟩,Z3131⟩,⟨⟨Z459,Z4510,Z459,Z459⟩,⟨(R (R Z1517 u77 77) u89 89),Z5435,(R (R Z1517 u77 77) u89 89),(R (R Z1517 u77 77) u89 89)⟩,⟨Z2348,Z7171,Z2348,Z2348⟩,Z3397⟩,⟨⟨(R (R Z771 u75 75) u77 77),Z4779,(R (R Z771 u75 75) u77 77),(R (R Z771 u75 75) u77 77)⟩,⟨(R (R Z1733 u33 33) u50 50),Z5754,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u113 Z2510 113),(R (R (R Z7434 u25 25) u77 77) u89 89),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3641⟩,⟨⟨Z1071,Z4983,Z1071,Z1071⟩,⟨Z1937,Z6734,Z1937,Z1937⟩,(R u49 Z2898 49),Z3873⟩⟩,⟨⟨⟨Z283,Z4274,Z283,Z283⟩,⟨(R Z1355 u89 89),Z5301,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨(R u105 Z2172 105),(R Z7058 u75 75),(R u105 Z2172 105),(R u105 Z2172 105)⟩,Z3191⟩,⟨⟨(R (R Z510 u66 66) u73 73),Z4586,(R (R Z510 u66 66) u73 73),(R (R Z510 u66 66) u73 73)⟩,⟨(R u96 Z1549 96),Z5493,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2386 112),(R (R Z7240 u25 25) u89 89),(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3463⟩,⟨⟨Z883,Z4905,Z883,Z883⟩,⟨(R (R Z1788 u3 3) u33 33),(R Z6041 u77 77),(R (R Z1788 u3 3) u33 33),(R (R Z1788 u3 3) u33 33)⟩,⟨(R u119 (R u113 Z2612 113) 119),(R (R Z7520 u25 25) u89 89),(R u119 (R u113 Z2612 113) 119),(R u119 (R u113 Z2612 113) 119)⟩,Z3675⟩,⟨⟨(R u118 Z1125 118),Z5028,(R u118 Z1125 118),(R u118 Z1125 118)⟩,⟨(R u118 Z1967 118),(R (R (R Z6768 u25 25) u75 75) u89 89),(R u118 Z1967 118),(R u118 Z1967 118)⟩,Z2991,Z3982⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z4074,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u119 Z1181 119),Z5082,(R u119 Z1181 119),(R u119 Z1181 119)⟩,⟨Z2018,(R (R Z6836 u25 25) u89 89),Z2018,Z2018⟩,Z3044⟩,⟨⟨Z334,Z4378,Z334,Z334⟩,⟨(R u32 Z1418 32),Z5356,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u48 Z2247 48),Z7093,(R u48 Z2247 48),(R u48 Z2247 48)⟩,(R u48 (R u32 Z3280 32) 48)⟩,⟨⟨Z617,Z4726,Z617,Z617⟩,⟨(R u96 Z1601 96),Z5592,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2434 112),(R Z7324 u75 75),(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3524⟩,⟨⟨Z988,Z4939,Z988,Z988⟩,⟨Z1840,(R (R (R Z6305 u25 25) u77 77) u89 89),Z1840,Z1840⟩,⟨(R u118 Z2773 118),Z7651,(R u118 Z2773 118),(R u118 Z2773 118)⟩,Z3767⟩⟩,⟨⟨⟨Z176,Z4150,Z176,Z176⟩,⟨(R u32 Z1216 32),Z5132,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u112 Z2061 112),(R Z6938 u77 77),(R u112 Z2061 112),(R u112 Z2061 112)⟩,(R Z3103 u116 116)⟩,⟨⟨Z383,Z4458,Z383,Z383⟩,⟨(R u96 Z1457 96),Z5402,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u112 Z2286 112),(R (R Z7120 u25 25) u89 89),(R u112 Z2286 112),(R u112 Z2286 112)⟩,Z3352⟩,⟨⟨Z715,Z4749,Z715,Z715⟩,⟨(R u96 Z1643 96),Z5626,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2474 112),(R Z7397 u75 75),(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3613⟩,⟨⟨Z1036,Z4965,Z1036,Z1036⟩,⟨(R (R Z1894 u5 5) u33 33),(R (R Z6499 u25 25) u89 89),(R (R Z1894 u5 5) u33 33),(R (R Z1894 u5 5) u33 33)⟩,⟨(R u119 Z2833 119),(R (R Z7731 u25 25) u89 89),(R u119 Z2833 119),(R u119 Z2833 119)⟩,Z3842⟩⟩,⟨⟨⟨(R Z244 u77 77),Z4222,(R Z244 u77 77),(R Z244 u77 77)⟩,⟨Z1322,Z5235,Z1322,Z1322⟩,⟨Z2156,Z7039,Z2156,Z2156⟩,Z3147⟩,⟨⟨Z471,Z4526,Z471,Z471⟩,⟨(R u32 Z1521 32),Z5456,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u48 Z2352 48),(R Z7189 u77 77),(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3433⟩,⟨⟨Z777,Z4819,Z777,Z777⟩,⟨Z1749,Z5773,Z1749,Z1749⟩,⟨(R u118 (R u113 Z2554 113) 118),(R (R (R Z7442 u25 25) u77 77) u89 89),(R u118 (R u113 Z2554 113) 118),(R u118 (R u113 Z2554 113) 118)⟩,Z3647⟩,⟨⟨(R Z1094 u117 117),Z4990,(R Z1094 u117 117),(R Z1094 u117 117)⟩,⟨Z1951,Z6738,Z1951,Z1951⟩,Z2956,Z3877⟩⟩,⟨⟨⟨Z293,Z4290,Z293,Z293⟩,⟨Z1360,Z5320,Z1360,Z1360⟩,⟨Z2189,(R Z7067 u75 75),Z2189,Z2189⟩,(R u118 Z3202 118)⟩,⟨⟨Z519,Z4626,Z519,Z519⟩,⟨(R u96 Z1559 96),Z5512,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2390 112),Z7248,(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3489⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z4921,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨Z1799,Z6097,Z1799,Z1799⟩,⟨(R u113 Z2616 113),Z7530,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3707⟩,⟨⟨Z1129,Z5036,Z1129,Z1129⟩,⟨Z1977,(R Z6780 u77 77),Z1977,Z1977⟩,(R Z2996 u121 121),Z3998⟩⟩⟩,⟨⟨⟨⟨(R u65 Z130 65),Z4098,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u119 Z1189 119),Z5096,(R u119 Z1189 119),(R u119 Z1189 119)⟩,⟨(R u119 Z2023 119),Z6848,(R u119 Z2023 119),(R u119 Z2023 119)⟩,(R Z3051 u121 121)⟩,⟨⟨Z346,Z4394,Z346,Z346⟩,⟨(R u32 Z1425 32),Z5375,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u48 Z2255 48),Z7098,(R u48 Z2255 48),(R u48 Z2255 48)⟩,(R u112 (R u96 Z3306 96) 112)⟩,⟨⟨(R u9 Z625 9),Z4736,(R u9 Z625 9),(R u9 Z625 9)⟩,⟨(R u96 Z1605 96),Z5601,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2457 48),(R Z7335 u75 75),(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3530⟩,⟨⟨(R u52 Z993 52),Z4944,(R u52 Z993 52),(R u52 Z993 52)⟩,⟨Z1851,(R Z6309 u77 77),Z1851,Z1851⟩,⟨(R u118 Z2780 118),(R (R Z7689 u25 25) u89 89),(R u118 Z2780 118),(R u118 Z2780 118)⟩,Z3774⟩⟩,⟨⟨⟨Z187,Z4166,Z187,Z187⟩,⟨(R u96 Z1229 96),Z5172,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u112 Z2070 112),(R (R Z6948 u25 25) u89 89),(R u112 Z2070 112),(R u112 Z2070 112)⟩,Z3108⟩,⟨⟨Z392,Z4474,Z392,Z392⟩,⟨Z1475,Z5418,Z1475,Z1475⟩,⟨(R u105 Z2326 105),Z7137,(R u105 Z2326 105),(R u105 Z2326 105)⟩,Z3378⟩,⟨⟨(R Z720 u77 77),Z4768,(R Z720 u77 77),(R Z720 u77 77)⟩,⟨(R u96 Z1649 96),Z5636,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2483 112),(R (R (R Z7412 u25 25) u77 77) u89 89),(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3617⟩,⟨⟨(R Z1040 u116 116),Z4969,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨(R (R Z1918 u97 97) u117 117),Z6535,(R (R Z1918 u97 97) u117 117),(R (R Z1918 u97 97) u117 117)⟩,⟨(R u119 (R Z2837 u117 117) 119),Z7766,(R u119 (R Z2837 u117 117) 119),(R u119 (R Z2837 u117 117) 119)⟩,Z3854⟩⟩,⟨⟨⟨Z263,Z4242,Z263,Z263⟩,⟨(R Z1328 u25 25),Z5240,(R Z1328 u25 25),(R Z1328 u25 25)⟩,⟨(R u105 Z2164 105),Z7044,(R u105 Z2164 105),(R u105 Z2164 105)⟩,(R (R Z3156 u117 117) u121 121)⟩,⟨⟨Z497,Z4542,Z497,Z497⟩,⟨(R u32 Z1531 32),Z5466,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u48 Z2362 48),Z7205,(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3439⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4858,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R (R Z1761 u66 66) u97 97),Z5841,(R (R Z1761 u66 66) u97 97),(R (R Z1761 u66 66) u97 97)⟩,⟨(R u113 Z2558 113),Z7491,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3656⟩,⟨⟨Z1101,Z5001,Z1101,Z1101⟩,⟨(R u118 Z1956 118),Z6746,(R u118 Z1956 118),(R u118 Z1956 118)⟩,Z2965,Z3881⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4306,(R Z298 u66 66),(R Z298 u66 66)⟩,⟨(R Z1383 u25 25),Z5331,(R Z1383 u25 25),(R Z1383 u25 25)⟩,⟨(R Z2211 u41 41),(R Z7072 u77 77),(R Z2211 u41 41),(R Z2211 u41 41)⟩,Z3234⟩,⟨⟨(R u9 Z528 9),Z4650,(R u9 Z528 9),(R u9 Z528 9)⟩,⟨(R u32 Z1573 32),Z5525,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2406 48),Z7290,(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3496⟩,⟨⟨(R Z933 u66 66),Z4926,(R Z933 u66 66),(R Z933 u66 66)⟩,⟨(R Z1813 u97 97),Z6114,(R Z1813 u97 97),(R Z1813 u97 97)⟩,⟨(R u52 Z2646 52),(R (R Z7580 u25 25) u89 89),(R u52 Z2646 52),(R u52 Z2646 52)⟩,Z3715⟩,⟨⟨(R u118 Z1137 118),Z5057,(R u118 Z1137 118),(R u118 Z1137 118)⟩,⟨Z1995,(R Z6791 u77 77),Z1995,Z1995⟩,Z3006,Z4014⟩⟩⟩,⟨⟨⟨⟨Z159,Z4118,Z159,Z159⟩,⟨(R u119 Z1194 119),Z5116,(R u119 Z1194 119),(R u119 Z1194 119)⟩,⟨(R u48 Z2035 48),(R (R Z6890 u25 25) u89 89),(R u48 Z2035 48),(R u48 Z2035 48)⟩,Z3056⟩,⟨⟨Z350,Z4422,Z350,Z350⟩,⟨(R u96 Z1440 96),Z5383,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u112 Z2269 112),Z7106,(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3322⟩,⟨⟨Z634,Z4741,Z634,Z634⟩,⟨(R u32 Z1630 32),Z5610,(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨(R u48 Z2464 48),(R (R (R Z7344 u25 25) u75 75) u89 89),(R u48 Z2464 48),(R u48 Z2464 48)⟩,Z3540⟩,⟨⟨Z1010,Z4952,Z1010,Z1010⟩,⟨(R Z1867 u116 116),Z6361,(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R u118 (R Z2784 u117 117) 118),(R (R Z7697 u25 25) u89 89),(R u118 (R Z2784 u117 117) 118),(R u118 (R Z2784 u117 117) 118)⟩,Z3799⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4190,(R Z191 u66 66),(R Z191 u66 66)⟩,⟨(R u96 Z1238 96),Z5198,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u112 Z2076 112),(R (R Z6982 u25 25) u89 89),(R u112 Z2076 112),(R u112 Z2076 112)⟩,Z3118⟩,⟨⟨Z405,Z4494,Z405,Z405⟩,⟨Z1507,Z5424,Z1507,Z1507⟩,⟨(R u105 Z2333 105),Z7149,(R u105 Z2333 105),(R u105 Z2333 105)⟩,Z3392⟩,⟨⟨Z735,Z4773,Z735,Z735⟩,⟨(R u96 Z1655 96),Z5671,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u49 Z2496 49),(R Z7421 u77 77),(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3632⟩,⟨⟨Z1046,Z4978,Z1046,Z1046⟩,⟨Z1924,Z6705,Z1924,Z1924⟩,(R u119 (R u118 Z2869 118) 119),Z3866⟩⟩,⟨⟨⟨Z275,Z4258,Z275,Z275⟩,⟨Z1350,Z5258,Z1350,Z1350⟩,⟨(R u105 Z2168 105),Z7052,(R u105 Z2168 105),(R u105 Z2168 105)⟩,Z3181⟩,⟨⟨(R (R Z506 u66 66) u73 73),Z4566,(R (R Z506 u66 66) u73 73),(R (R Z506 u66 66) u73 73)⟩,⟨(R u32 Z1535 32),Z5480,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 Z2376 112),Z7224,(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3455⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4867,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1770,Z5977,Z1770,Z1770⟩,⟨(R u52 (R u49 Z2579 49) 52),(R (R Z7512 u25 25) u89 89),(R u52 (R u49 Z2579 49) 52),(R u52 (R u49 Z2579 49) 52)⟩,Z3668⟩,⟨⟨(R Z1119 u54 54),Z5015,(R Z1119 u54 54),(R Z1119 u54 54)⟩,⟨(R u118 Z1960 118),(R (R Z6753 u25 25) u89 89),(R u118 Z1960 118),(R u118 Z1960 118)⟩,(R Z2971 u50 50),Z3885⟩⟩,⟨⟨⟨Z309,Z4330,Z309,Z309⟩,⟨(R (R Z1407 u75 75) u89 89),Z5339,(R (R Z1407 u75 75) u89 89),(R (R Z1407 u75 75) u89 89)⟩,⟨Z2223,(R Z7080 u77 77),Z2223,Z2223⟩,Z3249⟩,⟨⟨Z588,Z4678,Z588,Z588⟩,⟨(R u32 Z1577 32),Z5544,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2410 48),(R (R (R (R Z7296 u25 25) u75 75) u77 77) u89 89),(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3503⟩,⟨⟨(R (R Z959 u3 3) u17 17),Z4931,(R (R Z959 u3 3) u17 17),(R (R Z959 u3 3) u17 17)⟩,⟨Z1818,Z6158,Z1818,Z1818⟩,⟨(R u52 (R Z2650 u50 50) 52),Z7588,(R u52 (R Z2650 u50 50) 52),(R u52 (R Z2650 u50 50) 52)⟩,Z3758⟩,⟨⟨Z1142,Z5064,Z1142,Z1142⟩,⟨(R u119 Z2006 119),Z6804,(R u119 Z2006 119),(R u119 Z2006 119)⟩,Z3020,Z4034⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z29 65),Z4062,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1175,Z5072,Z1175,Z1175⟩,⟨(R u119 Z2015 119),(R (R Z6829 u25 25) u89 89),(R u119 Z2015 119),(R u119 Z2015 119)⟩,Z3032⟩,⟨⟨Z328,Z4358,Z328,Z328⟩,⟨(R (R Z1412 u75 75) u89 89),Z5346,(R (R Z1412 u75 75) u89 89),(R (R Z1412 u75 75) u89 89)⟩,⟨(R Z2240 u75 75),Z7086,(R Z2240 u75 75),(R Z2240 u75 75)⟩,(R u119 Z3255 119)⟩,⟨⟨(R Z613 u75 75),Z4702,(R Z613 u75 75),(R Z613 u75 75)⟩,⟨(R u32 Z1582 32),Z5571,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2431 112),(R Z7320 u75 75),(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3517⟩,⟨⟨Z984,Z4936,Z984,Z984⟩,⟨(R u52 Z1828 52),(R Z6257 u75 75),(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨(R u49 Z2700 49),(R (R Z7640 u25 25) u89 89),(R u49 Z2700 49),(R u49 Z2700 49)⟩,Z3763⟩⟩,⟨⟨⟨Z172,Z4138,Z172,Z172⟩,⟨(R u32 Z1210 32),Z5122,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u48 Z2048 48),(R Z6933 u77 77),(R u48 Z2048 48),(R u48 Z2048 48)⟩,(R Z3099 u116 116)⟩,⟨⟨Z378,Z4442,Z378,Z378⟩,⟨(R u96 Z1451 96),Z5396,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u112 Z2280 112),Z7117,(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3337⟩,⟨⟨Z695,Z4746,Z695,Z695⟩,⟨(R u32 Z1639 32),Z5619,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R u48 Z2471 48),(R Z7353 u75 75),(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3568⟩,⟨⟨Z1023,Z4958,Z1023,Z1023⟩,⟨Z1873,(R (R Z6449 u25 25) u89 89),Z1873,Z1873⟩,⟨(R u119 Z2821 119),(R (R Z7710 u25 25) u89 89),(R u119 Z2821 119),(R u119 Z2821 119)⟩,Z3829⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4210,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u96 Z1247 96),Z5225,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R (R u105 (R (R Z2135 u73 73) u97 97) 105) u121 121),(R (R Z6991 u25 25) u89 89),(R (R u105 (R (R Z2135 u73 73) u97 97) 105) u121 121),(R (R u105 (R (R Z2135 u73 73) u97 97) 105) u121 121)⟩,Z3134⟩,⟨⟨(R u9 Z465 9),Z4514,(R u9 Z465 9),(R u9 Z465 9)⟩,⟨(R (R Z1518 u77 77) u89 89),Z5436,(R (R Z1518 u77 77) u89 89),(R (R Z1518 u77 77) u89 89)⟩,⟨(R u48 Z2349 48),(R Z7175 u75 75),(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3399⟩,⟨⟨(R (R Z772 u75 75) u77 77),Z4782,(R (R Z772 u75 75) u77 77),(R (R Z772 u75 75) u77 77)⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z5760,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u113 Z2514 113),(R (R (R Z7435 u25 25) u77 77) u89 89),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3642⟩,⟨⟨(R Z1090 u117 117),Z4984,(R Z1090 u117 117),(R Z1090 u117 117)⟩,⟨(R Z1945 u54 54),Z6735,(R Z1945 u54 54),(R Z1945 u54 54)⟩,(R u49 Z2904 49),Z3874⟩⟩,⟨⟨⟨Z287,Z4278,Z287,Z287⟩,⟨(R Z1356 u89 89),Z5317,(R Z1356 u89 89),(R Z1356 u89 89)⟩,⟨Z2178,(R Z7059 u75 75),Z2178,Z2178⟩,(R u118 Z3192 118)⟩,⟨⟨(R u9 Z513 9),Z4594,(R u9 Z513 9),(R u9 Z513 9)⟩,⟨(R u96 Z1556 96),Z5497,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2387 112),(R (R Z7245 u25 25) u89 89),(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3465⟩,⟨⟨Z894,Z4906,Z894,Z894⟩,⟨(R (R Z1789 u3 3) u33 33),(R (R Z6057 u25 25) u89 89),(R (R Z1789 u3 3) u33 33),(R (R Z1789 u3 3) u33 33)⟩,⟨(R u119 (R u113 Z2613 113) 119),(R (R Z7521 u25 25) u89 89),(R u119 (R u113 Z2613 113) 119),(R u119 (R u113 Z2613 113) 119)⟩,Z3684⟩,⟨⟨Z1126,Z5029,Z1126,Z1126⟩,⟨(R u118 Z1969 118),(R Z6769 u75 75),(R u118 Z1969 118),(R u118 Z1969 118)⟩,(R Z2993 u121 121),Z3986⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z4078,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1185,Z5089,Z1185,Z1185⟩,⟨(R u119 Z2019 119),(R (R Z6837 u25 25) u89 89),(R u119 Z2019 119),(R u119 Z2019 119)⟩,(R Z3046 u121 121)⟩,⟨⟨Z335,Z4382,Z335,Z335⟩,⟨(R u32 Z1419 32),Z5362,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u48 Z2249 48),Z7094,(R u48 Z2249 48),(R u48 Z2249 48)⟩,(R u48 (R u32 Z3283 32) 48)⟩,⟨⟨Z621,Z4733,Z621,Z621⟩,⟨(R u96 Z1602 96),Z5598,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2435 112),(R Z7331 u75 75),(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3525⟩,⟨⟨Z989,Z4940,Z989,Z989⟩,⟨Z1845,(R (R (R Z6306 u25 25) u77 77) u89 89),Z1845,Z1845⟩,⟨(R u118 Z2774 118),Z7652,(R u118 Z2774 118),(R u118 Z2774 118)⟩,Z3769⟩⟩,⟨⟨⟨Z184,Z4154,Z184,Z184⟩,⟨(R u32 Z1218 32),Z5141,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u112 Z2064 112),(R Z6943 u77 77),(R u112 Z2064 112),(R u112 Z2064 112)⟩,(R Z3104 u116 116)⟩,⟨⟨Z385,Z4462,Z385,Z385⟩,⟨(R u96 Z1458 96),Z5406,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u112 Z2287 112),(R (R Z7125 u25 25) u89 89),(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3357⟩,⟨⟨Z716,Z4751,Z716,Z716⟩,⟨(R u96 Z1644 96),Z5631,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2477 112),(R (R (R Z7400 u25 25) u77 77) u89 89),(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3614⟩,⟨⟨(R Z1037 u116 116),Z4966,(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨(R (R Z1896 u5 5) u33 33),(R (R Z6501 u25 25) u89 89),(R (R Z1896 u5 5) u33 33),(R (R Z1896 u5 5) u33 33)⟩,⟨(R u119 (R Z2834 u117 117) 119),(R (R Z7732 u25 25) u89 89),(R u119 (R Z2834 u117 117) 119),(R u119 (R Z2834 u117 117) 119)⟩,Z3847⟩⟩,⟨⟨⟨Z247,Z4226,Z247,Z247⟩,⟨Z1324,Z5236,Z1324,Z1324⟩,⟨(R Z2159 u41 41),Z7040,(R Z2159 u41 41),(R Z2159 u41 41)⟩,(R (R Z3152 u117 117) u121 121)⟩,⟨⟨Z472,Z4530,Z472,Z472⟩,⟨(R u32 Z1522 32),Z5457,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u48 Z2359 48),(R (R (R Z7191 u25 25) u77 77) u89 89),(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z3434⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4828,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1755,Z5777,Z1755,Z1755⟩,⟨(R u118 (R u113 Z2555 113) 118),(R (R (R Z7443 u25 25) u77 77) u89 89),(R u118 (R u113 Z2555 113) 118),(R u118 (R u113 Z2555 113) 118)⟩,Z3649⟩,⟨⟨Z1095,Z4992,Z1095,Z1095⟩,⟨(R u118 Z1953 118),Z6739,(R u118 Z1953 118),(R u118 Z1953 118)⟩,Z2958,Z3878⟩⟩,⟨⟨⟨(R Z294 u66 66),Z4294,(R Z294 u66 66),(R Z294 u66 66)⟩,⟨Z1369,Z5321,Z1369,Z1369⟩,⟨Z2198,(R Z7069 u77 77),Z2198,Z2198⟩,Z3207⟩,⟨⟨Z522,Z4638,Z522,Z522⟩,⟨(R u96 Z1560 96),Z5513,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2401,Z7254,Z2401,Z2401⟩,Z3491⟩,⟨⟨(R Z930 u66 66),Z4922,(R Z930 u66 66),(R Z930 u66 66)⟩,⟨Z1800,Z6102,Z1800,Z1800⟩,⟨(R u113 Z2617 113),(R (R Z7567 u25 25) u89 89),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3708⟩,⟨⟨(R u118 Z1130 118),Z5041,(R u118 Z1130 118),(R u118 Z1130 118)⟩,⟨Z1978,(R (R (R Z6782 u25 25) u77 77) u89 89),Z1978,Z1978⟩,(R Z2997 u121 121),Z4002⟩⟩⟩,⟨⟨⟨⟨(R Z139 u75 75),Z4102,(R Z139 u75 75),(R Z139 u75 75)⟩,⟨(R u119 Z1190 119),Z5102,(R u119 Z1190 119),(R u119 Z1190 119)⟩,⟨Z2025,Z6855,Z2025,Z2025⟩,Z3052⟩,⟨⟨Z347,Z4398,Z347,Z347⟩,⟨(R u32 Z1426 32),Z5379,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u48 Z2259 48),Z7099,(R u48 Z2259 48),(R u48 Z2259 48)⟩,(R u112 (R u96 Z3309 96) 112)⟩,⟨⟨Z628,Z4737,Z628,Z628⟩,⟨(R u96 Z1606 96),Z5603,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2460 48),(R Z7340 u75 75),(R u48 Z2460 48),(R u48 Z2460 48)⟩,Z3531⟩,⟨⟨(R u52 Z996 52),Z4945,(R u52 Z996 52),(R u52 Z996 52)⟩,⟨Z1857,(R Z6313 u77 77),Z1857,Z1857⟩,⟨(R u118 (R Z2781 u117 117) 118),(R (R Z7694 u25 25) u89 89),(R u118 (R Z2781 u117 117) 118),(R u118 (R Z2781 u117 117) 118)⟩,Z3793⟩⟩,⟨⟨⟨(R Z188 u66 66),Z4170,(R Z188 u66 66),(R Z188 u66 66)⟩,⟨(R u96 Z1232 96),Z5181,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u112 Z2071 112),(R (R Z6960 u25 25) u89 89),(R u112 Z2071 112),(R u112 Z2071 112)⟩,Z3109⟩,⟨⟨Z401,Z4482,Z401,Z401⟩,⟨Z1486,Z5421,Z1486,Z1486⟩,⟨(R u105 Z2327 105),Z7142,(R u105 Z2327 105),(R u105 Z2327 105)⟩,Z3384⟩,⟨⟨(R Z721 u77 77),Z4769,(R Z721 u77 77),(R Z721 u77 77)⟩,⟨(R u96 Z1650 96),Z5637,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2485 112),(R Z7413 u77 77),(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3618⟩,⟨⟨(R Z1041 u116 116),Z4970,(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨(R (R Z1920 u97 97) u117 117),Z6561,(R (R Z1920 u97 97) u117 117),(R (R Z1920 u97 97) u117 117)⟩,⟨(R u119 (R Z2839 u117 117) 119),Z7767,(R u119 (R Z2839 u117 117) 119),(R u119 (R Z2839 u117 117) 119)⟩,Z3855⟩⟩,⟨⟨⟨Z267,Z4246,Z267,Z267⟩,⟨(R Z1330 u25 25),Z5241,(R Z1330 u25 25),(R Z1330 u25 25)⟩,⟨(R u105 Z2165 105),Z7045,(R u105 Z2165 105),(R u105 Z2165 105)⟩,(R (R Z3157 u117 117) u121 121)⟩,⟨⟨Z498,Z4546,Z498,Z498⟩,⟨(R u32 Z1532 32),Z5472,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2363 48),Z7212,(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3447⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4859,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R (R Z1762 u66 66) u97 97),Z5842,(R (R Z1762 u66 66) u97 97),(R (R Z1762 u66 66) u97 97)⟩,⟨Z2575,Z7492,Z2575,Z2575⟩,Z3661⟩,⟨⟨Z1103,Z5012,Z1103,Z1103⟩,⟨Z1957,(R Z6749 u77 77),Z1957,Z1957⟩,(R Z2967 u50 50),Z3882⟩⟩,⟨⟨⟨(R Z299 u66 66),Z4310,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨Z1385,Z5332,Z1385,Z1385⟩,⟨(R Z2212 u41 41),(R Z7073 u77 77),(R Z2212 u41 41),(R Z2212 u41 41)⟩,(R Z3235 u55 55)⟩,⟨⟨Z531,Z4662,Z531,Z531⟩,⟨(R u32 Z1574 32),Z5535,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2407 48),Z7291,(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3498⟩,⟨⟨(R Z934 u66 66),Z4927,(R Z934 u66 66),(R Z934 u66 66)⟩,⟨(R Z1814 u97 97),(R (R Z6126 u25 25) u89 89),(R Z1814 u97 97),(R Z1814 u97 97)⟩,⟨(R u52 Z2647 52),(R (R Z7585 u25 25) u89 89),(R u52 Z2647 52),(R u52 Z2647 52)⟩,Z3716⟩,⟨⟨(R u118 Z1139 118),Z5060,(R u118 Z1139 118),(R u118 Z1139 118)⟩,⟨(R Z2001 u55 55),(R (R Z6795 u25 25) u89 89),(R Z2001 u55 55),(R Z2001 u55 55)⟩,Z3009,Z4018⟩⟩⟩,⟨⟨⟨⟨Z160,Z4122,Z160,Z160⟩,⟨Z1195,Z5117,Z1195,Z1195⟩,⟨(R u48 Z2039 48),(R Z6902 u77 77),(R u48 Z2039 48),(R u48 Z2039 48)⟩,Z3075⟩,⟨⟨Z351,Z4426,Z351,Z351⟩,⟨(R u96 Z1444 96),Z5384,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u112 Z2273 112),(R (R Z7107 u25 25) u89 89),(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3326⟩,⟨⟨(R u9 Z637 9),Z4742,(R u9 Z637 9),(R u9 Z637 9)⟩,⟨(R u32 Z1634 32),Z5611,(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨(R u48 Z2465 48),(R (R (R Z7345 u25 25) u75 75) u89 89),(R u48 Z2465 48),(R u48 Z2465 48)⟩,Z3542⟩,⟨⟨Z1016,Z4953,Z1016,Z1016⟩,⟨(R Z1868 u116 116),Z6363,(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R u118 (R Z2785 u117 117) 118),(R (R Z7702 u25 25) u89 89),(R u118 (R Z2785 u117 117) 118),(R u118 (R Z2785 u117 117) 118)⟩,Z3800⟩⟩,⟨⟨⟨(R Z193 u66 66),Z4194,(R Z193 u66 66),(R Z193 u66 66)⟩,⟨(R u96 Z1241 96),Z5199,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u105 Z2110 105),(R (R Z6983 u25 25) u89 89),(R u105 Z2110 105),(R u105 Z2110 105)⟩,Z3121⟩,⟨⟨(R u9 (R u1 Z408 1) 9),Z4498,(R u9 (R u1 Z408 1) 9),(R u9 (R u1 Z408 1) 9)⟩,⟨(R (R Z1513 u77 77) u89 89),Z5430,(R (R Z1513 u77 77) u89 89),(R (R Z1513 u77 77) u89 89)⟩,⟨Z2335,Z7150,Z2335,Z2335⟩,Z3393⟩,⟨⟨Z747,Z4774,Z747,Z747⟩,⟨(R u96 Z1658 96),Z5687,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u49 Z2499 49),(R Z7422 u77 77),(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3633⟩,⟨⟨(R (R Z1065 u5 5) u17 17),Z4979,(R (R Z1065 u5 5) u17 17),(R (R Z1065 u5 5) u17 17)⟩,⟨Z1925,(R (R Z6720 u25 25) u89 89),Z1925,Z1925⟩,(R u119 (R u118 Z2870 118) 119),Z3868⟩⟩,⟨⟨⟨Z276,Z4262,Z276,Z276⟩,⟨Z1352,Z5259,Z1352,Z1352⟩,⟨(R u105 Z2169 105),(R Z7054 u75 75),(R u105 Z2169 105),(R u105 Z2169 105)⟩,(R Z3182 u54 54)⟩,⟨⟨(R (R Z507 u66 66) u73 73),Z4574,(R (R Z507 u66 66) u73 73),(R (R Z507 u66 66) u73 73)⟩,⟨(R u96 Z1546 96),Z5481,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2377 112),(R (R Z7227 u25 25) u89 89),(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3456⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4892,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1782,Z5994,Z1782,Z1782⟩,⟨(R u49 Z2589 49),(R (R Z7513 u25 25) u89 89),(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3670⟩,⟨⟨(R Z1121 u54 54),Z5020,(R Z1121 u54 54),(R Z1121 u54 54)⟩,⟨(R u118 Z1962 118),Z6754,(R u118 Z1962 118),(R u118 Z1962 118)⟩,Z2984,Z3886⟩⟩,⟨⟨⟨Z310,Z4334,Z310,Z310⟩,⟨(R Z1408 u89 89),Z5342,(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨(R u105 Z2226 105),(R Z7081 u77 77),(R u105 Z2226 105),(R u105 Z2226 105)⟩,Z3250⟩,⟨⟨Z590,Z4682,Z590,Z590⟩,⟨(R u32 Z1578 32),Z5550,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2411 48),(R Z7307 u75 75),(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3505⟩,⟨⟨(R (R Z960 u3 3) u17 17),Z4932,(R (R Z960 u3 3) u17 17),(R (R Z960 u3 3) u17 17)⟩,⟨Z1819,(R Z6237 u75 75),Z1819,Z1819⟩,⟨(R u52 (R Z2651 u50 50) 52),Z7596,(R u52 (R Z2651 u50 50) 52),(R u52 (R Z2651 u50 50) 52)⟩,Z3759⟩,⟨⟨Z1148,Z5065,Z1148,Z1148⟩,⟨Z2007,(R (R Z6807 u25 25) u89 89),Z2007,Z2007⟩,Z3023,Z4042⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u73 73) u97 97),Z4066,(R (R (R (R u65 Z34 65) u66 66) u73 73) u97 97),(R (R (R (R u65 Z34 65) u66 66) u73 73) u97 97)⟩,⟨Z1177,Z5075,Z1177,Z1177⟩,⟨Z2016,(R (R Z6830 u25 25) u89 89),Z2016,Z2016⟩,Z3035⟩,⟨⟨Z329,Z4370,Z329,Z329⟩,⟨Z1413,Z5351,Z1413,Z1413⟩,⟨Z2242,Z7087,Z2242,Z2242⟩,Z3260⟩,⟨⟨(R Z614 u75 75),Z4710,(R Z614 u75 75),(R Z614 u75 75)⟩,⟨(R u96 Z1599 96),Z5589,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2432 112),(R (R (R Z7321 u25 25) u75 75) u89 89),(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3519⟩,⟨⟨Z985,Z4937,Z985,Z985⟩,⟨(R u52 Z1834 52),(R Z6261 u75 75),(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨(R u118 Z2771 118),(R (R Z7641 u25 25) u89 89),(R u118 Z2771 118),(R u118 Z2771 118)⟩,Z3764⟩⟩,⟨⟨⟨Z173,Z4142,Z173,Z173⟩,⟨(R u32 Z1212 32),Z5126,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u48 Z2050 48),(R (R (R Z6935 u25 25) u77 77) u89 89),(R u48 Z2050 48),(R u48 Z2050 48)⟩,(R Z3100 u116 116)⟩,⟨⟨Z379,Z4446,Z379,Z379⟩,⟨(R u96 Z1452 96),Z5397,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u112 Z2281 112),(R (R Z7118 u25 25) u89 89),(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3339⟩,⟨⟨Z697,Z4747,Z697,Z697⟩,⟨(R u32 Z1640 32),Z5624,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u112 Z2472 112),(R Z7395 u75 75),(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3572⟩,⟨⟨Z1027,Z4959,Z1027,Z1027⟩,⟨Z1874,(R (R Z6493 u25 25) u89 89),Z1874,Z1874⟩,⟨(R u119 Z2822 119),(R (R Z7711 u25 25) u89 89),(R u119 Z2822 119),(R u119 Z2822 119)⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4214,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1307,Z5226,Z1307,Z1307⟩,⟨Z2136,(R Z7037 u75 75),Z2136,Z2136⟩,Z3135⟩,⟨⟨(R u9 Z466 9),Z4518,(R u9 Z466 9),(R u9 Z466 9)⟩,⟨Z1519,Z5442,Z1519,Z1519⟩,⟨(R u48 Z2350 48),(R (R (R Z7177 u25 25) u75 75) u89 89),(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3427⟩,⟨⟨(R (R Z773 u75 75) u77 77),Z4803,(R (R Z773 u75 75) u77 77),(R (R Z773 u75 75) u77 77)⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z5767,(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R (R (R u113 (R Z2521 u97 97) 113) u117 117) u121 121),(R (R (R Z7436 u25 25) u77 77) u89 89),(R (R (R u113 (R Z2521 u97 97) 113) u117 117) u121 121),(R (R (R u113 (R Z2521 u97 97) 113) u117 117) u121 121)⟩,Z3644⟩,⟨⟨(R Z1091 u117 117),Z4985,(R Z1091 u117 117),(R Z1091 u117 117)⟩,⟨(R Z1948 u54 54),Z6736,(R Z1948 u54 54),(R Z1948 u54 54)⟩,Z2946,Z3875⟩⟩,⟨⟨⟨Z288,Z4282,Z288,Z288⟩,⟨(R Z1357 u89 89),Z5318,(R Z1357 u89 89),(R Z1357 u89 89)⟩,⟨Z2180,(R Z7060 u75 75),Z2180,Z2180⟩,(R u118 Z3193 118)⟩,⟨⟨(R u9 Z516 9),Z4614,(R u9 Z516 9),(R u9 Z516 9)⟩,⟨(R u96 Z1557 96),Z5498,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2388 112),(R (R Z7246 u25 25) u89 89),(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3467⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z4907,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R (R Z1791 u3 3) u33 33),(R (R Z6059 u25 25) u89 89),(R (R Z1791 u3 3) u33 33),(R (R Z1791 u3 3) u33 33)⟩,⟨(R u119 (R u113 Z2614 113) 119),Z7522,(R u119 (R u113 Z2614 113) 119),(R u119 (R u113 Z2614 113) 119)⟩,Z3686⟩,⟨⟨Z1127,Z5030,Z1127,Z1127⟩,⟨(R u118 Z1970 118),(R Z6770 u75 75),(R u118 Z1970 118),(R u118 Z1970 118)⟩,(R Z2994 u121 121),Z3990⟩⟩⟩,⟨⟨⟨⟨(R u65 Z126 65),Z4082,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1186,Z5093,Z1186,Z1186⟩,⟨(R u119 Z2020 119),(R (R Z6838 u25 25) u89 89),(R u119 Z2020 119),(R u119 Z2020 119)⟩,(R Z3047 u121 121)⟩,⟨⟨Z336,Z4386,Z336,Z336⟩,⟨(R u32 Z1420 32),Z5373,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u48 Z2253 48),Z7095,(R u48 Z2253 48),(R u48 Z2253 48)⟩,(R u48 (R u32 Z3284 32) 48)⟩,⟨⟨Z622,Z4734,Z622,Z622⟩,⟨(R u96 Z1603 96),Z5599,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2436 112),(R (R (R Z7332 u25 25) u75 75) u89 89),(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3527⟩,⟨⟨Z990,Z4942,Z990,Z990⟩,⟨Z1846,(R (R (R Z6307 u25 25) u77 77) u89 89),Z1846,Z1846⟩,⟨(R u118 Z2775 118),Z7659,(R u118 Z2775 118),(R u118 Z2775 118)⟩,Z3771⟩⟩,⟨⟨⟨Z185,Z4158,Z185,Z185⟩,⟨(R u32 Z1219 32),Z5151,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u112 Z2065 112),(R Z6944 u77 77),(R u112 Z2065 112),(R u112 Z2065 112)⟩,Z3105⟩,⟨⟨Z386,Z4466,Z386,Z386⟩,⟨Z1463,Z5407,Z1463,Z1463⟩,⟨Z2295,(R (R Z7126 u25 25) u89 89),Z2295,Z2295⟩,Z3359⟩,⟨⟨(R Z718 u77 77),Z4761,(R Z718 u77 77),(R Z718 u77 77)⟩,⟨(R u96 Z1645 96),Z5634,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2478 112),(R Z7410 u77 77),(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3615⟩,⟨⟨(R Z1038 u116 116),Z4967,(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨(R (R Z1897 u5 5) u33 33),(R (R Z6503 u25 25) u89 89),(R (R Z1897 u5 5) u33 33),(R (R Z1897 u5 5) u33 33)⟩,⟨(R u119 (R Z2835 u117 117) 119),Z7739,(R u119 (R Z2835 u117 117) 119),(R u119 (R Z2835 u117 117) 119)⟩,Z3849⟩⟩,⟨⟨⟨Z261,Z4230,Z261,Z261⟩,⟨Z1325,Z5237,Z1325,Z1325⟩,⟨(R Z2161 u41 41),Z7041,(R Z2161 u41 41),(R Z2161 u41 41)⟩,(R (R Z3153 u117 117) u121 121)⟩,⟨⟨Z475,Z4534,Z475,Z475⟩,⟨(R u32 Z1523 32),Z5464,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2360 48),Z7202,(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3436⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4831,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R Z1759 u97 97),Z5817,(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨(R u113 Z2556 113),(R Z7460 u77 77),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3651⟩,⟨⟨Z1096,Z4993,Z1096,Z1096⟩,⟨Z1954,Z6740,Z1954,Z1954⟩,Z2959,Z3879⟩⟩,⟨⟨⟨(R Z295 u66 66),Z4298,(R Z295 u66 66),(R Z295 u66 66)⟩,⟨Z1378,Z5328,Z1378,Z1378⟩,⟨Z2209,(R Z7070 u77 77),Z2209,Z2209⟩,Z3211⟩,⟨⟨(R u9 Z524 9),Z4642,(R u9 Z524 9),(R u9 Z524 9)⟩,⟨(R u96 Z1561 96),Z5514,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2403 48),Z7262,(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3493⟩,⟨⟨Z931,Z4923,Z931,Z931⟩,⟨Z1809,(R Z6106 u75 75),Z1809,Z1809⟩,⟨(R u52 Z2637 52),(R (R Z7578 u25 25) u89 89),(R u52 Z2637 52),(R u52 Z2637 52)⟩,Z3710⟩,⟨⟨(R u118 Z1131 118),Z5045,(R u118 Z1131 118),(R u118 Z1131 118)⟩,⟨Z1984,(R Z6784 u77 77),Z1984,Z1984⟩,Z2999,Z4006⟩⟩⟩,⟨⟨⟨⟨Z141,Z4106,Z141,Z141⟩,⟨(R u119 Z1192 119),Z5108,(R u119 Z1192 119),(R u119 Z1192 119)⟩,⟨Z2030,Z6860,Z2030,Z2030⟩,(R u52 Z3054 52)⟩,⟨⟨Z348,Z4406,Z348,Z348⟩,⟨(R u32 Z1430 32),Z5381,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u48 Z2260 48),Z7104,(R u48 Z2260 48),(R u48 Z2260 48)⟩,Z3318⟩,⟨⟨(R u9 Z630 9),Z4738,(R u9 Z630 9),(R u9 Z630 9)⟩,⟨(R u96 Z1607 96),Z5608,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2461 48),(R Z7342 u75 75),(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3533⟩,⟨⟨(R u52 Z999 52),Z4946,(R u52 Z999 52),(R u52 Z999 52)⟩,⟨Z1859,(R Z6317 u77 77),Z1859,Z1859⟩,⟨(R u118 (R Z2782 u117 117) 118),(R (R Z7695 u25 25) u89 89),(R u118 (R Z2782 u117 117) 118),(R u118 (R Z2782 u117 117) 118)⟩,Z3794⟩⟩,⟨⟨⟨(R Z189 u66 66),Z4178,(R Z189 u66 66),(R Z189 u66 66)⟩,⟨(R u96 Z1235 96),Z5182,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u112 Z2073 112),Z6970,(R u112 Z2073 112),(R u112 Z2073 112)⟩,Z3112⟩,⟨⟨Z403,Z4486,Z403,Z403⟩,⟨(R Z1489 u25 25),Z5422,(R Z1489 u25 25),(R Z1489 u25 25)⟩,⟨Z2329,Z7143,Z2329,Z2329⟩,Z3385⟩,⟨⟨Z723,Z4770,Z723,Z723⟩,⟨(R u96 Z1652 96),Z5640,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2487 112),(R Z7414 u77 77),(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3619⟩,⟨⟨Z1042,Z4971,Z1042,Z1042⟩,⟨(R (R Z1922 u97 97) u117 117),Z6617,(R (R Z1922 u97 97) u117 117),(R (R Z1922 u97 97) u117 117)⟩,⟨Z2840,Z7768,Z2840,Z2840⟩,Z3860⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z4250,(R (R Z270 u2 2) u5 5),(R (R Z270 u2 2) u5 5)⟩,⟨Z1333,Z5242,Z1333,Z1333⟩,⟨(R u105 Z2166 105),Z7050,(R u105 Z2166 105),(R u105 Z2166 105)⟩,Z3158⟩,⟨⟨Z501,Z4550,Z501,Z501⟩,⟨(R u32 Z1533 32),Z5473,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2364 48),(R (R Z7216 u25 25) u89 89),(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3451⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4860,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R (R Z1763 u66 66) u97 97),Z5862,(R (R Z1763 u66 66) u97 97),(R (R Z1763 u66 66) u97 97)⟩,⟨(R u52 (R u49 Z2577 49) 52),(R (R Z7501 u25 25) u89 89),(R u52 (R u49 Z2577 49) 52),(R u52 (R u49 Z2577 49) 52)⟩,Z3663⟩,⟨⟨Z1107,Z5013,Z1107,Z1107⟩,⟨(R u118 Z1958 118),Z6750,(R u118 Z1958 118),(R u118 Z1958 118)⟩,(R Z2968 u50 50),Z3883⟩⟩,⟨⟨⟨Z300,Z4318,Z300,Z300⟩,⟨Z1395,Z5333,Z1395,Z1395⟩,⟨(R u105 Z2217 105),(R Z7074 u77 77),(R u105 Z2217 105),(R u105 Z2217 105)⟩,(R Z3236 u55 55)⟩,⟨⟨(R Z537 u3 3),Z4666,(R Z537 u3 3),(R Z537 u3 3)⟩,⟨(R u32 Z1575 32),Z5542,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2408 48),Z7292,(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3500⟩,⟨⟨Z936,Z4928,Z936,Z936⟩,⟨(R Z1815 u97 97),Z6129,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R u52 Z2648 52),(R (R Z7586 u25 25) u89 89),(R u52 Z2648 52),(R u52 Z2648 52)⟩,Z3719⟩,⟨⟨(R u118 Z1140 118),Z5062,(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨(R Z2002 u55 55),Z6796,(R Z2002 u55 55),(R Z2002 u55 55)⟩,Z3015,Z4022⟩⟩⟩,⟨⟨⟨⟨Z161,Z4126,Z161,Z161⟩,⟨Z1201,Z5118,Z1201,Z1201⟩,⟨(R u48 Z2041 48),(R (R Z6906 u25 25) u89 89),(R u48 Z2041 48),(R u48 Z2041 48)⟩,Z3082⟩,⟨⟨Z352,Z4430,Z352,Z352⟩,⟨(R u96 Z1445 96),Z5385,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u112 Z2274 112),Z7109,(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3328⟩,⟨⟨(R Z642 u5 5),Z4743,(R Z642 u5 5),(R Z642 u5 5)⟩,⟨(R u32 Z1636 32),Z5616,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2466 48),(R (R (R Z7350 u25 25) u75 75) u89 89),(R u48 Z2466 48),(R u48 Z2466 48)⟩,Z3543⟩,⟨⟨Z1017,Z4955,Z1017,Z1017⟩,⟨(R Z1869 u116 116),Z6389,(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨(R u119 Z2818 119),(R (R Z7703 u25 25) u89 89),(R u119 Z2818 119),(R u119 Z2818 119)⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4198,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u96 Z1242 96),Z5212,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R (R u105 (R Z2130 u97 97) 105) u121 121),(R (R Z6984 u25 25) u89 89),(R (R u105 (R Z2130 u97 97) 105) u121 121),(R (R u105 (R Z2130 u97 97) 105) u121 121)⟩,Z3124⟩,⟨⟨(R u9 (R u1 Z411 1) 9),Z4502,(R u9 (R u1 Z411 1) 9),(R u9 (R u1 Z411 1) 9)⟩,⟨(R Z1514 u89 89),Z5433,(R Z1514 u89 89),(R Z1514 u89 89)⟩,⟨(R u105 Z2338 105),Z7151,(R u105 Z2338 105),(R u105 Z2338 105)⟩,Z3394⟩,⟨⟨Z748,Z4775,Z748,Z748⟩,⟨Z1712,Z5692,Z1712,Z1712⟩,⟨(R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50),(R (R (R Z7423 u25 25) u77 77) u89 89),(R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50),(R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50)⟩,Z3637⟩,⟨⟨(R (R Z1067 u5 5) u17 17),Z4981,(R (R Z1067 u5 5) u17 17),(R (R Z1067 u5 5) u17 17)⟩,⟨Z1929,(R Z6732 u75 75),Z1929,Z1929⟩,(R u119 Z2876 119),Z3869⟩⟩,⟨⟨⟨Z281,Z4266,Z281,Z281⟩,⟨Z1353,Z5261,Z1353,Z1353⟩,⟨(R u105 Z2170 105),(R Z7056 u75 75),(R u105 Z2170 105),(R u105 Z2170 105)⟩,(R Z3184 u54 54)⟩,⟨⟨(R Z508 u73 73),Z4578,(R Z508 u73 73),(R Z508 u73 73)⟩,⟨(R u96 Z1547 96),Z5487,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2378 112),(R (R Z7238 u25 25) u89 89),(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3458⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4903,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1786 u33 33),Z6035,(R Z1786 u33 33),(R Z1786 u33 33)⟩,⟨(R u49 Z2590 49),(R (R Z7514 u25 25) u89 89),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3672⟩,⟨⟨Z1122,Z5021,Z1122,Z1122⟩,⟨Z1963,(R Z6765 u75 75),Z1963,Z1963⟩,Z2985,Z3974⟩⟩,⟨⟨⟨Z320,Z4342,Z320,Z320⟩,⟨(R (R Z1409 u75 75) u89 89),Z5343,(R (R Z1409 u75 75) u89 89),(R (R Z1409 u75 75) u89 89)⟩,⟨(R u105 Z2227 105),Z7082,(R u105 Z2227 105),(R u105 Z2227 105)⟩,(R u119 Z3251 119)⟩,⟨⟨Z591,Z4686,Z591,Z591⟩,⟨(R u32 Z1579 32),Z5552,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2428 112),(R Z7308 u75 75),(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3506⟩,⟨⟨(R (R Z962 u3 3) u17 17),Z4933,(R (R Z962 u3 3) u17 17),(R (R Z962 u3 3) u17 17)⟩,⟨Z1820,(R (R (R Z6250 u25 25) u75 75) u89 89),Z1820,Z1820⟩,⟨(R u52 (R Z2652 u50 50) 52),(R (R Z7633 u25 25) u89 89),(R u52 (R Z2652 u50 50) 52),(R u52 (R Z2652 u50 50) 52)⟩,Z3760⟩,⟨⟨Z1160,Z5067,Z1160,Z1160⟩,⟨(R u119 Z2009 119),Z6817,(R u119 Z2009 119),(R u119 Z2009 119)⟩,Z3025,Z4050⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24741 ok24741)
