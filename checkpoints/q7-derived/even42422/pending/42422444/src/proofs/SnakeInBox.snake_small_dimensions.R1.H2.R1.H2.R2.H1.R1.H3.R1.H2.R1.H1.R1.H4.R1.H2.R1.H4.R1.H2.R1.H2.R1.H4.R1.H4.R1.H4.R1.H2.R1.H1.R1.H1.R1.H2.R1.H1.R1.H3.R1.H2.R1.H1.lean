import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1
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
private def s28406 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3195219) (lf 90117) (lf 90117)) (node (lf 134702322573477) (lf 7379517370382741323804) (lf 134702322573477) (lf 134702322573477)) (node (lf 131406606491847) (lf 6051171644292049518604) (lf 131406606491847) (lf 131406606491847)) (node (lf 16174915757) (lf 137453047332946) (lf 16174915757) (lf 16174915757))) (node (node (lf 14228553880) (lf 3342715) (lf 14228553880) (lf 14228553880)) (node (lf 11585104751533025091610) (lf 6715398561528040243240) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 48934106587207) (lf 97866064740366) (lf 48934106587207) (lf 48934106587207)) (lf 69827109511223)) (node (node (lf 122606218076311) (lf 1080973869248479299) (lf 122606218076311) (lf 122606218076311)) (node (lf 104466222612656) (lf 9371900852629469298742) (lf 104466222612656) (lf 104466222612656)) (node (lf 121510733373595) (lf 7305793441184017317910) (lf 121510733373595) (lf 121510733373595)) (lf 14093884494345342271550)) (node (node (lf 846773498580074636) (lf 7895909108658213191704) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 50033081278475) (lf 107762474844186) (lf 50033081278475) (lf 50033081278475)) (node (lf 122060556402896) (lf 7748524313849688014884) (lf 122060556402896) (lf 122060556402896)) (lf 3326247))) (node (node (node (lf 1812045835) (lf 3391835) (lf 1812045835) (lf 1812045835)) (node (lf 65424633258007) (lf 9298086840443081441308) (lf 65424633258007) (lf 65424633258007)) (node (lf 7583965201) (lf 7231871351402665394188) (lf 7583965201) (lf 7583965201)) (node (lf 61030076637231) (lf 8560181060790966075442) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 12282224791) (lf 783705504496336912) (lf 12282224791) (lf 12282224791)) (node (lf 8389107771) (lf 9298059825442386935848) (lf 8389107771) (lf 8389107771)) (node (lf 135804250415303) (lf 7305793436785970806798) (lf 135804250415303) (lf 135804250415303)) (lf 1117028512710705334)) (node (node (lf 10773132748219717271556) (lf 1117024657037197379) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 1026937276964864197) (lf 9298239990318203011150) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 6241869901) (lf 9076897045045469675542) (lf 6241869901) (lf 6241869901)) (lf 3227907)) (node (node (lf 1071961176664227982) (lf 7895981166252251250712) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 51132458688581) (lf 115459861659686) (lf 51132458688581) (lf 51132458688581)) (node (lf 16040927463) (lf 135251071254566) (lf 16040927463) (lf 16040927463)) (lf 3326259))) (node (node (node (lf 918828892453732493) (lf 3178857) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 9076653869361651925158) (lf 8855193846986918133790) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1522266157846519874) (lf 7305793435686459179020) (lf 1522266157846519874) (lf 1522266157846519874)) (node (lf 9372022478413690945710) (lf 9002902928456405270596) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 50031738707979) (lf 963857187447791646) (lf 50031738707979) (lf 50031738707979)) (node (lf 9298010295745849426076) (lf 7896161321232462676012) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 5973401673) (lf 9076842997451894620174) (lf 5973401673) (lf 5973401673)) (lf 69827377979451)) (node (node (lf 1035927981531660455) (lf 8855139796094808195088) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 14430101703) (lf 1146892) (lf 14430101703) (lf 14430101703)) (node (lf 16980353181) (lf 137449289236506) (lf 16980353181) (lf 16980353181)) (lf 3440913)) (node (node (lf 16174686381) (lf 7822347312344609701912) (lf 16174686381) (lf 16174686381)) (node (lf 14027432077) (lf 107764085456946) (lf 14027432077) (lf 14027432077)) (node (lf 1621361844068098120) (lf 111062620389426) (lf 1621361844068098120) (lf 1621361844068098120)) (lf 3522881))) (node (node (node (lf 10035389090457605750796) (lf 3309941) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 12416639145) (lf 7896107270340352737310) (lf 12416639145) (lf 12416639145)) (node (lf 119311307530437) (lf 8781325797102559870990) (lf 119311307530437) (lf 119311307530437)) (node (lf 1675407239156768852) (lf 9003083073541012045894) (lf 1675407239156768852) (lf 1675407239156768852))) (node (node (lf 1279072875734867980) (lf 963865983540813870) (lf 1279072875734867980) (lf 1279072875734867980)) (node (lf 12819292335) (lf 9298113871936450363438) (lf 12819292335) (lf 12819292335)) (node (lf 9150562459341049888920) (lf 7748380190965030502422) (lf 9150562459341049888920) (lf 9150562459341049888920)) (lf 1144052309766652090)) (node (node (lf 828759099802173604) (lf 7896107262643771342864) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 128107132035271) (lf 134149948997646) (lf 128107132035271) (lf 128107132035271)) (node (lf 14967038111) (lf 108862657576996) (lf 14967038111) (lf 14967038111)) (lf 3391773)) (node (node (lf 1482805) (lf 7895918118056491204636) (lf 1482805) (lf 1482805)) (node (lf 100949364644900102929465414) (lf 134153707094086) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 9150634525732254580904) (lf 115462009143366) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3539273)))) (node (node (node (node (lf 2483134469) (lf 3342675) (lf 2483134469) (lf 2483134469)) (node (lf 16443187381) (lf 8855256896282189807644) (lf 16443187381) (lf 16443187381)) (node (lf 8781587041621250719886) (lf 7453124193896525578252) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 1080992568731861164) (lf 137454523727976) (lf 1080992568731861164) (lf 1080992568731861164))) (node (node (lf 47830836387863) (lf 3441021) (lf 47830836387863) (lf 47830836387863)) (node (lf 105015911276699) (lf 7895990182247599030312) (lf 105015911276699) (lf 105015911276699)) (node (lf 65426781003847) (lf 115458251046926) (lf 65426781003847) (lf 65426781003847)) (lf 1684415537923153974)) (node (node (lf 855771350710796430) (lf 1144026463994478659) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 680003) (lf 7822347338732888768584) (lf 680003) (lf 680003)) (node (lf 122610245066907) (lf 8560181045397803286550) (lf 122610245066907) (lf 122610245066907)) (lf 140204578824415)) (node (node (lf 34637770711055) (lf 6420178589958019465240) (lf 34637770711055) (lf 34637770711055)) (node (lf 99740291179273090748661770) (lf 97867541135396) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1925351) (lf 9224416962136467374116) (lf 1925351) (lf 1925351)) (lf 3506473))) (node (node (node (lf 5033385995) (lf 3408225) (lf 5033385995) (lf 5033385995)) (node (lf 101717107957927) (lf 8855401011470265925660) (lf 101717107957927) (lf 101717107957927)) (node (lf 14027448465) (lf 9002758782482003574796) (lf 14027448465) (lf 14027448465)) (node (lf 13503584176538449985582) (lf 8560199075189475590194) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 1253401) (lf 927825091357073432) (lf 1253401) (lf 1253401)) (node (lf 8389107757) (lf 9298086847040151207976) (lf 8389107757) (lf 8389107757)) (node (lf 122609976631447) (lf 9224254820455253835790) (lf 122609976631447) (lf 122609976631447)) (lf 13872496543863466033208)) (node (node (lf 98967590600869) (lf 5756068777307456864272) (lf 98967590600869) (lf 98967590600869)) (node (lf 125358554316997) (lf 9371909876321398472788) (lf 125358554316997) (lf 125358554316997)) (node (lf 6241820701) (lf 91269800181786) (lf 6241820701) (lf 6241820701)) (lf 3318163)) (node (node (lf 3288719377) (lf 8855220865286147522584) (lf 3288719377) (lf 3288719377)) (node (lf 12249052440094493409292) (lf 135251071254566) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 16577847527) (lf 7453367402570055188518) (lf 16577847527) (lf 16577847527)) (lf 3424567))) (node (node (node (lf 43433863553039) (lf 3211631) (lf 43433863553039) (lf 43433863553039)) (node (lf 9076653868811560468630) (lf 7822203200455068467230) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14631469267) (lf 8781541968785162420236) (lf 14631469267) (lf 14631469267)) (node (lf 13577312605488242360368) (lf 9003056050843736145988) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 102815008792731) (lf 1144001175226966046) (lf 102815008792731) (lf 102815008792731)) (node (lf 4228341791) (lf 9371765740242601426990) (lf 4228341791) (lf 4228341791)) (node (lf 5973385241) (lf 9224443971639603740686) (lf 5973385241) (lf 5973385241)) (lf 13946306041455445884986)) (node (node (lf 57727112241189) (lf 9297870661063897497616) (lf 57727112241189) (lf 57727112241189)) (node (lf 44535120453701) (lf 111060070252556) (lf 44535120453701) (lf 44535120453701)) (node (lf 6376054863) (lf 9224173762259030786074) (lf 6376054863) (lf 6376054863)) (lf 3211543)) (node (node (lf 1466419) (lf 9371873814539030609944) (lf 1466419) (lf 1466419)) (node (lf 14832738445) (lf 130853829984306) (lf 14832738445) (lf 14832738445)) (node (lf 136905372803303) (lf 134152364916786) (lf 136905372803303) (lf 136905372803303)) (lf 3227973))) (node (node (node (lf 114908697059469) (lf 3252619) (lf 114908697059469) (lf 114908697059469)) (node (lf 12416622745) (lf 7896134291938117009438) (lf 12416622745) (lf 12416622745)) (node (lf 134704470319301) (lf 84671925010446) (lf 134704470319301) (lf 134704470319301)) (node (lf 139104933028069) (lf 9076843030437243453514) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 121506572230797) (lf 1144009971319816227) (lf 121506572230797) (lf 121506572230797)) (node (lf 17114325167) (lf 9298239972726016966702) (lf 17114325167) (lf 17114325167)) (node (lf 52232909905995) (lf 108861718052886) (lf 52232909905995) (lf 52232909905995)) (lf 1711436586065559612)) (node (node (lf 1044936280432255142) (lf 9150512881256066826256) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 8560262142083443769540) (lf 91269531746326) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 778333) (lf 130852890460196) (lf 778333) (lf 778333)) (lf 3490079)) (node (node (lf 64324987412517) (lf 6715371533333206204444) (lf 64324987412517) (lf 64324987412517)) (node (lf 100949364644900102929432590) (lf 127556905664586) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 8255299691) (lf 135253218738246) (lf 8255299691) (lf 8255299691)) (lf 3260747)))) (node (node (node (node (lf 1237135) (lf 3473749) (lf 1237135) (lf 1237135)) (node (lf 9002857885867424759972) (lf 7822320292945868685340) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1712209) (lf 9076437672385918910476) (lf 1712209) (lf 1712209)) (node (lf 1957999) (lf 135256305746036) (lf 1957999) (lf 1957999))) (node (node (lf 1252047977422454807) (lf 3359103) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 855787295844221082) (lf 7822239234749645635624) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 65426780905495) (lf 135249460641806) (lf 65426780905495) (lf 65426780905495)) (lf 136905775440087)) (node (node (lf 999903581552427150) (lf 1117005965339246659) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 46734143692805) (lf 9298113886230101524552) (lf 46734143692805) (lf 46734143692805)) (node (lf 138003407855819) (lf 9224281846451064619030) (lf 138003407855819) (lf 138003407855819)) (lf 1148555360443678942)) (node (node (lf 91277957943850287122137102) (lf 7895918115857467949080) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 129207314800843) (lf 127554355527716) (lf 129207314800843) (lf 129207314800843)) (node (lf 15638241477) (lf 97867675353126) (lf 15638241477) (lf 15638241477)) (lf 3522861))) (node (node (node (lf 81000834017453136196747268) (lf 3514795) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 105015642841255) (lf 9372026939125384740892) (lf 105015642841255) (lf 105015642841255)) (node (lf 16174948553) (lf 108861046964236) (lf 16174948553) (lf 16174948553)) (node (lf 132507192058031) (lf 9003083062545895768114) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 12416393367) (lf 1080949679992627228) (lf 12416393367) (lf 12416393367)) (node (lf 12685107357) (lf 9298113868637915480104) (lf 12685107357) (lf 12685107357)) (node (lf 135804653068487) (lf 7748542316153569624078) (lf 135804653068487) (lf 135804653068487)) (lf 136905775456473)) (node (node (lf 1368103) (lf 7600743184681767469072) (lf 1368103) (lf 1368103)) (node (lf 1468216364308684866) (lf 9298239994716249522262) (lf 1468216364308684866) (lf 1468216364308684866)) (node (lf 14832853197) (lf 107762474844186) (lf 14832853197) (lf 14832853197)) (lf 3449251)) (node (node (lf 7583703085) (lf 7896026202248525037592) (lf 7583703085) (lf 7583703085)) (node (lf 121509793849541) (lf 1622086) (lf 121509793849541) (lf 121509793849541)) (node (lf 16577781927) (lf 7453376409769309945894) (lf 16577781927) (lf 16577781927)) (lf 3473723))) (node (node (node (lf 43433863667727) (lf 3342703) (lf 43433863667727) (lf 43433863667727)) (node (lf 8120639543) (lf 7379517371482252951582) (lf 8120639543) (lf 8120639543)) (node (lf 51132995625029) (lf 8781559983183671934988) (lf 51132995625029) (lf 51132995625029)) (node (lf 16175194289) (lf 8560199086184591867974) (lf 16175194289) (lf 16175194289))) (node (node (lf 102265185861787) (lf 1116985074618228776) (lf 102265185861787) (lf 102265185861787)) (node (lf 8523341879) (lf 7822320302841473335342) (lf 8523341879) (lf 8523341879)) (node (lf 16711885015) (lf 9076491721079005593622) (lf 16711885015) (lf 16711885015)) (lf 139105067163835)) (node (node (lf 10920940896786848227366) (lf 9297915697060171284496) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 57729796874309) (lf 91268994875406) (lf 57729796874309) (lf 57729796874309)) (node (lf 6375989279) (lf 7231871364596804927524) (lf 6375989279) (lf 6375989279)) (lf 3375385)) (node (node (lf 1378133375302656034) (lf 8855401009271242670104) (lf 1378133375302656034) (lf 1378133375302656034)) (node (lf 52232104534087) (lf 115461874925636) (lf 52232104534087) (lf 52232104534087)) (node (lf 132506789388489) (lf 111063828348996) (lf 132506789388489) (lf 132506789388489)) (lf 3211591))) (node (node (node (lf 114361021636750) (lf 3424633) (lf 114361021636750) (lf 114361021636750)) (node (lf 16711622809) (lf 7896161313535881281566) (lf 16711622809) (lf 16711622809)) (node (lf 14564368581) (lf 8560027918612425900046) (lf 14564368581) (lf 14564368581)) (node (lf 139104664330421) (lf 9003083092232709718120) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 1302559) (lf 1116992771199516707) (lf 1302559) (lf 1302559)) (node (lf 466993) (lf 7896107283534492270646) (lf 466993) (lf 466993)) (node (lf 67626072694811) (lf 130851950936086) (lf 67626072694811) (lf 67626072694811)) (lf 16980598973)) (node (node (lf 1351112876781576204) (lf 9371900831738748370960) (lf 1351112876781576204) (lf 1351112876781576204)) (node (lf 1044953874766045380) (lf 108861718052886) (lf 1044953874766045380) (lf 1044953874766045380)) (node (lf 729169) (lf 7231925407792333471780) (lf 729169) (lf 729169)) (lf 3260709)) (node (node (lf 11363716799950966136868) (lf 7895963154052764991516) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 131405666967751) (lf 127557442535506) (lf 131405666967751) (lf 131405666967751)) (node (lf 2056427) (lf 130855440597066) (lf 2056427) (lf 2056427)) (lf 3457357)))) (node (node (node (node (lf 1630359) (lf 3424599) (lf 1630359) (lf 1630359)) (node (lf 34638307680295) (lf 9371846795140289593372) (lf 34638307680295) (lf 34638307680295)) (node (lf 5436448841) (lf 90169349013516) (lf 5436448841) (lf 5436448841)) (node (lf 69826572574767) (lf 8560172053591711318066) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 118208171548823) (lf 3473791) (lf 118208171548823) (lf 118208171548823)) (node (lf 1126004372998078618) (lf 9371765736944066543656) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 103367511432038389123694614) (lf 8560090969007209201678) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 140204310192311)) (node (node (lf 1351717) (lf 1117009263874179139) (lf 1351717) (lf 1351717)) (node (lf 11953868501719538221060) (lf 7896161339924160348238) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 9224371956933029675210) (lf 9224416954439885979670) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3162371)) (node (node (lf 855780697969049742) (lf 7895963151853741735960) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 128657491853515) (lf 1359910) (lf 128657491853515) (lf 128657491853515)) (node (lf 1876133) (lf 115459861659686) (lf 1876133) (lf 1876133)) (lf 3195187))) (node (node (node (lf 94568470151309) (lf 3228003) (lf 94568470151309) (lf 94568470151309)) (node (lf 135802505322663) (lf 7379454321087469649950) (lf 135802505322663) (lf 135802505322663)) (node (lf 50033618231379) (lf 130851279847436) (lf 50033618231379) (lf 50033618231379)) (node (lf 9372026984762366017710) (lf 7453376426261984362564) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 1269787) (lf 900806791725080606) (lf 1269787) (lf 1269787)) (node (lf 16980091061) (lf 9371909852132142661672) (lf 16980091061) (lf 16980091061)) (node (lf 9076798002144061472918) (lf 9224281842053018107918) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 1121531563521802424)) (node (node (lf 1324087980348203042) (lf 7379400270195359711248) (lf 1324087980348203042) (lf 1324087980348203042)) (node (lf 13893181639) (lf 82472767504396) (lf 13893181639) (lf 13893181639)) (node (lf 16980353237) (lf 127553684439066) (lf 16980353237) (lf 16980353237)) (lf 3358987)) (node (node (lf 11879702701) (lf 7822320290746845429784) (lf 11879702701) (lf 11879702701)) (node (lf 121509793849485) (lf 1949806) (lf 121509793849485) (lf 121509793849485)) (node (lf 66528037642313) (lf 9224281855247157641254) (lf 66528037642313) (lf 66528037642313)) (lf 3408193))) (node (node (node (lf 10671497359) (lf 3482023) (lf 10671497359) (lf 10671497359)) (node (lf 3825541145) (lf 9297978755151535980574) (lf 3825541145) (lf 3825541145)) (node (lf 12544200349672429731908) (lf 6124994650483552600078) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 1085498367650955440) (lf 9224317901636362715206) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 119859250970779) (lf 900815587818102830) (lf 119859250970779) (lf 119859250970779)) (node (lf 12819325111) (lf 9298086850338686091310) (lf 12819325111) (lf 12819325111)) (node (lf 14564368537) (lf 7748371183765775745046) (lf 14564368537) (lf 14564368537)) (lf 1144052860663447770)) (node (node (lf 128104447402149) (lf 7822239221555506102288) (lf 128104447402149) (lf 128104447402149)) (node (lf 12101532535098593321028) (lf 111060204470286) (lf 12101532535098593321028) (lf 12101532535098593321028)) (node (lf 17114587355) (lf 9002758795676143108132) (lf 17114587355) (lf 17114587355)) (lf 3522841)) (node (node (lf 102266796671155) (lf 9372080980121890029592) (lf 102266796671155) (lf 102266796671155)) (node (lf 61028197556239) (lf 137452107808836) (lf 61028197556239) (lf 61028197556239)) (node (lf 136904835670185) (lf 134153572876356) (lf 136904835670185) (lf 136904835670185)) (lf 3342663))) (node (node (node (lf 14295670937) (lf 3219847) (lf 14295670937) (lf 14295670937)) (node (lf 67624059232307) (lf 9371909846634584522782) (lf 67624059232307) (lf 67624059232307)) (node (lf 16443482325) (lf 9224110705267177717774) (lf 16443482325) (lf 16443482325)) (node (lf 1117027413064843444) (lf 9224471046013926146158) (lf 1117027413064843444) (lf 1117027413064843444))) (node (node (lf 10551960982613777399822) (lf 1116994970222878778) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1564849) (lf 9371873831031705026614) (lf 1564849) (lf 1564849)) (node (lf 121510733439179) (lf 7748434234160559046678) (lf 121510733439179) (lf 121510733439179)) (lf 2089087)) (node (node (lf 103915460010125) (lf 6420169582758764707864) (lf 103915460010125) (lf 103915460010125)) (node (lf 58829979623499) (lf 137449020801046) (lf 58829979623499) (lf 58829979623499)) (node (lf 1827025) (lf 9076599815166644076580) (lf 1827025) (lf 1827025)) (lf 3211559)) (node (node (lf 103915996995749) (lf 7822203199355556839452) (lf 103915996995749) (lf 103915996995749)) (node (lf 113813078204559) (lf 137454523727976) (lf 113813078204559) (lf 113813078204559)) (node (lf 16846250187) (lf 127557442535506) (lf 16846250187) (lf 16846250187)) (lf 3440975))))) (node (node (node (node (node (lf 286725) (lf 3227987) (lf 286725) (lf 286725)) (node (lf 16443154611) (lf 7600878299267658596380) (lf 16443154611) (lf 16443154611)) (node (lf 122609439662223) (lf 78074720927756) (lf 122609439662223) (lf 122609439662223)) (node (lf 16980222125) (lf 130857453863016) (lf 16980222125) (lf 16980222125))) (node (node (lf 14228553884) (lf 3375485) (lf 14228553884) (lf 14228553884)) (node (lf 103916399648923) (lf 7379481348182792060968) (lf 103916399648923) (lf 103916399648923)) (node (lf 48934106587159) (lf 107761669537806) (lf 48934106587159) (lf 48934106587159)) (lf 66528440148023)) (node (node (lf 105014032031887) (lf 1117002666804314147) (lf 105014032031887) (lf 105014032031887)) (node (lf 565315) (lf 9298239977124063477814) (lf 565315) (lf 565315)) (node (lf 138003542139035) (lf 7748515298953851863062) (lf 138003542139035) (lf 138003542139035)) (lf 140204578889967)) (node (node (lf 1433647) (lf 8855139800492854706200) (lf 1433647) (lf 1433647)) (node (lf 58829174300683) (lf 127553684439066) (lf 58829174300683) (lf 58829174300683)) (node (lf 194620672196642) (lf 8560181053094384680996) (lf 194620672196642) (lf 194620672196642)) (lf 3408169))) (node (node (node (lf 5033271307) (lf 3490139) (lf 5033271307) (lf 5033271307)) (node (lf 65424633159703) (lf 7896161312436369653788) (lf 65424633159703) (lf 65424633159703)) (node (lf 14027448525) (lf 7305658327697637818380) (lf 14027448525) (lf 14027448525)) (node (lf 69826438094895) (lf 8781541989675883348018) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 14429708439) (lf 837748700024881168) (lf 14429708439) (lf 14429708439)) (node (lf 4094074925) (lf 7822347321140702724136) (lf 4094074925) (lf 4094074925)) (node (lf 135804250415255) (lf 8560172033800502018062) (lf 135804250415255) (lf 135804250415255)) (lf 1144050110474928310)) (node (node (lf 10773132750418740527108) (lf 1144046255204073507) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 116561924391109) (lf 9372081009808703979598) (lf 116561924391109) (lf 116561924391109)) (node (lf 8389369947) (lf 9224470997635414523926) (lf 8389369947) (lf 8389369947)) (lf 3252619)) (node (node (lf 1450033) (lf 7600842268271616311320) (lf 1450033) (lf 1450033)) (node (lf 42336231399437) (lf 127554489745446) (lf 42336231399437) (lf 42336231399437)) (node (lf 16577798375) (lf 137450094542886) (lf 16577798375) (lf 16577798375)) (lf 3391797))) (node (node (node (lf 1171471) (lf 3211625) (lf 1171471) (lf 1171471)) (node (lf 9076653869361651925142) (lf 9297915704756752678942) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 120410953392339) (lf 7453367388276404027404) (lf 120410953392339) (lf 120410953392339)) (node (lf 1974385) (lf 9076689904751377694788) (lf 1974385) (lf 1974385))) (node (node (lf 10404369013426501156891) (lf 1080950779504255006) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 1564735) (lf 6863008546213539004462) (lf 1564735) (lf 1564735)) (node (lf 8120901719) (lf 9224416950041839468558) (lf 8120901719) (lf 8120901719)) (lf 68727732002875)) (node (node (lf 1384489) (lf 9297861653864642740240) (lf 1384489) (lf 1384489)) (node (lf 15503909063) (lf 97865930522636) (lf 15503909063) (lf 15503909063)) (node (lf 1826911) (lf 7231925402294775332890) (lf 1826911) (lf 1826911)) (lf 3457297)) (node (node (lf 11879653521) (lf 7896134288639582126104) (lf 11879653521) (lf 11879653521)) (node (lf 14832738501) (lf 108863597101106) (lf 14832738501) (lf 14832738501)) (node (lf 1621361844068098088) (lf 115460666966066) (lf 1621361844068098088) (lf 1621361844068098088)) (lf 3547567))) (node (node (node (lf 1225023082331250702) (lf 3342709) (lf 1225023082331250702) (lf 1225023082331250702)) (node (lf 12416639129) (lf 8855337962174994251806) (lf 12416639129) (lf 12416639129)) (node (lf 14564368595) (lf 9002686725987477143566) (lf 14564368595) (lf 14564368595)) (node (lf 1675407239156768820) (lf 9076870049835984470086) (lf 1675407239156768820) (lf 1675407239156768820))) (node (node (lf 10537361549) (lf 1080959575597105187) (lf 10537361549) (lf 10537361549)) (node (lf 12819292319) (lf 9371900848231422787630) (lf 12819292319) (lf 12819292319)) (node (lf 1794139) (lf 8781397859094644441110) (lf 1794139) (lf 1794139)) (lf 2072701)) (node (node (lf 8560118009301034123428) (lf 8855337954478412857360) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 128107668906183) (lf 135249460641806) (lf 128107668906183) (lf 128107668906183)) (node (lf 17114587343) (lf 111061680865316) (lf 17114587343) (lf 17114587343)) (lf 3490077)) (node (node (lf 31339638579237) (lf 8855148809891132719132) (lf 31339638579237) (lf 31339638579237)) (node (lf 100948774286038799349235726) (lf 135253218738246) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 9150666052579047833768) (lf 127556637229126) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3162443)))) (node (node (node (node (lf 4630618117) (lf 3375445) (lf 4630618117) (lf 4630618117)) (node (lf 12685058213) (lf 9297978754052024352796) (lf 12685058213) (lf 12685058213)) (node (lf 8781650092566125297806) (lf 8559928838321111941132) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1135039063197843628) (lf 134156391448686) (lf 1135039063197843628) (lf 1135039063197843628))) (node (node (lf 47832447000599) (lf 3473789) (lf 47832447000599) (lf 47832447000599)) (node (lf 138001528610995) (lf 9297942731852075089960) (lf 138001528610995) (lf 138001528610995)) (node (lf 47834326425623) (lf 127552879132686) (lf 47834326425623) (lf 47834326425623)) (lf 1684412239320891446)) (node (node (lf 999886538786652302) (lf 963883575726948419) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1613893) (lf 8855365006862502707272) (lf 1613893) (lf 1613893)) (node (lf 138003676356811) (lf 8560199059796312801302) (lf 138003676356811) (lf 138003676356811)) (lf 140204578824383)) (node (node (lf 61026049777679) (lf 7379409281792660979736) (lf 61026049777679) (lf 61026049777679)) (node (lf 99740291233316286277107722) (lf 107763145932836) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 15705358564) (lf 9224443983734231646244) (lf 15705358564) (lf 15705358564)) (lf 3522857))) (node (node (node (lf 9814001127880497659915) (lf 3440993) (lf 9814001127880497659915) (lf 9814001127880497659915)) (node (lf 101717107957911) (lf 9298122869240100470812) (lf 101717107957911) (lf 101717107957911)) (node (lf 14027432137) (lf 9076545758776975998988) (lf 14027432137) (lf 14027432137)) (node (lf 132507192090831) (lf 8781560004074392862770) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 1261056277933662230) (lf 1116976278524944408) (lf 1261056277933662230) (lf 1261056277933662230)) (node (lf 8389107741) (lf 9371873823335123632168) (lf 8389107741) (lf 8389107741)) (node (lf 135804116164807) (lf 8560181040999756775438) (lf 135804116164807) (lf 135804116164807)) (lf 13872496543862660726840)) (node (node (lf 125355869667493) (lf 5829855753602429288464) (lf 125355869667493) (lf 125355869667493)) (node (lf 1630279) (lf 9298239993616737894484) (lf 1630279) (lf 1630279)) (node (lf 8389369933) (lf 6567788572444494970906) (lf 8389369933) (lf 8389369933)) (lf 3326211)) (node (node (lf 7583703087) (lf 7379517368183718068248) (lf 7583703087) (lf 7583703087)) (node (lf 114912724082885) (lf 137450094542886) (lf 114912724082885) (lf 114912724082885)) (node (lf 16040911047) (lf 7748515307749944885286) (lf 16040911047) (lf 16040911047)) (lf 3522871))) (node (node (node (lf 25840603750411) (lf 3244399) (lf 25840603750411) (lf 25840603750411)) (node (lf 3825655861) (lf 9297942726354516951070) (lf 3825655861) (lf 3825655861)) (node (lf 14631485651) (lf 9002902897670079692812) (lf 14631485651) (lf 14631485651)) (node (lf 1657386792259289136) (lf 9003083072441500418116) (lf 1657386792259289136) (lf 1657386792259289136))) (node (node (lf 120407194837147) (lf 900812289283219496) (lf 120407194837147) (lf 120407194837147)) (node (lf 8523341883) (lf 7896044228741662457902) (lf 8523341883) (lf 8523341883)) (node (lf 5973286937) (lf 9076897040647423164430) (lf 5973286937) (lf 5973286937)) (lf 13946306041455445753914)) (node (node (lf 57727649128487) (lf 7379454313390888255504) (lf 57727649128487) (lf 57727649128487)) (node (lf 48933166964805) (lf 137448349712396) (lf 48933166964805) (lf 48933166964805)) (node (lf 8523604055) (lf 7305793443383040573466) (lf 8523604055) (lf 8523604055)) (lf 3277079)) (node (node (lf 32439284441139) (lf 7896161310237346398232) (lf 32439284441139) (lf 32439284441139)) (node (lf 8117504253868195217548) (lf 135251876560946) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 132506789404841) (lf 135251876560946) (lf 132506789404841) (lf 132506789404841)) (lf 3293509))) (node (node (node (lf 114910844559501) (lf 3277175) (lf 114910844559501) (lf 114910844559501)) (node (lf 16711622837) (lf 9150512888952648220702) (lf 16711622837) (lf 16711622837)) (node (lf 14295916741) (lf 90169483231246) (lf 14295916741) (lf 14295916741)) (node (lf 136905641205941) (lf 9076870052035007725642) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 12684861581) (lf 1144009971319988270) (lf 12684861581) (lf 12684861581)) (node (lf 17114325151) (lf 9372026949020989390894) (lf 17114325151) (lf 17114325151)) (node (lf 52232909905947) (lf 111060741341206) (lf 52232909905947) (lf 52232909905947)) (lf 1711436585662906428)) (node (node (lf 1417261) (lf 9298086833846011674640) (lf 1417261) (lf 1417261)) (node (lf 1044949476249747652) (lf 1228822) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 778329) (lf 134151425392676) (lf 778329) (lf 778329)) (lf 3522847)) (node (node (lf 64325255864357) (lf 7379454319987958022172) (lf 64325255864357) (lf 64325255864357)) (node (lf 100949364644899552838074382) (lf 130855440597066) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 7449960523) (lf 137452242026566) (lf 7449960523) (lf 7449960523)) (lf 3293515)))) (node (node (node (node (lf 1368207) (lf 3490133) (lf 1368207) (lf 1368207)) (node (lf 1499191) (lf 7896107269240841109532) (lf 1499191) (lf 1499191)) (node (lf 5436465225) (lf 82472767504396) (lf 5436465225) (lf 5436465225)) (node (lf 69826572574827) (lf 137455329034356) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 1252047979033067543) (lf 3383707) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 1126004373065261234) (lf 7896026211044618059816) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 103366625961301253300994070) (lf 137448483930126) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 136905775440055)) (node (node (lf 303139) (lf 1144027563506122787) (lf 303139) (lf 303139)) (node (lf 46734412128261) (lf 8855401035659521736776) (lf 46734412128261) (lf 46734412128261)) (node (lf 120410684874907) (lf 8560235088593331830806) (lf 120410684874907) (lf 120410684874907)) (lf 1148555360443547838)) (node (node (lf 131403519221927) (lf 8855148807692109463576) (lf 131403519221927) (lf 131403519221927)) (node (lf 1053962173398221003) (lf 130852890460196) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 15638241445) (lf 107763280150566) (lf 15638241445) (lf 15638241445)) (lf 3359023))) (node (node (node (lf 112710479126669) (lf 3539297) (lf 112710479126669) (lf 112710479126669)) (node (lf 100617327796375) (lf 9372080982320913285148) (lf 100617327796375) (lf 100617327796375)) (node (lf 14027399313) (lf 111060070252556) (lf 14027399313) (lf 14027399313)) (node (lf 140203907735759) (lf 9076870038840868192306) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 14563877015) (lf 1116978477548462108) (lf 14563877015) (lf 14563877015)) (node (lf 16980091067) (lf 9371900844932887904296) (lf 16980091067) (lf 16980091067)) (node (lf 9076798002144061571270) (lf 8560199055398266290190) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 136905641238745)) (node (node (lf 30239724216359) (lf 7822104113566684741648) (lf 30239724216359) (lf 30239724216359)) (node (lf 1468220762355195970) (lf 9372081014206750490710) (lf 1468220762355195970) (lf 1468220762355195970)) (node (lf 16980353243) (lf 108861986488346) (lf 16980353243) (lf 16980353243)) (lf 3482023)) (node (node (lf 3288670225) (lf 8855256894083166552088) (lf 3288670225) (lf 3288670225)) (node (lf 13758980293) (lf 1654858) (lf 13758980293) (lf 13758980293)) (node (lf 15503777959) (lf 8781541983078813581350) (lf 15503777959) (lf 15503777959)) (lf 3506491))) (node (node (node (lf 9961593097067841052682) (lf 3375473) (lf 9961593097067841052682) (lf 9961593097067841052682)) (node (lf 3825639465) (lf 7527091324072197799966) (lf 3825639465) (lf 3825639465)) (node (lf 64327672045651) (lf 9224281840953506480140) (lf 64327672045651) (lf 64327672045651)) (node (lf 132507192074449) (lf 9002920943954426413126) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 119857371906203) (lf 900814488306475052) (lf 119857371906203) (lf 119857371906203)) (node (lf 4228243487) (lf 8855337970971087274030) (lf 4228243487) (lf 4228243487)) (node (lf 14564384921) (lf 90170020102166) (lf 14564384921) (lf 14564384921)) (lf 139105067032763)) (node (node (lf 10920940896786848227364) (lf 7379481334988652527632) (lf 10920940896786848227364) (lf 10920940896786848227364)) (node (lf 99135754527527676485877828) (lf 1163278) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 8523603999) (lf 7305658340891777351716) (lf 8523603999) (lf 8523603999)) (lf 3408153)) (node (node (lf 1378133375436873762) (lf 9371909843336049639448) (lf 1378133375436873762) (lf 1378133375436873762)) (node (lf 61028197556295) (lf 127556503011396) (lf 61028197556295) (lf 61028197556295)) (node (lf 136904835899561) (lf 115461874925636) (lf 136904835899561) (lf 136904835899561)) (lf 3227975))) (node (node (node (lf 114361021636748) (lf 3449251) (lf 114361021636748) (lf 114361021636748)) (node (lf 9150418326558640242840) (lf 8855392005370522796062) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 16443449557) (lf 8781388847497343172622) (lf 16443449557) (lf 16443449557)) (node (lf 134705544077493) (lf 9224444021117626990696) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 17044242358287) (lf 1144014369366499382) (lf 17044242358287) (lf 17044242358287)) (node (lf 1441185969646010416) (lf 9298059833138968330294) (lf 1441185969646010416) (lf 1441185969646010416)) (node (lf 67626072629275) (lf 134150485868566) (lf 67626072629275) (lf 67626072629275)) (lf 16980549853)) (node (node (lf 97318390243469) (lf 9298122862643030704144) (lf 97318390243469) (lf 97318390243469)) (node (lf 1663051) (lf 111060741341206) (lf 1663051) (lf 1663051)) (node (lf 1585318752055656528) (lf 7305712384087305895972) (lf 1585318752055656528) (lf 1585318752055656528)) (lf 3309861)) (node (node (lf 101716973740197) (lf 9297915703657241051164) (lf 101716973740197) (lf 101716973740197)) (node (lf 114912858267791) (lf 130857453863016) (lf 114912858267791) (lf 114912858267791)) (node (lf 1925323) (lf 134153975529546) (lf 1925323) (lf 1925323)) (lf 3539277)))) (node (node (node (node (lf 1630375) (lf 3490135) (lf 1630375) (lf 1630375)) (node (lf 34638307680279) (lf 7822347314543632957468) (lf 34638307680279) (lf 34638307680279)) (node (lf 7583965261) (lf 7453223273088327909388) (lf 7583965261) (lf 7583965261)) (node (lf 62129856700463) (lf 8781532982476628590642) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 12282175639) (lf 3506559) (lf 12282175639) (lf 12282175639)) (node (lf 1548349) (lf 7600959370658021179432) (lf 1548349) (lf 1548349)) (node (lf 119311441748167) (lf 8781451897892126474254) (lf 119311441748167) (lf 119311441748167)) (lf 1144050661371723990)) (node (node (lf 29139809902597) (lf 1144030862041055299) (lf 29139809902597) (lf 29139809902597)) (node (lf 11953868503918561476612) (lf 8855392031758801862734) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 8191345281055680184474) (lf 9003083047152732979222) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 3187075)) (node (node (lf 1071961176731410598) (lf 8855193843688383250456) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 128657491869899) (lf 97867675353126) (lf 128657491869899) (lf 128657491869899)) (node (lf 16443547845) (lf 127554489745446) (lf 16443547845) (lf 16443547845)) (lf 3227955))) (node (node (node (lf 112160656195725) (lf 3260771) (lf 112160656195725) (lf 112160656195725)) (node (lf 135802505322647) (lf 7600815249972386922526) (lf 135802505322647) (lf 135802505322647)) (node (lf 12470404365078758056002) (lf 134149814779916) (lf 12470404365078758056002) (lf 12470404365078758056002)) (node (lf 8855513644349823500462) (lf 7748524331441874059332) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 32437673615371) (lf 918821190502998046) (lf 32437673615371) (lf 32437673615371)) (node (lf 12684992669) (lf 9298239969427482083368) (lf 12684992669) (lf 12684992669)) (node (lf 9076798001593970114710) (lf 8781596013080202592270) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 1121531562716496056)) (node (node (lf 11745435815) (lf 7600761199080276983824) (lf 11745435815) (lf 11745435815)) (node (lf 127008023060679) (lf 84671790792716) (lf 127008023060679) (lf 127008023060679)) (node (lf 14832803997) (lf 130852219371546) (lf 14832803997) (lf 14832803997)) (lf 3178765)) (node (node (lf 16174686383) (lf 7896107267041817853976) (lf 16174686383) (lf 16174686383)) (node (lf 13758980237) (lf 1998964) (lf 13758980237) (lf 13758980237)) (node (lf 66528037642281) (lf 9076743931454231822374) (lf 66528037642281) (lf 66528037642281)) (lf 3440961))) (node (node (node (lf 13892722831) (lf 3506545) (lf 13892722831) (lf 13892722831)) (node (lf 8120639529) (lf 9371765731446508404766) (lf 8120639529) (lf 8120639529)) (node (lf 12544308438262711230546) (lf 82472901722126) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 2007157) (lf 8781695123058330501190) (lf 2007157) (lf 2007157))) (node (node (lf 1286173) (lf 918829986596020270) (lf 1286173) (lf 1286173)) (node (lf 12819325103) (lf 9371873826633658515502) (lf 12819325103) (lf 12819325103)) (node (lf 16711885001) (lf 9076536757075279380502) (lf 16711885001) (lf 16711885001)) (lf 1144052860663447738)) (node (node (lf 128104984289447) (lf 9297978747454954586128) (lf 128104984289447) (lf 128104984289447)) (node (lf 114912455614661) (lf 115458251046926) (lf 114912455614661) (lf 114912455614661)) (node (lf 14967070879) (lf 9224119724561060380708) (lf 14967070879) (lf 14967070879)) (lf 3244315)) (node (node (lf 12215287987) (lf 6715326497336932417564) (lf 12215287987) (lf 12215287987)) (node (lf 61029271330887) (lf 115462009143366) (lf 61029271330887) (lf 61029271330887)) (node (lf 9150666052579048063176) (lf 135253084520516) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3424585))) (node (node (node (lf 14295670941) (lf 3244411) (lf 14295670941) (lf 14295670941)) (node (lf 34638576115739) (lf 9298239963929923944478) (lf 34638576115739) (lf 34638576115739)) (node (lf 16443416773) (lf 91268994875406) (lf 16443416773) (lf 16443416773)) (node (lf 1135041811574325428) (lf 9224480053213180903534) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 10551960982613777367054) (lf 1144016568389754938) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 1548473) (lf 7896161326730020814902) (lf 1548473) (lf 1548473)) (node (lf 138003542139091) (lf 8781451902290172985366) (lf 138003542139091) (lf 138003542139091)) (lf 69827243729007)) (node (node (lf 12684992677) (lf 6715317487938654404632) (lf 12684992677) (lf 12684992677)) (node (lf 50032947060747) (lf 90170288537626) (lf 50032947060747) (lf 50032947060747)) (node (lf 1810649) (lf 9224173767756588924964) (lf 1810649) (lf 1810649)) (lf 3227943)) (node (node (lf 12685058227) (lf 7895990175650529263644) (lf 12685058227) (lf 12685058227)) (node (lf 131406606491851) (lf 134156391448686) (lf 131406606491851) (lf 131406606491851)) (node (lf 16175161549) (lf 130855977467986) (lf 16175161549) (lf 16175161549)) (lf 3457359))))) (node (node (node (node (node (lf 548875) (lf 3277139) (lf 548875) (lf 548875)) (node (lf 12416622757) (lf 7822239228152575868956) (lf 12416622757) (lf 12416622757)) (node (lf 131406606491791) (lf 6567680478356856487948) (lf 131406606491791) (lf 131406606491791)) (node (lf 1135039063198040268) (lf 134155988795496) (lf 1135039063198040268) (lf 1135039063198040268))) (node (node (lf 1237015) (lf 3391869) (lf 1237015) (lf 1237015)) (node (lf 138001394393267) (lf 7600842277067709333544) (lf 138001394393267) (lf 138001394393267)) (node (lf 52232641470535) (lf 108861181181966) (lf 52232641470535) (lf 52232641470535)) (lf 69826975031351)) (node (node (lf 122606218076303) (lf 1117002666804314179) (lf 122606218076303) (lf 122606218076303)) (node (lf 581699) (lf 9372026953419035902006) (lf 581699) (lf 581699)) (node (lf 122610245066955) (lf 8781532967083465801750) (lf 122610245066955) (lf 122610245066955)) (lf 140204578889951)) (node (node (lf 26941189316623) (lf 9371648634557661675544) (lf 26941189316623) (lf 26941189316623)) (node (lf 58829979607051) (lf 91270471270436) (lf 58829979607051) (lf 58829979607051)) (node (lf 1892581) (lf 9002902910864219226148) (lf 1892581) (lf 1892581)) (lf 3424553))) (node (node (node (lf 1812062219) (lf 3318163) (lf 1812062219) (lf 1812062219)) (node (lf 93694038668630720082395158) (lf 8855392004271011168284) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 14027448521) (lf 7453232280287582666764) (lf 14027448521) (lf 14027448521)) (node (lf 13503584177088541573198) (lf 9002902918560800620594) (lf 13503584177088541573198) (lf 13503584177088541573198))) (node (node (lf 118209782210711) (lf 927820693310562320) (lf 118209782210711) (lf 118209782210711)) (node (lf 8389107765) (lf 7896134297435675148328) (lf 8389107765) (lf 8389107765)) (node (lf 122609976631495) (lf 8781532962685419290638) (lf 122609976631495) (lf 122609976631495)) (lf 2039929)) (node (node (lf 99517413531813) (lf 1135043453861691427) (lf 99517413531813) (lf 99517413531813)) (node (lf 125358017413317) (lf 8855401042256591503444) (lf 125358017413317) (lf 125358017413317)) (node (lf 6241820749) (lf 9224480004834669281302) (lf 6241820749) (lf 6241820749)) (lf 3260675)) (node (node (lf 3288719405) (lf 7822203197156533583896) (lf 3288719405) (lf 3288719405)) (node (lf 12249052440094493458500) (lf 130853024677926) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 15638257863) (lf 7231925408891845099558) (lf 15638257863) (lf 15638257863)) (lf 3473717))) (node (node (node (lf 25840603766799) (lf 3309929) (lf 25840603766799) (lf 25840603766799)) (node (lf 9076626847213796245654) (lf 6715398556030482104350) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 119861130461395) (lf 7453376395475658784780) (lf 119861130461395) (lf 119861130461395)) (node (lf 62129856913457) (lf 9224263857341322543172) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 10404369013426366930954) (lf 1116979577059827742) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 4228341815) (lf 7822239238048180518958) (lf 4228341815) (lf 4228341815)) (node (lf 5973401625) (lf 9003083042754686468110) (lf 5973401625) (lf 5973401625)) (lf 67627146502203)) (node (node (lf 26940786663461) (lf 7379409277394614468624) (lf 26940786663461) (lf 26940786663461)) (node (lf 1035945575865450695) (lf 107761535320076) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 6376087639) (lf 7305712378589747757082) (lf 6376087639) (lf 6376087639)) (lf 3490065)) (node (node (lf 16174686377) (lf 8855364980474223640600) (lf 16174686377) (lf 16174686377)) (node (lf 121509793800333) (lf 111062620389426) (lf 121509793800333) (lf 121509793800333)) (node (lf 1621357445551554600) (lf 127555295051826) (lf 1621357445551554600) (lf 1621357445551554600)) (lf 3178821))) (node (node (node (lf 1225023082331250700) (lf 3211639) (lf 1225023082331250700) (lf 1225023082331250700)) (node (lf 16711622839) (lf 9298059819944828796958) (lf 16711622839) (lf 16711622839)) (node (lf 121510330785989) (lf 9076473702282449567758) (lf 121510330785989) (lf 121510330785989)) (node (lf 1675405039931916340) (lf 9076897071433748742214) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 12684861595) (lf 1116988373153112110) (lf 12684861595) (lf 12684861595)) (node (lf 17114325175) (lf 9298122879135705120814) (lf 17114325175) (lf 17114325175)) (node (lf 51133398278171) (lf 97866601611286) (lf 51133398278171) (lf 51133398278171)) (lf 68727731888189)) (node (node (lf 1044931881915957412) (lf 9298059812248247402512) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 128107132035269) (lf 137448483930126) (lf 128107132035269) (lf 128107132035269)) (node (lf 14966972575) (lf 115459727441956) (lf 14966972575) (lf 14966972575)) (lf 3359007)) (node (node (lf 64325255864371) (lf 9297870667660967264284) (lf 64325255864371) (lf 64325255864371)) (node (lf 100949364581849158054887438) (lf 137452242026566) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 9150666052578913616040) (lf 130855172161606) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3195211)))) (node (node (node (node (lf 4630814725) (lf 3391829) (lf 4630814725) (lf 4630814725)) (node (lf 16443220149) (lf 9371765730346996776988) (lf 16443220149) (lf 16443220149)) (node (lf 8781650092566125265038) (lf 8781289767206029213708) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1135035764260307116) (lf 135255903092846) (lf 1135035764260307116) (lf 1135035764260307116))) (node (node (lf 47832447049751) (lf 3506557) (lf 47832447049751) (lf 47832447049751)) (node (lf 138001528610971) (lf 9371729708147047514152) (lf 138001528610971) (lf 138001528610971)) (node (lf 65426781003799) (lf 130851414065166) (lf 65426781003799) (lf 65426781003799)) (lf 1684415537855774774)) (node (node (lf 999903581552459926) (lf 1080977167783411747) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 46734412161093) (lf 9298086864632337252424) (lf 46734412161093) (lf 46734412161093)) (node (lf 122610245001371) (lf 8781559988681230073878) (lf 122610245001371) (lf 122610245001371)) (lf 140204578693311)) (node (node (lf 11142328850567662002214) (lf 7600770210677578252312) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 99740291233317385788735498) (lf 108862657576996) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1908965) (lf 9224471005331995918372) (lf 1908965) (lf 1908965)) (lf 3391789))) (node (node (node (lf 1155085) (lf 3473761) (lf 1155085) (lf 1155085)) (node (lf 135802102669491) (lf 9371909845535072895004) (lf 135802102669491) (lf 135802102669491)) (node (lf 16174948557) (lf 97865930522636) (lf 16174948557) (lf 16174948557)) (node (lf 140203907735783) (lf 9003056040948131495986) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 1261056277933662230) (lf 1143997876692082712) (lf 1261056277933662230) (lf 1261056277933662230)) (node (lf 12685107381) (lf 7896161319033439420456) (lf 12685107381) (lf 12685107381)) (node (lf 118211661586583) (lf 9002902898769591320590) (lf 118211661586583) (lf 118211661586583)) (lf 136905775554793)) (node (node (lf 125356406538405) (lf 6420151563962208682000) (lf 125356406538405) (lf 125356406538405)) (node (lf 47834058006599) (lf 9372026969911710318676) (lf 47834058006599) (lf 47834058006599)) (node (lf 8389369885) (lf 9076545766473557393434) (lf 8389369885) (lf 8389369885)) (lf 3350935)) (node (node (lf 3288703017) (lf 7600878297068635340824) (lf 3288703017) (lf 3288703017)) (node (lf 14027432139) (lf 1458226) (lf 14027432139) (lf 14027432139)) (node (lf 16040911015) (lf 9002893904764476096550) (lf 16040911015) (lf 16040911015)) (lf 3359035))) (node (node (node (lf 43432789794827) (lf 3285391) (lf 43432789794827) (lf 43432789794827)) (node (lf 3825655849) (lf 9371729702649489375262) (lf 3825655849) (lf 3825655849)) (node (lf 1744981) (lf 9076689873965052117004) (lf 1744981) (lf 1744981)) (node (lf 16175194345) (lf 9224444001326417690692) (lf 16175194345) (lf 16175194345))) (node (node (lf 120409073885339) (lf 1080956277062393896) (lf 120409073885339) (lf 120409073885339)) (node (lf 4228309039) (lf 9371783754641110941742) (lf 4228309039) (lf 4228309039)) (node (lf 14564384981) (lf 9224470993237368012814) (lf 14564384981) (lf 14564384981)) (lf 13946297033705294348346)) (node (node (lf 57728185999399) (lf 7600815242275805528080) (lf 57728185999399) (lf 57728185999399)) (node (lf 57729259987013) (lf 82472901722126) (lf 57729259987013) (lf 57729259987013)) (node (lf 6376054815) (lf 9003083049351756234778) (lf 6376054815) (lf 6376054815)) (lf 3293463)) (node (node (lf 11289668611578937106466) (lf 9298113859841822457880) (lf 11289668611578937106466) (lf 11289668611578937106466)) (node (lf 1695823) (lf 137450899849266) (lf 1695823) (lf 1695823)) (node (lf 136904835915977) (lf 137450899849266) (lf 136904835915977) (lf 136904835915977)) (lf 3342661))) (node (node (node (lf 96766755192972) (lf 3309943) (lf 96766755192972) (lf 96766755192972)) (node (lf 12416524441) (lf 9298086841542593069086) (lf 12416524441) (lf 12416524441)) (node (lf 16443416787) (lf 6567779558648170446862) (lf 16443416787) (lf 16443416787)) (node (lf 136905641074869) (lf 9224444004624952574026) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 14832345229) (lf 1116991671687872547) (lf 14832345229) (lf 14832345229)) (node (lf 9371806279240076607646) (lf 9372080992216517935150) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 67626072694859) (lf 115458787917846) (lf 67626072694859) (lf 67626072694859)) (lf 16980599029)) (node (node (lf 26941055082509) (lf 8855391997673941401616) (lf 26941055082509) (lf 26941055082509)) (node (lf 1044953874296258756) (lf 97866601611286) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 761945) (lf 135250937036836) (lf 761945) (lf 761945)) (lf 3178789)) (node (node (lf 64325524299813) (lf 7600815248872875294748) (lf 64325524299813) (lf 64325524299813)) (node (lf 114912858300615) (lf 134153975529546) (lf 114912858300615) (lf 114912858300615)) (node (lf 8255266891) (lf 115462277578826) (lf 8255266891) (lf 8255266891)) (lf 3342667)))) (node (node (node (node (lf 1630351) (lf 3539285) (lf 1630351) (lf 1630351)) (node (lf 31339772796967) (lf 8855337961075482624028) (lf 31339772796967) (lf 31339772796967)) (node (lf 7583965263) (lf 84671790792716) (lf 7583965263) (lf 7583965263)) (node (lf 62129856929871) (lf 137455463252086) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 1252047979033116695) (lf 3408255) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 1126004373065261210) (lf 8855256902879259574312) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 103367511432038939215151126) (lf 7305712371992677990414) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 136905775308983)) (node (node (lf 319523) (lf 1144027563506122819) (lf 319523) (lf 319523)) (node (lf 11953868503918762827842) (lf 9298122893429356281928) (lf 11953868503918762827842) (lf 11953868503918762827842)) (node (lf 138003407855771) (lf 9076743922658138800150) (lf 138003407855771) (lf 138003407855771)) (lf 1148555359906676926)) (node (node (lf 131403519221903) (lf 9297870665461944008728) (lf 131403519221903) (lf 131403519221903)) (node (lf 119860593524939) (lf 135250937036836) (lf 119860593524939) (lf 119860593524939)) (node (lf 2007269) (lf 108862791794726) (lf 2007269) (lf 2007269)) (lf 3522863))) (node (node (node (lf 112711552868493) (lf 3162467) (lf 112711552868493) (lf 112711552868493)) (node (lf 135801968418983) (lf 6420223629252828135454) (lf 135801968418983) (lf 135801968418983)) (node (lf 16174948497) (lf 115458116829196) (lf 16174948497) (lf 16174948497)) (node (lf 140203773452495) (lf 9224443991430813040690) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 14564139161) (lf 783713201077731358) (lf 14564139161) (lf 14564139161)) (node (lf 12685058221) (lf 8855401018067335692328) (lf 12685058221) (lf 12685058221)) (node (lf 8191327264458147414166) (lf 8781559984283183562766) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 1121531563521933528)) (node (node (lf 1324083581899038754) (lf 7895891089861657165840) (lf 1324083581899038754) (lf 1324083581899038754)) (node (lf 1468220762757849154) (lf 9372081028500401651824) (lf 1468220762757849154) (lf 1468220762757849154)) (node (lf 14832853149) (lf 111061009776666) (lf 14832853149) (lf 14832853149)) (lf 3514795)) (node (node (lf 7583703081) (lf 9297978751853001097240) (lf 7583703081) (lf 7583703081)) (node (lf 112713566560397) (lf 1720402) (lf 112713566560397) (lf 112713566560397)) (node (lf 9076870068535266164902) (lf 9002902911963730853926) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3350935))) (node (node (node (lf 9961593105863934074890) (lf 3408241) (lf 9961593105863934074890) (lf 9961593105863934074890)) (node (lf 3825639449) (lf 7600878300367170224158) (lf 3825639449) (lf 3825639449)) (node (lf 64327135158341) (lf 9076870017950147264524) (lf 64327135158341) (lf 64327135158341)) (node (lf 16175145169) (lf 9076707920249398837318) (lf 16175145169) (lf 16175145169))) (node (node (lf 981886983952629915) (lf 927836086473351212) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 8523341871) (lf 9298059828740921819182) (lf 8523341871) (lf 8523341871)) (node (lf 14564368585) (lf 6567779563046216957974) (lf 14564368585) (lf 14564368585)) (lf 140204578660539)) (node (node (lf 97318121824421) (lf 7822203192758487072784) (lf 97318121824421) (lf 97318121824421)) (node (lf 12101460473106039095364) (lf 97866064740366) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 14967070935) (lf 7453232293481722200100) (lf 14967070935) (lf 14967070935)) (lf 3424537)) (node (node (lf 102816619602099) (lf 9298239960631389061144) (lf 102816619602099) (lf 102816619602099)) (node (lf 43435743043599) (lf 130855037943876) (lf 43435743043599) (lf 43435743043599)) (node (lf 136905372803273) (lf 127556503011396) (lf 136905372803273) (lf 136905372803273)) (lf 3260743))) (node (node (node (lf 12147990681) (lf 3506553) (lf 12147990681) (lf 12147990681)) (node (lf 1531963) (lf 9298113863140357341214) (lf 1531963) (lf 1531963)) (node (lf 134705007206597) (lf 9002749776382260445198) (lf 134705007206597) (lf 134705007206597)) (node (lf 1135043461982748884) (lf 9224471042715391262824) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 52228882915351) (lf 927843783054745658) (lf 52228882915351) (lf 52228882915351)) (node (lf 1564861) (lf 7822347328837284118582) (lf 1564861) (lf 1564861)) (node (lf 104576584825608357357961242) (lf 135249997512726) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 16980549821)) (node (node (lf 11879686309) (lf 9298239956233342550032) (lf 11879686309) (lf 11879686309)) (node (lf 58829174317131) (lf 127553416003606) (lf 58829174317131) (lf 58829174317131)) (node (lf 1827037) (lf 7748434241857140441124) (lf 1827037) (lf 1827037)) (lf 3326245)) (node (node (lf 12416622771) (lf 9371702679952213475356) (lf 12416622771) (lf 12416622771)) (node (lf 122609439695047) (lf 134155988795496) (lf 122609439695047) (lf 122609439695047)) (node (lf 16846282987) (lf 135253487173706) (lf 16846282987) (lf 16846282987)) (lf 3359055)))) (node (node (node (node (lf 108862792450190) (lf 3539287) (lf 108862792450190) (lf 108862792450190)) (node (lf 30239992635415) (lf 7896134290838605381660) (lf 30239992635415) (lf 30239992635415)) (node (lf 7583965257) (lf 91268860657676) (lf 7583965257) (lf 7583965257)) (node (lf 69826438324303) (lf 9076680887656518287410) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 14429659287) (lf 3539327) (lf 14429659287) (lf 14429659287)) (node (lf 4094124085) (lf 7896107275837910876200) (lf 4094124085) (lf 4094124085)) (node (lf 135804250415315) (lf 9076599803072016171022) (lf 135804250415315) (lf 135804250415315)) (lf 1144050661371723958)) (node (node (lf 10773132750418941878306) (lf 1117010363385823267) (lf 10773132750418941878306) (lf 10773132750418941878306)) (node (lf 117111747322053) (lf 9298122896727891165262) (lf 117111747322053) (lf 117111747322053)) (node (lf 9224371956933029609626) (lf 9076870023447705403414) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3195139)) (node (node (lf 1071953480082833550) (lf 9297915701458217795608) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 1679437) (lf 107763280150566) (lf 1679437) (lf 1679437)) (node (lf 16443547813) (lf 130853024677926) (lf 16443547813) (lf 16443547813)) (lf 3277107))) (node (node (node (lf 112161729937549) (lf 3309923) (lf 112161729937549) (lf 112161729937549)) (node (lf 135801968320663) (lf 7822176178857304195102) (lf 135801968320663) (lf 135801968320663)) (node (lf 1522263958689046594) (lf 135249326424076) (lf 1522263958689046594) (lf 1522263958689046594)) (node (lf 9372026984762365821102) (lf 8560181070686570725444) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 50029859659787) (lf 927828389891956766) (lf 50029859659787) (lf 50029859659787)) (node (lf 16980091053) (lf 9372026945722454507560) (lf 16980091053) (lf 16980091053)) (node (lf 1777753) (lf 8781695092272004923406) (lf 1777753) (lf 1777753)) (lf 1121530463204868280)) (node (node (lf 12282306727) (lf 7822122127965194256400) (lf 12282306727) (lf 12282306727)) (node (lf 14430052551) (lf 90169349013516) (lf 14430052551) (lf 14430052551)) (node (lf 16980353229) (lf 134150754304026) (lf 16980353229) (lf 16980353229)) (lf 3211535)) (node (node (lf 11879686313) (lf 8855337958876459368472) (lf 11879686313) (lf 11879686313)) (node (lf 14027432133) (lf 2015350) (lf 14027432133) (lf 14027432133)) (node (lf 62129453998121) (lf 107764085456946) (lf 62129453998121) (lf 62129453998121)) (lf 3473729))) (node (node (node (lf 13892837519) (lf 3539313) (lf 13892837519) (lf 13892837519)) (node (lf 8120639513) (lf 7600959365160463040542) (lf 8120639513) (lf 8120639513)) (node (lf 12544308438262509879364) (lf 6567716508253387145230) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 66528305913909) (lf 9003056051943247773766) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 51129237069837) (lf 927837185984806947) (lf 51129237069837) (lf 51129237069837)) (node (lf 12819325087) (lf 7896161322331974303790) (lf 12819325087) (lf 12819325087)) (node (lf 14564270233) (lf 9224110709665224228886) (lf 14564270233) (lf 14564270233)) (lf 1144052860663316666)) (node (node (lf 128104984289445) (lf 7600959357463881646096) (lf 128104984289445) (lf 128104984289445)) (node (lf 119310502125765) (lf 127552879132686) (lf 119310502125765) (lf 119310502125765)) (node (lf 14967038159) (lf 97867541135396) (lf 14967038159) (lf 14967038159)) (lf 3277083)) (node (node (lf 12483723443) (lf 7600770212876601507868) (lf 12483723443) (lf 12483723443)) (node (lf 52232104501263) (lf 127556637229126) (lf 52232104501263) (lf 52232104501263)) (node (lf 9150666052579048063144) (lf 137452107808836) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3457353))) (node (node (node (lf 12080873624) (lf 3277179) (lf 12080873624) (lf 12080873624)) (node (lf 67624193450035) (lf 9372026940224896368670) (lf 67624193450035) (lf 67624193450035)) (node (lf 9003002018649834406084) (lf 7453232281387094294542) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 2023543)) (node (node (lf 87421577519247) (lf 927851479636181059) (lf 87421577519247) (lf 87421577519247)) (node (lf 1548465) (lf 8855392018564662329398) (lf 1548465) (lf 1548465)) (node (lf 121510733439131) (lf 9076599807470062682134) (lf 121510733439131) (lf 121510733439131)) (lf 14093884496544902398014)) (node (node (lf 11611185293) (lf 7600761203478323494936) (lf 11611185293) (lf 11611185293)) (node (lf 58829040082955) (lf 1261594) (lf 58829040082955) (lf 58829040082955)) (node (lf 1810641) (lf 7453367401470543560740) (lf 1810641) (lf 1810641)) (lf 3260711)) (node (node (lf 134702859460787) (lf 9297942725255005323292) (lf 134702859460787) (lf 134702859460787)) (node (lf 122609439694991) (lf 137455329034356) (lf 122609439694991) (lf 122609439694991)) (node (lf 16980467917) (lf 134154512400466) (lf 16980467917) (lf 16980467917)) (lf 3490127))))) (node (node (node (node (node (lf 1161964990027087876) (lf 3293523) (lf 1161964990027087876) (lf 1161964990027087876)) (node (lf 134702591025317) (lf 7896026204447548293148) (lf 134702591025317) (lf 134702591025317)) (node (lf 8191291231262545068174) (lf 7305550241306580729868) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1135039063198040236) (lf 135255500439656) (lf 1135039063198040236) (lf 1135039063198040236))) (node (node (lf 30238650343447) (lf 3416479) (lf 30238650343447) (lf 30238650343447)) (node (lf 138001394393243) (lf 7822203205952626606120) (lf 138001394393243) (lf 138001394393243)) (node (lf 52232641470487) (lf 111060204470286) (lf 52232641470487) (lf 52232641470487)) (lf 1684415537923154006)) (node (node (lf 122608365592731) (lf 1144024264971190339) (lf 122608365592731) (lf 122608365592731)) (node (lf 614467) (lf 9372080996614564446262) (lf 614467) (lf 614467)) (node (lf 138003676356819) (lf 9076680872263355498518) (lf 138003676356819) (lf 138003676356819)) (lf 140204578889919)) (node (node (lf 61026184060967) (lf 6198817661073102192664) (lf 61026184060967) (lf 61026184060967)) (node (lf 99739700883462732043010058) (lf 1343524) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1925349) (lf 9224263839749136498724) (lf 1925349) (lf 1925349)) (lf 3457321))) (node (node (node (lf 5033287691) (lf 3375457) (lf 5033287691) (lf 5033287691)) (node (lf 93696104730989123407757334) (lf 9371900838335818137628) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 16174948559) (lf 8560036924712169029644) (lf 16174948559) (lf 16174948559)) (node (lf 13503521126143666798638) (lf 9076689894855773044786) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 963870386419859607) (lf 783709902542848024) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 4094009373) (lf 8855364989270316662824) (lf 4094009373) (lf 4094009373)) (node (lf 135804653068499) (lf 9076680867865308987406) (lf 135804653068499) (lf 135804653068499)) (lf 66528440393833)) (node (node (lf 125905692598437) (lf 1144050653250650147) (lf 125905692598437) (lf 125905692598437)) (node (lf 125358554284229) (lf 9298122900026426048596) (lf 125358554284229) (lf 125358554284229)) (node (lf 8389369941) (lf 90170288537626) (lf 8389369941) (lf 8389369941)) (lf 3293443)) (node (node (lf 3288719401) (lf 7895990173451506008088) (lf 3288719401) (lf 3288719401)) (node (lf 12249052440094493458444) (lf 134151559610406) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 15638257831) (lf 7305793449980110340134) (lf 15638257831) (lf 15638257831)) (lf 3359031))) (node (node (node (lf 43432789811215) (lf 3342697) (lf 43432789811215) (lf 43432789811215)) (node (lf 9076653869361651826838) (lf 7379481342685233922078) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14363033811) (lf 8560181039900245147660) (lf 14363033811) (lf 14363033811)) (node (lf 1657386792661942320) (lf 8781695121958818873412) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 10404369013426501148682) (lf 1116979577060089886) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 4228341807) (lf 9297978763947629002798) (lf 4228341807) (lf 4228341807)) (node (lf 5973385289) (lf 9076870019049658892302) (lf 5973385289) (lf 5973385289)) (lf 13946306041455445885018)) (node (node (lf 31338833174565) (lf 7822131135164449013776) (lf 31338833174565) (lf 31338833174565)) (node (lf 1646665) (lf 108861046964236) (lf 1646665) (lf 1646665)) (node (lf 6376087583) (lf 8781451904489196240922) (lf 6376087583) (lf 6376087583)) (lf 3522833)) (node (node (lf 16174686353) (lf 9298086838244058185752) (lf 16174686353) (lf 16174686353)) (node (lf 13758931085) (lf 127555295051826) (lf 13758931085) (lf 13758931085)) (node (lf 1621361843598065704) (lf 130853829984306) (lf 1621361843598065704) (lf 1621361843598065704)) (lf 3195205))) (node (node (node (lf 97316511015053) (lf 3228023) (lf 97316511015053) (lf 97316511015053)) (node (lf 12416622761) (lf 7822347315643144585246) (lf 12416622761) (lf 12416622761)) (node (lf 14832804051) (lf 9224047654872394416142) (lf 14832804051) (lf 14832804051)) (node (lf 1675407238955171892) (lf 8781695125257353756746) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 14832345243) (lf 1135002771931029550) (lf 14832345243) (lf 14832345243)) (node (lf 12819226783) (lf 9371909855430677545006) (lf 12819226783) (lf 12819226783)) (node (lf 51133398212635) (lf 107762206408726) (lf 51133398212635) (lf 51133398212635)) (lf 1711436586065756252)) (node (node (lf 1044936279962468516) (lf 7822347307946563190800) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 128107668906181) (lf 84672461881366) (lf 128107668906181) (lf 128107668906181)) (node (lf 17114587295) (lf 127554355527716) (lf 17114587295) (lf 17114587295)) (lf 3440927)) (node (node (lf 33538661834789) (lf 9371657643955939688476) (lf 33538661834789) (lf 33538661834789)) (node (lf 100949364644900102929465358) (lf 115462277578826) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1925227) (lf 134153707094086) (lf 1925227) (lf 1925227)) (lf 3244363)))) (node (node (node (node (lf 1170973288927690757) (lf 3424597) (lf 1170973288927690757) (lf 1170973288927690757)) (node (lf 16443154597) (lf 7600959364060951412764) (lf 16443154597) (lf 16443154597)) (node (lf 8781650092016033906830) (lf 9002650696090946486284) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1135039062795190444) (lf 137454926381166) (lf 1135039062795190444) (lf 1135039062795190444))) (node (node (lf 1252030385236410391) (lf 3539325) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 138001260109979) (lf 7379517376979811090472) (lf 138001260109979) (lf 138001260109979)) (node (lf 65427317907479) (lf 134149948997646) (lf 65427317907479) (lf 65427317907479)) (lf 140204444672231)) (node (node (lf 999903581552459918) (lf 1080977167783411779) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 42336097181701) (lf 7896161336625625464904) (lf 42336097181701) (lf 42336097181701)) (node (lf 138003676356763) (lf 9076707893861119770646) (lf 138003676356763) (lf 138003676356763)) (lf 140204310388959)) (node (node (lf 11142328850567662002190) (lf 7822131139562495524888) (lf 11142328850567662002190) (lf 11142328850567662002190)) (node (lf 120410416455883) (lf 115459727441956) (lf 120410416455883) (lf 120410416455883)) (node (lf 16443580645) (lf 9224480012531250675748) (lf 16443580645) (lf 16443580645)) (lf 3457325))) (node (node (node (lf 42334217674763) (lf 3490145) (lf 42334217674763) (lf 42334217674763)) (node (lf 135802102669479) (lf 9298239962830412316700) (lf 135802102669479) (lf 135802102669479)) (node (lf 14027432081) (lf 107761535320076) (lf 14027432081) (lf 14027432081)) (node (lf 132507192058063) (lf 9224416969833048768562) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 153937533927449) (lf 927827290380328988) (lf 153937533927449) (lf 153937533927449)) (node (lf 12685107373) (lf 8855392010868080934952) (lf 12685107373) (lf 12685107373)) (node (lf 135804116164759) (lf 9076689875064563744782) (lf 135804116164759) (lf 135804116164759)) (lf 136905775554777)) (node (node (lf 125356406571173) (lf 7379382255796850196496) (lf 125356406571173) (lf 125356406571173)) (node (lf 12027664488512367419458) (lf 9372081013107238862932) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 14832853205) (lf 97866870046746) (lf 14832853205) (lf 14832853205)) (lf 3391749)) (node (node (lf 3288702993) (lf 7822239225953552613400) (lf 3288702993) (lf 3288702993)) (node (lf 114912724082829) (lf 1605700) (lf 114912724082829) (lf 114912724082829)) (node (lf 16577781959) (lf 9076680881059448520742) (lf 16577781959) (lf 16577781959)) (lf 3440955))) (node (node (node (lf 43433863536651) (lf 3309935) (lf 43433863536651) (lf 43433863536651)) (node (lf 3825655833) (lf 6863008537417445982238) (lf 3825655833) (lf 3825655833)) (node (lf 48933972369477) (lf 8560199054298754662412) (lf 48933972369477) (lf 48933972369477)) (node (lf 16175194321) (lf 7748542346939895201862) (lf 16175194321) (lf 16175194321))) (node (node (lf 120409073901723) (lf 1116985074618007587) (lf 120409073901723) (lf 120409073901723)) (node (lf 4228309023) (lf 7600959373956556062766) (lf 4228309023) (lf 4228309023)) (node (lf 14564384969) (lf 84672461881366) (lf 14564384969) (lf 14564384969)) (lf 13946306040904549089338)) (node (node (lf 10920724719606218145828) (lf 7895963147455695224848) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 57729796874311) (lf 90169483231246) (lf 57729796874311) (lf 57729796874311)) (node (lf 8523604047) (lf 91270471270436) (lf 8523604047) (lf 8523604047)) (lf 3326231)) (node (node (lf 1378131176279400482) (lf 9371900836136794882072) (lf 1378131176279400482) (lf 1378131176279400482)) (node (lf 44535523106831) (lf 108864805060676) (lf 44535523106831) (lf 44535523106831)) (node (lf 136904835915945) (lf 108864805060676) (lf 136904835915945) (lf 136904835915945)) (lf 3162439))) (node (node (node (lf 936845489248256140) (lf 3342711) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 16711622825) (lf 9371873817837565493278) (lf 16711622825) (lf 16711622825)) (node (lf 134704738771141) (lf 7231862345302922264590) (lf 134704738771141) (lf 134704738771141)) (node (lf 139104664461525) (lf 9003083080138081812562) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 990895282651873420) (lf 837769590745808950) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 499769) (lf 9371783759039157452854) (lf 499769) (lf 499769)) (node (lf 50033349713947) (lf 127553416003606) (lf 50033349713947) (lf 50033349713947)) (lf 16980599005)) (node (node (lf 33538124849165) (lf 9298113855443775946768) (lf 33538124849165) (lf 33538124849165)) (node (lf 1044953874766045382) (lf 107762206408726) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 761937) (lf 137449960325156) (lf 761937) (lf 761937)) (lf 3195173)) (node (node (lf 11363464596172608782372) (lf 7822176177757792567324) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 114912858300559) (lf 135253487173706) (lf 114912858300559) (lf 114912858300559)) (node (lf 1958123) (lf 127556905664586) (lf 1958123) (lf 1958123)) (lf 3440973)))) (node (node (node (node (lf 1368215) (lf 3359063) (lf 1368215) (lf 1368215)) (node (lf 31339772796951) (lf 9298059818845317169180) (lf 31339772796951) (lf 31339772796951)) (node (lf 5436465169) (lf 6125057699778824273932) (lf 5436465169) (lf 5436465169)) (node (lf 69826572574799) (lf 7305793456577180106802) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 10671562903) (lf 3441023) (lf 10671562903) (lf 10671562903)) (node (lf 1126003273486450842) (lf 9297978760649094119464) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 103367511432038939215052822) (lf 7453286324582622838798) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 140204310323383)) (node (node (lf 417827) (lf 1080980466318344259) (lf 417827) (lf 417827)) (node (lf 11953832472922519257092) (lf 9298239987019668127816) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 138003407790235) (lf 9076843001849941131286) (lf 138003407790235) (lf 138003407790235)) (lf 1148553160883421374)) (node (node (lf 131404458746023) (lf 6715371531134182948888) (lf 131404458746023) (lf 131404458746023)) (node (lf 128656686547147) (lf 137449960325156) (lf 128656686547147) (lf 128656686547147)) (node (lf 1876165) (lf 111061815083046) (lf 1876165) (lf 1876165)) (lf 3162419))) (node (node (node (lf 112711552966797) (lf 3195235) (lf 112711552966797) (lf 112711552966797)) (node (lf 135801968418967) (lf 6715371534432717832222) (lf 135801968418967) (lf 135801968418967)) (node (lf 1728595) (lf 127552744914956) (lf 1728595) (lf 1728595)) (node (lf 9372026984762366017742) (lf 9224480020227832070194) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 118759605084310) (lf 837756396606275614) (lf 118759605084310) (lf 118759605084310)) (node (lf 12685058205) (lf 9298122875837170237480) (lf 12685058205) (lf 12685058205)) (node (lf 9076770979996205891734) (lf 9076707889463073259534) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 1121531563521933496)) (node (node (lf 1324087979945549858) (lf 9297843639466133225488) (lf 1324087979945549858) (lf 1324087979945549858)) (node (lf 118211393167559) (lf 78074720927756) (lf 118211393167559) (lf 118211393167559)) (node (lf 14832804045) (lf 115459056353306) (lf 14832804045) (lf 14832804045)) (lf 3547567)) (node (node (lf 7583703057) (lf 7600959361861928157208) (lf 7583703057) (lf 7583703057)) (node (lf 14832738507) (lf 1900648) (lf 14832738507) (lf 14832738507)) (node (lf 1908841) (lf 8781559997477323096102) (lf 1908841) (lf 1908841)) (lf 3375425))) (node (node (node (lf 9961593105864873598986) (lf 3457393) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 8120639541) (lf 7822239229252087496734) (lf 8120639541) (lf 8120639541)) (node (lf 102762974726248130400632900) (lf 6051207674188580175886) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16175145137) (lf 9076743949046417866822) (lf 16175145137) (lf 16175145137))) (node (node (lf 119859250954395) (lf 837765192699297838) (lf 119859250954395) (lf 119859250954395)) (node (lf 8523341855) (lf 7822347324439237607470) (lf 8523341855) (lf 8523341855)) (node (lf 16711885013) (lf 7305649325995941199894) (lf 16711885013) (lf 16711885013)) (lf 138004481663163)) (node (node (lf 101716168335525) (lf 9297942718657935556624) (lf 101716168335525) (lf 101716168335525)) (node (lf 12101532535098593321030) (lf 107761669537806) (lf 12101532535098593321030) (lf 12101532535098593321030)) (node (lf 14967070927) (lf 7748380198661611896868) (lf 14967070927) (lf 14967070927)) (lf 3490073)) (node (node (lf 102266796671155) (lf 9372026936926361485336) (lf 102266796671155) (lf 102266796671155)) (node (lf 61029271330891) (lf 135253084520516) (lf 61029271330891) (lf 61029271330891)) (node (lf 132506789159081) (lf 130855037943876) (lf 132506789159081) (lf 132506789159081)) (lf 3293511))) (node (node (node (lf 14295474329) (lf 3187075) (lf 14295474329) (lf 14295474329)) (node (lf 33539064487963) (lf 9298122870339612098590) (lf 33539064487963) (lf 33539064487963)) (node (lf 14832804037) (lf 9076536752677232869390) (lf 14832804037) (lf 14832804037)) (node (lf 1135043461982748852) (lf 9224480049914646020200) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 10551960982613777399830) (lf 963872580610580538) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1564857) (lf 9298086854736732602422) (lf 1564857) (lf 1564857)) (node (lf 104576584825608357357895706) (lf 137449020801046) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 1139548161054572732)) (node (node (lf 11879686285) (lf 5829873772398985314328) (lf 11879686285) (lf 11879686285)) (node (lf 43435877294091) (lf 135249997512726) (lf 43435877294091) (lf 43435877294091)) (node (lf 1827033) (lf 8781451909986754379812) (lf 1827033) (lf 1827033)) (lf 3162407)) (node (node (lf 134702591025331) (lf 7600842270470639566876) (lf 134702591025331) (lf 134702591025331)) (node (lf 131405532717255) (lf 135255500439656) (lf 131405532717255) (lf 131405532717255)) (node (lf 16040943819) (lf 137452510462026) (lf 16040943819) (lf 16040943819)) (lf 3408207)))) (node (node (node (node (lf 1006739467) (lf 3359067) (lf 1006739467) (lf 1006739467)) (node (lf 65424633258023) (lf 8855364982673246896156) (lf 65424633258023) (lf 65424633258023)) (node (lf 5436416017) (lf 6567788564747913576460) (lf 5436416017) (lf 5436416017)) (node (lf 69826438324271) (lf 7453376416366379712562) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 118209782161559) (lf 711647910458277904) (lf 118209782161559) (lf 118209782161559)) (node (lf 4094124077) (lf 8855337967672552390696) (lf 4094124077) (lf 4094124077)) (node (lf 119311441748119) (lf 9224173755661961019406) (lf 119311441748119) (lf 119311441748119)) (lf 1144050661371592886)) (node (node (lf 10773096719422698307588) (lf 1117024657037197347) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 125908377215173) (lf 9371909873022863589454) (lf 125908377215173) (lf 125908377215173)) (node (lf 6241869909) (lf 9224443976037650251798) (lf 6241869909) (lf 6241869909)) (lf 3219847)) (node (node (lf 1071961176731410574) (lf 9371702677753190219800) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 44535388921925) (lf 108862791794726) (lf 44535388921925) (lf 44535388921925)) (node (lf 15369543845) (lf 134151559610406) (lf 15369543845) (lf 15369543845)) (lf 3309875))) (node (node (node (lf 112161730035853) (lf 3342691) (lf 112161730035853) (lf 112161730035853)) (node (lf 7010591510958326464662) (lf 7895963155152276619294) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1522266157712302146) (lf 137448349712396) (lf 1522266157712302146) (lf 1522266157712302146)) (node (lf 9372026984762097385646) (lf 8781541999571487998020) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 50031738740763) (lf 954849988058832926) (lf 50031738740763) (lf 50031738740763)) (node (lf 16980091037) (lf 9372080988917983051816) (lf 16980091037) (lf 16980091037)) (node (lf 5973401685) (lf 9003056021156922195982) (lf 5973401685) (lf 5973401685)) (lf 2056315)) (node (node (lf 12282355879) (lf 7895909104260166680592) (lf 12282355879) (lf 12282355879)) (node (lf 127008023109831) (lf 91268860657676) (lf 127008023109831) (lf 127008023109831)) (node (lf 14832738461) (lf 135250265948186) (lf 14832738461) (lf 14832738461)) (lf 3244303)) (node (node (lf 11879686289) (lf 9298059816646293913624) (lf 11879686289) (lf 11879686289)) (node (lf 114912724033677) (lf 2048122) (lf 114912724033677) (lf 114912724033677)) (node (lf 66527500509225) (lf 108863597101106) (lf 66527500509225) (lf 66527500509225)) (lf 3506497))) (node (node (node (lf 927837191354318991) (lf 3178869) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 12416639157) (lf 7822320294045380313118) (lf 12416639157) (lf 12416639157)) (node (lf 12544308438262711230532) (lf 8559964868217642598414) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 68727329169461) (lf 9076843028238220197958) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1279072875734867994) (lf 927837185984978990) (lf 1279072875734867994) (lf 1279072875734867994)) (node (lf 17114325179) (lf 8855392014166615818286) (lf 17114325179) (lf 17114325179)) (node (lf 16711884953) (lf 91269531746326) (lf 16711884953) (lf 16711884953)) (lf 1135045110511911098)) (node (node (lf 128105521160357) (lf 7822320286348798918672) (lf 128105521160357) (lf 128105521160357)) (node (lf 128106595147973) (lf 130851414065166) (lf 128106595147973) (lf 128106595147973)) (node (lf 17114587351) (lf 107763145932836) (lf 17114587351) (lf 17114587351)) (lf 3293467)) (node (node (lf 12483739827) (lf 7822131141761518780444) (lf 12483739827) (lf 12483739827)) (node (lf 61028197523471) (lf 130855172161606) (lf 61028197523471) (lf 61028197523471)) (node (lf 8855486620552901755048) (lf 111063962566726) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3490121))) (node (node (node (lf 14228357272) (lf 3309947) (lf 14228357272) (lf 14228357272)) (node (lf 67623924949019) (lf 9372080983420424912926) (lf 67623924949019) (lf 67623924949019)) (node (lf 1761367) (lf 9076545759876487626766) (lf 1761367) (lf 1761367)) (lf 69827109511255)) (node (node (lf 105014032031895) (lf 954873077803057219) (lf 105014032031895) (lf 105014032031895)) (node (lf 1515697) (lf 9298113876334496874550) (lf 1515697) (lf 1515697)) (node (lf 138003542139083) (lf 9224173760060007530518) (lf 138003542139083) (lf 138003542139083)) (lf 14093884496544365527102)) (node (node (lf 12684992653) (lf 7822122132363240767512) (lf 12684992653) (lf 12684992653)) (node (lf 58829979639883) (lf 97866870046746) (lf 58829979639883) (lf 58829979639883)) (node (lf 1777873) (lf 7453376408669798318116) (lf 1777873) (lf 1777873)) (lf 3309863)) (node (node (lf 12148170917) (lf 9371729701549977747484) (lf 12148170917) (lf 12148170917)) (node (lf 131405532717199) (lf 137455463252086) (lf 131405532717199) (lf 131405532717199)) (node (lf 16980517069) (lf 135254024044626) (lf 16980517069) (lf 16980517069)) (lf 3162451))))))
set_option maxRecDepth 524288 in
private def p28406 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3ee63cc87d190f21f44198c30506613dbe0898f6e9db70c1476d8e8090d321a4425487b9d061f1a367c6fb0d9d1c8e391887a9d4b045c7524ed9860a045476c413982721c9e00387270efd3d6613f8f589f6f17a437d8869109618a27dac583000e1c9c41e4fb38a26112a7d8c305066a3ebe00387d110f21c7241dc83b08813eb63bc81369dc31bec3144e958fca18a4424c879109120fe41f8582907320e474a4e9f822a3b8239fc0f300ae001c74f873e9f570964057466f8cde162a7d4c1b50b7a192a7d3c1bf00dd213e2f5862707121fac4274fa58ab21c5a7d1c55f09650db621a81c700e10dae1b5857f06d93e8621585310b013e7e0d586468ce319c47cec5390ded3e6e15586e89d9316342b382eb0e2e1c542d18ec89f33165c1924f97899e15747cac4250b013e0e2f7864087530c3420c83a89efb15cc7be80fa8e8711b422440ab8ae61d0c05547818f0204da3f0c35f1f05096e12d81528e8f1d1c3e187e09f27216c3a2c8310e893dfe2c78f888e6b14b439a8f7e81bf14b415580de8ec720c43b1476b8b36162a39bc7370ed53e462ca86069f1f1ef43254f8d841e060206fc0df0e6b1d8c39a888d0dd53e2e2c98f898b46162a7c3c59f064d0386155852d01c11e1e42c87868eab21cc3aa4f858f760bca7c1c5910bb51e363c682f29ea73d4c17948138e6a204a3d5c7370f551e9e44987a690eb097435480af10ea1d5e41887569f0306ac325409f813e02da7bfc2ab01c13df63b288268e871d54439882a8e671ccc3a14f7b90a61d9644987649ef3165c1944f778f32219643c88648e4b1c9400341cf822a073a7bac59d02593dce2ce86769ee31624302474188f61d027b7c31b1ece0482771c7370e8d3a3e747858290af01ec01f48358b3a3b8a307c8350b05182e39988568bcb183c2c3860a8bc717942c285e28fbb21643ee478b8e6e1e2a3a0c59b0651019603287318e821cc43aa80ae9edb005c05b4f6b9d2e1f3a7b4c1b70842192a442c88711093d9e3b987cb904a1f2a7b2c4e308fe112a3acc7370eb13d8e09281628f8b004405b463f8b061f1443b88348c7b18fc2c4863c9ec30a3c0ef4f5f860e009c1c44f5d888220160038805109a1c927adc5a90c6d3b663bc81388f031e0476c83329eb308747594f578ac616027aac1bd024a0582128c4c304a20b3434182f30d563d4e43887ba8ec31d840704f518b220ca279fc5731e7e117a7a7c5730dfa22444134f4d85623d2e16c83009e93165c1934f47888e146a7a2c59f02593d0e2c9812c931301240238988880f10942ab8acf080e16041c784d50651307e1108223183d2b3e2978531065129764c6804513451ee63dc82f2880f10942038580948f29740248047148d297652e8045159d3cee79d82f2880f0d742034a998e6e20ca438c73110e11d862b98761110e20a2540ca9905aa2a023c6c7b9110e1e327a0c53f006e03ba79fc829101b221c406482f8e6a20bc2b94f3d8672007279dc7b71123224c448474990f21d223d1c8870f453ce626d86ba9e6f031c401875b90d21d6a79ac27f1b793cce2c883269e6317c43064f2f851608c40ef4f2d8be21822795c1bd056a04940c04f29824a3c9e15a82109e4b169c2c54f238b1a162a790c4d508560c741b84f1f8b5a065c38586409e3b1c2c31c4f1b840a055c0964f1980fa3c4c0414f1784da3c4a78ac1ff03b93c4e26c80b69e23137405b4f0f85ba0422786c7e7100521fe00080c70d9a1d7c412887e9e173c0c3e94f098b56162a778c2ab1de13c1e2d4858a9e0b015c3bd8f0390d21cfa780c54b0e013bfe0ff81da9dfb11ac6f04efb8e0616a43514ef98956112a3d6c8930f593bde2fb839a9deb17d42c54ef38b5616bc7064ef18a5a0bcc07087b9110e1d823dec2f310ae21643de4eef88d61122776c8031dd721a443d481f8ae6207c44988269dd30d7c1a24ee78b3a162a40bc893102d3b9642987f591261fd2771c20f025d3b863bc8134906f20dc2c14edf8efa1d2e426874a8faf20943eb4ea19d420e32390c721000d3b7623584468e53001c393c7290e4d1cb639687809db71e0419a8ed98e5a1f6238fc71f060a1f4419a4ed786123b4239ec8790e793ace08a8eb302713b563eb88250efd3b4e18484891da30cd42208ecf8fa221e440047e790d21f9a766c31b0e371f1438d87198e32001a765c00d02453abe08a8eae8eeb1cb43ba4ec98be2162a763c5f10b2e162a762c3b5065110fe184843e9d873a5c3ff4e91800e3a440914eb9822a3ae2403c825100d20ee41d85829d83160c21f883b90763afe42688048ef3160c3bc8879106d3af6184844103a63aee40388250f3d3ae60c581389d6f052409b4eb5822a087c752c5831d4a074a759c7790e3e1e640e94eb19d061e620e7c1cf0f321c7c3bc81369d5f087c0e94ead9076160a3cbc7970edb21dc3b64eab9d523a942c14ea983d2074239dc8770e753a9e23580829d4b20ec3cec84d0f393a8e1c58ea1800e1f9c74fc8690e413a6e74d838c8fd720943f54e9d87163a6e39187e69d333a343f24e9790ee1f1274ac3070b053a4e10186769d231db443b87189d1f20dc746c8790fa11c8e3918e8b9072160a744c019048d3a1e256844a9d0b21a441c4e8390f21de2740c115027139fe2d8869c839b045c0e64e7d822e073a21dc3090875) (ReplayFast.packedGroup 6 0x43ee041807f04d202da87cc64d0c110a662f88f22852f0a5c17a8298a1ef1a1431450f5873a43ce1e68396a1e3062c75950ef803e1ca2876c31b0f962182391c7230d993d9e00683191ece0482875c14302593d3e2a982d71e9d43a616b86fea1c7438c18d498193c2021c4c0497b93b602244bd50e791221bfa872c51501a5438e089863e9f5b04547d650e1843a39f286fc4ef087d4376014838c9dc3003418b440988123b8286dc00d068e0c6286cc4550631435e75690d58f3a39f2869c76d0245434608a87791d71433e3b68ecaa19b0ed41cb50cb88da111a864c47b064d3f361108fcca18f087c76d50c5801a0c6a861c14902693e7e7cf81d0a18312347e04e9d860e3a7285fc5950b1542f610981e103b542ee0a19052a17317bc2c550b78226003485450b5873a0c5a859cfed06691a1e3538686a1633d9c09150af8fae0cc2856c18b026942ae0128728a15318fc18c50a78b32162a852c8850e5d428e08b8582a14313b4220509f822a3a2a84ec0b70101426e2f49099843a3a9284bc00d023d184e30985829f3f3aec21f46e583563e7c429885b10ba2244742882f0dca1bfa84ac76f1d0604da849c82b0b8d424639381368fa30e243e887e4a11f17cc1dd8396a11b0d3418b908b9ed60cc2844c5ef0c6d421e2f98396a10b099435d42f18f7e1ce4399875500c60bc4057508381de0adc04050818a5e147283fc4d5099a0d1283ec515089141ee1a385dea0f31a94345507787a60e2283ac48906693f1e7e38e7ca0e722143dc5071891a10f2837c44d09c61122836c04900c541ae2ec8678a0d3087c09b5067844604da832c47f1037113422347b390361eca831c5a10b15418628a844aa0bf08840e9505d856a06e4180505b87d23b943244f1d8bea065c78e50598d4e171a82bc4550ccd415610f8e7c8cc71a9c331505383c204b2828c21f204704dc0a19022a09f04b433c81430d4a04dc345904d90d61df2811d0230259412e435868ca093190c2e2504781e20252809c48d2025411624483329e773cec37f50438fce0e2a820c44d09c610fa7d3c42f1f4d1b46368867aa07f11fc19a503d8f3a1c9281dc449088e126c81650398dbe1b6c1728fa490bf099435c424987aa217a122c24905ee091242fc85f066140de2c8835f064940d62338448a06711ac22384490646126c1ad902ca06311ac799502f84de1ae23eec7dd0f7d40b627d85070b0140ae111884aa05311a4223502780ce00e27e8c0e31d6e01fc0418287051a3f4238dc71b062d40961ea87d70669408e0f08e7c90730e243f38838a0430a3c75b501f868e0c8280ec38d1e1a10fa80dc6f90d1940662fa876aa02f163c2c5501584423fe2809c223012940462118324a01f0f4c19a500d87a60cba805c2231d0140263a48094a00f138c1c64e999d320e3243bc87710d940163b487b29d1f3a3c1995003873a1134194500189a21ae27ffc4e308813ff62c8858a9ff700345ce4ff983d239f27fbc347089a0c9a7fac68b0b7e04da7f9c34d0665262616889890dfd3fc643b85829fdf0ccc7f6cecf08793fae049874b0e493fa63948fe78f3e39f27f1c2871fc5081e10381571ee93f9621780709fc70a341804fe189be02027efc20b025d3f7617181109fb707840e84fd983c219e27ebc20310f1335e244848d19ad3f560d58f849533060c54c4fd3887a3aec73e4fd184d20c027e7c009023d3f3641b8fcb90ca1a2a7d5c5f50b563b9a52ec45508792626417889a9127038c01f48878b3e0ca243cc28f03b921de403843c90e73a641c4485f871221661a3839d0649213e21e8ec30635213637c8686908713bc220484187aa0cd241ec0e3010520ce32388318c161efa416c307109d20964c48a5c904713247d547c384da02da1d4c52507510c56181831486370c0c18d431986060c6218bc303062d047e089811e865f0c141974333860a0cca091c113024504860898120823b044c08e4389860e0e221c5c30707150e1e1838386871b0c1c1c647958f861e523c8c7c30f21206e41888228ffb20c440d47df90621ff23dac8310fbd1da64188768800f1ed400347a18f6a1e823a7c7b50e9d1d7e412875e8e9b20943a647fb90b21fea3f8c8590fe11e3e42c878e903321cc40c480f90e6203a3edc8730fb51ea643987a8801f221c0074821910e2082015c89300551d76426875c905721e4421482990ee217a413c8771081160e41e85828ae720cc2b947bf905a15ca39cc82b0ae51cbe41485728e57209c2b942f38f7e0bca015c7390055003e397800e800f1cac003471d8e3a001a21ec3090879110618484409d53045c75441d1822e074209bc115026d04d608a8134866b0c1419a4fa9883a3ea27aac2671ea93ca61338f289e830aec7a04ed182a21eee17987bb0f0b21cc3c24a998c860f3431d47c185e615cc54c87c09d6f038c06b47b78f6e0bca742c2f30f861f02425c1151d6d103e18284891da110262c18e85109506862078579081106760ce82f903411cfe012873e9dc317a47704781860a1e023c9c8930f253f26746876e8f0304543c04ebd822e3af2768c4ed1da13f1608b8fc49f8f3a343cc4fc583d204727e1c491066925a6535804512d13f06353868a9f7f144c1cd4fbd860a0cd47ddc68b0faa21ae426886a9d97044c765487d909a21f20e9c11703a5)) (q (ReplayFast.packedGroup 6 0x111a918c47f04261a94350522f873a4312916c27f09e23af21dcc3b90b0148ae0f4922984fe13c47cf5227816e3c44912c4d30689488e2719221873a0e6290fc455087a20043ff8e8d1d2e0c6c87a8334a43b201421f4249804e0922439c5eb10e53a862f58ea0a1af045c86b4fcd822e3f327f8c3091fe11c6e181871a88bf132422f4f5d822e3d728bdc5af22f5463e013918e9d57044c7554573882615ca90dc11708e9438e00690e2a35b16748d6513b86b644ea8aed15d072d1cd615587349edf0c0c7b7520d8b424832902c1b7240919260d58648a3eb0abc8fa52198b5247aa8e3c305238d4636130918ca34b0ecc8d251c98bea3c1a7e1c3051f85191e2108646a19317cc8e441678b3643220b2c16705fe05927adc5f51eb546a61b391a8a20717bc88151058bde4412898c5932261445e0149116a267164c89951098bf2442278ec5ad1e393e6e2968f9aa3f716648fd51f785be47da052c2e30149473626b91cca32716648c951b185d646c28c1c2eb230545fe182917ea21709c488551078b2e441a489c2df1225485e2cf83248d071a0c2e35215873a0e5a909c455242341142448feca41f16cc2c5520d8c9a1772905c34d1dc148261ef818b1db5481e17c82ff047d481621080611f26191a901c4910665480611b81daa3ff14cc37b51fd837206622e5c1c50b9618ba8fdc17d0255192630d8648a3f304cc05682270f4e1d428fbc6d50ab21c528fac6d7052547ce2d7836888bf02bc22f880d0ea51cc63988062a3e31a3c2c551ef8b460a62375c52d0dd520c621088311ed147b62f78f06a3d717bc85f51e99d6204da8f3c5a11ff947962f7864d0b4218e2831c5ef20c5478e1ff8ef6a3c30ffc1cd4647836e191a419c1b7084220ca8efc6fb0d1947762f983bb0731476e10181dca18f122486351d98bce3ed2874c55321d1475e39c88190929465640e875901590ae6742885d0c8d076611a81db046a17d438181d90b5a1a7413582b90516475c8ca866b0b15475e13585ad0282064c18051958b5a08d4381869d1df6134435e85f50ba6162a15cc23503bd07661429195057207628eac3b5219a0e648ba91d3880e0c92806d1c70fb20cc2439c3d3064e0ca41a3839d10e64032141c28303b947461848bd186062f42747c305069a3a3a8e7c53501dd02960528561021915ce26085490ae54736135866d0d7901ce0df8072a397136423e4475804a001a237c46f08ea16028e4c3b30731471e08a8006a38b0af40dc8180a38717c437051c1a32213c479b51bf8732108c1cd51bd8be21bb436f51bb90561dba317c62f2373109c32c512b82fa16648c983c70c1244ac30651b78b3e11ac1944ea1860e0f6475051b58fda0e323cdc79b1006074421f81e12367113404151b18ace1c4a8d7c391071e45728d6c2d9025e44e47ba511d86ba0c9a880c4232202112c88e8448a3570c5c1ba8330a353118479951a788c6127c2224eed887e3bb436650e38606438a8d2d10d0aae0e628d1c5a31ff93b061848ec0a00b0b24140900501f146862d2835f0b22177a38fc71f10013d6e3818f5aa33f09d40e8519d8b560d128cdc48d1d79466600088e2a32f1ab433b503da07a074a8cac2850db5464e0be812ea32313c422050638b1a418a8c7c3d51f61463612f918b8b3204b28c4c3df069a0cc283bc5eb20ed12ee0db84210c9112de25d8577096d461e02282d301f546161cf83a10e71460e2b38110a2ff0c0c1838e38a26f44dc0ef810f9e1e0b7408784a922fd44de17191372303043c8bfc55b089545f6278843ea2f71a8c34e84a10d7945e60bd8175060145de0b98179060119c615c8670a2eb0fe41cb51738dda1b6a8b8c5a70bbd45be2d8858aa2db17dc1ff8396a2d7134435a51698bee0e5a8b3c48b0879459621485570819458e08b8baca2c3038c0684e1f877605f401e490d921a45841ec83df1c3d458671583d51c45325e1758567021d3256226808092470b9438a490d993632541e98c9691d30d3418b48e388aa3b0a46ec8e911ba238c311890c91bb186430b88dc9227156436a871291d3244c491861b11d1457e26d84d71f0d45762cf888707320c9426a85570a5e3e528a0c5552281456e1d18316a03b13b480e515989da10fa8abc12f04ce04aa8aac4310cb1454e09582b50259454600d836aa29f1e3c3d8440b8846102a8a6c69d0d46452e26886bca293158c38a492791e224743428926a28f1a9c892d1250b8d129e253844aa28b0d3418c51438a22112a8a0c4cf1f4144fe1ec838ca27b099485f86bca2770ec41ae8580a273098489a513785c602942b08110a26b06f41578300a26705642d385e0a26305640954ec39d860c6a897c83508f93b0e761843ea25b122c76b512b857217fc3388886a253181c30482b90a7b14f437b5127869a171419891258fae2112891c5890b0a1834303842d0cb144862b0810aa23f025419a874f0fb14476266911b8aba160288cc5a90e061a6a88bc5ed09e60e3274dc3071d351a0e7418e8d06661a0c09b5091822a0874848511589a21aea889c5f50b42405a888c4af088d443e0d886468d33157c17286990e2544361d99086a217137c35e51098a220e62883c3c70649441632685a122060ba431b51038b42193431d51018a6214dc22450ff807e00ec0df807081db15ec07690fd88ce) (ReplayFast.packedGroup 6 0x48aa9afc4551d813a860138ea09a3f17a467b4d119a2217b42f48d0c9a2334442f58d1ea6bb425408f4f539ea61aa29adc55f0e294be60e88e7d04fe33dc10e8da299a308846684d859b0a404a7ecc02501e64d3c3924fcda5f2435c7e6844d1fb11ece27b87b305011c8e3718722a6b313c413f9307804a03cc9838724a293452434d5357891a088408b8ead1d4a1d2c75f9013017e11023acc0af0eb222729aac80110123a0c3d0813721764152967c00b259d413e107904ea6a7404c805804b000d4d46228844f0f813f663528fd8a69f1d2c04a534d9d5a21ac8ef487788aa21da9a5c5f907354d262468ebb20bd4d1e0138c7a8e6f1c0407d873711394d16356867881d303a487f53438d5a1a6a875d0eb026d4d06172823ea67b045c3bcc77926794cfe36c82df0e2d4cf610e90d7217604da99dc67b0cea4ce6135911489ff17e427f52b9822a4ae2696c5f51be13346668821d1a594cde13f8d6ea66b17e42c55333886600ea09cc21d02714cc62c68de29b07360c2ce85931cb94cbe181921c8807044c0a48402a65b20ac2e2532b860604547664fe9843a3fa281ec21d20794ca61a3844d06314c6e006931a87930f041e453278bd620fa992c0291b814c8e2ca858d1c094c861ce8ee088071c9c85643f388060fcc2c0531f8a2e4772937c455001a044c18181e924dd1d7e3af81d286f700043e5880706f60c6a3e4c7c906354c762f583d91d354c6e089930ca633145c1cc531789e23b02204c5e908114c560068d60a62716546f3526fa4de1c62988c02118114c3e3bf8136905b0f64416530d86063ed227fd2850a1613fc944530b86063b32984c0c7011a074a983c75d018d21de246822110ee3f02942c39b250a0e62982c2e103314c0e0798f36a6031a9c2468fcc9e6f3cdc21f52ffa5ea0c6a97ec77925e54bee2ce85931c094be62468ff0a5ef431497ad223087d4bce10e8eb8a5e31cb495852ef84fe37aa6c2c0bd0881360e6c1858f1b094bb6705858f1c054bae6f3858f1bc5452635082e5229149ae014926aa5bf496440492dea36b00a41ea90b523694ba613286bca5cf0b7408652e587aa3a64420438189160c147da85830fae201c94b838108814b8e1bf8440a5c340240e952df8916210a39fc30507aa1cfa96ec095017e074a96dc4551fe14b661a69292a5af16642ca8d6a9f5f0c147d79292a5ab115486f52d3860a486c1ea87ed1ebd18fe182863ea5a31c0c36d4c1b801a002c60d52c381e64b0a7ddcfbb240540fe1e6903e9fdb11548b34ecf8042001a402c117060a2012447d2931d9e459a42ec48b08aa3fb494947978f2e07423c5c759111d05460a8878b10b9451622a9144a59f008439452cda1c23ac675892b08ebf031c3af879ea5971244110911ea593163469c52c782d204a2962c30507be062c39f52c389220252960c0a9011d4afe3bf8e8091d3145c1cd463f8c7e23a295ed09502414aee30d8134a57300947da50f3873a43cc198520b869a1f643e6833121ea482a029c025252e03cc02952b78d4a171a855c3052155491e244821f026e491c3bf52b182924ac2804d0090f314ad676f9012a38309fc8e050b5860a11d2410c8210ea53c2e1cc834d2169014e7858052a567050c83452b1843a04da957c091012a093c05752ad8fb220247ff52ab843e1e02251c4a322314a8624592a125254aa61a68bb6a54f0d345c852a58b1a2fca75ec8011d7a1d24951c0bb01294a867678440a53f11546af48818f42220292ec48b060a497294ac39d25294a7622a921d89de00a490e508b869a422c905529b82922e8294cc4f10bd23b0294bc48b06694a561a383228e3f122c38f9166a4930e6c1cb84e3073a3b0a821c48b219a0ed41e692490731201640291668f93410c3e4529389160cca334c6690db50f261e48580a523155c840528f805231a2946d26f0ffd4a2e071807ea5130ebc2c083ed072d4a1e2be853721fd4a161fa83ae9fcb00e47f2803ea50709ac35e528184d2134c05b527fa46e321a062c0db01890ee615681de856f0adc15a83b905fa0adc15a8071007149be006926ea4fb08d40a0526d8b0a49b275dcebb087942c685890c490770c0c41d527b8fb20cca7dccfb903a10ee601f842f00710ebe1d783b8a4f31a9c7e652778bd6323288dc39b237e446a89ec55b021543562c685870b0a15dc38786a3227a1a6a3b8c12121aa1dc293ac17f24e705dc18052718df21a72937c76d1d2e20a409083190b7e1992936c7030d3949ae277838aa4d308d40ed5263a4c63232933c2d90529248e49186a0a4cb12247f852638bd6321a3c6c78d02e1498629785370731497e0a49254a4bb49644048842a4b705245ae52598052001a92bc14920b149561118137209a3f022e8c5870b0a1742929c49b088d18de0f490548ba30d8c2e885810ab218da880d1010731494624f924f88c6111a926c0a90101492e84791dd079a49262718ed6a48f1f5c4038fff866a0f347ff839aa48b422c18c4f6b86323dac1995213869a484a921c51122124406880839aa483135c223523f8d4a446291ec74901253a8e27780291d450dee1bd843ea1c307a4870523b829207a4090487b90f60c6291cd1c7107d48de2f68c9286f30de41be921ca1530d34854523589da17b4760523389f248ca7b3c149069a3d9a919c581093a))) (q (q (ReplayFast.packedGroup 6 0x1d6c00180c303ca1fa43568baa8fd307942c784ef087e113443f93448d5b087440088091d061e840e98e7d04f609dc09b82530fd107962c784ef0d59000e243875b10764b5440088091d061e840018bab043a074c73e827b04ee07943f4c5b7026e3a040d383138f76054a061ce13001613bc014827f0bda030c189926b0fd21d743ce8ebf018e4ecc0e940c38bda030c914922d03c20874614475b907613bc014830326d62f942c78d53089a4d143ad81e11afe083c6ad483b89de00a4181800d1076360c2c78d53089a4d143ad81e11afe2eaa6c1c00d17cb2ff4014830304fe40f45d34be1890e36d45f08be5000713bc2f6800297c313bc2db830326d6360c5f08d53089a4d143ad820f1b0d1d6e2f6875a8d5b17b4356844d0eb536d624384ef06e60c0c006883b17c24ebc6a9844d1bd61d6e2c7827f0eb535fe08b8fe89aa7045c90e483b801a4daa243c48710762eca656c45503d2199421e92311cf920ee2c6883a97db20243e692fe847f08fc13085e2910320243e692f6907717e47c44803a1c21e7c3e5880725ed121e2438bbe8e470fdc21f84e31ded121e2c6827f09e2121c2d193bd0e461ab4226875b0d97179c2c546ad8d5a09fc27885a322fa48a4401880903c23bac3d0919703a61b8c10992710d951c8e41d888117da1c8c611c013190d22064408bed88aa2fb2440c27f22fa1c8c40487a103a6087400a8c7c907709fc729883b08aa45f4914880903c21e840e98f43043a05646d847618ec24f7413f811722fa48a440481e10f42464c0e9821d1d9e308a3b0c27f0ec208740e9879f100e4f748be44878b1a121a41dcd7f2456394a3b0cd53245636d2243c4871c1e121c3b0801b1bc91d8613f84f10ec2113422a8e0b0eb6179c7bf476184fe45f440487a103a608746ce472384fe13c40129302890f1d8422684550e46121c1818deb1c264d140f080151926009441d800d10ff083c6b7483b810a045c392879d25f11c8e39187608eb74d149da81e10dc6074444086cc8e471d6c00d875b0bd209fc2788455089a045c181883b00261c8c079887f0dc64ed46f3483b8eb609fc2788455089a045c1818013260e1c8e2f4872319591d6e181827f0bd2426422685a3010a07243ad847f10761ab49a286a10d36097c9a0483b88aa2e9a3adc5e909e2045c41d4487803637aa061c4870906045c278827f22fa48a477688030ffe2024152875b1d2e1e840e9808d1d9e030a3b0c761177d3cde8488025002a324a3b0c1172531030e79b80c3000214b418d831908321d82829d053245141ee9c3907a9e631bb479853ed8c9a176a879c7d721e54fae90e8df4a7d30d3482293e78faa1f643ce93e58e5a4142875c48921d541ee7468e83066241ec09a523d85f20a421c1c0af24790dfe245837f07060e14896437f822e3ec41bf8f5ca63317e498c48e98bf223a29f1c3030b060dec7da501b8db6219480d40038006000476083131d394f861a692d925421f3c2718e971e150c4624583030442402418893c325424a4c3cf87d520be02fe3a580bf01294026245822127163af406080bd2012417a75ec48b1d7a11023acc71f22ce2004432874909164d24110827b0d1a1a2c049861d0a9e1d6437f53df8cf619d40f086a51cfa3dde7bb868aa7bb11546f353db843a413e9eb8d61091a413a9ecd3d726f235829c7c77f10da37949c78e80a7af37a47c48de2a1d73aec21e880110123a0c3d090eb20a94f563d68280a3c3138c8f053d3869a05243c053d18d4a17829e7c3030b061f5c244833306223fc2811c21d204543ae0f081cb21d53aee2448ebb1d5d4f362f78dc6a79713343504d59825a04bc0ab9176985330a48c98d58a6a71d3c3969352a793122421e53c789c647729e2ccc90bd632e29d8c5e727614f0e3eb880725260c448b353b189160c0c2c18ff10fae4ec29e0c30d065a0e1a9dfc02909de3d729dec5f71e0d4eee6b6919318794ee62f98f7ea76f1d9407d4ecf8606002c76747238e464ed63568674a76702348c8519b8442466a9d8c31125254ebe6f585ed1bbd4eb66f585e91bc9103e1e9840ea4ab123492a4d859b0a1ca2363c6fb0d8d4eae2f68e789c6b17ac2f68e34a1bb13bc86e53a988524e9e0e18070a74b157c38853658be64d929d1c6ed237a1b6c89193a185f23e929cfc5eb19e14e762f58dc6a73717b467b53998c9a177a83dc14320f54b3e18192cea72f464c8fd939583c2050c0e753938bd637ea6c2c48d1b094e4617587169b0b1d344038d84a71f187c346538d891a115475d9014a717123411081170e4a3d743a5879d012a02fc82f46cf8bd21b3a9c4c221091a3f4a83cc86520f14d362f4934ca70f190c3134fcd891a088408b8fcca70b045c1819091207a3b3438d8f5d0296053413d827706a24d4624393508e4f1c9c75c533f8dda4cfc8de53838dda19ea9c0c0f3031629129bfcee7191d4df610f8eb88eb309743ac537b80162d029bcc48d087a4d5610e93548b97172c3045377900e42829bacda30bd236729b9c5e9177d32c6014802519614dc66f6936f8bda38029b6c5330c094dae22a932f822e4cba9b3d3671c254da66fb85e91be14d9e2f68df2a07b045c81e53098eb61e74984528f804e4a3a9b2c3ed07ea16041db850107314ade0f092b70cf14d8e0a191faa6c3205c24b522b88aa) (ReplayFast.packedGroup 6 0x10842e044f18f12023e5d8801b173213c41c1937b011d13c604782e1801a2e1a0f2c12f272a04aa061c00b1861023e04780c300360c0c27880290d961e0c27886cb06060b8413f80290006045c0f292590d161c747038e15264e3a0c70692b11f5635b2365c30305c209fc13a84ef0052045c2d786cb1b464cbc22a8d9f10764c746ce85f50e0645ca365c30305c209fc0148003022e35fc90e871d03c2113422a8e8310ee4ac47da92d70d9521de7048e0526464e0a278c30309e2365c0f28df489e30c0c43b8d9709e237dc08b80250e3a3a0c90d8809043a40f475c82751be234b48e480b9086e1c0c37086db09c614cc220851b08fe43525f2c5770a352f86157829090ef005464340c380060c0c0618be505c209d413f8de31bd237ac246822110ee210c6f388010be21bb480d40c3822e0c0c0618025243613c44048be509de0b8496a82751bd6379c98e86ed0be24b446f246d98dda1b62061c0c317c12f960478dde97c3023c00181170606377c01484ef05c209ec13b8d951bc635fc8489385243a4efc129814b073e4d4209cc11702710b862778029022e4efc39093090e49023e047801b05c1120e1a3932085c3120c18182e1004a4e2c6f442e185c23212241c08f0036120a0ddc1e1039606ea241c2e10eb20c0c08b91d9011e16c424190a71ac1120e17084830eb3009464244838606045c8ec8003011e378c93785b1217e379a170c013011f023c1708483002a1d641818783a7163682241cd9505c3023c18181e5177906ee9608080817705249ae408f822e0c0c05d82e1011e06ec2c380151a9e167463d8025243620246cf845525ea3b320ddc08f05c216bc1819335002a31ec2788da2811f0b8405d800306062f8400a808f037621fc08b871d1d061664179cc6b25e635a2047c783011e00942cc8c6a811f087408b903d1afe4244392827f04f609dc129814b0e96324c17980f31fb21d5c0478483015d2f8617085af266a0c0c05d82e117c200949de8303002a324c646827f21352f8681e8d7f212242ec99b4783991613c470442e185c202ec2cc8d6085c3365405d83031ac219a401082e08cd335fc85d909085c30e0c61840bb860602ec3c1801505c231ec90d880910c600942c2811706061c943ce8cad0b2a367a0ddc5850b0e00540dd42e18b0e00543ad8be083770fdc3818f5b0c8206ec0cc82f705c20b6c8bd866924d92f8618193230292424443fc02516a51e0e6ca80bb0b0e1d6c98940bb8f0602ec3ddc5af26691d660128c7a817736540018303043a1d646f192b102921dfc3bb90910e9a201c3b680bb0182023c21f8121015211340f080808f07000c18187830f76368c18180030f7613c441dc01518f51eee3dd8e0902923cda3ddc21d04fe13c40e98799002a3a0c9588c8a8f07000c6f5827f1b2a1d6610e81d31d62378a1c1c21d272d000e3dd8383001a00043c180030916004c5c3859302b204b45a980f3041e470408b8bbd17760c449e78759069621723ddc383001a1e0c0018b870b26045c9d8916e87070e0c181800320122ef21c1c00307060c0c08b92df17650e0e3c185a70706164c0ac93350f764ee45dd47bb88aa414c5df43838b1a1e0c2d380030b6e4cd49dc8b87177648ac1c1848b08aa3fb440288091ade07a43dd478997320e0e1818383017d1e0e00185b710762e641c1c00d091608749e1877f0f3e3a0409b81d31cfa069c13b825302a61e243c187570f4607c47f6885d10020d2c1c1483b8606000c05f8b988f771d3c3ba87a10242048c3dd81d1035a085c10d82771da102fe245821d017e3af406080bd25c102fe10e848b022e1c947ae80bf2079200e0e880910fd3078492647bba546074a001c0030ec3006c5d8468b822e0c0c708929d1be913c608b935884b7169c34540c380263212001c0030606030c2c7825b001a13c42d28bbd0ec2353c77385e71f991d8618193570bce1ab62d2901689e3163c2db8de91b2a35849ab93790bce11349ed425b8186000c181825b09e212340f286ad277e365a356c5a50d1607942468221245a368a0f2c48d022e36149c5879f20be0794060874910021102278cda10b1e0c0c2788df50fd200a42268d7f207a078413f93831c2913c62d284f11c2a1a2e2fc901689e3045c278827f260e121e00a8c9084b7030c00183031bd21234110922d1bd6444c6f48d950442123408b8d85271e4d5a061c0030b6e2eec22a80c3001a2ef42468221269210f413d8277100220243a48e8310ca1e840498e7d04aa2e64345900b026e069c3dd825a8187121c5dd84550186000c181932f0ec21fa49c68d630d5a365a3b0c455022e0c0c2fc8761091a08849a4843d109e3f64400839d0e9245d40f28c7a8fd3045c9f547619b42115408b8303002a3244012921b0e3a2024741872325e638323adc4551005121e5dd84550006121c0068de91b2a3584356c59326f1121e5dd845500060c0c6f4848d269210f44008d950e92079680980bb2715030e00180c3001a079422a84870d5a164c70a93791b451ab699b93491b1d121e278827f22fa466c40487a103a608745d440c381861694001848703ca11549b586ad0b26162c2f385f31bee045c98b46ada66e4d246b6448780060794915938d1c2907960018e11091a08849168e1281871d846f54003a3de2f8400d84871076)) (q (ReplayFast.packedGroup 6 0x3d2a767c3090e513af637685f1237a1b6c2ac852f0a353ace4328e831d1a122410f8ff5208908b61168b7a8b1f163c2368449088e4d142aa850d09713ac603e80810a7603ba6dac4892555064e29785590b01056e0c9815b02811a2e930868a9a4f08dc3514beda22212bc11b920100f2029a5bdc1f503b5227611a85b10d4522060ff9162908f03443ffc2e303bd1ee614e87b88fd3150407747ab8f56227229fc53f01dd1ee612987b68f2b1e5444e47b3838e01ba3d8c2010f5f076c8d681dc8f47111c2cd82c88f1f39f43cc8e8d24051e260ac8f428f0b19ec33a84db04d61aea214c03b0852016c87f475b8b1a4fb239cc00d02260c0c85447278b1a193438fc6090c0a0af47ce46cba232472477d82650b221af2354c58922011a2e266911a8cd314bc26686458aaa1602164c2c9064d14367f0867889ef008c1d1838a862710c4302431184be099433b42f385260b7406942c98652450422442c7869a46aa0f8c3b5064906ee6eb818b1b2506a608a801f0e4d03060c58dc6815317cc054838326f60302054c0c1001a002c10e81a90376122c956874f0f42024c73e80a903c230640328d2683770304006800b035206ec6b085ab07ee2cf45bd80e30f120c420ddc0c1001a35840d480c1001600341818015022a30646938d6905e61d6a060c303022a03040dd85e70b0e20fc2c1872d0fae4ac496c933d0bee1fa46b041bb81824f840dd41e388aa2fb20ddc303037603e42cc8668837703e45d880150706063e5a9801f1681054e1078f7481f30c0c060811501f235fc003903d212204e414e81490296053416387b917da1e8c22a81f081f303e45d880c10b560fdc1cd839709c60e740a9877f25622e1a0a9c7cb100e1b2c18b40f9818203e4966845524922fb417983f91ac103e618180c1043a06a408a80f91ac234cc6f392b10efa3a0c3ce883703a64eb413a8517237903e618180c10352045407c801502a620fc0c78d2718d61434345418f86060454060883f0bd2211c404821d03520dcc0a492b1017622043b8877f0efa0a8c226844f03c61d343ce81d303760c4c2a682c9091a4014140801f0f5e1ec4438878f0d5205c432285c282a71cb495882f281f3030410e81a91ad234ec0a492b10ee21cb40f08881089a20f461c801f002a3232060c3730182063c0a980f90bce045424592db060620fc39687a10e71054e2458303022a354c6bf903d212230a42c182530d8a13da07cc48b023208740d492ad0e9e1cb43d08093012a04dc7408e7d03a6095416481a700961ecc38f855101f2054c3c287668f67115439cd2fb2045063e0c780c10b0e179c181933c8e47017406c418f8182063c3918de30b261ecc0c787230182378c2c9808502621ce424693550882478400e472387ee1c8c06092fb1e111c8e22a87230ffe3a5c90a831a8ef3038c7f2418f8182063c6f185930ef21ece22a93791bc6164c9eb47799bc6164c08c821d1bce4f64226904e831f005410e818f08aa1ecc3bc8eb90efe1f2c40392fe8ef3322c2d280c11916164c1818115266a324c2f487788f6732340608e030b2606a469d83030f6630e400f8668831f030410e81a9060604541b98db51d623ae40c5877f0efa3a0c759874d100e1e7441b8e7d0bd20a742cc8313091a063c2c543138626114421e4eb1991616949bf4db59c064bb46cec5a50b151ece00a831101c615fc1dd90fe8d17007c60c454788fe411a189c09508820b242a387b2831f16942d78e06818304c4345818f0bce122c1818115018220fa0c7c1310d160c4c24583031b3a1844956821d022a1d3c39687a1000e024c04a8e81026e39f412c82d30096069c0f3818f0f261eda189c48b043a4ab43a7872d0f42024c04a8e81026e39f40e9825905a6069c14e831285e71cb41794d9d891604549568bb91b3a0306060844d1fe13676245821d0e5a0304740844d0c421c7a6c3c307264d360e01392e49ab704549624d53860a1ca2696c30724b13256294845e98530c247ae4c23860a403243bc5f9248521d60068f6e909f163c8cb483b8b1e4ed2324c4150c9120862c6920c900717cc8d247e98e5a00541794789a0fe137403f475b907e14362f4931f1add0c46188850d25091b2e365844089bb137491246cb88fe0d1c1a2468b97322e1c0018bb10eb616ac1fb85f707360e5c271839d0d1611fc1a28b7d176e1434365475b802a045c181875b0bce2d4c97e8bb88f072eec7bf8bbc8eb71d6c5db86ad17751ce697593d68d970d8c7d0468b8882213c404844d01811406134821089ef045c18187250e96001c404821d00063d747f5843d012a1144227854709ee208405744f189c60362188d2850a024a22060c21d0e9e1e84047c0930fd239f2032c0e300f9014e0548c948007045c047848b03520194001834d25b2223c42e92a10f9e1f4c3ea87d908a2113c18884eb09de209c781874b0f3a3b3c06092dd0002085c0298c228183122c950888f089a045c7d780bd0182200a0d4c08f0916045c0328003069a4b64747888f10ba4a843e787d30faa1f642f38451089e0c4427184eb1d2e209c781874b0f3a3b3c78592dd0002085c0098b5300a7122c0798053255e0f3c3aa87388007000c5db4065811e122c278834d25b24a843ea874b0f3a4b7410e8b9880a7122c079805300ae02440d4887500ca) (ReplayFast.packedGroup 6 0x466422a87c8a4cb009c0035259a4ba4964774525d87560e5a92cc669073549361d98597221a0ce4192524387663de2920c1c122a92dee0058b7aa47308dc0ef4073806a01ca91ac30306363a5c30752318bd62312916c59b22dd48ae2f8916ea4530f547af4ee98b4a3ba2912c5af0d3526064c08a06a43b16947fe52158b2e4722906d05f252d47861e99116a3b30ecc2f98604a38317dc2c551b5869a08ca8d7c303073a354a8d2c47f0d69465e23682030cf5463e24586b49e631654798518b87161fb40058303000d45ee2268230a2eb122c82350d3891a411a3f1d0d30fc53c262f78f08a2c71bec464515f8be6183280fc43f0662113480f515380123a428a8c3471f0d452e74187289b0b0c246c251418e364afa89ac1490239449e0128ecea22b0c1485a8134a1df0f6486ac5eb21b942d6741871ca157168477a50a98faa21ac7e0509b95162aa40288a42a08f0c24823508b9d7e20da82fce8d0e51414e0068120a09f165c30650479fea11027f8c3051fe13f9e38d8fe6a0370ecc7cc50138b4e3ff21d3c3a7024140361e987d0a01317c485f500586be3cca7fac00710111b5e36b90169fe3001c93d4af19fe22bc40448a509fe3022c0438a609fd716b47e64fe982b2169c0a04fe590d620da7f0c331000e1f627ecc5ab1de93f362f790a69f6b17c48534fb187aa0cc27d7c44300fd0e9e38d8772813f027c1d34f6f813e43ba767c09f1d9d3db604f92649ed7027c96d4f5d813e4f8a7a5c09f26a53d1604f934c9b0b027c6c24ecd813e4b3a760c09f24713ab604f930c9d47027c91a4d87813e361a750c09f26bd3a7604f8fd89d37027c8da4381813e0e0223ac09f08e918fe04f863e9d23027c748473f813e1cfa747c09f21553a2e04f90b49aa7027c7664d2d813e354a66bc09f1d45249e04f921c924b027c696491d813e4972481c09f1d1d0de604f837891e3027c7da48ed813e463a46ec09f1d41233e04f8ec0918b027c74d48ab813e3fc2204c09f0811220604f8e9c8c27027c3094839813e20e238ec09f0e391c6604f87188e43027c3904725813e1c9241fc09f107d20de04f8eac8c1f027c3074787813e3a2a2c1c09f0b051ca604f88368e37027c3944007813e001a35ac09f1f6115061ef833486fb027c9834233813e1c6a118c09f261507ce059847300fd07be23884770b0102d605a808083af09bc0a7c1bd02d1049e16f8294822f201c8b3411583e6076a089d15f0d75027e8b1809f02263d2c0ff8127022a1ad435c815f1e85045626b8fe082273d2c8b1822d03fe049c0ee81db05b2075c88586bd09ae020204fc09f022e053c08a91630226353c0ff81dd045a07bc0ed41d78b2615020a7c1150226353c8b181ff024e367c6d086a71b363d0c0af815d029e075c123837d013601f20ebc1151101045e8b18f4b03fe075c7a2811703b5075e8b181ff03b6458c0ff92691ed61e240938231022e04a40ee82af060245440e08902822f05548b181ff1ed608cc1be8f1881df11ec2cd8678813f458c089811501de23b40ff8d4f022e005c8b181ff03ae22ac08a81131a9e027c94085b10d41075e0898cd311e204546a78087118a004c04f91831cfd045e8b188ed03fe044c08a8d4f046a027a077c1e101de045c03e81d704c604540898d4f22c607740f7c2d9231604540898d4f226a23720ebc1e1029f076c8b1411781de07848b18f6b010601f426c8f6c81df07848b18f5d24d203bc04fc1131ada027c21b8017003612dc66b891c81df458c0f08f5d24d2049c0778925054a3dac08b81d71779045e0898117022a068c0aa88cf04a607bc3c3814e83af027c21b916306fa075c158830105be006c4938017096d3dae11481da86fb0df48b14f5d822a2e6204fc115013e2e625bdc34d1ed523762cc812e9103044c6a7916305b23c523ffc2dd0ffd1a6626c80a68a8315047a145dd8a823d1204fc113013e17740ac8b86877308d41dc92688bbb3d2c8b185a70d322dec2c987b10256454c096830120ba070448f81410bbe15742ee469984623dbc0ef455d89b6217a04fcbb51e96458c04f8155110206e448f801703820be45bd8f5d0026006c3d8890322a2167c46e85ad1dea05042ae863d0d321c4c2ac844a8abb101c2ae48dd97723cdc46e855d235e068248fc5b124f9240e4818bbc8abb112c22484cd0aba12e2481cbbb12061a9c5db4903923e240c46785bd176d22068b181ff11013eae1ef92449103027c0aa8128813f22048b181db03ba2dec7a6809f00f93dc609e81289ebb3d7493491cd0402452c2234f6f85b605027aec6bb222a49027adc3df0c51116640784589e97044c5c34f378e2e3e942af844a96f7458c1148b7a813f458c04f82291e2709a40ed4f0b89a61364223409fa2c63c2c1198f131e16111c269809e9e17458c0ed8017250201e42234f039cfe22743d7c4d12505150689a812e824f1ebc8b140ef8a820afc37b919310f203ba092c125024e19ea776d2190cb11fce19683568f670cb41f447a58b0a3dc215dc2bb030114fe2cf812a806700cc29f47878f0e1e923c8c4350f650e9e877930e86fb3d340ee41b183aa112403d80d6813f098c04f402f860a0524089800d069a422c8938331248a1f3c74685250eda04841518c23005e06c41be88368363106c0d883a70fe61e440b84ee784be)))) (q (q (q (ReplayFast.packedGroup 6 0xf86196841307c141b6044808b14ad2a365028a230d0a289a1d2c419061a0e92384c7050e121aec17f865895030b4c39b4971838a058a4acc1a720d91fc62a4854b155509c626f82710d751efe54082d1059a2a321d4c525098e1efc3f883a8926725c44a3893312b20b540438736a53f05245db4ba5974a05245f950e79aca4a7c6b54f0185a23c020c8c13303210b2e16590e70f710b5e16b86fca76b133c268875a896b15e42bf84b4a767008c44053518bf20e4a762c3ab0b0107c62fc90cd03e23b142129350a70716549c15139a2723c529d8c1492579421626b91cd210a076a34fc1df0d421a7c2d491f68db317c436c520d861248329ccc46b08894e5e37d8bbca72b11a4224538f860a160a80dc5a1203549761f6925c8cf317cc5d941d7841e20d40a981d70cf14dce9b98bb8a4070d34901538d8d421a7416f935aa71716441645387889611249c2c4a508ca16029bfc59f227307fc89c81daa6f3006c5cc467b8da619ea997c39d1e614aae2c28678a53b0bdc17d81f5052549c67c4858b0b5e0dba8afc34d26163fca899c019176142762b092dca0f3165c1644fe988024a727e3c5ed07aa49c27dec15902a53eee29d847c9ee3080c0ed4f4d88aa3a8a3d8c4891f7a0cd4859865d1f8d1e660ff9192825304a4170478f8b623ed23c4c5550a391a561dd915e85cf0b6417180d0847b21f417380d084730d34955422f84421e3a103c23d1df504a60058b410ec204a45dd859d041e081c3d88bad002e2dac78c80e316fa000c5da846d0a1a4272094c01702522eb408a81ff1e2a076c78c8f4d02e63dc2094d3790f122edc1a6801716d621745da865b02fa1e645de822f0472111c23191cd0d7a055c09442398b62127434a86bd02ae0502117d3790f122edc1a6801716d621745da8799177a16c40be80ed045e11fc48185e7214d08be2d886a10d36111c225822f04723dc42ac8463041601ec2c0830100d600e23ccc6a7092208847dd47898f1244c47f481e103fe005c109932f175a2dac5de84910f1e39f41a3879920f244ca9bcc13b23f54dae1a69044a6bf17bc2cc908f077605f470f83ff06da182277fc15d025504fe09f8efea6bb33b439f8dec8453179c2c141158452045274ac5eb1d2a1fa289fc3d5004e4a8419442498fae1fac12447e9804e17ac89f42b1856203343f45359849e022c0564ee7855a3b9a9abc557084616029aac3090e390fce1af85a50b2212ac1a2900507e6112a047c74b0f3a023a792c5931e4944e616c812f227204b29a9c4d727954d0e2d193429feb3fd421e53518bf211bc18e850b0731066617a82fd033118e62d48638a2a311348a85233a46611229a6c5611f654d2628986a9250a4d2418e833d08894d261d583b1064e11842c084a507ea0d1279cc2650d263ce29a2c59b0cf2059c04081db04e2026c7884f398b9a3ce2849c6a721261ca27afc3d90bd60e8c7af534183aa40e299bc5ed09e62202997c22f047245da993c819112d4c861928327084607ba059c57b0166420a98ec14320a542560a4821f212a414a98bc0d325ba035a987c0e31d6e005496e80d2a61b138c3e4530b88fe206c18c530985fa0bfc10850f58292414a18bc7d70f960cc487a831697b70d345ed52858a264a14225530780d200ea981c4fd20694bfe33288290c1d4bf6235907ca5f711b483e5083a10601fa97cd28100fd4a162c3851325094b6e269807e8853038c21452858d1611225f6d285226e2fb282dc2eb25b5265e2a589968c731c0c2fa86389a4310cc038479581423f72113c24d0266089a055c529015505467d485bd02a11cde2a980510c461cda0c8c7010f2a0642324c64900a20b4c6904ee5882a416a1f4c4150c36192477283e8a5ef0a2c37082e503bd4716167855101f5404612784cb0159067e17a82fd033d3e4e30291c50c1112ee25d8f932021354e00580231aa51bae15586eaa2ab14b48528f9a8baf07142eb9154a5eb175479c52ed86ce3cca975c02711894b963598580882f105c02392e18aa23df296fc27109be02da96ec2dd02214b6e2b3810c952714dc2158580946f10bc039499989be09c435c49978d0a1bf24c3c987146e26640468996946f021c0448a92930f28fc4c3808b146d1ece2a487b28d830b2c30b86c10a9e3cea808c42120214b5e35e816502d206f441a487d855a0b6c18046cd89da220232fc79d1d7e21f40e8843f0cbe1b3280dc64d2111101e88685972192101c80d52d188c2160219cc339084a0dba967c30520be41123d1c4690f452cf60058b3c9f2b16842c693989ef7136c7ca4d219ef603ea5fdcb9b174e07a45c24b9397262f240f48bfa99fb33f466d81e91a4119ee221867aa54f05245ce834d173d2e365c692a717154b1613f8bbea57f2f045e1834d178d4aae82f833086ef0c1c3948e8d1d820ddc19852a386c21602950c39d10714a761f88580a53300342358ddaa52f12942c052918c0a4a260e08180a02306dc03142c988d60b220d8c5151ec206c443c4f05a01603cc78243f38aae14bc23083f30b02101c808528597da12bc91c80cf08954a0e06982b1052549f62ad856108953b7e7408edf012943462f490d097232fd45c881e9178d49ee223929108953ac617d82671d6149c627688c4a4df0f548594315869a0c52164c2c9088d49b61568300a4d7) (ReplayFast.packedGroup 6 0x16bc34986910db20c4c4aa8503019a4d5c05c83cb08220b3c5938b151666202c2638f4e859f037c4f88a13143a281c5118a2913f628b412684c70aa20b3c30d86e4819f15b407081770b2a1bb433a86af0be2181435f90090d1e16bc34886d90626255428180cf019a4d5c1e58a6913c229e45308a7714e210442a787b3898e45522b6c5950dda19d42f8860508fe25548f880e10b2a1bb433a907d017206fc0de81b903461abc2f8867d0c0a196c35f86d90c62140c28780cd0b024d5c7d084110ada1a4c2c5456d92ce12fc4bd89a1130215b41688997112a226444287fb131629945258a6d1292012431187b2934312fc2a6808d111a2bcc54b8af7158e2c0c4ad8b07065a188c02285bd1dc925ee25f897b0ada15344468af7158e2a04583456d8ada276a4bdc97b13020b444cb854b097e225444b88851032125c4c58a65065a29b24c5c5270dcd260653f80df13cd25ee25f854d059e223407b820d0eca25c6294872a92cf259c2a68971011a0b3c07b87670ed21ea444d89971566089c5714971940a037c57f496793be037c53a488d8a4e22324aac0e102ee165437686750be2111c2c589130d1e1b62499c2f9125524b62bd857f079510ae13583011dce0b7c36c86a30d7615ec5f2436983821962189c36908560c4a495c20317c1244e298851b0af20f2a446c72f110a1b9a412c4c1277d1d8e25f93588e6f15d4298933e8e1302343244225849a04cc16682248ca30ba482e4151849a04cc0a845739d0a15ca322c5f10dda07047f183010dbe1b6c385870d0e0e140c322857f0caa1aea322d2e50cb118c62f886ed0db61b64298855b019e146a316c5310c890da626d83688ae3080c9c144df8db246f4386926c81c317c42ca86ed0c0e19d407085c9053103869c1820301c10aa615484df14ce011456b44df808e012452442a992ce24cc4aa41af904a24c449580511259022e4c0897b011a022c4bb40e19e6206bc36c853101c217c42ca86ed0c0e10b42c08675270609ac35d850f23921b6c156923c841b288451989e513fa282c168873681c3165437686751e6206bc36c85f10db6038421b85f10c0e10b426f85770a62083428d83bb210506be79885f10b2a1bb4303842d0cea4e0c13582a90a6206ba154cf310be216543768607085a09ac8de82ad05be0c0432b8651055247c499f40e18be21654070858a855315dc384420d8a1e03342c084df00fd06be2ac85810d661abc0d7870b0ca2083418041afa7421962070c5f10b2a1bb430386750b92038436f86db0d1e18b2070c5950dda19d42f886070b923cc42169383055a080c07084df04e21a3c77686d905f214c42c0850f05210386070847f088e4e0c1078203055a165437686750be2181c2e48f31085a09ac0f086bf035e0be416f828d05ba1964776862f0db249042d686bb0a62059c2bb851b0776473c16c847f014e0aa467c8cd91a26345467090951a0506be9c18203055a165437686750be2181c2e4826b060219442b881af0db115c64898290855312f426d82a9011a022c4c6898b12ee11744ca42a992f615b42a68089135626b415489b48adb29545288a5908bb1524154c41322a906be34786bb0aee4cfa070c5f10b2a1bb43038675270609ac10682a9097a038436c91bd05be0c0432b91f10d750386154856d0ad612f49c1820d1e6217c42ca86ed0c0e10b433a826b0cb61afc29885810ab2156c2aa80e1164e29c459486e70b16220c2e488910d7619f416b40e1885a12f429885810a1615542ad850f26ae15c42b6826b0cb61afc26384c90c621b9c444888b111a203c399876308ba0c2c1e5802d01c225c403a8033134226444e18935008e06bc03049719426162c97a85d523e518c61358b1524e24bd2154d383040608349fc82a88aa7093479d42a9a706083c101820d1e6217c42ca86ed0c0e10b433a826b0cb61afc9fd85310b021acc26f84d10d5e111c2c5862d0db6244c28d923d077618442d686510c62473c4b8830105860b741548553101714a42938a2a8aa7202c22d42a995ba2c9c5388b29155a272c56081a70552154c12c8f3a9017202c4098891111a1b9c53b90e9166548f691e86589227033403f462d8be216543768607122618b49d153fba70608342f885950dda181c33a826b0db246f416f83010ca247c438b53f99e6217c42ca86ed0c0e10b433a938304d615dc9fc86d90e1a1c2432b8300a7f315dc79885f10b2a1bb4303842d0cea4e0c135850f0ab21b6c2c585c90d7648f477653f797162f4c0a48b9ca0bf0f7c2f4905f06694fd62d784ab06894fce9c393f18a1216028dac00b23693a661e98e99201d4fbe0ed844b088e1a7c35185a323994be6381812683fb4be422341f783ee07f41804f0583163c129f6c5f90a220e4a212c597076644344018424a7d70fd41f6858109ae48ca212c329064a10940f750f386060d3431f90f30b0542be857938ea7c704dc85e9052a7bb0e8c41c53db8b3e4cf29ecc0e300714f5e289839507ea0fb4224844b262e133429d8580a79f16941af85910bb6135c8025241a2261e1289dc3f507da07bc990913b065146ce376859b064a3cc492086049f231bb47c8473b860a23c206dd1090bf214441ce839b079a4232018c73b1d2e00c418d80db23650e9629283a49e031a1478053cb877601ba9dfc41f0e5d)) (q (ReplayFast.packedGroup 6 0x2afc3428a96841b00dc7ca85950dda17c4302883b036e4e0c33a826b01c21b648de933f05be15e493a80fa836f17c439b40cf806e1bb42f885950c0a3b242238630815b4d0481c82d9048101ce16d905c80df00b41e540378dda17c42ca86052706038415a867504d6196c35f806f0d7609c499c87850afe15dc25e80cf0ca206dc2b88167006e0eec8a188e91e8201cc0568f2b044e184438b82f91f1902b67a082ab041a02b412c82cf05521524209888d05ae25d2154ca1f05522c8216bc549111a28bc574852900920bc2167ca2916620aa6411878b1f3509664b68a2516562c9458d841f059d02b612c85bd1f522fc45c18bc717a6216c001875701590836106841f055225fc4e689cb13820b3e2a491548553107c16789d513a20aa44e242cf883e06cc2de8fa917ee2fc45c18bd310b611443a287b5105e018c1ab84eb07ba3b4a155cf41059e08344dc89bf137626f415589b6859f3d0416782d720b6004464b42d785ae257c5878b0916222b4452f852d06250b5e29482d712c62c4c5858ad314c60c4e1698089082d0b5e16b895312ba251420a82d300a225842a480891ef90b5e0da8259148e108439842cf927228545078a13142e2844155c421055315240dc422785560aa44a58aa1153a2a7c54d852d044d0aa616782a9083e1bac8aa888b0c16191c55a8549154d0b3e4a7894d08ba2542155c9ed13d627bc4f889f30a92104c44642a995622adc5548abb0a52089e2a48832841b24d44948931125e117449b41b78b2a1bb40378785270619d4138826b0d7617c430281b70dbe0e3c01bc0e102ce24b401b807e836f033c2ca86ed0cea4e0c135806f0d7615dc16f87170c6a47aa0d7ca010d0a28620d5c22127bd06460668f40819f1bb42f886db0db2165433a938304d601bc35d857f0af61e1499c860501c2033c17c81771256145c07dc1670795033e37685f10db61b642bb857b2706165433a826b1fc6033c1dd8f46819f4e0c07082b51f1901be37685f10b2a18149c180e1056a19d435782cf019e01bc045c3c91f1901be9c185950dda19d413580e10be245bc30286af059e033c7b182b506021c1c36d828d1e821b64298935705ba21f477382c30cfa196c35f85430aaa01bc09281910356022c07d808525bd03ee25f820d0a5206bc07d8a7f15da2cd4028841525c103ee37e8897113620643b4882f092e0f3c20a80fb14f506be57b8b2315b21bf43d58226811712fc4c5888311221d943d388170dfa06bc045808d01f6223424b8227079e2b6a045c9e714fa022c53741af95f228340458b0483570ad413583010586196c96f80850356262c44188910eca1bf458f8a7915ce014407d41ab95ca29dc5998a81163905460db815080c3262c39a888b143a27ec49f89e114261ccc02881a7083e01820c8c2b504d60c04161865b035606445938b2515f6288c37581b5049a0aac83941ab835609340d786fd144e2b8c5978b2d0556089c3d48fd4835f225444b88850f52089c4fc8f9b15c106ae5808a57158a2a0457a4191856a09ac18082c30cb6083c0c0802d006a0644502873515fd0646046824d128e277c53a8a73036e3bc2092c191155a2a4451e808d024906460b186fd112a226c442876913162adc54b8a4321362aa404691c482c72ae455f8aab157a27d425f808b882a4552037d3830b2a1bb433a80e1056a09ac2f886050d5e0b3c06783010e0e1b6436d828d0aaa150c8b78f631e8214c49ab82dd10fa3b9c161867d0cb61afc037808b024a058c37e8ab9133e2afc5558abd098a0aa20b1c895112e22143aa898b156e26743b18a96824b2acc51e8a8715022a8a045c67d0d7e022c12c812502c602b43a888910dfa296c8fc8a4c82c713142648a70824b0964092816305ae225c3aa80ad098a132458c416384b22c7c56d8af9098a47e2092c259024a058c02880fb0ece1d543d480ad044e13142648afa82c727fc5718aeb09921054055412585ae2a0444b8755015a13142648adc8117022c4bb897912fa2a044c2408b8322022c4d289cf1502263a045c5290116058c09284bf13a62a044d34191938e27244d189ad138a0aac30c81a70aa5058e20a89d7150226a2092c88d1e9e2762045c1ab132101be9c185950dda19d407082b504d617c430286af059e033c18087070db2141c36d828d0aaa10ac2d785430af221f47a0853126ae0b7477382c322de19f432d86bf0116049401a806f1e560f2c02189870616058c0d78191062606ae4ca8993131a10540dc419193a627444d889a7138606ac30d81908627023425f89ad136a26cc154c415111906be4d789cb011a263a0b1c259192a41b4538808715f504960709383056a1654376867504d60c042f886db051a3d0416e8ee701161b64298935710fa196c2b681af02c604948fd898707960c2c15441638302058c1e3898706262bc45c692a7176d15b69c185950dda19d413585f10db621f407082b506020b7402f8ee7041e058c4c38c6b253e31ea167c3ad076e160428587050db1033e07082f90b2a1bb433a86af0be218149c180cf07860ef42c087050db61b64287892a855306bc1548259192906f64ee893b008a27da067c5950dda19d42f880cf23e21b6a0dcc4bf1119033e2ca85f10b16033c2b680e1037a06e40bb85950dda19d4357867d0be2181432d86bf0d1e) (ReplayFast.packedGroup 6 0x162a039c6590afe1aea037c2e905b61b6a030cf830b521aec99c857b0aee0182031c0e1006e16549c182b50dda19d413581c1060219142f8858b0b9219642be85790afe1aec38386910db2018615a820f088e0604847851a806f1bb49c185f10b2a19d401b883b20c61814359806103721b7c36d8fa505f2038415a808a80c300dc83186ed107617c403080630db2157c99f406380c216543768675270609ac07082b50be2181401b86b31076058c0928073146e162c2d39063015a17346ce81ab015616dc32d86bf0c5a155436a8191082212cc25c843720fa0214031806f0366037c294808d013203ec22d881510223b8c30580cf12ea256457440fb8992131c4df40df96222cac57f896f02a22b82046c65b0a5202340da81b710b6204c22d84c715aa089c4b2408d94f62c5c4ba8ae905a6011c26392e080df02142968f9b1106222444587650f4e203c305808d019e01bc22d856b098e258c569918714c501be58d8a7315fa01bc4b6408d810a026416e83010346192c5f081c9011a2b7c1128afc811b116c26484c71379018e042865b011a026416e810f0602010c0d18063143e28bc5188a15128228944c1854f098e149c17840638c96214c42d885511221d1444280631316037c0d9406380c624f206fca3314160b442a786170dfd023632d808d01be06cc4a18a2f044e27f206fc6e7131615a45128a1b13f219244ef408d9106222c3b2860b011a033e0da864a811b287c50489e3128201be02391c480c316543768675270609ac07085f10c0a00dc41d816300e628dc2c585a720c602b42db865b0d7e01bc03084110af20eb41e0933f0daa064404680cf151a262c445860b1e8e3f8c0d1864b146228243428a28819f1bb42f885950c0a00dc41d816301c228dc8318061075a15e499f806f0cb6037a046c6ed0be216543028675006e1acc41d8163024a4e0c13580e1146e418c067805f267e162c2d380ad1b3a06ac055839d0cb603ec6d0808d01bf037c05c8f46811b017c0468caf1caa398c0c583d913ed023602f808d1cd6331c1ea81bc811b023465b85eb07a6008c806893b143e280c0a889f681f71cd462a8c2b189a3044046c18b07be27da030c0e10dda17c42ca860501f6064401b883b02c619d435985810a1615640468543270609ac0928073146e01bc2c585a720c602b42e681ab0156196c35f8167079600b439a8bbd151a262c2938061111622140d7860b1f5220944a040fb8dda17c42ca86050cea00dc359883b02c64e0c13580e10b02162c2e686d909be1c340bb80fb0dda17c42ca86050cea00dc359883b02c604949c180e1056a23a41018290811b418c764855b0db101be9c185950dda19d413580e100e617c401b883b0b16169c83180ad0b9a18143598163024a06ac05581b3011a16042a1806e811b1bb42f885950c0a19d401b86b31076058c092938301c206ac055858b0b9a09ac2d39063015a01cc0d98d9d0b6e10442bc83ad267e033c36a813316622ba45818a7b166a02343428a80826706d4099864b10b61ed410682278c36012425d41b3961a2bdc56c896b02a22c82037c0370b2a1bb433a85f10b16173430286b31076058c09281ab015616dc0378b1712ea2cc45958ae9098e104c0d980490fe61d1c031406f8dda4e0c2f885950cea09ac01b883b0b16169c83180ad0b9a367430286b302c604940d580ab0b6e04cc0b3806e826725944b9895b12ae0cb4099861b1b6501be0da81b710b61ed442987f5082a01bc106cae115ca2b5425f87f280df105430d804907ce48141b9806e83731b7c2ac86da836f105432541ab8be216542e7858a82c7418c0db412588464d5c7ab86d8815716543768675006e1acc41d85b70be218149c180e1056a09ac32d86bf024a162c6ce90630b4e173405681b703561b6c36c8073032218b42aa8411085e12e4042816301320b7418081a3037208345588abf15422a5c4f9899d098e093c554854f015508364c586eb13dd06e6444888b0eaa182c3258a9f1336404454a41ab8b6e1afc76486510abe3e8c2c084b920fa104421780851e82058e0b185690356215444286e71552154452141ab835615444a68f69154d06ae5208f811469058e0b189ed153625345538aa3155214b4263883082c706ac0b18abb1516192452141ab947a2a1c3248aae82c7262c4468883098e1d9451c8a83230e252a092c0370b2a1bb433a85f1024a17342c541258b2a1bb433a80370d6620ec2f8860501c24e0c1358f95036e04941d688e90b02142c26f89332379049637693830be2165433a826b006e20ec8b88f95015a16dc070865b0d7e033c0d58411024a19440b18aa5147e2a745568ab70aa209020b1c1630a92153451d416382c606e45548abb15422a2c84d832d07d1058e5488a3d150e2a8c3848aae824b06ac208820d006e3e542ca80cf0dda4e0c2f8867504d620ec8b880ad0c0a038432d86bf0db601cc0c887bf04b21fc4092822702c61a144f48a8f0f662a420b1c163156509665528ab9153a2ab455b854f0483131c44641ab806e3e542ca85df019e059c10686ed0be2181441d81b7270619d41359171015a169435985b701c2196c35f85810a86156428786db1e8201cc3df8125079600b493a80350516017c1208aa5147e2a2455a890d03561922120c2270e6a27d434289e8844f))) (q (q (ReplayFast.packedGroup 6 0x21e1d985970be60ca4221868a80870c14183830320f238e2002c4cf099a3d2438b84cd09a2133c25e8577060e0c0c184830522fe38ec2f9849f093a340472187311a960e9439384e30a2211640218397010e18441748e3d000a029407a80dd120a23fc47e86a707d639043fb87f50b2a19d440688530bfe180c22b890111a615bc88740dd860a0c0c6a580f5060e0374353891107d6104c3fc87db06a90376182830322fe423c6208d4b060e39042ca86750bfe1bd48e780dd0b72107448c891111660f943fa897081bb0c0c458890f122e03742098f3e814b0c0c18288c711721a9c2dc8e41118616542ff8674800b0c141818d4b1a020014078810d00261ffc6d38e170dce088c3af4087860a0c0c72283091c761274721849f1a02134c26684cf097a15dc23f8e3f274a1bec48a891b120e22b420980871192029408688f30ffe088470b4087860e0c142a8808707c6477c3fa88670e563bac293837888b30c14181917f061238ec1d287270a2239143988d4b093a390c24f8d01227a328407984591c7e4e948b14459a2fe0e94393873106060c141848e3b093e44f46a58d01194203cc26788b909a2231c24e8e430be613341748e3d0d4e16e472088c30b2a19d42ff8396874b0c1418187311a960c2471d849d1c86127c680917f099a134426784bd060e1cbc399845905d20ffc71e913d194203cc45f88bb118e22e429283a50d4e1fbc407845688b30c14181917f061238ec26691091c8a127472184cf097a0c1c71f93a50df6242448d8907074a149422c87ee8e6745fc39785f307311cc61818305061238ec8bf84cd0a261122397c38f099a0c141818309089238ea393c5f307351c5e18183090936374a386c8ab1fee4b3a385c59f05911c262c0902d0952112a26ed111095e1134986844a87ef144c354418f87ee423c382937b0e1213741fb8ef709c616ac1a3834508fe411c00a818e8e1300540c783f70bee0e5c1ce82330e0b17dc1fb839707662eba134c08304d201fa37fc00b166d1bf6226808e8aab077c15681da89bb13745da43718aee15541b883448dd7359494d8df88a7f141429f469989ba1a641d98dd28dd30edc37444dd8dd617dc1fb8fbf211e16ac77b83970a0a13e41d6858109ba420a375c3f70b5617dc83f8ef7072e498428286e9875a1602373cddd1e6a34c2372c2232016413434646d5968a00245c546cd801a2e3a134c269244d1b1e77f83008d83006405b469987ee45a20abc15502ae0c0220dc4cd0d31026620d80988d674a4c7fb91668d5f1224420415182a238c2355d26109aa1602349c1490d051a461a692ce8d1f088c24890a91fe51a0e181860f107e1db439693e28cd7084c0ed46658bda20fa330c64b0efd194622a848d035d19263eb87cb0c920cca325c307004e1c6a324c47f10360aaa323c02707aa12ea322c47f219518d60a48223257918c62f68c3286af080c1ab428383f60a0a317c48925590e7e079848b01290bbe28b80d8854b0e7c8c2872f10e2221415286ab05de095c3748666854b199433082a50dd118662f685eb1ce5182e21c83868bcb1e5c76545dda17a04da133c0351f4d0986130826703b5175e226922e8ba317bc2c690f88b9f0eec8b640c984c63c4a027c05f00224b9c064803a80970c140258edf012a447c3a5804f0e49012e182804b0fb20cd4028804d2281012e39691c700963a022e6c6a71fca1a222e4c3d31f8515c68df8399076e16022b6c3fd0b0115ae0048b428ad349946c3455f8d4e12341108f772029154e1848de08a9f087c8f48ff8834708740d1419189da06422a1c59f00f208147888326837706ec64141fd83fa020a29fc4f90b0114b62d591ea8a53009c0c5882c8a3720ac341419389aa064a286cc15185a09fc61f450b81c64c3c06985790aca43fc1a28ee91e41141e33587ae847b0be411e44df88aa49ba262c2a10d8112ee1828fe0896b3af401b44b388e61432250c3092601125e2f58e9888bb0c1482f445b804a3c12215c029266d10861ec8e94882f09bc96b44118bda1b321f4c2351e050f9e2f78726817f0c1405f43e18be24cfa1eec08519a10f3e2f6901c879715241f043798bd21b1a1abc47b268902d610280b486270a2442342f18b3e17720dac59f03690ba62d093b485bb003459e42d185a2265a16bc20f23590b3e2cb91d88557003418c42a98b421d6a077c20301dd056e2d3815a852314c49ab427189aa2a4a12cc5672721093e00690b084830c1c1bc4227860a3b02112c30719ad08361838926837b0d842e841b5a20e0f1c0be91fb2326175c79681b4836f10cc9d341b58a7e167c7bc92170ce2179430685ef0bad06ce2458902835f0c247fa41a3844236ba0cdc4b50cd10646845844082c71c0c8a641519a36353472580031cdd04ce26692da824b12842c0410f88e600da07dc6ed0ced038617e819a81bf3f2408f40cfa6123c62055c4c10fe5026629590a50dd102369ea87b681170c2476790a280e70f34462406fa05a112a031d3610e5501862878580806f1bb42ca85f10cea038401b81c100c2162c2e4862e80c3038401b859527060ad4376867504d60704180807305be1b642f8806f0c8a022c030806281174e0c07082b50b2a1bb433a826b006e0704180807305be1b642e486d680e717c42ca86ed0db61c1c38580730b92) (ReplayFast.packedGroup 6 0x135c15943e1800a4b8c2c143cb826e0d3443d4395843e32421c9c21f043a343a1c8c5ed09da4eca1c7d28301b10dc617c82fd05250d56156829286a7001474f4341811e1df219dc1e903ce3d4a19bc27f18d10c261a38307800a42da182c44d04190c0e2d691ea85d3174c28342e38db2158c1f042d589da0d7c1929005073a11341c58f0d22b100ce002845525fd00161838303006637440198307060a00146ef42b38d364ba4351400589f60014134419f8b5e1a6c0c9844a809317cc827403380660c1418480491bc102261ad852724b9012692683090606374c019c0050092005488482d506120c0c0248699006614e4044819d033e16cc37b85f30cdd022616a8671000a012406e80a5066e07740ed82b324cd00ce002804901ba0294171833700660b8c024830906061a6400280dd05aa239c17483ed07ea0d0447088db0a56112c89b84f9072214fc45a85bd0d5612f426b84d90a9a1c4446c88e5114e0224475433780660c0c373845885d3001484342e38c5a012216ac5f3000a0e5c224804907da494c29f42d3a466141422440e185b6038414a404986060c140248dce811319fc044841923ad0af6213910c854f166c23490291f2e0c82138c27f03a1097676e846b1f2e0c8a028c5970be60b3c86482710c1101162cb82a6806700cc02280508067097401942a78be61c7a043c3ef0ad900ce019808684e30af48ff4033800a0144134801b00660c2400a827084d33b74084846b094a12b4191835b066e0cec9c382690b01029608480a4853746e488642719b32062c644425d88d6014206ec513072a3a1c269405186aa0b5412e80dc80670c1c181803300a23742133c57906e109762688303003606ea028c03309a20c0c6eb4033800a00cc028825d0a66060c04382430bee0c8c19485850892111c28284cf1f2e1604218863a84bb00cc1828de4848713e481a405180660c1c18483051c9e01262358045800a3de2019c045000a0424019835b00920c7c00c8447089212942c0853503f901262358005065100ce0028325000a485c08480a50092060c01983070b0a161c2cd801b0646059408680510c760d149fa84b11ccd01461f88050821b11949c2806f27e649ec1a2410988c20d7419140a5821249741c9853f07ea0292084c043088e149c1ad8108809300cc00283030612011402486990be6010c814925d06d219642cb92430c1a0bf48a184650ded042e22381098ade112a028c30717d501261838bb2808b0ba418483030d3237ea019d037000b01140028edd060600cc1f140478a6e4b42022c2e9006700141c785530212112c282844700663ecc3348045085e118c29f404580be00443ff810c80670ecc1818309060a011c0858047021200141c785531f6644dc2258505088e09c418483050092242c45e88fd0a9a0b4c02284c1114a10bc133853f11aa3c2c26b81a511522444044825d09262074742829b054e00cc4574049808e0424002838f0aa63ecc89b844b0a0a111c138804900a210bc46088b90a7e135c46382431186423c3c84243882613041838303060a186c2dc83cb0b7e0d4a023c109000a0e3c2a98fb3226e112c282844704e219a48a183b306120c1446f88e1116a23642a684c10486011c450842f0a7e3c2c26b88a711ca022412e91950925090e1818309060a3284654869927ea32943888ca70df623aa084c669071e00142a991431f660ecc18183eb02121b9c14b824280930144024889e84870c0c1848305116e235c47a80510217328400d85ba82130fac334838f000a154c8a18fb307660c0c08482970dce021464b810b11de0b8c8c0410b86120c1447d88d711ea23dc31186850a923c04993849882130fac002838f0aa63ecc334914307660c0c08581091e1e090c2bc82f90dce235c47a80492796228a1f5c3b305ab0c0c1828265802a2f3a121c30706060c1482d82970dce235c47d88f511ee0b54311854907d61f7c44d87011e0219f433f88ef11f20b8c13282428cd30ecc06e80150c5b006c18483030d3206722dfc7db0ff115be230853e8aa315446df438f8ade00141c785bf2732021a2dfc56f071e001418183050612112c71d45bd8b5e4fac8a4456f8aa60fd41c78423000a15bc1c78553000a118c22245bb8d3206ea2b7c5810a6e11122a9c3b323a112c68b584b08aa34bbc699453386120c1477e45278b0e0c92292c5870591010e24d84a50086149c1c985870a49149e252849b00860fb419b938506451496252849b008614941ad83248a4b129424d80430a7e0e521c9d25d0a7e0e4a27dc3091769134e1fc93d689a3063c06e42698a6a09a2266c59b267614cc9ca44b18962248448285bd11a112c625888cb0b722332258c5bf0b7624021d2c35b064d07c61359000824b12c409240c5818a020a07ac59b03e1010e1d88ec4800b001402183a501ea129424fc6e90be615c424f8396876f0edc2f99365072d0ede2f983b7075a18b488d40f5861203d45e8449f87da14fa24ec5a51e45116614b88d688af169414c43e589f640d21f1c3071ba10e9607a8355860e0c0c6e840f58086001407a835507860ef42c084a505d10d562cb83290b2e010c002832506b64e1402180f505d30c1c1848dec81eb17cc921925d0cd24322021c043010f0c142a940438086021c06ec3050606373a052d0350b01)) (q (ReplayFast.packedGroup 6 0x2daa469c42511d60c8c47388e511e2234c64148f18bf223be9058bb691d71e0c19148c18b1a3e22320c5a10c811e0e2fc88e711ca18bc46085f903c61e0a473c00d175d23967458b5291a700944698dbc91c3165c1d990c9221a138c1e6901e91bf432488684e3079a3b4a46dc21f0f0d22a621288a891b3004460948d5806e30ea454cb410646235446c8021001222a246cc8771ba5235e7c48dfe91ab0c8c5d785f9001200848e3862f1d9e1dcc0f18783253e2edc5dd9097236a05ac99748d391463752468c54d191d19ae0f0866b109516fe10985be919b144477748cba7923fdc82248c9a17a0e9a463d1ef1bb5230e1a38f9891832ebc8d1862f177922fe0048c02915322a45da48bd8b521fea454c51108921134225847f0d6a22a411848bb9b8637fc31b8dfc91530f341ce93ec9143370c6ff937d1bf518b6226844889ff32046568c8e872b087c316435d889a115401b8c8e86472ec445084ff072a00345d783b506ba11c41914395872a2ec400a818f16a622ec5dc43959762005445085f911522ebc4448bb1072a00542fc901710fe001c0f18bba872b22845d88889002a17e42c291d50b4a16bc0c7929f117a380c6468025072922f65a988bb912a2eda45ccdd7190622546ea48b78b22401489d9258914322d445088b7175e165c99a48b791122ec445080151162001c2fc81e320122eea450cbb1002a228445ac009168122864448bb10b4a22c45db929f1d9e0e9c3bf81e1026e084c5a985af031e076c459439582623b3c3bf90c3026e06ec45088b3072a3202459c149112a3b3c7068dc70efe41a2458c021004a300a457c1491143003445048ada012379a454c3b5219a0e642c891d2914f002461848a5868e416244cc44d11311d663ac8de311470524450cecf074e1dfc2ee489f802233a244cc0371bcd225e0b58f2c912b00942014891804a0fc2446d143094a126c374488b804a08c21cdc5f90736168c2d082e2911321dc5da4885a19e183a441c00d1ba521f60068009185d21ee6f0818f1bf521c6111874690cf4c6c6e747f18bd61fc242fc6ed006e421474947e18fc23d9a380c701006d216e2f5885a8f13122490446f3a32e1d0c86586f30f1120ee3a1883b2195216e244881090ab008c60a4853801a2e02426c6b910be09ac0ed484784421162334c48b0cd11f462cd847b02ce0ca41a3839d0fa120fe23584471dde20ee23f84e3092d20de1108716906712248234831a04a4e3a417c48d214120b6110882583d21162411c1e9074d206e00387d90e323a5c1a691ab0de9206675f872a902f0e8c9d947d3a48a0cc422687d308921f9c80348158e361e7a409cf65118912ee35a8f6507190dd61a6800d263612ec1ba823290231fd4807480f804e1bd2406c3cd068e0fb2405cfcb0e4d1ffe2cd8f068ff73a0c74687030bea04dc09a821303063bec81f86408ff320ac39347f7878e3de2368c59b08f6080c36891da8feb3a34393468b8f4612ac77c844708c21a2c84047f383160d4a345c55905650e361c687e70e4117f67bf868b08f617f441d47f187a648323f7d38d03bd1f8622691108fbf17b437a47bf804e3f1a3dece970c1d099e2558ef924f6111c13390808f6b001c3e647b383c23ee2332c1e12401001600286648473001411c43a7800a0e9a2e6c0050b991eae002914a8ad300142b447a9800a49e23d3c00527b51e5e00290928f2300146a9478b800a43423c3c0051fcd1e160029152813f001404f477b800a3dba1bec00506f904e6002813886ff00141bf4769800a35fa3b2c005213106a600281a88ec700147a5475b800a3d123abc00520791d46002933c880700142014747800a3a723a2c005257111d600284748e6f00147484735800a486a399c0052121102600284088e63001484f4613800a184a38ec0050e391c6600287188e4300143904725800a1c92397c005107d1cae00288368c1f00143074729800a1e1a2c1c0050b051c9e00287288e37001438d4007800a001a38bc0051d491c460028eb48e1b113422a80371a791c0622682aa8deb001447846ab84261a6e2578efa8d33212483d468b88f63d42154cf3305523e54238902e8bf7050c9e841099ffa0d7c2c885fb0caa042408683208cff46843f093cf205d19d62cb90b8899b11a48149395099a1e22337c3a520750dde1a683768cd34ddc9c74191800a17b4244819086ef0ddc31f448382d63e5424185d08c1b060c306430986120d1232cc0051d5518b674081370c47060c0a1860da3ca208437c86a50d11174e7db877a8b7f07849d845bb8746008c8da43859eba090411883851d8516e621b8037096a113413a8eba8b6700140f4821f21ad15be11184928adb0524249455d843e07a40a487708aa70e8c118454d88f600da29cc1b50bde44aa29ac4890e190c1e002883f0c1e0c1c3ba8827089a4adc829453388aa3db2295cf950aba2082293c44d1ed9141e9bf8f1489f7122c10e878089a7122c10e8fd289a3451c82244cf8b3e4f9c2cf90eb22a2411225ec7bd221d12c6002821f1fce1c6c0f0877f25663dd224cc2fb1e31124e0028fac88cb112c22381df27de15648fb87032101116600290d6886341648dd9052884f084c7b843f1800a42d475c43ef8956432a114c00504510fb6154901b0d4a21321f5c47f20510f8e2d487032232) (ReplayFast.packedGroup 6 0x6141e38ddf03d70c147bc4185804a001c3f687251d7e1c6474b8ecf0ee6377c87785f11b9e37940c292d50c9a050c6f3909702d63e420c2cdcf1bca4b547ca8de7068e1c020a8c1491bdd02ce00387ed21de175a055c0b3191202cc0558de10b2e3f646fd8457017a37b42f5818b02621bac1a940b3815602f431080b302a2301c60487671822061460287db181605242a7854d181d06163b38c11017a302427785970c42115c7ec8c0b181a07ac0a485eb181e22044628797119e10641eb83a882a3165c7678007108a1fb40c2815121de3f6461c41518b2e115c7ec8150830b165c62290ef18924724626820d089a00dc62590ab064e311c1a39256816702ac05981ed0309089600c8c5c83db02f43108c870b2e1bd47ec927683d702e4227839d24c608920c2cc85016702ac05e86210ef61dfc3cf80b30ece1b9427787910fb60f840c28c29041a07ac31b81e9074e05245fb41eb8e4a1d745fa8149018b04dc1d381e1039603120c2c7db000e1fb4877877b108a1dfc6e4820d178e052486183a7031206140f581ed0cba171c2e1841d05711f6e106844d20091e4605e8621000e1fb437290ef0ef61dfc2cb813108ae3f645d28783919204da372c5970dc91d9e2d78ec68eb3052483447238be21dac25a852d0b5e09d43918e2b1d5e39aa391c4031c524df473446e588ae3f646f885d7880637ba059c621000e1fb43928ebf0ef621143cf877f0b2e02e46ef84ef21de175c37283e10e461104106847f089a1d6431b90e103d20e9c0a48e5b1a1202cc72f47599c4638848e481491c4e229419347239c4a398472e91c9029241a473246e58c42377c3ac85d7800e1fb487785970ae742ac6f244bda226375a209c5eb0de902ae0558bae86a3052441142338bd61fca055c0ab16810546627840318a102ae05584510746054464480bd0c420e8c0a884130ef6222c00382330ee61dfc3cf8845089a1fb401b8f5f0ae637f45f8814921860d4487a9097031206140f581ed0cba12f42e14573806e17c42c68f891175104e22b8b5b0ef61dcc6fc814921ea42f404f4151817a1884209815109de238c3928007046208cc1128ebf0fda11341a385eb08820e1c01b8cc508fe0f348ce415189de238c05c888b0e4a001c1198225089a3afc3f683470bd600dc220838708fe0f341a280190b560542209c4ef11c602f431084570ae602f431080b90e3222bc74b8413197d15ce22b84ef11c6222c11288af089a17ac99180371fb239c2209c4131226113a165c21f26fa41a475790550d1a05141654451817a2eca227c4b520121bb4798828525121e92209c0370bae17c48de85950dda1b9479840ab817a1c8c6f086210e4a3afc0558c4525aa312c1f0c305006d02ae3108725000e1fb475f871b0efe1dcc6ef83a30f2208cc1c3844f08a20f8405583a7212e04d4151816d026e0b3412585728157152420981490fba02aa391c0bd1bc213bc6ef46e5850a4a42310c029004a4c4205ec8770179187600586f4817b02f45da40f98c3a188437240bd81f24c7c05e470d9a66063c69d43f99a8a063c6a3435986b21f6c3b340f9970e03e43dd80bc8737116408d849281f303e405e88e92632145c1e683f90ac62ebc1ce800d211a17e45db8bad07361e0c5dd821f0f610fe607c83f90179158e28b88e9051e1c8a1fcc8e907f22ec21cdc5f90736405a05ec0bd16f90fd63048347209103e65a083f526320ecc1fa88e901f2158c00f8b528ac700241e68563176e308c1a68bae8ac700241e686b5091217e43c140a18a2e23a42fc80a10ac50fd61fa80f9001202f4634801f000e1c1640487d911c10fd600480f9017a34c4634801f000e20243e685f90e1a4f241558d3f069a34e49648f8881f303e41fa80bd0e0a1eee1d993188e0b1c140048b3a8e0b3054634801f0f750fd62fc83f511d2145c469856317590fd607c889906161c1405e8c15001231a400f85f9243a0fd244cc0bd1a650fd669d84031a7103e689983f501f2373c382887d19ce375c6418c2f0d5b08740d440f98d5a0fd489985f9001a03e462d88f118250fd689986ad07ea145c47485f91b7a158e14788f30ac61b821fac00d11d2145c44c83f511e630b44788c8091e73d841478fdd01b123c60069319073a17e400f80070462078c22688eb806e2eea44ccc851862007c98c839d0bf2001c11881e311311ab605e8d31017a34cc60a80bd031e31a400685f9003e001c0f185f91a7634f420186ad1a711eee6348d33182a1dec0c7877f1a764df42018d3f25921eea469c0a1003236fa050c5171ec20a3c05080d88d97007c00340b38d960f8c05948c19ac2063c6b448b98032334a454d38f1113201c3eb84891ffd1906226803721cd02f65c380bd11110c8e6448d5b1bf502fe91f85c6817b0c8c05e8641002217e405f8b6a8f0723045de40bf817e087424592ad0e5a1e8409b811b1cf9190621280bd0c820c8a062c44d08720312320c8e70bf21e0c94f92471152320c45c8ddb004a16a432048a9976e2d4c745920a8c831fec38e40bd91520c8c2fc88d320860c8c4698bad017a2ebc2458bb7069a4f4c42e82131ee22eea05ecbaf001a122c2fc80bd177a3dfc90f8bba817b122c31782231b0a160c3a7872d238e0254740886d017a060c3468ed30df2187c1e686411771234e46988e58022))))) (q (q (q (q (ReplayFast.packedGroup 6 0x72c393406f804a02ac05e8249064e01bc38e8e83000e1f64392879d08420f5442084bb08fe17ac22390cb1dba113c1f18469043e2fdc06f8bd688d3212c7fc8bf4889f2fcc06f8bd488431c7474185d717d22fac0a492b1109641a45b982130d362fba037c1c9004a001c3f687d9017a2ecc1ea8841097611fc2f584470896432c23184e300de0e1c1ce90630b6e4a945c98655112e1cda193c24901560c9c012871d1d0610845db92b1085b00645b54421804a1c747418bdd029222549589069026e2f7c5b886ab17c50c9e124802508ae0c9a20ecfe927e90c9e38e8e8320c60a645ef85a326fa2f8a124c025000e1f6405580bd04920c9c20e88411f6211fc76e832b08424afa193c02517660f548318326849302f40558249175a00942104249a7162ecc22b8248884307ac5db441d804a2fa40f58bc4864f12ec191c5eb177104362d2859107e60d7c337846908c219fc086842d206d037e0a483d5069a00bc06f8fb0849300942c685730bd6219a055c0ab16a503be07786d11ee2059c79c876a82a302f464340ab976a02ac0a8845109de0f54769824911ce2ee490a8bbc823720243d088011d0641a408d905482a30c8c0a880ab064e2ec42d588e720320f8600c8bad07532edc5dd92cd16d50c9e19185f5064e02aa1cac00d1b7905460a883230b5219d447380aa86a300346e8415181560c8c22883510156003400484ef175e3b1c2cb85ab1bc637a4618815102920f1c8838de706520d1c2269059087e201c42243518bea0c9e00691e7175d0c8e2288bb9049313bc877818b07b217ac3f287eb084221243098626816705243f940ab816602ac64441518b2a217a055c24902a202ac05e80b31bda32c4193871d0cfa1afc6e18df907520c8a193cded196223b423f87250f3a19f435f8dc306461c0c77d934304263fe46fe43238c8e23b4260871d0e7a471c42883d5272637ec74d92d303160c9a124c151015602f40598ded196207ac6fc8647068e32c438e91c710a2168c12487fb02863e52124c5a311da11fc1ea9393064637ec676818b0c521be469342378492160a0a8c151017a02cc658871d1d0608dc6fc8dc30eb237fa11bccb1046d0c9e02b86290832139c7a742378e3608dc6e183951bfd08de38e8e831141054605e80b31962054411b432182921dcc3bf866b024108de0f58df882a302ac05e80b31bda32c40a841ed8bea479a0e5c18b07aa3a347418849108243dc75c4151a38e21446ff88ed07aa418c9c98dfb031643dc44840c78286120a059c0ab017a02cc6438151018e072c01491c710121c741068227089a17ac01b81ed0b521fec763814907c2328a0f6ccbd19360d4466241cb815602cc05e8c8702a2031c01481eb0052471c404891d1086089c62f847f0bd608dc77d8cbc818f00a4392875d1d9e1dfc3b991c7101213bc4198cc10292228c42590c3074e047c64e8215043206940f381cb123a210c3db80c7090a4eda0a8cc8702a207b42d18ec700523b3c3cf91c710c62024106844d006e13fc64141ed82a2321c2d18029238e202448e8843044e11fc93b8c5b0e06349a0a8cc87005213bc4198c90818b17ac11340b3815602f40128e8f1d161c743b9879f0fb21fb405981ed02a223b41ea86af0c8e13bc87780c508fe0d1c1c3839d048211341868327006e0c8420e844f0b521fec77d814904263fe4724444f9c8e48ec725441d9c360ea470c43279bb60c862cb832082a302f40a883268753052445e4151804a1c742eb8df10b5205443fd43278d7e37d41938dc083db02f405580251d161fb43ec81ed11da0f54357864709de43bc0628485070e179c120830d089a10641ce8347083a468c6eb83a90c9a16340168f930c7110766ed858d064107b605981ec872b21b43bf8394864f3a3c436879f0efe0094244883309d60b2a0f6ce8b10123a3c430879f017217c46e083271be607b42d191a3195a3742193c5b9096a1bb46fa82751fb6213a062c4ef1d3502ce01281eb1d161f6419380b31bde380c47686af08fe122c70380c519dd0f5e1ef818b0d310c9e2c68e8b0fda1f640128bb311da0f54357864709de43bc23f848b21ba0d1c1c3839d0482113418683211bae376c67380c5846e3bea055c0ab018a32220f5c71b03d5031605e80ab196203146f083271b8637e40a48895074e37ec0f4852d1bf90c9e05e80ab018a32c405e8ded1bf2192c0f5c77f089d031622b8de0815702ac0628305064e32140f580bd07ae320c2778c8b1902107464792d508aa07a4946441d806e14b42269263119d0f5e64180b9251e0f5a1f0d2d5197d0f5e4578c8a864f02f40628c86860b115c6424185803233aa062c0ab017a061419380c5078e3de4226820d0b2e1d9c0128ecf0f3e1dfc05c83050e4607b2182c0251d9e1dfc059844f1fb2399a062c0bd0156061419383d707c2009400387ed21de13bc3928ebf0eba3b3c3bf85c3060a10746148149018a08322e1c025201214b42d788b31c050f8605e83d7004a3b3c3bf844f004a1c9475f83e10839113e0a48782883b375496a8e0487af0094767877307ae37bc6e08dd121ea22540f48df10a5a37ca1ebc0251bde22bc6e843279bbe0c9c0f5c3c703d50c9e6ef80250e4a3afc106844d006e379c96a8dce830b115c0c243059b924b546de41ed9b8237d431b8df2830b) (ReplayFast.packedGroup 6 0x4346e980bd16fa04340b88ded00521c6c3bf81f70482031c3268230848300a438d9393271d07de2c684b50dda08a414582850cae07dc180831103b508c60f081db04263a0409b8183028618e429540c7800e1f3439b80c7074d08a62f880370dda11348d7860482e305c40f6c015007905c65be811b0b6e05c499890aa82e3120c6f24165800e1fb41d184f720de08c20a8c44d006d049601491c70f9a1fb43ec84ef044e4f048d5411b817a00f400a8dde821b02f45be803d021a00340008bb309de004400a8bb116d6122c24b806e821b02f45be803d01be2ecc014810d002a2ec48e387ed08d2247467381ed19e104362778029002a043402b844d08aa00dc48e8cf2821b13bc0148ce9124a434c4048de925aa168c45640df802200f2037cbb903da2eba02bcec3238e09041c688090f9a10ec19682aa80ab122c476404b82920874249403d96a6012c0378b7d007e00f402a84ff1769015600492fd186900f635f803d01be02f402a804b1766015c94f8bbd046603de90a8bb881bf00f40258055017a2ecc06f929f177a2ec4119801917720ea42fa87fe81bf4a7c5d8854f04662eec2968bb880af0f5424486af1da61f543ec84e90f3a21ac39682ca80ab00fc01e806f00aa015c06f938b1769037e2c880df177a168c76340df8236232c3eb815080af00fc0378b7d00ae00240068c2f09fe374a02bc06f16fa00fc0068055007a231c004800d0392046c10f848927924824220844d09c630bc7e8883d097a4c2202ac055009602f45d8810d17690156025803f001201bc5be8055176240dc80280190a6e2d041df85a5177a04940f7850f0a15015601e803f001201bc5be811b176216948028019089a10f421f907108fe138c2858b388097239c01fcb53050200fc01e80bd00de2df4114804b00aa009c0b888ed08fe41846ff92151bf2100c6fd4055a5fa37b2025c229050200fc185803d017a01bc5be804b00ae037c01383d50c8e192c476871d09821dfc242873d177a485402a818b17710156861805481bf02f40378b7d007a00fc140822900ae37d407b859b017a37bc06f8df3029222f40f4876f024103de05e806f16fa00f401f82810452015c6fa91c901bf0cac0d081311bde37c40ce814903160f7c0b28a8480af05c40a8877b01bd0156740805700aa086407b841f06b1054610f86bf0efe1e7c8348e8120aa05447574171804e192c3bf879f02e10a061148451007e00f403780270c961dfc3cf817105021d9c0138e07029215a41d38e0d1de607a480c8e10850337a42b492151bc908a601f8451007a009c037864b0efe1e7c0b88591177a08a47c441718d7e087c46d90691d5e3a040a8c1e7028a062414087ad0f71037e10f8def186605249d8854f03c237cc23d883c807f037c01f8c8300de2df40a8817109fe32220b8cc031912008c1d1917b20f905461ae838481bf054401fcbaf017a01bc5be80df007a175c5d9864b0ee605c4013857303c207a4071883d089a08c41ce803f02d6425c0a48df925f638122ebc0df007a01bc5be8451004e001c3ec81710ae6175c420847f20c22ed22ebc1e903c2009c00387cd0c961dcc2db80e3107a019422690c505564c8c1ce8347007e05ac84b81430bae169400c92df0bc1175e6f092fb1bcd15ce013873702d6224c1ce8231089a41f45da4171804e192c3cf802d0d7e05c40f0851f907a11341c241718e6e0e9c3c381d1028a086414f8171229e0a0227fc0e30a2a41848728eb70146427227ac44d08aa00dc6f944f1907a410475b44eb81e213c206fc0df16810c361ea8027070a001c32388ed0fda0c3430543058032304a06fc0bd00de00f45d9877b0efe007c38e80df060a37540a4840320d20e9c6ed8dd703d222f46ec852d1b9d0c163bd877f003e001c3e68b7d0d7e0e8c7708231089a41f418284eb1bf23784958801919d913ae00f83a3046210e6226845511d5037e5d780bd1766007c00387ed1ebe037a182c4c7000e1fb41ea88ed06920e1c2a284390a3e207c27a40df80de2df41d18231089a41f45dc8bb50bea168422a90171775012e10e804a807b2eb45a9806f16fa21e47b0821303c20c1406f8149026e1ddc3b6913502d600244738597007a2d0206fc06f16fa0c1400480df09d500f61e3803d06da3cb2275c28f1ec215cc61b40df817a0c145d984570be201bc5be81b111ce479c8d184eb01be3782275cf6108ae084c27584fe8ae740848b0850f0f290e8641e8065078e472a182cbad060a01bc5be8f61042621e40f093b1176d0c1618284510b1a42ac2b942a587420a922b9cc81004e4e7437a4305a0c611442b9806f16fa06c41828c890ae602f40378b7d051e498c64683d3241a1c9c62d8e8d2472403c2448c90860b11442b9830489bf122426f45c38fea1aba2b9d06300de2df42b981b10b86037e2c685f11bf6037c46b45c38b1a17c45be8f8909d73d8410985c3091213ac70645c3a4122ee22dcc489177915ce0378b7d1ec216348558457042613fe6f284eb8bd61eac75c404b8916012a273c3d3246112ee95a9066890700a4209446987a64352227c3d30bd61f4a210c49124bd0f8e5b0854f16c501be0378b52864f0f4c2f584ba849307a463140ab8e86432c2ca91db040619ea037c0ab20f2239c03741bd837a4fd20e5c46b20660efc81d40df8bd6)) (q (ReplayFast.packedGroup 6 0x4c40638189095600640d382491932327c6368c5d0bda05242498213088e1a8435193532216105c8c1898684a738d44074249834e14aa11fc1771a41069e063937904a6069c9bc8019063e0c841248c7318ae17ac10e823e8643361c39785ed199109260a487750e5a04849588248863f00649bc8c5f198608742f6823e834f069c2f3880e834f00640d3858a84a7062400c80c726f247b40d38b52844b008c2a941a78c96069c1298582834f192c3cf877f004e069c95887df19ed069e99190e116e906260639379031200640d38e350e5e1cb44078c9d193231b48158c5c834f069c18f83731a22203a0c4c0c726f206241908c9d1932327c6368149000a1cb483382248643031c0c493790032009c19087df1af50c861908149101e17b467f8e370cc2419a190c0270fbe38ba0c4c0c70032062214ec80f04a717b46b74189a6f206240d3c32106c617b46618ccd259a31e20c4c0270c22062437a85ed1a4a337468c855d1a450626013821d0ed21d5c325829d0efe21b437a8733027217b412981a7031210046c48d8f1b1a1a9c7e08689091e3cea200d2b103d239d2063c4011902031c2008ef909c623742c693cd1b3910062c68d9d0bce00649bc880f06c6316a063c01906e6031c2008d11101e2d32200c0c7080238d44078b548803031c9bc8373063e1004204c5ed278910061b19378863f087401383f10ed235a40f493ab0de9031e18f8ce5063e4de4063832198ca318c62b8c67043e07a42f68458818f0c7c9bc8027018e087c9cd872f0e4e124c39688650286183474040c78c9a0c8466d8cfd018e341a18fd379063e102464e8c9f0bda0014393872d10ca1002204c31f26f2009c37a85ed1c6e192c3bf886d0803088c805862320cd0c7e9bc8373063e49fc1b1c21d0ac50c7e9bc80270c961dfc10e87331d02050c0c18f951042479488183630d72100417b871285cb0f640c58408847f4de4249925b169d06f62558ef9088e099c27e8461063e10720c9c1bd0b1612ac77c84470a5e064c79e8fe90c561ac42ed41939df212ac22393f506c2064c0cf86a30baa481c982863c837b12ac77c84470a5e06f479e8fe90d624d4c91282e50c6608fa0decef90956111c29781bc88a32494002404788d24014023865308a1011e2348653008d175e2cc91388b7f008c0138c028b7b16ac223834508c63fa21d2c447045a432c23186bd12460aca1a2c44726520d12133c68b04cd039e23580e7223a0e9494b84468ae708843a345718df617322b1c459191e07a4635454f803233da29dc5ed1c1114ae407851f8bda3732285c4ab1df2111c271844d071a001c1e687cd21b64fd2274c01919bd05760ae87788213169408444bd831e16f2073c57b01cd12d62ca86f28553059c154404587660112028c3b300a108f617b823c890709b475844698b4a19fa228c461270911062f98570887b1a7c225443b80522152024c3b300910b7616e86d4875717c47c8419b8886066a1d4d34901b90d662ca91968143158c05040898756022201ec119007900c60058030815b097c05641d78b3a075a1a0c5f123650cb64168d9e86430fcc2d287a30cfd011e77490370802011c80242818b4a111c225834509aa142427e92a281cf039c87e41ed8b0213f4222853b262d07ae27988c4823700f46b140ef9aca00f601e844080af0824788403d81de015c08d803d11ca00349668151975e0b242cd8bba80af110401e801100ae2daa05dc0230de9015e05e8bb302364ac43bf874d043a4ec40f080bb02d6052439992cd00ae00f4014802316fa0544830847f012a03c487280e325f630ea0a8cdfd186a20f444980e308e60a0208dcbad01de07ac00680f7a0f22eba077c0571769037e277806f919e400c440405780ae03bc037803d01be11040088b6b0752087424592b108f60d0206fc28b0079015e473805701be03bc01e81ed0659015e220814901be03dc08d8057069a0e145be844d08aa235441e81e120a61dbc3b9876d1d1a1f2c8d5860e823711040a480df01ee03bc1ac821d00060e14966877116fa11340f0851f11a9037e077806f007a02f406f8def25621dfc6e880150fae4b646ef40f781de01bc228843d00464d5474192b10ed207a46ea8e050746054499540ef975a046c21e806f007a02f45d980ef176e00545d88bbb08422ef43f880f683d701bc22881eb176d046e5d6811b0882239c0f5c1eb005210ea08dc43d017a046c1a88441017a0c843eb92d91ba111060378bb6887b239401e4125802233ba02bc00d09de00a402b8125208d10ee5be88790b7e3d8221cc39d1185037e05e80df19d5107e6f18403803233ba1acc03d002a227a120c21d073504362f58dd680df043401e80bd00de4bec5d9835900222eec5b581e9043a0904118435980de04340d88bac859717ac408406f976a0b2c01e8011002a02f41858bb317622dac3f8806e8597239c05e82ca865b373c196838106210cb61bf83118022339a165cbaf17662ed421c8384851700545d84285a4ea409c1804281879205c6287810501a504360868bb52716239c0b842418bd611620b8c1710b220b240868bb483ef0f94384417196fa114401481f702e20c9c118d063177108a60108c3283ef04346e981f7017a2df40868ded005216346e18231018e19340f482291bf908c69c9931a83ef) (ReplayFast.packedGroup 6 0xfbc63e8cb9196a08742f484590e2e1bd4249827f04fa00ac0a287b887df00fc00d80471bee365c6f882b3843a1e2a0fec5e908ea1cba0e5c025190d046e60d8c43001235f201fc01b023621dc0238d63007e365a08dc877008e006c08d8d55001a36a2023d07907de175c02340c782522eba023c047018e00640e583e525fa11ac777844703fa420c24d91cf05f602da0e5c0470396031a133ca53061e29420f6ce1d1a86386c6d282232701068e69881a301e629120ead121034f44f4225419f9aa2002461040c7975e0fbc0638019175a04a49bd8b9907062daa076c1291731011e0768373008e16bc25584471df2069c133927b21024fd42bc819f0bb247ec023837303260cb406341a7808e0dcc0c980c708560cb2076c373008e064c06380ed09e5064e2d783f304ce16bc25587a307e6006477c844709fa142423081ed05660d6c9fa8fe90e2a452417b86bc81db031c0ea8bd9083a0b7402385af003212ac000837301da006c77c826908562df4133851d032615643518213034e1e2c682442b8956111c2318ef90032038c28481ed085610a401d843327e910ae255844708c60f221f1c21f092642ec22c424984922e72023c019008d09a67fd8b84808f011c62d83e304d2011c2158b55246e1e9a215c04707350f8e1348047018e0f8c5a88b5507061bfc5ab43e3818e04a46414269808e031c1b9845b073613cc2358269095a40141ce8b7d099a10ac92d83e316a910ae2158c7889e72d3c0068b5688b722fc5a7439b80362d42023c04716d50e5610f81e4808f2eb40238bbe81cf08741ca859f03ca11ac8db80e71e823a9c2a1807e872b2f640058b4a808f4de4023838326f2011c063832d0b3e17b43a8432d9682002c5d742e180163072047c17d011d09260058129167d023e44993d9085e4e9c8fd4047818e011c5b6808f19a64e6c5bb8241843e0e6a047c01b16d1011e0638047065a023c1208d771af635e41ec818b0ba6402a120c08f072a023c2b58dcb17920f64256845b16f9023e17082410492087404744ad88d620f49459281088d023e235844708fe023c395424188120902170cb87001a0b82196c0c7065a011c20e80011c6a2f241ec92a104d110761ca8d5c865b031c1968bbf177a17b4110801b0f462fec22c432d88160b9600d8ffa808f031c1f7832d083a2e243d1804717962f341728bc6883b2e1c3d18047083a2fe49668bfc883b08742f6839a865b0cb400d8b9a865b0cb4205c01b1a9d0cb65df83ef0f460cb41f8c01b17510cb600d85ed06590fbe06381d505c3239c6af41d585c2031a0d3c0f304fe13cc3af40c796a6031c0ea81a704a716bc7da41a7834e175c06341a7834e009c0639379101e17ac00c82531a3a0fbc71942538bd60fc41298cfa87e34e7c2cc80270e6642ec3b443ef843a0fc470642538446192c3bf8252829f04b40a7812e863307fc78a801903b60b648c68246853b1ef418c42818c9a11a20eac1a703a9094e0608e8083ab009c20486f4837b08147a141a78b563f34063c0c726f2062601e8b86818f0dcc063829d0b5e12ac77c818904ce14241d28189053a0dcc12981a7037a2d5a0d3c29d0956432c063829d031212ac22383730b5e099c5f6822d08c60fbc35e80b7056616fc350918300ca07548b0418984a60a7477c84e3095616bc1b983f3083a069c0c48c6f0b061cbc3e587eb124a0d1427b8b7d0aae102c2148c008313094c14e83f316ae0a7477c84ab083a06241b985bf251e0a04284840b08511076129829d07e6320c14e8ef90956111c297844708c616f47f487cd050224945be4253853a031c1b98253083a12ac77c85af04ce14241d2441d86e60a7412981bd083a2eba0dec5af037a0b22247c5ed1bb9107601383ef8956111c77c852f0f6a16f20c4c29d0b5e062428542e5844617b42b6429d96a60a74172880f0bd617b473d42e5a6f2094c14e80c708120b941f782130446076c0f080190e5e1dd4090814919dd0b966b482e51add10262f585ed1c1d0fbe39384931d06052475c8e02853b0a7418fc5ab0ce90a7614e831f07de10062f68e1487df4de40638253063e0de670381490d06376a18fc0c70032094c9bc831f27360064677869319cd0c7e18f83218bda2efa18fc223253e124a084c10908d1094e2d2880f0313179c79140c7818e0fbc0c441a786e610220c4c1891902069c0c48252834f14b40634189818e4de40c481a70b0a16ac2d2831f18ee31cc63c82490df6087c39887270eb63bac432847f0d121a9422c81e10cee1b8c22584e306f10c7e9bc831f0802107218fcc8b25e20c820d3c189018e0c7c63593790032069c190872d256210766308c6718ca432c10f847f0eb5069e00c865b034e2d343979379043a1bd4492845900462df40f08b3706c711b441e431fa3d6031a0c4c0c726f206241b185ab063e009c0a4873306e61bd46888401895a432a1b1c01923d60c7c01381490e6608cc67841898312031c32d880f034f179c991858a818f069c5aa80c70b56094c0d3c0c70b5e16942d59379034e0d8c190840118ee31cc63a8c790492087c2b844018e5a1dd49bc8149024207a48348cca86c733046388cbf0c3216ca0d3c5af0b5606240d3831f901e09262f585ed1b15069e013814904661bd42f68e7b0aba39e20c4c5a50b56186440740c7a6f2))) (q (q (ReplayFast.packedGroup 6 0x179c90e40dd85a60acc1338269009616441af85a5002a00645a6848d01b9012e159804b0bda00f45df42418012192a025c2b3048200645fb804b16ed0906159803d05a6087c1338015003209042b6925b1986317c014802309da12ec8cd8b7d181603c413a916085670fc413482d30036005400c8b5116d2009c18e8ba30566157c5d58ba70bda13b42cd806e863b07241af900502ce11345fd93888567157c2a68ba684d309a400a8019063a0c7c169800d070a113410f803d056617b4388824108b209fc013802303c22df441e8b3685672de41598b64863b09a46ed801506390c7e006803d17fe17b42c1864b090d0c7601e8bd90bda099c5ab431989da009c86942b3804e0aca134c01b04d20b4c00a8019268e36841598cde8613008c30e42e580462d02169c02b17690ace110848d0e4a1bf40d742978ea233b2133c0270483090437a42478e421f9c27b4245843e07f2111c0811f7601f20fec09f21761e1a0f6c149060d069e005915a83471e849f2402b802a00aa0cec5ed0bd639320c9c00d0016305a0b2c0231839046e9a787248217008c617410984461d6a073c631187d0376397872d0446419c2fd880a8183002c0b240a58a7637ba021cf930a7a181a01fc023187d00ae084801b007e0c64015403f80320f7401f818f191a00fc640803f014a064c0218c5b07ba042c64982e518f50296052803f032631a2052c03f190200fc1ee818f191a00fc02180a504fe17a40608c650e223162060c27f0172046c1728c7e814b00fc06e8c92808700fc098839a807f00fc1ee80c107522df201fc3dd031e2ee406083dd0086450c1d48297031e006c0ce803f0032091405280e71b2207f467240e784fe039c878821d0345039e6d08cdf04fe03cc11086fb149e46c457740a587ba030400c8043014a006c1da9143075237346d18cf707ba063c015821d01ce0aca060c0c10859068e66f8cf519e233dc10f818b04fe2b0a060c0c1021316bc25583dd01ba3be422384f90a0a12f483f849e8183064c0608d3f01ba006c0608dcb01e602141228193052e2ea410e8109258a448452740c187ba063c06e801b032603046948d4106a234ea060c0f30182037400d8bad010a09140c982970442042696281a7149d0306195802b07ba063c06e801b010a064c0848245033a11fc24d84a522424e941a1833d0346030485385e70b0e1d4469441a381e6068c1d781ed04ce088c1108b9a8183352469583f90446030437d8ac8834703cc0d1800b03db15cc4388d9083470a5c2868c1f149d064e1ee8fb3048e0f72084c1bb010a09140ce829702121b9c8d89121159a2b0c3428aca830b007c60a40dd81ba0f72085c4ab2285037606e810b266904e600f8c1c821714448a1888d067e4d42084c19d037619f40d181ec81bb166401540b384fe0fba044c00b1691011e4378fc0805700ac04481850056022409c802b0112042401e802b008e064c5f78109007a00ac0c980dd00560c7c0238109003200f40858d0d1a163444059410b807a37c41a88df6821300ac1b080898112010c08540dd8f46042201fc043014a450c1d88089097a4fd418e82d280572d4c1ee8309017a00fc015818f068a2e542d784ab1df203741d2434587ba0c2401f88b9017a2e5c195835111810c26205803f87ba00fc2f9849c856735044488e0e848f126c1db40dd88ae16942558ef9088e13e425e93f520fe0aca01fc02b07ba00fc1f980dd048e0c242898ef92202179c1bc4309801a063c20e8e0d1c0e225469f424781ba0fcc006801b007e0f7412385131df23682123cda11a5216bc2558ef908ea13e43e684bd0689037601583dd007e006c1f980dd007e006c1f984e90a9e100c01583dd031e052434185e906110376042867d001a063c21580dd06a2088c70193b10292091a22dc513220103760c793750e5e11d4694851301ba11241ce844d246910ae33e8085001a38246d181490c6a091e0f081db03ba0b6412382fb052a144c88085e70d0510762d784ab1df20e9628283a487e7006c01f83dd031e06ec6ee8d931bae375486185e90f550d86023836087df2054757402b8056063c1eec04717650d8600d8d96866f062c2f4835283fb0d446e54185808e321a09cc0471ac500ae09c8dc70272320409c8d5d0272006c015803f1b9a07f46de800d0bd20cdc0c28b7e866f17a43a242b386c214fa0fecdcd1b4a00342f481fd030a34aa09cc01b005600fc1958139118231ac6b78d4f056622e209cc13917710c2600c8cf085cb17a419b8764827304e45a941858a2603741ce862d21c504e600d802b007e061409c82e50a263be400c830919be1e2c10f8b76861303741ce85131df20acc2f48da10e4e438c37d822110ca1134346847f08890b9600685e900320b94397873516cd0b962f482e50b5e12ac77c844709f2113425e830885cb0b9401283dd0f1634a2172c5e9263504e600c8b6f030a00ac09c85131df2006c6ed83511b2504e60c2801b05ca00645b781bb1a62364c012813885cb0b9400c8b6e85cb0b94429818b1eb1061601f8bbe823717a441b402b87de0614023802b003600fc5ac8047023637c402383f30bd21cbc37a872d003e4bcc61243f39b7239b43568c528057011c6b1802b07df011c5e2435184461e2a015c02b030b011c0c2402b805a006c01f804706a2) (ReplayFast.packedGroup 6 0x457a162c3d5078900060008b86857f122c8c8429f986617ac61c427da5b23fb4716425b804e3742067c8b118d1000e6fa92191be5000600088e7000500060018001116a005c1e39107089e038c0678d21007506761e383e71ef104363eb886b04b5023632685ef0ba2181c894853d057e1262001cbad16a6000c0008761011a0674086427b87aa009c4098830840f0b2c7b284e6833b081c97d8303004e1c7474687191d2e0f54476847f0896138c1c685e70bda067416384af17f1081e1ea8027093d06be1fb85f30b150436001808d00021d8408681af176602e45dc41af8c8a1172086d2fb177d02e6942821a811b1d84001808d06e6192c05c81af004e1c7474686af0dea0dcc2f385ed081e0c3470a87ff091d02e65da80270dea009c209871d1d1a1abc1bf88ed061a11fc05c84bb1bb6081c67340b98bce3834916810c811b023405c8bb284b7122483a880d2089093600f8c328173000c0008761017209345da85f711522ef43ff8f7f175e43cc5db424d976a02e410bcbb907be48340d6c01716d502e605c801f035a09dc61a41ad803e085c0d68b410912492a10bc5e70b2a45bc10b908f23ba0f342718ed3090d085e61f85e9187102e65da80070bce18bc05c81ada4322ef205cc5e7000e18bc05c93b9177902e605c80f597f217a45f940b9800e18bc90580b90e0a2f5205cc0070bd213cc9168bfe811b1d840018001011a2ecc00187610002096c4749319079a0e7437a801f017203d45a0418d8ef2070c9ec408d9766096c4749319079a0e74046859b01732ebc8468bb6811b23a428b85e722de086c171400396a6000c00080b91766009c325879f177607a44078ea91ff21cdc1d385ed058a06b414f824d011905b601383d509da17b41c6400380021d84203800316a6144c5dd8baf23ba21dc0f48131177e2d0400f8785074e1e1c696800702da05bc126879f0be63aa4905827d1da1000e5a98bbb042e101c001802d031a2ed45df827b070e078a13dc1e90eea1e8476581211d523fe40d6829f04fa09343c64003975e2d04001801f0bce3ab213bc3bb0852423a10bc40700022eec98f85f900072ebc5da8b410d96078a000cbad16fa2d4c0018761042e00240068001175e2d045d983d504ee11ac3fb427797662ed42778ed3177a165c3fb922b089a0f3c5df4217801a06362038bae81230ed42fc88cd219a0e645da83cd09c6005c8968b6a80072d4c3b0809116fa063400187350fda085c13b8bb309d62efa13bc7d904ee0c0c5dc4277a3120a645db42178e6a1fb410b845709d61e8c6ee4217842e09dc13d84bb175d09ee3d18dd684ef009441d42179ba2085c25d8df0835f4dc49c7418d8ec202445be81af1d1e1e7c0128131031a2eec0f48ea91ff21cdc1d3827b04ee06b41268bb306ea3b420c6cbbb031a2eba193c79f04e22efa0c6c02517660c9c0c6820d8b5a19d20c6ce8f0f3e3fe401281e9074e093439b81ad1d5209dc13d81310f6e1e4c0c6873f002e33c20d7c09116fa06bc39a880917762ed496a8bb2835f1d840488b7d035e16b45d78e8f0f3e00941b481e91ff20e9c1098017028605040c1935d041a2eca1b4c0251be608346fe41af804a06bc6fd8dd7041a37c20d7c0250dea179c1b485eb0b2e37b48b781af1be902465be87610122000a10dc5ad2381085e01283eb06f10246747879f0122085c5d7873504362ee42d685f7202e23ba10dc0250c8a0de210bce8f0f3e1e8c048cbbb1d5221dc962400396fa02445da801716d6000c5d7409196fa005c3b0830b004a1c943a58e8f0f3e2dac5da80f3100a122c1cf821b042e024422f84c903d23aa49578737074e09dc3aa84d888bf0094392874b01e645d4402848b09ca117c04843878bce1cba106c3d51d161fb410684ef089a0e1c94a864689e7482c5ec44eb87aa445a274d28b0a0220f202bc47b02ce20f402b928a89b306b47c244cda75e1bd2067c2ff019d12f600f931a897716b480c44b9907a136403244b58ad23792257c5a7202d12b628b88e901a6159498b44ab80562ec2252c01719d1127e8d29028893b403c5dc449b9a3e33c220ec41d1b8d121e70a85e91c1911be70985e91c1511862d68ef488af1e8c6e840fb841203ea1f7c68d10ca1c9a1b4c10d1ba106e62f880370dda06e423741af891206bc1f78ff0809301241b482ce889f0f1c3a0442d89da01ba114c029045110ae28f8dc0883b17a46e6440f88124da2205c1050a31100e14982ad09310fe66758cf519ee103c67843f3891a046c27590d2854f0d342274051854e01421f8c48908b90fbe1a3844d1e910426248810887bb03bc6ab43c5879e113489f43b78af615dc28c4051a21a200c02882bd08190ea60128378874b0d341cb439b892211721cbc7271d1a0ccc832829c86f30f7c35a43618b4617cc7914351895e112a0cdc19b0972158406942998b4e0a621a2d3d900b245821a1c3df003e463a19fd03123520d9412185810a7e12a49cc41fb83f63c6219ec3df20e90a9e1d98243054d0c7e6b785e91ad10b560088bec8567166c29a42a7854e4432074c34d01d102ae05584b484d317cc04386e9072d03a638c8ff11d2e4c2a06ec3c501d1012e159803d01ba100406e804b056609a416a82d2863b20648ac42d585aa009c24342d5807a2ffc133c59105a90376134804b01ba)) (q (ReplayFast.packedGroup 6 0x99e00881ca84af10b46e6424d846e324a0c2ce09030a322a11fcdeb186237846ef8229804610b210bc42503f62ec42128011176a167c5df8bb3030a2d4a0ecc3bd06ca3e62022c1d907661d0402241d98a722efc00a81d883e308a421d8d3483b307ec5da81cb0b3e06020eacceb0ade37d20e5c5bf049a321a0cac5a5050219347f4870f211106062168bb280df008c037408d819a16440ce91ed05520d941b3808d030216040ca8405220506f63a88b6a8093008c024419f8e4e067c39541a9802232220cfcebf1d1a1aca0cccbbd099e2ed20cbce07034637120c9cdc1031e371a0c2c027058905760ae812a81670094059415f8056163a067c15f019d03762be80dc82cb05946cb41838326067a025c1190095057e012818482b700a40e5414182be06f2093c0130001046e12b833a8087440c882819923fa010a066c5970199045e88383c701c600ec11f889281e716441af91c9055103a63f3879a819b0f0c23b8328809317b41334045831e490c1d98045206e0a6c02482fd1f3902e608b877e81230fec326858d0bee20847ca84db1ef61ba49b6844080ab07bc976858080a3002c0d44001970e2d4c0008055017208d40ef83b924d201440668289012211fc223843d04d6056c8e640918566000402a8051017249a415d80cd1766005c0ec81fb1b06138c0488448819b000402a805101720aec11a81df24d207840ec83b90b5a4be4232829516fa1a740cb802501e6247c0a188e7074d02e6000805500a2005c15980cd036202e407483cf04f633aa074c051019a015405c82b301d2046c23f8491088e37d401383d508d6376c006838720c6381a08dc0e9056620c402880cd00aa02e45d940e9800201440668055017206c40fd40cd835a046c02882b300aa03345be80e908fe1244223844b09c637d41cc92991d3503a60128127041a418c6f78dd1001a03a2066c11b00a20acc000805504360504066847f0922111c2258d3f1c2a1134271847506fa3a3c431827503ba07843398e110cce1b0c2c140cd80020154028811b02822df401280cc8283086c0068597175d046e02a805105662df40d6802510ee046c2488df5041a418c6ed83751c0d046e08d812791da00341068bae823721dc5d9405180a206b2079c7a327161eba066c7470426076c0ef855503c209d414a83a706fa0b6c0a184e30d520502028c0850566000402a805124d208d40ef80f303e24a04093818316fa046c0668fae830700340f8847f24d2078401283a706f2050c48f81830e7e2faa093c00100aa01440f8847f01e602140ea812683e308d40ef844b23ee22720eac05505662ecc0138bb90002125c271811a824f015407982b316fa00945dc8baf107e2eca079c00100aa014411a81df24d207841dc8085056621dc0ea8127052a03cc44e82db08fe247c0a190530ede3a342a08bb883ab144c08d40f3a4d216c411a88770fde077c1dc8127052a227416d847f123e0ba48b785251bae11746ee4051977a0acc02a849100a20dcc1ea88410faa1d2c0798491081220c2079c02b03421244042800103623cbc0ea8b7d1e6e03cc9618a6f14d2084c34081db03be29ac99c81f10cda169c36b844880a30acc248805500a2003415e8217092200040d88b7d004a0e7a15ec2b300aa21dc0d7800d09220af422e8d3b004a4dcc98d42bd892235041d48e0e80a3014402a90791ba10146159805510ee01420d7d285035d01460288ddd0736375a028c02b00a10aee11a81df03b20ee493480b904360a5497c8197113a39fc174891e856712ac02a411b889249a4048c4a700f64c5a02acbb516a60244006811b056601540d642179bee11746f8411b8632046c04882bb00020af40068217004e006c266421783b2085a18cc2bb0036377a08dc091001a046c24488ed05670aec5d9407389da01ca08dc0910576046c18c82b28237005c08d801b19d1046e00080910576006c08d8f61051e084c0068ddf004e0fca08dc001002e19f4048801b02350c66042867d001a006c18c42bd81220aec00682bc85772ed40d682bb066a17dc048800d0916487c15d83350bee024400693e12646086a15dc335031e2ec208dc00d1bd234cc674802501e6123432882bb02350cd65a983350ec202440068bb9002e2dac245834307be117476b93c7187d0cd63b0809100022d4c00b800d16d602842458b7d004a0f1215dc4271bcd0ace00d84a4842f006c6f4415b82b60c02048cbaf0ec20aec5da80010122101c5ac821716be16b42cb8ef503f62d7c1598b63002e07645a6866916c90ace2448535259e3db415985830e4e16442638b610fae201c4328b5d08a60cd485086871f820d3c1e88988842f005c3f88b4c8123083410b820d01222ee45de83f1177d0246004809107cf2ee45de885b176502460488b4085772ed410682ba821b160c086872a879f4e6c6754399880237d215dc76105762d4c10bc399042d0f161bc8bb88733179c2cb916e85771d8415d8399192238342b48df487330e645a9439f91da0de46f84399891223b45d942bb977a237c3b041fb86422eca088c55b0221060615d818105f607ea18ccdeb1bd2377c18c8ce8871b4ebc6f58de91bbe378c6f38027082221643cb42cf803e30c215ec01b096a377a024c2cf057a01221c3c34d0fa50da69228303879a4922163c7cd0fb2) (ReplayFast.packedGroup 6 0x37d46f98ded1ba2023622a90ea80933a3401383d71f6248a4696830f1bad000e83c8003007a2e1c283804917590156238911c8093012400a80bb011a04c402a859f018a2ef45db8bb5043e068c4378bbb21822daa062c019009102ee0248003017617e445b40bb809204c40018055011a11a4321903701e618042cf8395206e0e7400c859f03ca08741c98c650a523472024c049176102d61f18de8811b0124046409f8bd61d4444f408d8006094c5d84049800600f45c3850700922eb2043c28d1fc645e477f4049800600f45c3804900e71fdc1e3817d10ae464a021c01101c605c402781ef0085013e1df9306809301cc5da8003009e01240438011099e2ef4001859f23922ecc5b587f11771021e2cf85170bf24c6447491bf07620f341fe805d010e4c840f780d9068e02d413a828d0f660bc2024c003007a01245c340738312000a024cbb500921094001859f239201cc03bc323176501ce5d98bb50b3e07c406f8b7c80df01dc053404f800600f45c38507009e2eb202ac05500dd013e0278003007a06645c3404f96a6101c001803d170e167c8e48bb30646013a037c47b03ad01562cf8054808301ec0db804080ab11ec0b38153041e41aa027c59f046d01262678bbc808b45e43634043a516150c41e403f848614941da825d2199000e83c800280133b54856400583b20152001c4250006001402282170a72165c004840f007e010a004c003000a011410b859700124dc4021c2971b8500260018005008a085c29c8597001200fc9d784cf23da0e6201fc0090ea233ac609822919ed002621580c4800b141c001c425009200145c38597007e113c00480030e820e740278043081e059c1a385830c1e1cbc0c287d700de209c39681490b8a4ac40088ce919e24aec198404fa53e0054207872f0e5a0232004d371009d000e2f787ff0e820e740b38347089e010c00180a501ce0e640a48009043e36d404f93af002a49fa001c44f0e820e742f787ff0086196c2cb80030e820e740218167068e160c39781850fae1cb4958806f002233a48228cf480df072c0868c85186209046ef40038032012c94f80030ade33aa021cdc11b9a0e44616403f809200145c38597176a010c207872b0c1e1cbc75f876d0e5a00fc94f8bb716822efc0048121175a4ac40f48b6b1be6099c216403fa20e1fdc1e38073089a11c415d803f16f9010e0248005170e01bc05d804326ce029421580e703d205249668009074e099c1e74043970e165c11f819f008604361138009186610b461f40c59b8230b401182568177012400283e1170d01be2f780490b2e441c3fb83c708e21c7c3278f0906dd01262128b87009211ec2fe844f200a418c037840f1bf637b461a8de107a6008c3e8406f83f60f9c6188ddf114e02ea024cb8720c6103c0ce8049009f30d41698ded0012008c1138de080932e1c831840f033a012419580c50b2e067c0c080439682099c0118cea807f038c9998042800b109401f8b8702620014207860f0e5e1db4396806f1bf237b46fd8149046632240278c35001203862ee812080df0d5c002803f170e165c0988bb702920384027806f081e004400a8289033e0fe2037c149081e183c3b68015018a01bc6198ddf0012067c090866519d501be276806f168103166fb8c3f1c1e37ac0048023018903860a4840f0e563afc397872d0b2e01cc046c1cb011a10b47078233192502366f890ad190d01ce3fb8117089a0aec5be400583f6165c8f6803f170e01cc7008df91bda37fc0a480050e5a419c676801900220aca039c59723da17bc01f8357170e01cc04680e10292183c397876d104e1cb400a810d03ba3f3c0b58195073a0e4400881d483bb30ec61e8c3108422362086c011053503867048c37045237ba046cb8706ae00fc2cb91ed00e617bc0e5808d0292183c395876d104e3afc070810d1f9e05ac0ca839d08222eca0cac59707ea3e62086cc33187a300c2e1882f060a0e32070c72f0e5a05246fb8c930536093400c838c811b382461b8def1c0e322c00480050b861d8c20f40738bde165c88387f7078e0d1c226871f0c8601cc0a487f90b8901ce704831d1bdd013e3fb8471078e441c02183390af210cc01d80e300f60774070804e808700541b7403f884a07ec1ab819d008601cc01f8ded1bf630d41e980230e4e20e47468280807f2e1c021807306ae06742cb803f186600242c1819f19d6099c767403f8b2e02341e987270e523a343f38331068e3ccc7cc844d073a3a8c01f9076811b30e40048237070232340088cf080e70cac1ab859723da02341598b53021a08dc6fa404386ae010c5da8049833a2e1c02480731bbe30cc00a800903961bd2039c7290fce067414581cb177e13b420887e9073a40dc64240499be2379461c80491c1d010e1ab819d03b2033402a85770b2e04c40ca808d1bd637846ef8043039601ca0ced1070fee06741a3835f089a0b141748ded1bf60f4c85742e98fee11348838347033a165c44782e9111e1c9c746833107a60f7c6758011190d0ba66f88cf1002208dc64642c59bd6378418e8dde808719342f78042811b004404641858b36378c6f78185033e049215ecce50022320215dd0df22fa37da159cde11bda08dc64442a99872062c601429b99ee419c70a428999d2379c6f18de124aa37a2140c4390661)))) (q (q (q (ReplayFast.packedGroup 6 0x37446e98ddd091e1efc0288c8280930234847805b1c3d011e02388770bae0122060c023018101262cc8048813f000c6e84049809212ac023407782fa0e52024c04700ee42ac09891c9029a04840248dc11b9237146e5868f069a027c3e78fb10579027e74b8827034e41649b18c2c8093011c855804920fa4184226847f176e3fcc5bd87d50fb21e743968162809304c402390ab239205345d9809f009234e469e8d3f0d1e00446674049809216ec5de839502fa2d02024c0291c0e0e540b5817d009230da04fd0ab23922ecc947809f191632441ca85bb02fa300a04fc047215647245d9809f069a3ec43e787d50fb23a5c3ce872d034e058e811905123920f9467a8c3d24a21c240be864f07823cb204fce07043e079404f817d186d053623681d680ef011c01581310be23ed403b8dbf1bca377c2f585830ea21fac674814d0b6a0d4427187e9002232120a6c02b0bd61c9c7418f891bd24df444f8c8480ef01dc0a6404980160e8c02481e111b5053602387271d1a0534830847f02c6004424e816682c7418423f87271d1a13fc0b181cb040e1504643414d829a011a0b3cdc10ea233aa0b1cc8d04f637c20a6cbb917662df40148206806300c430740478bae011a092ccef013233ca065c3011fc602fe0819160808f2eb40238bb481170e8c5a04047808e022c1298599017d022e0238015029a011c045812100060cb42cc8373024a0e142268455006e235470880cb191d05361298046817702e4617408b976602ec045810d81522daa045c0bb0116000c086408b9766011c001818f002a094c045414b865a1bd2092c015039504361c18ce68117022c07ccc2f003e320a045c1310376376c10f8e8101161dfa05dc019008d02e61968ddb048a320a05ac3a30093008c0244053843a02e409b4049801600c438c4047976201240298046813311541a68368811b4d7c07c4047976a04c409285990006011c04c834d0176078405a808d045e2174708408d99ea023467940b58b3202d405fc17d03ca087c5de40b58006011c05f801116a602d45de40cb843e027a05fcc3d011a30ea05dc34d0b3204640969193028613ec6da8cf51c224eec22a800b070a451492280bb0f9a0f3400891c711d2033a04cce05011a381a023cddb1baa376410f84890346011a029c04902620494029407da2f204aa029c121013201240298bb503c201f405f821d0152134c73e84f50f3e4f0c1bf40bf8be233bc679834d08aa02fc0a191fb1826002c1c29245060633aa05fccef0b3217c406580bf02fa47ec9cf8ceb266a423c1dd85ca80fb08142cc807d028647ec0959179047604345dc8003176e0d340088bbb16a60cb422a8faa80fb08140f081cf042604345dc8205021a01f400885eb01f2498c0048dee81f3423c70f916523b901f6008807d16a60026004918880fb30dc645800b003e062c88a4053976a166409681432326048404c804900fa014c065ccef19e6304c1a680bf08aa002c9228cf1228a185499687c680fb464c2cc812d000604c40a7918d090609bc136807d044602042bf85770946106c00880cb081a4d2c931829f1766002c1864053843a04dc3bf874d100e122c049805322cd037e0088c82813304c402480f9024a166435f80030132037a092c153041e1bb401b8f7308e6105a04cc1c90e4e1cbc3078e8d1d0620ac3d081971d2e20a47f98239069a152409281e1013205340a585b91bfe37f410f86a70b9a198c0e684c50b8102661a690690b8e17146ff8e110986074422a9057062a0a8404c4125823204b40a190691bfe38449dd800b228904362d4816281f316642f88049024204340f0820f040a1cbc30787a1105203e40a1812b22f2467c38386db0dc62ed482b8bba81f31c9c415849306a622f407c860f10521cbc3d08e051bf2380c22a9057006607440c388ab05420942086c1210b3204b40a187270ea222f4086412180062eba05fc34d0b521c0c05f82131df61a7423f86a5224a3fca05fc1370f021ddc23f8827017d04361a9810d1c06062c0928c8a821b1c9c41580f984720d342e2861b1771039e0018dce81bf1c9c6ed8dd31d663752062cde11b9e02a467440498092054c10786ed03563dca05ac21f003e027a024c0490b4217d42c9858a813f002c0fe4049816a01240018de11bca373c04f8ddf0152227a04fc593013d02d60248593000603142f880b51bf637fc10f801119da1d4424880f91f863b6c3ea861f209502d607380b501be02a40088cf501e7068c31740df817617ac06f40e79ba6376c6eb8dd9043e068c3d883d30c5e374206fc72f0ea2068c0088cf4818b17c47c5408b865a1c6a028c751062101262c98003009217e47c4808b190a37946e78de9043e07940be80511861022e2c985f91f12164c001808b191e3224641808d1921022e001808b018a2ed42c9845521d62ef2062ce111bfa382c10f8788816b382c0468e0c8117375c1ef80de8093000c2f880c50092164c6f285eb1f1202d2024c003018a01240458c8f1912498c64185331921022e1ea80df011617ac9c98e0b09be3832045c02707aa1c9c41c8e8d1f620c3c0458bb481bf04c46e98ddb0376431a024c5930d7e19f42d183230b6e1c9c394860f0b061f9c4148049191e32246418c8d08aa3dac242848106f60a9483b40c59bbe17c42c98f890177) (ReplayFast.packedGroup 6 0x359a052c009014a359c444877f253e41a409b84271b89052e244810b001216844818b87007a052c70481911bdd052e2c488a8826700246b0803d1bd504962c48368821b004466f410b8b5a2e62077c0ef021616b46cc410b8b5a03bc0858d930b5a367c2d085ad1b3616a42d692131b41042e2d680ef0b563652077cbaf01de37f407785ab1bce16a42d08e05001216242c28e11021605246b5410ba6d61f3c4138e970eda0d340048b87001a047c77085c502d60e74321860881df16a408580ef08aa03540068149021a0d347b384d1079607840f4821303b6372a086c5ab176103be004810b0b5616a4077810d171e0024366858902922f9c6ff834d20b20c5c422410d8b563782077c00901de04346c08e571cb205242f68bdb0f2d043600486cd01de04343eb834d0f9646ac1bb410da6de160a085c10b0b4237e2085c5a10b5216ac0048b870b12378c7038489001a11541c2921f17d103e60088c7a81e73f1484b8dac8167115405940eb984e08e461040e1877e160206ac009170d020e41e808301d60a52067c05900d24fc406940c9a3b6080c1ac846d0e860ac404140ab84060d8c05540c5801a052416387750e5a0382061c489279248448598801068e0f3443283ec817708b414180e3050902e690c8dda8093012470f91fb211e00549d440b3a46a488c46740a381a649f405192dc815316242ef4089985e008469840818216374203bc6e104b20352037ccc10022345a031c5f30766457202dc51106a1014e5dd8bbd27722eda004c5d70011011e2ce80a9008d01468b0806501e24b02023c46d041e054c25987c3010100265d6859900a6016c028804703f6179c0048b6b043a079403183ff22da478c7df83ad1e8214fc099924e80c7011c9b940538b32014a02dc01100a1014e0288011037901462cc8003175e2eb4004802b1762011c0318b530642014402d8b7d00de011c098800300a60cb40a78e8f03c20c9a031c04700a2000c059872f00de018c196800680b7014404480090056011c02d807701662ec203bc0470bce17b47c580771c2902ce9478b5307aa2df40f58bbe8113016c037c009005601245d9406390fe2df202dc05100060cb4023805b0bce3e2c0318c691806324c6488ecd04fe1e7c75740638bce3e2c001832d008e2df45df80b31779016e06786f480a301bc0288009008e04c4031809f0a262ecc271802b03f6016c5d8406f80a205f40ae405b96a60f5497540518012011c098806f03960024015804700b64ebc004802b00a1016e044804703f6072c5a9805b1681022602381fb0396022411340a988da083c865809d010101be0158513003a469c220851309524d34222838f01b2034c16c806e8137002c38d4053840a120c096405181861bd2004c5d700122ed2018c1931b7d002600180091b7a011c02881530286083c01880a919ce087409b877f0efa201c3ce81d304ea1b9c278809b002a373c24586fd00a502a60a98143041e00c400180112326026e641859d026230bc07c832d01721dec9de877f037604d2004c05101762eb401880a916d6083c0088b532326000c196801102a6050c2ce80470012052c258871b0efe42b404d8e0d031e37a204dd3bd00324eb2004c59d018a4fa4004809a817701445d6803101760432062c59d018a12c488a818b013503162f9859d003e03cc61b93b9187902ee018801102a6050c2ce80470e5e068c5df8b53066e026e5dc93bd177901465d680510241018e17e82fb041605e49634051806202a45b5803100a200640244051824202ec02885e7006202a40018047065a018c67b81250bd203140c78cf080c7000c19685e70152011c008809b02961c9438c879d1d7e3a5c064845514ba436418d843f083213042a2852100c63abc3628bbe819311bc0c78de681372eec06480990f9a30dc3658c8a80a300c405480030b061f2c02884551d42138c2f9809a819345145db40bb8062032400185f30b260cb405d8ce7043a053400a8dcf09164ab439687a12045053661780f903fa320a05dc5f30b26004407c8f8b017503260238bbf006217cc06485e90461052e00c82cf1909032600180a90b061f2c02884551d42138c04dc32d24420c6a028cc3b19e6002c3bd8011191d00c6028883502fa011c04d93711766014441a816b041e000c61a80311ba502d61d1839081372ecc028809b05ca000c090832d168217b42768246813720d40b5820f008e000c6ee80b5187d01fe0ff81db01c6019404d80c91e3101462cc913900a2011c0a5807f26e237b46e1919303c205f41c187290e5e33b43f387a104e234dc4498019073a378491481a880ff052c03f8051176613b42f6814d1d4237220a6d19303c247ec0be84ed0bda0e0c7508cf30e5e1e841388d3d002206320a5c047177d027e07182f31d6d02361058179025d01fe04f80031ba6011c6ee84ed1bb2123c028872b00fe197c3cc8dbc80ff000c6e980471bba13b4247913904ea000c6e980471b7a1b9c3a888cf01c64584673844d012e01fa028c59900a100c61d180230061014689c8051008e052c023808d26e230d41848dec82974d9c7098dfd1be630ec1d1802309da462a046c047011a30fc7a68c32811b115400583851765016e1ea93dc80a3014402d800304c9016e0e5804700063744247814a80a3000c6de80470006)) (q (ReplayFast.packedGroup 6 0x2e42079cb8703764fdc5d6813501e506a60be8b8702ee05fc0b58027060202c403281e11e5209ac0cdc5e302221dd408ececb27ee047205dc4ff004e224c3bc83c905f21424080838e81570004031817d05f21de204ed3d9085e224a013c02704ee2eca03fc097251501e641e91cb00c9009e1168b9900fe038c001802702420a0c189809d03c207d4101830101460e7403c928b089a14dc23e84d709aa49d49ec81c3038e2e1c2f1929f10e901e61b980270506038c1898121013a07d418080790156409c08580bb21f615ec2bb8519262d02ee0138121013a080c0718283062607d418080a3073a02ec27181a9177646645da40bb81c6025c06940ab8506038c18981f524e5028e07180a2813b038c189828303b601941318301013a028e01d81bf1125027641e844d00fe0e740e68b86804f000c5d7802700d74a2c41e8447013a4a02013c0e3089a118c05d80270896028c75b402780fe2e1c0068b53004e038c189828326060dcc055802b045a138c28481d70b020e7401d801d00d60b54180884d03ea08ac13080b104e502ee231930301c602ec22585090b0201a41e0803a8177004423180e3062600ac05d819a845b01fc0934229855a0d12075c111124a21dc6cb4061959e0182012c02501d502ce01280b2818300940604227804a3d6a111c0251151086e0128236842f009413d420b804a211a100c02507dd07fe012839683fb00942b641fb804a0a72019c025006507e6012868283db009426e41eb804a48a20f4c0250f5106ce01281b283cf009493541e5804a1ce20f1c0250ec90776012822683b3009475041d7804a1f220eac0250701074e01284a0839f009431f41cd804a438a0dec02508b106e60128658836f009446741ab804a22aa0d4c0251101069e012883883470094395419f804a1ca20cec02507110666012838a832f00943644195804a18a20c9c0250c4906460128716831f0094388418d804a12f20c4c025033d061e01288248223009439740c981560322010c02101c9034606b811101a106160c28db107b236ca0c2c3df07aa36da0c0c02506a504fe0128ed8825707e4100812b07d204fc0ef40638b323c6c8bc806282f70bac06c414b9956328c62f814b198105e6012872682c732140b1817919122d8c1ae80251ed905e66448c910532320c0bc88d1004a00042448527008301042cc88871f0e0ecc1a3817b181632cc011887282f700949c786a70e561c9c3eb886b10560cbc34386170b8105e62f88cbb198e05e465280250002166429a4179804a00043488f251979058e2f880010b3245ba0aec0250c1d055e012858282ab0094879412b82b204aa020d19323f6441c1e3817d00821fda0a7c025102d04fe09f82df02ae247a0a5d20316b904de01288848267009439d412b827e247a08ac025120503d601283a481cb009437a407d8b32045414c818100f9036e3c78df4818704cc6ca406380c604aa05ed3471b2d02660aa812a81230d041de81b880df029477a40638b32058a018c6f102f6082c07282c0805f002405e402580c6042c0fd937320c6018c0048b87176e036c00680910bce01bc03180991e0e16a4308845b005600bc386931300623b3438d8c31004a173c5a9403186e605243b9877f21ea04dc0f081e90426076c018402f829200342f3834d058e19243ba872d108a425c86185c5153200ba04cc5e70056002418f93ad01ea00341a6809908de42fc0a78773108a11b40a5409980564eb4004831f018a107496681e90fc2126a048c06f0056036c03180090262179c048831f275a03d42da8487069a052485f846f086207a4062841c81231844037802b01b6018c0048b8717622edc1a68149001a179c90583170eea1cb442290f5212e430c09b85c5049600bc15181a5059a105415c406f976a018c0048b8701b60c2c048806f26e50246048937323d62eea048c1fb012207a45d681e126e6063c5d880db08aa00342f3809902ba2edc90080c3177902469b9818f1762018c06d8455001a179c7b38bb703c649243ba931d012105762f3800d013200342f3921f0912122c67a836119dd036e09080639732049c5cc859902ba086c5cc8013173205749b9804900c605e40158299065a2ebc5d880db176d05e65cc801b002e2ee4196817880c7018c0ae418182aa45e40ab86f1224505e65a08bb116d62ed41a18b5282bb2e640ae8bb282cf3fac093415d8bce049c009859916a63c940ae8bb682c7055c8bc8fde82bb009c2f58bb90bce483c1068bb1175e04a440d414da0c60b1c6cd412590ee3662085c03d01a903be13c81e703a102960378003021501be5d785a100de37e4092810b029200f42d5806f01de1614052937117b60c1a052c5a9021601bc05281250c2221ec1a681491bfe053487a851b0edd05360a481e1029a1dfc42590690426076c6e1414d869a053a092c10b001201bc6b240a580121b32037c10b001216a4052806f001a2e52037c0a5021600242d48d6d029a029408580ef0b5216842c2806f1c0e0d34092844d029e1dcc422814a829f162418b406f807a0e64037834d03d901be73b8e690f7e17b41c0806e829b02942d585a91bd102962d58bb1021600240778489014a0d349b58fef0f9e11343b68827170e052e87a814903c2171c35292aa814b052c08580ef0b4216240528009007a) (ReplayFast.packedGroup 6 0x1428786e104b20362021c5f110f23d842cb803b04be0154021806125ee3a22021c59706b60ef4192403b8006366435f85971d8e0a3c91c87671ec21a5c8e184e3018601bc0508d97003a05940c484e719c500e605686970db500d624581aa804f12440f4401d804e00d49ec809d0076012400e8065008645841b8807100720bdc3e24039803a00d49ec80e300860274013803b22c20dc4038801108050076024803b006a027444993d9004e013c29885810ab6458494e835505f200743e28070803b00ec013804f006a027402488930a6216042ad916100724a74156821104ea007427181e1073a4a2c226847b170e073402e404989720124027c03b004e029a024c01d006a00ec44983bb076d00ee01c801d0076138c024844d024e023c03340498072009c01a809d112600ec298850f0b02043c02484b9045213a2024c035112600e401d809d0a62143c2c084b9004e043c98487788077038c069803b008700d404e889327b220f403284b90a6e1604082810100e20bfc05b403b80763adc1468287006a4f6401c802700860c0410881c70755010e01a82ff0ef100ee07180d3006a01649ec4035804e00ec17a80351d6e0a3404f403584ee00e401d80e302d6007401384e30086156c2ab916104ea0b6c027839d006a0f1c02f8b8700ae07840348049026e373c6418dbd1ba603a40f5406980ae07840718027003a00e40b584e30086156c8b08275009e0e745c383c70aee006487d844d049e017202bc01d007209dc021855b22c2013c1ce803b05b6155c01a805f078e143c2bb82f7107a019422686c1170e015c0e68dd080af2e1c47381cd1906374c6ee816d1b9d013e01d80430aee15e4271803901c60bdc00e8027009e015c03287c521fd015e226816b03c23c9c227805700d6035202ecdbd1f3e374a02bc1271731010e021857b0afa14bc298804f81c643ec00890fe809307846b18dd10bca3702021c27700760bd4027828d0be2458408182eb022e45cc17b82f500720074013821100f100ee01380e30086012406882af052612b402181170092038c0218027003a00e409380d104ea0abc149810b00760e746cb80bd00ae138c98b85770aea034c2b381770db211f47e8403b8076010c07190fe8077010c00e8039024e009c071804901a20abc149810b04ea15f42bc857f262e138c8fa86d30a2e365c05e8057073a00ec21a84330c0a3e6487d859508f9015e0cc87e71b221e6c6cc40498086012402e82b700ad017601c8043170e05ac00e812701c601a40f08f5500ba02c413582092516045c943847d0afe135487f86010335017601c812700d207840248101008647f40b5802701c6084418081f30146070402e80dd01c1017608083af0032038c02e8581250e01fa02ec39d00722e1c00e81270afa108c027810b00ba365c63d8ffb268e06143f1819c809f0074013804e80d3012402bc09700c9013e28c809e809300e4093802722c20abc149810b1731010e0088043056a00e401380e300924584201817100d2013c02b81ef09d101a6071804901a6009c8b084030a06007401c8127008601a4046808f807a2e62034c57f00d243ec01d847d0846082482e805e811b038c02480d3004e4584201850302e2138c00e803900860ad42c0810f09d21134033404981c60124055808e8093041401c8127008607840b580e30092023487d8581089a013c034803b073a2e1c01e824f1b2501762fa805c811b012401c8127004e010c7aa82b503c2038c93a810f04d613a4226847109aa0234047c05900750236091801502d6007401c8127004e0e7430085e3011a138c75b8275011e055c08887d7100e1e840e88d751ae235cc13e8cd4811f00f41278ffb1b2e337c6d381d51b5502360358067824e06dc1ee405d814a18ea024c105003a009c02182b5013e146402e908e8087009c071883d00ca12e4021847900223c6496f82fb0b2a03ec149916101760414134404380220074071817f008602ac1d04043907a009c071803b00d2010c0f7805902e20a4c8b0404381c600ec41e801d097211f4297805901a500e600e802701c6023c01c8eb701a6040c07e8403008601240b991771fa2081403284b91e2e3dd423e80590a6e00ea024c0391d6e038c04780d30206009c07e8403050e010c00e8893204e20d40558301040a01e201cc08f003a038c01c857702fa224c008807301e500e604780e3007215ec297801121f500e60468893011e047403380390092007428c8581097208147f180bf22ed0236047811d00ce012400e85310b3228dc28c808d22ae032a08ec0e3023900e6047801d01c615f42bf804f00d200ec008842321f600e423e80651e2e054a091c05d11d100e60718039011e08148bb8103047a017a08ec17d007103ce055912f21f5033e00b8b988177007475b91610a5e102a055c57b0a6e43ea035c11103461dd475f8123087e220a00ec0e300d6119c231801d019e00ec0558105079102ae071806b08ce118c00e80cf00760044013916121ca034c148805f05b6100a053ceb7055a027a00ec06b015600ac00e84ff08da118c233846b089a009c07180bb02d605f40bf8177170e027c37b850908860f2401d842906da34843d281a905ee03fc173816122c2029c16f86a3211226642f1811102ae1dd439687cb023a03cc84b82ab254e))) (q (q (ReplayFast.packedGroup 6 0x66004802b0b6a36440148d948003003c2f880310b320024002916f23de00040be91fb22ae05a40e2860907823644009925103ed000600482490032016c00040198012365c0f88019074607b4000401980122cfa007c03100321e3c01b800f1782175c0184037802e006600c8031806e00f409380311b2500de6af8031970e049c01e800d000a03ac5be400180023642014c027005a00245c380291772004c042843716a600be0c583df02ae04440cf813f03021f5c3d08869043e086410a81450a820cc4113834b0a96125440e87fd1d0a226c07782d0805b007c5cc4029804e048400f801300520cfc6c94029803e31ec6cb8d930b22086a013c0110025007e00b80138002049c00f801302b247ea009c001024e009c2cf80c70025009e009800102520b245d740138002004c5a980270052039400081270e16096a014c027003e00fc5d740278956009695481fe801f2dac00084ab024e007c5de82210922003c10581e11ab204b409e813b022208040c8874f0df209d404a80f105d9003e00084ab001e004c5b5802b177a049c2c9859f0b3a124411080e502f23a343a48fc3012a013464780270295003e00081290956049c00f802d02322dac0148491044200940bc8e8d0e920ccc04982550996003c3a980ae805300040948127003e01cc6ed401f803e0004093870b065900961058b6a803f00945a08001003e010a012c133095500065cc800116d60094289821d03c6068c13a874b01b2151c2254025973200045b5802f177e00945be4001800200ac6ca8ddf005200c407340298056042c5b581c903c600742a8400197322dac0858001177e0094003c01d16f900065b580370012001c00087a301aa21f401490cb018211fc1658c38806f087406a81871be6042c7098025000606440d18157037a2df46ec82750e9600dc0f08051187501060f880e4806300ac0608c30805300ac6c98dcf01020772000c74309c6000400e8bb30cb605440a78b40800f1e8c6e88d63001a33ac0158ddf024e365c10e80f5037a37bc0f0815e8003011c022802900022df40ad8b870f4600c40e48041001a001c0a6815b03b900c6022802900022e1c5be87a3019201046e0800d00610116014800116fa1e8c0158dcf1bbe030c98a84508053004c0228b7d0096003401580291b2e00c46ca4029801a00ac0888029124a377a014c00d03ba00a45d9404b81aa353a022c7a31abe1e8c0648b7d0083364c6de8ce7007a00946ee40238046081a01dc21f023500e68fb82df26b6112a01bc023013500ce8ed8f7105ae049a018c0290265009613f81e2803300246c9400b8ce247fc2244005821600ec0058d9f006e17c498f8019000a364c17080b2801717c4005858d021600ec01b8f8911d2145c01840198032042c0058039004a0a646c8402580160a640124031a2260b8a012c10b006e23a41e685f1001616347c488771b7600940a0808705de00c40788045259603fc67040258216049c09280368033042c00c400b821600cc01d8041007600140858d93021600ec01b931f000a366c98c839d11d20f34012800b039d00ee025851711d24c641d681270036166401d8f1b00c6004c7f182ef0aca0bac20686dd0bfe3c72025c013003a072c00e800500930cb4072403b82ea026201bc01d02ca006400282490265006600c803380360074002801518f604e412480e4803336540938019000a17c42cc8063051a00dc01d812f0f1e0124019907d08c201ec03b403380c60a3401b91310b323c6c3c786b7025e0784002836b00660bbc00b80d7020e12dc03a807b09c21102019ce391ca6394472a8e4f0d4e00ca01dc0190075012628a84e30a2e38e472981d91c9d00ee031803b0092145c6ef4049851a05ec36e403b8c064c646ef40378b323c6c03185f1006e1bb410784731e4a3dcc36d87070d7500660938019004600ec1d180630be2004c5a98049034e0f645ef40499e3e0f340d3403b800a373a00cc01d168d00163dd8005024e00ec00c80031b2e0124027804b1b29013e01c8005024e000c6c84049800a2e1a00cc0030b2e001409390790f76365c10d801918f500ee2cb8005024e1d9c01d810b18f61eec6cb821b00831afc061403b80761d9c002812700062e7a01dc597000a049c83c8b87007a0062002c70b0012165c3dd803b1b2e001410d8c7b001200665d081890219001601d8009173e002401d854d000a094c01c8d9f00320102002c0cd0b2e0504002850f010e00c4022810701b101065cd804116d100ee106803a8087004c5a94041976a2ef40e98bb6807706d42cb922b0f7617c4809920f00c60bdc17c828d022602440098163034200ec0368179033e086c42487e71bca0f643f484e30dc21be412c819512d2379c6f186a71bd100ee2cb85f12026018c146809103463afc0bc8e8d241e1eec6f880db1bbe37cc6f6848927920cf42268013008100e601d8ec7007216b4797807d024d00ee050828f003a3c540d8803b007a30643208d6305ba08946af403b851e3c540938d9300760a3c78a81270142365c00e808a807706c41478f15024e00747eb8d9f0be200ec0938d928077049c0c180a11b2e21e40f0828f0076138c36f86e31b32115487690568077049c0c18d9903ce364a01cc59705923b1c2cb88791ec20a3c2f8806f00721bbc01d80430b6a) (ReplayFast.packedGroup 5 0x2e64003800d000617cc0aa80b30446014a008c015002200345a0818d16a50036008800d000d004608c81270025003608c81271732007400640058232049c002400d807a2df45df8157001a449c0d18ebf16a6004400a8bb1057e2daa009c1211731000e004800305b9002e0408048800f00045da400580062e62000d079000e000400281671b25001600380ed09560064000c01f01ee04a42558005003e004c005800103462efc5dc8bbd10d61bec00b92a9176e07ec8328686802f12ac002801f002605e47468bbd1772163400b85a716d6162c2e48678803f001c5cc400b800e2e6400280331775001e83c8007095600240028baf018a2e1a003c00b176e084c83181791d06001c5a98eb91771001e00f84ab20c6067c3f3800117722efc0108bb323c2001a010c001177e418c5dc84ab06c22ef4008810916d5007e109907920c6008c010801f1771008600482dd0956055c8318001035e0d840088025004230fc0158c3c804306bc0108b7c804b375c0168c38804712ac09f907902f23a0c0ab906302622d4c0dd82a9042e3ae46f881af0059007e2558b4100462eca005d079004a0014004800b1ace375494f81f88017007c0148baf0956067c43480050012418c5c3800103b6155400581df007216340f081f9026e050c0b580270d2a190c5dc8bb305960f4c23f819327de4e5a014c001177d00965db800503be09d40ed81e10aaa12ac004800120c62e1c012800d00520a5416181f9026e07fc0cf8157028a051c1a5834910d23bac5a0816f005a00dc017803106c2010201bcecd1a8100be7c7802e80633b3469f402f8df61b3c0cb81930a460f6c3e0402d9d9a34ea015c109182500a60d784ab20c62ecc5a080231771009e00484ab170e00342c681e1000204dc0ff816b068e02a48944025801212ac831800305ba375c01381af01020092013c4ab011204ca012c2071ba1007e002800123b6080c7b8846d05b2020a009c23524d204ac09340058956001400f8bac800b00145c3800f80122e62002cbad000a41e40008013001e009401386e70372063c05c8dd8804f06bc6e8821701bd00960068019a0c60092007c0050232049c83c800f004e05240fe81810222057410c81bb0eea209c006834d03ca045487a811f0b8e12fc0d2803a801f00a40138013010a10dc7018dd5005e322a002c119024e00b46c84001a0f200c42eb88770be200c48538009005600042d68d971736004c6ca8009042e03e2000c001001e17c401890a7000a00ac00c8f25025200dc5e18bc5007e4c94697403f97920a9c5e340379766003c01885f1214e000400c812900260014008928f01c9)) (q (ReplayFast.packedGroup 2 0x40d98fbd176d000e002800900162ec400380011776115401a80cf16d500060008bb5175e000c006859f170d0036002800f00162ec40c481ac8017000c5c3801b001d00165c38003800a00440068003001500460038003001a04640938b99007a2d045d980b5177d000e08c8127002600445d88119024e) (ReplayFast.packedGroup 0 0xa00245cc81ad000e0014001800b1762))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28406 : (runProg 6 (evenMask 217) (s28406,get4 s28406 0) p28406).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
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
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z641 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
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
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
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
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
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
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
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
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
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
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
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
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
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
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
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
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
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
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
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
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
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
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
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
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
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
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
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
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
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
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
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
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3114 := (m.upC 60 0 [61, 52, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3128 := (m.lowC 60 0 [61, 62, 56, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3140 := (m.upC 60 1 [61, 52, 28] (by decide))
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
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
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
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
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
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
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
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z4007 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4109 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4241 := (m.poolC true [14, 59] [16] 0 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4301 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4379 := (m.poolC true [22, 28] [32] 0 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4389 := (m.poolC true [22, 38] [16] 0 0 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4417 := (m.poolC true [22, 62] [16] 0 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4457 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4471 := (m.poolC true [26, 28] [32] 0 0 (by decide))
  have Z4501 := (m.poolC true [26, 59] [16] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4523 := (m.poolC true [28, 38] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [28, 42] [32] 0 0 (by decide))
  have Z4543 := (m.poolC true [28, 59] [32] 0 0 (by decide))
  have Z4551 := (m.poolC true [28, 62] [32] 0 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4577 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4633 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4645 := (m.poolC true [38, 62] [16] 0 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4681 := (m.poolC true [42, 59] [16] 0 0 (by decide))
  have Z4709 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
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
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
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
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5981 := (m.poolC false [3, 20] [15] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 20] [63] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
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
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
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
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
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
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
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
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 60] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 60] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h3 h4 h9 h21 h50 h51 h57 h67 h68 h74 h85 h118 h121
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u4 := negOk (f:=f) (i:=4) (fun eq => h4 ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := posOk (f:=f) (i:=67) ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mpr h67)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u121 := negOk (f:=f) (i:=121) (fun eq => h121 ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mp eq))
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
  have u54 := (R u118 Z2734 118)
  have u16 := (R (R (R (R Z5981 u4 4) u21 21) u68 68) u85 85)
  have u80 := (R (R (R (R Z5982 u4 4) u21 21) u68 68) u85 85)
  have u64 := (R (R (R (R Z5983 u4 4) u21 21) u68 68) u85 85)
  have u128 := (R (R (R (R Z5984 u4 4) u21 21) u68 68) u85 85)
  have good : Claims4 f s28406 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3699,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1342,Z5128,Z1342,Z1342⟩,⟨Z2020,Z6887,Z2020,Z2020⟩,⟨(R u118 Z2776 118),(R (R Z7672 u21 21) u85 85),(R u118 Z2776 118),(R u118 Z2776 118)⟩⟩,⟨⟨(R u74 (R (R Z509 u66 66) u73 73) 74),Z3872,(R u74 (R (R Z509 u66 66) u73 73) 74),(R u74 (R (R Z509 u66 66) u73 73) 74)⟩,⟨(R Z1490 u21 21),Z5328,(R Z1490 u21 21),(R Z1490 u21 21)⟩,⟨Z2191,(R (R Z7107 u21 21) u85 85),Z2191,Z2191⟩,Z3006⟩,⟨⟨Z763,Z4575,Z763,Z763⟩,⟨(R (R u96 (R Z1658 u80 80) 96) u128 128),Z5692,(R (R u96 (R Z1658 u80 80) 96) u128 128),(R (R u96 (R Z1658 u80 80) 96) u128 128)⟩,⟨Z2330,Z7353,Z2330,Z2330⟩,(R Z3236 u64 64)⟩,⟨⟨(R Z1142 u85 85),Z4915,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨Z1886,(R (R Z6783 u4 4) u68 68),Z1886,Z1886⟩,⟨(R (R u112 (R Z2487 u80 80) 112) u128 128),Z7532,(R (R u112 (R Z2487 u80 80) 112) u128 128),(R (R u112 (R Z2487 u80 80) 112) u128 128)⟩,Z3506⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3735,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1376,Z5170,Z1376,Z1376⟩,⟨(R u48 Z2050 48),Z6961,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2803,Z7699,Z2803,Z2803⟩⟩,⟨⟨(R u67 Z555 67),Z3995,(R u67 Z555 67),(R u67 Z555 67)⟩,⟨(R u32 Z1523 32),Z5380,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2223,Z7128,Z2223,Z2223⟩,(R Z3049 u121 121)⟩,⟨⟨(R Z907 u50 50),Z4711,(R Z907 u50 50),(R Z907 u50 50)⟩,⟨(R Z1759 u97 97),Z5833,(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨(R u48 Z2350 48),Z7395,(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3321⟩,⟨⟨(R Z1200 u85 85),Z4960,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨Z1929,(R (R Z6811 u4 4) u68 68),Z1929,Z1929⟩,⟨(R u113 Z2602 113),(R (R Z7576 u21 21) u85 85),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3561⟩⟩,⟨⟨⟨(R Z299 u66 66),Z3793,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨Z1408,Z5204,Z1408,Z1408⟩,⟨(R (R Z2109 u9 9) u57 57),Z6992,(R (R Z2109 u9 9) u57 57),(R (R Z2109 u9 9) u57 57)⟩,⟨Z2839,Z7738,Z2839,Z2839⟩⟩,⟨⟨Z638,Z4231,Z638,Z638⟩,⟨Z1570,Z5488,Z1570,Z1570⟩,⟨(R u48 Z2247 48),Z7161,(R u48 Z2247 48),(R u48 Z2247 48)⟩,Z3109⟩,⟨⟨(R Z984 u81 81),Z4764,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨(R u67 Z1809 67),(R (R (R (R Z6719 u4 4) u21 21) u68 68) u85 85),(R u67 Z1809 67),(R u67 Z1809 67)⟩,⟨(R u112 Z2390 112),(R (R Z7433 u21 21) u85 85),(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3394⟩,⟨⟨(R u96 Z1242 96),Z5029,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u118 Z1966 118),(R (R Z6829 u4 4) u68 68),(R u118 Z1966 118),(R u118 Z1966 118)⟩,⟨(R (R Z2649 u50 50) u51 51),(R (R Z7635 u21 21) u85 85),(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,Z3619⟩⟩,⟨⟨⟨(R Z377 u16 16),Z3848,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R u96 Z1444 96),Z5271,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2164,Z7064,Z2164,Z2164⟩,⟨(R (R Z2967 u50 50) u57 57),Z7791,(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩⟩,⟨⟨(R (R Z697 u10 10) u16 16),Z4399,(R (R Z697 u10 10) u16 16),(R (R Z697 u10 10) u16 16)⟩,⟨(R u96 Z1603 96),Z5570,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2292,Z7325,Z2292,Z2292⟩,(R Z3157 u121 121)⟩,⟨⟨(R Z1036 u68 68),Z4862,(R Z1036 u68 68),(R Z1036 u68 68)⟩,⟨Z1850,(R (R Z6745 u4 4) u68 68),Z1850,Z1850⟩,⟨(R u112 Z2434 112),(R (R Z7503 u21 21) u85 85),(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3452⟩,⟨⟨Z1307,Z5067,Z1307,Z1307⟩,⟨Z1998,(R (R Z6853 u4 4) u68 68),Z1998,Z1998⟩,⟨Z2678,(R (R Z7653 u21 21) u85 85),Z2678,Z2678⟩,Z3660⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3706,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u74 Z1349 74),Z5134,(R u74 Z1349 74),(R u74 Z1349 74)⟩,⟨Z2026,Z6893,Z2026,Z2026⟩,⟨(R u118 Z2783 118),(R (R Z7677 u21 21) u85 85),(R u118 Z2783 118),(R u118 Z2783 118)⟩⟩,⟨⟨Z519,Z3876,Z519,Z519⟩,⟨Z1504,Z5334,Z1504,Z1504⟩,⟨Z2203,(R (R Z7111 u21 21) u85 85),Z2203,Z2203⟩,(R (R Z3021 u51 51) u57 57)⟩,⟨⟨(R Z771 u80 80),Z4619,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5761,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2334,Z7364,Z2334,Z2334⟩,Z3251⟩,⟨⟨Z1165,Z4923,Z1165,Z1165⟩,⟨Z1894,(R (R Z6795 u4 4) u68 68),Z1894,Z1894⟩,⟨(R u113 Z2511 113),Z7556,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3514⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3759,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨Z1388,Z5179,Z1388,Z1388⟩,⟨(R u112 Z2065 112),Z6968,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R Z2813 u51 51),Z7706,(R Z2813 u51 51),(R Z2813 u51 51)⟩⟩,⟨⟨Z565,Z4091,Z565,Z565⟩,⟨(R u32 Z1534 32),Z5395,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2228,Z7136,Z2228,Z2228⟩,(R Z3075 u64 64)⟩,⟨⟨(R (R Z930 u66 66) u81 81),Z4733,(R (R Z930 u66 66) u81 81),(R (R Z930 u66 66) u81 81)⟩,⟨(R (R Z1763 u66 66) u97 97),Z5842,(R (R Z1763 u66 66) u97 97),(R (R Z1763 u66 66) u97 97)⟩,⟨(R u48 Z2361 48),(R (R Z7411 u21 21) u85 85),(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3326⟩,⟨⟨(R u32 Z1209 32),Z4975,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R Z1950 u54 54),(R (R Z6816 u4 4) u68 68),(R Z1950 u54 54),(R Z1950 u54 54)⟩,⟨(R u113 Z2612 113),Z7589,(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3575⟩⟩,⟨⟨⟨Z310,Z3820,Z310,Z310⟩,⟨Z1412,Z5228,Z1412,Z1412⟩,⟨(R (R (R Z2134 u73 73) u97 97) u121 121),Z7005,(R (R (R Z2134 u73 73) u97 97) u121 121),(R (R (R Z2134 u73 73) u97 97) u121 121)⟩,⟨(R Z2865 u64 64),Z7756,(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨Z647,Z4251,Z647,Z647⟩,⟨(R u32 Z1575 32),Z5531,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2255 48),Z7169,(R u48 Z2255 48),(R u48 Z2255 48)⟩,(R Z3127 u57 57)⟩,⟨⟨Z993,Z4782,Z993,Z993⟩,⟨Z1819,(R (R Z6723 u4 4) u68 68),Z1819,Z1819⟩,⟨(R u48 Z2406 48),Z7443,(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3424⟩,⟨⟨Z1254,Z5035,Z1254,Z1254⟩,⟨(R u118 Z1970 118),(R (R Z6835 u4 4) u68 68),(R u118 Z1970 118),(R u118 Z1970 118)⟩,⟨Z2659,(R (R Z7640 u21 21) u85 85),Z2659,Z2659⟩,Z3635⟩⟩,⟨⟨⟨Z383,Z3854,Z383,Z383⟩,⟨(R u96 Z1451 96),Z5286,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2170,(R (R Z7070 u21 21) u85 85),Z2170,Z2170⟩,⟨Z2983,Z7806,Z2983,Z2983⟩⟩,⟨⟨Z706,Z4417,Z706,Z706⟩,⟨(R u96 Z1607 96),Z5582,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨Z2306,(R (R Z7334 u21 21) u85 85),Z2306,Z2306⟩,(R (R Z3182 u54 54) u64 64)⟩,⟨⟨(R Z1040 u68 68),Z4880,(R Z1040 u68 68),(R Z1040 u68 68)⟩,⟨Z1865,(R (R Z6766 u4 4) u68 68),Z1865,Z1865⟩,⟨(R u48 Z2456 48),(R (R Z7508 u21 21) u85 85),(R u48 Z2456 48),(R u48 Z2456 48)⟩,Z3465⟩,⟨⟨Z1316,Z5076,Z1316,Z1316⟩,⟨Z2002,(R (R Z6857 u4 4) u68 68),Z2002,Z2002⟩,⟨(R u49 Z2692 49),(R (R Z7658 u21 21) u85 85),(R u49 Z2692 49),(R u49 Z2692 49)⟩,Z3666⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z125 65) 67),Z3712,(R u67 (R u65 Z125 65) 67),(R u67 (R u65 Z125 65) 67)⟩,⟨Z1355,Z5150,Z1355,Z1355⟩,⟨Z2030,Z6899,Z2030,Z2030⟩,⟨Z2787,(R (R Z7685 u21 21) u85 85),Z2787,Z2787⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z3880,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨(R Z1513 u85 85),Z5356,(R Z1513 u85 85),(R Z1513 u85 85)⟩,⟨Z2209,(R (R Z7116 u21 21) u85 85),Z2209,Z2209⟩,Z3033⟩,⟨⟨(R Z775 u80 80),Z4639,(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1727,Z5772,Z1727,Z1727⟩,⟨Z2338,Z7376,Z2338,Z2338⟩,(R Z3258 u128 128)⟩,⟨⟨Z1173,Z4931,Z1173,Z1173⟩,⟨Z1911,(R (R Z6800 u4 4) u68 68),Z1911,Z1911⟩,⟨(R u113 Z2551 113),(R (R Z7567 u21 21) u85 85),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3534⟩⟩,⟨⟨⟨Z272,Z3763,Z272,Z272⟩,⟨Z1397,Z5189,Z1397,Z1397⟩,⟨(R u112 Z2073 112),(R (R Z6973 u21 21) u85 85),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2820,Z7727,Z2820,Z2820⟩⟩,⟨⟨(R u74 Z594 74),Z4175,(R u74 Z594 74),(R u74 Z594 74)⟩,⟨(R u96 Z1548 96),Z5401,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2232,Z7145,Z2232,Z2232⟩,Z3086⟩,⟨⟨Z936,Z4743,Z936,Z936⟩,⟨(R (R Z1788 u3 3) u51 51),Z5858,(R (R Z1788 u3 3) u51 51),(R (R Z1788 u3 3) u51 51)⟩,⟨(R u112 Z2376 112),(R (R Z7424 u21 21) u85 85),(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3333⟩,⟨⟨(R u32 Z1216 32),Z4996,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z1955,(R (R (R (R Z6820 u4 4) u21 21) u68 68) u85 85),Z1955,Z1955⟩,⟨(R u113 Z2616 113),Z7597,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3594⟩⟩,⟨⟨⟨Z320,Z3825,Z320,Z320⟩,⟨(R u32 Z1420 32),Z5248,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2141,Z7012,Z2141,Z2141⟩,⟨(R u118 Z2870 118),Z7770,(R u118 Z2870 118),(R u118 Z2870 118)⟩⟩,⟨⟨(R (R Z665 u69 69) u73 73),Z4303,(R (R Z665 u69 69) u73 73),(R (R Z665 u69 69) u73 73)⟩,⟨(R u32 Z1579 32),Z5544,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2274 112),Z7305,(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3140⟩,⟨⟨(R Z1014 u4 4),Z4797,(R Z1014 u4 4),(R Z1014 u4 4)⟩,⟨Z1830,(R (R Z6735 u4 4) u68 68),Z1830,Z1830⟩,⟨(R u48 Z2410 48),Z7491,(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3432⟩,⟨⟨(R (R Z1279 u9 9) u57 57),Z5043,(R (R Z1279 u9 9) u57 57),(R (R Z1279 u9 9) u57 57)⟩,⟨Z1988,(R (R Z6841 u4 4) u68 68),Z1988,Z1988⟩,⟨Z2666,(R (R Z7644 u21 21) u85 85),Z2666,Z2666⟩,Z3644⟩⟩,⟨⟨⟨(R (R Z404 u68 68) u80 80),Z3860,(R (R Z404 u68 68) u80 80),(R (R Z404 u68 68) u80 80)⟩,⟨(R u96 Z1458 96),Z5292,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u74 Z2177 74),Z7089,(R u74 Z2177 74),(R u74 Z2177 74)⟩,⟨Z2991,Z7837,Z2991,Z2991⟩⟩,⟨⟨Z724,Z4501,Z724,Z724⟩,⟨(R u32 Z1636 32),Z5666,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨Z2314,(R (R Z7339 u21 21) u85 85),Z2314,Z2314⟩,(R u118 Z3193 118)⟩,⟨⟨(R (R Z1119 u21 21) u54 54),Z4888,(R (R Z1119 u21 21) u54 54),(R (R Z1119 u21 21) u54 54)⟩,⟨(R Z1870 u68 68),(R (R Z6770 u4 4) u68 68),(R Z1870 u68 68),(R Z1870 u68 68)⟩,⟨(R u48 Z2465 48),Z7512,(R u48 Z2465 48),(R u48 Z2465 48)⟩,Z3493⟩,⟨⟨(R Z1333 u10 10),Z5082,(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨Z2009,(R (R Z6863 u4 4) u68 68),Z2009,Z2009⟩,⟨(R u118 (R u113 Z2712 113) 118),(R (R Z7663 u21 21) u85 85),(R u118 (R u113 Z2712 113) 118),(R u118 (R u113 Z2712 113) 118)⟩,Z3675⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z129 65) 67),Z3719,(R u67 (R u65 Z129 65) 67),(R u67 (R u65 Z129 65) 67)⟩,⟨Z1371,Z5156,Z1371,Z1371⟩,⟨(R u48 Z2041 48),(R (R Z6947 u21 21) u85 85),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2796,Z7691,Z2796,Z2796⟩⟩,⟨⟨Z545,Z3884,Z545,Z545⟩,⟨(R Z1518 u85 85),Z5362,(R Z1518 u85 85),(R Z1518 u85 85)⟩,⟨Z2215,Z7122,Z2215,Z2215⟩,Z3044⟩,⟨⟨Z883,Z4663,Z883,Z883⟩,⟨(R Z1736 u50 50),Z5817,(R Z1736 u50 50),(R Z1736 u50 50)⟩,⟨Z2342,Z7387,Z2342,Z2342⟩,Z3317⟩,⟨⟨(R Z1195 u85 85),Z4946,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R (R Z1922 u69 69) u97 97),(R (R (R (R Z6806 u4 4) u21 21) u68 68) u85 85),(R (R Z1922 u69 69) u97 97),(R (R Z1922 u69 69) u97 97)⟩,⟨(R u118 (R u113 Z2555 113) 118),(R (R Z7571 u21 21) u85 85),(R u118 (R u113 Z2555 113) 118),(R u118 (R u113 Z2555 113) 118)⟩,Z3555⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z3769,(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,⟨Z1404,Z5198,Z1404,Z1404⟩,⟨Z2084,(R (R Z6978 u21 21) u85 85),Z2084,Z2084⟩,⟨Z2835,Z7733,Z2835,Z2835⟩⟩,⟨⟨Z618,Z4215,Z618,Z618⟩,⟨(R u96 Z1558 96),Z5407,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2240,Z7151,Z2240,Z2240⟩,(R Z3101 u128 128)⟩,⟨⟨(R (R Z962 u3 3) u51 51),Z4758,(R (R Z962 u3 3) u51 51),(R (R Z962 u3 3) u51 51)⟩,⟨(R u67 Z1798 67),(R (R Z6715 u4 4) u68 68),(R u67 Z1798 67),(R u67 Z1798 67)⟩,⟨(R u112 Z2386 112),(R (R Z7428 u21 21) u85 85),(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3361⟩,⟨⟨(R u96 Z1229 96),Z5014,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z1959,(R (R (R (R Z6825 u4 4) u21 21) u68 68) u85 85),Z1959,Z1959⟩,⟨Z2645,Z7611,Z2645,Z2645⟩,Z3615⟩⟩,⟨⟨⟨(R u67 Z331 67),Z3830,(R u67 Z331 67),(R u67 Z331 67)⟩,⟨(R u32 Z1430 32),Z5256,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R Z2158 u10 10),Z7055,(R Z2158 u10 10),(R Z2158 u10 10)⟩,⟨(R Z2891 u128 128),Z7781,(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨(R (R Z670 u69 69) u73 73),Z4383,(R (R Z670 u69 69) u73 73),(R (R Z670 u69 69) u73 73)⟩,⟨(R u96 Z1599 96),Z5564,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2281 112),Z7313,(R u112 Z2281 112),(R u112 Z2281 112)⟩,(R Z3152 u121 121)⟩,⟨⟨Z1019,Z4842,Z1019,Z1019⟩,⟨(R Z1844 u4 4),(R (R Z6740 u4 4) u68 68),(R Z1844 u4 4),(R Z1844 u4 4)⟩,⟨(R u112 Z2430 112),Z7498,(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3439⟩,⟨⟨(R (R Z1302 u81 81) u121 121),Z5056,(R (R Z1302 u81 81) u121 121),(R (R Z1302 u81 81) u121 121)⟩,⟨Z1993,(R (R Z6847 u4 4) u68 68),Z1993,Z1993⟩,⟨Z2674,(R (R Z7649 u21 21) u85 85),Z2674,Z2674⟩,Z3651⟩⟩,⟨⟨⟨(R u74 Z501 74),Z3868,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨Z1473,Z5302,Z1473,Z1473⟩,⟨(R u74 Z2181 74),Z7094,(R u74 Z2181 74),(R u74 Z2181 74)⟩,⟨(R Z2996 u121 121),Z7850,(R Z2996 u121 121),(R Z2996 u121 121)⟩⟩,⟨⟨(R Z748 u16 16),Z4543,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u96 Z1645 96),Z5686,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨Z2326,Z7346,Z2326,Z2326⟩,Z3211⟩,⟨⟨Z1138,Z4907,Z1138,Z1138⟩,⟨Z1879,(R (R Z6778 u4 4) u68 68),Z1879,Z1879⟩,⟨(R u112 Z2474 112),Z7520,(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3500⟩,⟨⟨Z1338,Z5108,Z1338,Z1338⟩,⟨Z2016,(R (R Z6873 u4 4) u68 68),Z2016,Z2016⟩,⟨(R u113 Z2724 113),(R (R Z7667 u21 21) u85 85),(R u113 Z2724 113),(R u113 Z2724 113)⟩,Z3683⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3701,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u74 Z1343 74),Z5130,(R u74 Z1343 74),(R u74 Z1343 74)⟩,⟨Z2021,(R (R Z6889 u21 21) u85 85),Z2021,Z2021⟩,⟨(R u118 Z2780 118),(R (R Z7674 u21 21) u85 85),(R u118 Z2780 118),(R u118 Z2780 118)⟩⟩,⟨⟨(R u74 (R (R Z510 u66 66) u73 73) 74),Z3873,(R u74 (R (R Z510 u66 66) u73 73) 74),(R u74 (R (R Z510 u66 66) u73 73) 74)⟩,⟨Z1498,Z5330,Z1498,Z1498⟩,⟨Z2193,(R (R Z7108 u21 21) u85 85),Z2193,Z2193⟩,Z3009⟩,⟨⟨Z764,Z4577,Z764,Z764⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5703,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2331,Z7355,Z2331,Z2331⟩,Z3248⟩,⟨⟨Z1148,Z4917,Z1148,Z1148⟩,⟨Z1887,(R (R Z6787 u4 4) u68 68),Z1887,Z1887⟩,⟨(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57),Z7533,(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57),(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57)⟩,Z3509⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3739,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1380,Z5172,Z1380,Z1380⟩,⟨(R u112 Z2058 112),Z6962,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2807,Z7701,Z2807,Z2807⟩⟩,⟨⟨(R u67 Z556 67),Z4007,(R u67 Z556 67),(R u67 Z556 67)⟩,⟨(R u32 Z1530 32),Z5390,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2225,Z7131,Z2225,Z2225⟩,(R Z3051 u121 121)⟩,⟨⟨(R Z908 u50 50),Z4717,(R Z908 u50 50),(R Z908 u50 50)⟩,⟨(R (R Z1760 u66 66) u97 97),Z5837,(R (R Z1760 u66 66) u97 97),(R (R Z1760 u66 66) u97 97)⟩,⟨(R u48 Z2351 48),Z7396,(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3322⟩,⟨⟨Z1201,Z4971,Z1201,Z1201⟩,⟨Z1931,(R (R Z6812 u4 4) u68 68),Z1931,Z1931⟩,⟨(R u113 Z2603 113),(R (R Z7577 u21 21) u85 85),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3564⟩⟩,⟨⟨⟨Z300,Z3794,Z300,Z300⟩,⟨Z1409,Z5206,Z1409,Z1409⟩,⟨Z2110,Z6993,Z2110,Z2110⟩,⟨Z2840,Z7739,Z2840,Z2840⟩⟩,⟨⟨(R Z641 u9 9),Z4239,(R Z641 u9 9),(R Z641 u9 9)⟩,⟨Z1572,Z5521,Z1572,Z1572⟩,⟨(R u48 Z2248 48),Z7162,(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3114⟩,⟨⟨Z989,Z4766,Z989,Z989⟩,⟨(R u67 Z1811 67),(R (R Z6720 u4 4) u68 68),(R u67 Z1811 67),(R u67 Z1811 67)⟩,⟨Z2401,Z7434,Z2401,Z2401⟩,Z3395⟩,⟨⟨(R u96 Z1244 96),Z5030,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u118 Z1967 118),(R (R Z6830 u4 4) u68 68),(R u118 Z1967 118),(R u118 Z1967 118)⟩,⟨(R (R Z2650 u50 50) u51 51),(R (R Z7636 u21 21) u85 85),(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,Z3620⟩⟩,⟨⟨⟨(R (R Z378 u4 4) u16 16),Z3849,(R (R Z378 u4 4) u16 16),(R (R Z378 u4 4) u16 16)⟩,⟨(R u96 Z1445 96),Z5273,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u74 Z2166 74),Z7065,(R u74 Z2166 74),(R u74 Z2166 74)⟩,⟨(R (R Z2968 u50 50) u57 57),Z7792,(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩⟩,⟨⟨(R u74 Z702 74),Z4405,(R u74 Z702 74),(R u74 Z702 74)⟩,⟨(R u96 Z1604 96),Z5571,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z2295,Z7328,Z2295,Z2295⟩,Z3158⟩,⟨⟨Z1037,Z4864,Z1037,Z1037⟩,⟨Z1852,(R (R Z6746 u4 4) u68 68),Z1852,Z1852⟩,⟨(R u112 Z2435 112),(R (R Z7504 u21 21) u85 85),(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3456⟩,⟨⟨Z1309,Z5069,Z1309,Z1309⟩,⟨Z1999,(R (R Z6854 u4 4) u68 68),Z1999,Z1999⟩,⟨Z2679,(R (R Z7654 u21 21) u85 85),Z2679,Z2679⟩,Z3661⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3707,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u74 Z1350 74),Z5136,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨Z2027,Z6895,Z2027,Z2027⟩,⟨(R u118 Z2784 118),(R (R Z7682 u21 21) u85 85),(R u118 Z2784 118),(R u118 Z2784 118)⟩⟩,⟨⟨Z522,Z3877,Z522,Z522⟩,⟨Z1505,Z5338,Z1505,Z1505⟩,⟨Z2204,(R (R Z7112 u21 21) u85 85),Z2204,Z2204⟩,(R (R Z3023 u51 51) u57 57)⟩,⟨⟨(R Z772 u80 80),Z4627,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1712,Z5764,Z1712,Z1712⟩,⟨Z2335,Z7371,Z2335,Z2335⟩,Z3252⟩,⟨⟨Z1167,Z4927,Z1167,Z1167⟩,⟨Z1896,(R (R Z6796 u4 4) u68 68),Z1896,Z1896⟩,⟨(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u121 121),Z7563,(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u121 121),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u121 121)⟩,Z3515⟩⟩,⟨⟨⟨(R Z218 u21 21),Z3760,(R Z218 u21 21),(R Z218 u21 21)⟩,⟨Z1389,Z5181,Z1389,Z1389⟩,⟨(R u112 Z2067 112),Z6969,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2816,Z7708,Z2816,Z2816⟩⟩,⟨⟨(R (R Z588 u10 10) u16 16),Z4109,(R (R Z588 u10 10) u16 16),(R (R Z588 u10 10) u16 16)⟩,⟨(R u32 Z1535 32),Z5396,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2229,Z7139,Z2229,Z2229⟩,(R Z3077 u64 64)⟩,⟨⟨(R (R Z932 u66 66) u81 81),Z4734,(R (R Z932 u66 66) u81 81),(R (R Z932 u66 66) u81 81)⟩,⟨Z1765,Z5848,Z1765,Z1765⟩,⟨(R u48 Z2362 48),Z7412,(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3327⟩,⟨⟨(R u32 Z1210 32),Z4992,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z1951,(R (R Z6817 u4 4) u68 68),Z1951,Z1951⟩,⟨(R u113 Z2613 113),Z7590,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3579⟩⟩,⟨⟨⟨Z314,Z3821,Z314,Z314⟩,⟨(R u32 Z1414 32),Z5233,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R (R (R Z2135 u73 73) u97 97) u121 121),Z7006,(R (R (R Z2135 u73 73) u97 97) u121 121),(R (R (R Z2135 u73 73) u97 97) u121 121)⟩,⟨(R (R Z2866 u54 54) u64 64),Z7763,(R (R Z2866 u54 54) u64 64),(R (R Z2866 u54 54) u64 64)⟩⟩,⟨⟨Z648,Z4275,Z648,Z648⟩,⟨(R u32 Z1576 32),Z5536,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2260 48),Z7170,(R u48 Z2260 48),(R u48 Z2260 48)⟩,(R Z3128 u57 57)⟩,⟨⟨Z996,Z4789,Z996,Z996⟩,⟨Z1820,(R (R Z6730 u4 4) u68 68),Z1820,Z1820⟩,⟨(R u48 Z2407 48),Z7444,(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3427⟩,⟨⟨Z1255,Z5036,Z1255,Z1255⟩,⟨Z1972,(R (R Z6837 u4 4) u68 68),Z1972,Z1972⟩,⟨Z2661,(R (R Z7641 u21 21) u85 85),Z2661,Z2661⟩,Z3639⟩⟩,⟨⟨⟨Z395,Z3855,Z395,Z395⟩,⟨(R u96 Z1452 96),Z5289,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u74 Z2171 74),(R (R Z7083 u21 21) u85 85),(R u74 Z2171 74),(R u74 Z2171 74)⟩,⟨Z2987,Z7813,Z2987,Z2987⟩⟩,⟨⟨(R u74 Z714 74),Z4419,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨(R u96 Z1608 96),Z5583,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨Z2308,(R (R Z7335 u21 21) u85 85),Z2308,Z2308⟩,(R (R Z3184 u54 54) u64 64)⟩,⟨⟨Z1095,Z4881,Z1095,Z1095⟩,⟨(R Z1867 u68 68),(R (R (R (R Z6767 u4 4) u21 21) u68 68) u85 85),(R Z1867 u68 68),(R Z1867 u68 68)⟩,⟨(R u48 Z2457 48),(R (R Z7509 u21 21) u85 85),(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3467⟩,⟨⟨Z1322,Z5078,Z1322,Z1322⟩,⟨Z2003,(R (R Z6859 u4 4) u68 68),Z2003,Z2003⟩,⟨(R u49 Z2693 49),(R (R Z7659 u21 21) u85 85),(R u49 Z2693 49),(R u49 Z2693 49)⟩,Z3668⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z126 65) 67),Z3713,(R u67 (R u65 Z126 65) 67),(R u67 (R u65 Z126 65) 67)⟩,⟨Z1360,Z5151,Z1360,Z1360⟩,⟨(R u48 Z2035 48),(R (R Z6920 u21 21) u85 85),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2789,(R (R Z7686 u21 21) u85 85),Z2789,Z2789⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z3881,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R Z1514 u85 85),Z5357,(R Z1514 u85 85),(R Z1514 u85 85)⟩,⟨Z2211,(R (R Z7117 u21 21) u85 85),Z2211,Z2211⟩,Z3034⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4645,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1730,Z5775,Z1730,Z1730⟩,⟨Z2339,Z7377,Z2339,Z2339⟩,(R Z3260 u128 128)⟩,⟨⟨Z1181,Z4933,Z1181,Z1181⟩,⟨(R Z1918 u97 97),(R (R Z6802 u4 4) u68 68),(R Z1918 u97 97),(R Z1918 u97 97)⟩,⟨(R u113 Z2552 113),(R (R Z7568 u21 21) u85 85),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3536⟩⟩,⟨⟨⟨Z288,Z3764,Z288,Z288⟩,⟨Z1400,Z5192,Z1400,Z1400⟩,⟨(R u112 Z2074 112),(R (R Z6974 u21 21) u85 85),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z2821,Z7728,Z2821,Z2821⟩⟩,⟨⟨(R u74 Z595 74),Z4179,(R u74 Z595 74),(R u74 Z595 74)⟩,⟨(R u96 Z1549 96),Z5402,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2236,Z7146,Z2236,Z2236⟩,Z3092⟩,⟨⟨Z941,Z4744,Z941,Z941⟩,⟨(R (R Z1789 u3 3) u51 51),Z5862,(R (R Z1789 u3 3) u51 51),(R (R Z1789 u3 3) u51 51)⟩,⟨(R u112 Z2377 112),(R (R Z7425 u21 21) u85 85),(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3335⟩,⟨⟨(R u32 Z1218 32),Z4998,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u118 Z1956 118),(R (R (R (R Z6821 u4 4) u21 21) u68 68) u85 85),(R u118 Z1956 118),(R u118 Z1956 118)⟩,⟨(R u113 Z2617 113),Z7601,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3595⟩⟩,⟨⟨⟨(R Z322 u3 3),Z3826,(R Z322 u3 3),(R Z322 u3 3)⟩,⟨(R u32 Z1424 32),Z5249,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2142,Z7015,Z2142,Z2142⟩,⟨Z2872,Z7773,Z2872,Z2872⟩⟩,⟨⟨(R (R Z666 u69 69) u73 73),Z4331,(R (R Z666 u69 69) u73 73),(R (R Z666 u69 69) u73 73)⟩,⟨(R u32 Z1580 32),Z5547,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2275 112),(R (R Z7308 u21 21) u85 85),(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3141⟩,⟨⟨(R Z1015 u4 4),Z4816,(R Z1015 u4 4),(R Z1015 u4 4)⟩,⟨Z1839,(R (R (R (R Z6736 u4 4) u21 21) u68 68) u85 85),Z1839,Z1839⟩,⟨(R u48 Z2411 48),Z7492,(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3433⟩,⟨⟨(R (R Z1280 u9 9) u57 57),Z5046,(R (R Z1280 u9 9) u57 57),(R (R Z1280 u9 9) u57 57)⟩,⟨Z1989,(R (R Z6842 u4 4) u68 68),Z1989,Z1989⟩,⟨Z2669,(R (R Z7645 u21 21) u85 85),Z2669,Z2669⟩,Z3645⟩⟩,⟨⟨⟨(R (R Z405 u68 68) u80 80),Z3861,(R (R Z405 u68 68) u80 80),(R (R Z405 u68 68) u80 80)⟩,⟨Z1463,Z5294,Z1463,Z1463⟩,⟨(R u74 Z2178 74),Z7091,(R u74 Z2178 74),(R u74 Z2178 74)⟩,⟨Z2992,Z7839,Z2992,Z2992⟩⟩,⟨⟨Z735,Z4511,Z735,Z735⟩,⟨(R (R u32 (R Z1642 u16 16) 32) u64 64),Z5670,(R (R u32 (R Z1642 u16 16) 32) u64 64),(R (R u32 (R Z1642 u16 16) 32) u64 64)⟩,⟨Z2315,(R (R Z7340 u21 21) u85 85),Z2315,Z2315⟩,(R u118 Z3201 118)⟩,⟨⟨Z1133,Z4892,Z1133,Z1133⟩,⟨Z1871,(R (R Z6771 u4 4) u68 68),Z1871,Z1871⟩,⟨(R (R u48 (R Z2471 u16 16) 48) u64 64),Z7513,(R (R u48 (R Z2471 u16 16) 48) u64 64),(R (R u48 (R Z2471 u16 16) 48) u64 64)⟩,Z3495⟩,⟨⟨Z1335,Z5086,Z1335,Z1335⟩,⟨Z2010,(R (R Z6870 u4 4) u68 68),Z2010,Z2010⟩,⟨(R u118 (R u113 Z2713 113) 118),(R (R Z7664 u21 21) u85 85),(R u118 (R u113 Z2713 113) 118),(R u118 (R u113 Z2713 113) 118)⟩,Z3679⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z130 65) 67),Z3722,(R u67 (R u65 Z130 65) 67),(R u67 (R u65 Z130 65) 67)⟩,⟨Z1372,Z5165,Z1372,Z1372⟩,⟨(R u48 Z2044 48),Z6951,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2797,Z7693,Z2797,Z2797⟩⟩,⟨⟨(R u67 Z546 67),Z3885,(R u67 Z546 67),(R u67 Z546 67)⟩,⟨Z1519,Z5374,Z1519,Z1519⟩,⟨Z2217,Z7124,Z2217,Z2217⟩,(R Z3046 u121 121)⟩,⟨⟨Z897,Z4671,Z897,Z897⟩,⟨(R Z1737 u50 50),Z5819,(R Z1737 u50 50),(R Z1737 u50 50)⟩,⟨Z2343,Z7392,Z2343,Z2343⟩,Z3318⟩,⟨⟨(R Z1196 u85 85),Z4948,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R (R Z1923 u69 69) u97 97),(R (R Z6807 u4 4) u68 68),(R (R Z1923 u69 69) u97 97),(R (R Z1923 u69 69) u97 97)⟩,⟨(R u113 Z2556 113),(R (R Z7572 u21 21) u85 85),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3557⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z3771,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨Z1405,Z5200,Z1405,Z1405⟩,⟨(R Z2105 u9 9),(R (R Z6979 u21 21) u85 85),(R Z2105 u9 9),(R Z2105 u9 9)⟩,⟨Z2836,Z7734,Z2836,Z2836⟩⟩,⟨⟨Z632,Z4219,Z632,Z632⟩,⟨(R u96 Z1559 96),Z5413,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2241,Z7154,Z2241,Z2241⟩,(R Z3103 u128 128)⟩,⟨⟨(R u67 Z968 67),Z4760,(R u67 Z968 67),(R u67 Z968 67)⟩,⟨Z1799,(R (R Z6716 u4 4) u68 68),Z1799,Z1799⟩,⟨(R u112 Z2387 112),(R (R Z7430 u21 21) u85 85),(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3372⟩,⟨⟨(R u96 Z1236 96),Z5015,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u118 Z1960 118),(R (R (R (R Z6826 u4 4) u21 21) u68 68) u85 85),(R u118 Z1960 118),(R u118 Z1960 118)⟩,⟨Z2646,Z7616,Z2646,Z2646⟩,Z3616⟩⟩,⟨⟨⟨(R u67 Z333 67),Z3831,(R u67 Z333 67),(R u67 Z333 67)⟩,⟨(R u32 Z1431 32),Z5257,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R Z2159 u10 10),(R (R Z7056 u21 21) u85 85),(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨Z2946,Z7783,Z2946,Z2946⟩⟩,⟨⟨Z671,Z4387,Z671,Z671⟩,⟨(R u96 Z1600 96),Z5565,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2285 112),Z7318,(R u112 Z2285 112),(R u112 Z2285 112)⟩,(R Z3153 u121 121)⟩,⟨⟨Z1022,Z4847,Z1022,Z1022⟩,⟨Z1845,(R (R Z6741 u4 4) u68 68),Z1845,Z1845⟩,⟨(R u112 Z2431 112),Z7500,(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3445⟩,⟨⟨(R (R (R Z1304 u73 73) u81 81) u121 121),Z5061,(R (R (R Z1304 u73 73) u81 81) u121 121),(R (R (R Z1304 u73 73) u81 81) u121 121)⟩,⟨Z1994,(R (R Z6849 u4 4) u68 68),Z1994,Z1994⟩,⟨Z2675,(R (R Z7650 u21 21) u85 85),Z2675,Z2675⟩,Z3654⟩⟩,⟨⟨⟨(R u74 Z504 74),Z3869,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨Z1478,Z5308,Z1478,Z1478⟩,⟨(R u74 Z2182 74),(R (R Z7095 u21 21) u85 85),(R u74 Z2182 74),(R u74 Z2182 74)⟩,⟨(R Z2997 u121 121),Z7851,(R Z2997 u121 121),(R Z2997 u121 121)⟩⟩,⟨⟨(R Z749 u16 16),Z4551,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u96 Z1648 96),Z5687,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨Z2327,Z7349,Z2327,Z2327⟩,Z3222⟩,⟨⟨(R u118 Z1139 118),Z4909,(R u118 Z1139 118),(R u118 Z1139 118)⟩,⟨Z1880,(R (R Z6779 u4 4) u68 68),Z1880,Z1880⟩,⟨(R u112 Z2477 112),Z7521,(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3501⟩,⟨⟨(R u74 Z1339 74),Z5109,(R u74 Z1339 74),(R u74 Z1339 74)⟩,⟨Z2017,(R (R Z6878 u4 4) u68 68),Z2017,Z2017⟩,⟨(R u118 Z2763 118),(R (R Z7669 u21 21) u85 85),(R u118 Z2763 118),(R u118 Z2763 118)⟩,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3703,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u74 Z1347 74),Z5131,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨Z2023,Z6890,Z2023,Z2023⟩,⟨(R u118 Z2781 118),(R (R Z7675 u21 21) u85 85),(R u118 Z2781 118),(R u118 Z2781 118)⟩⟩,⟨⟨Z512,Z3874,Z512,Z512⟩,⟨Z1499,Z5332,Z1499,Z1499⟩,⟨Z2200,(R (R Z7109 u21 21) u85 85),Z2200,Z2200⟩,Z3018⟩,⟨⟨Z765,Z4579,Z765,Z765⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5704,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2332,Z7358,Z2332,Z2332⟩,Z3249⟩,⟨⟨Z1154,Z4920,Z1154,Z1154⟩,⟨Z1891,(R (R Z6793 u4 4) u68 68),Z1891,Z1891⟩,⟨(R u113 Z2506 113),Z7536,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3510⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3756,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨Z1381,Z5174,Z1381,Z1381⟩,⟨(R u112 Z2061 112),Z6963,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R Z2808 u51 51),Z7702,(R Z2808 u51 51),(R Z2808 u51 51)⟩⟩,⟨⟨Z557,Z4019,Z557,Z557⟩,⟨(R u32 Z1532 32),Z5391,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2226,Z7133,Z2226,Z2226⟩,Z3052⟩,⟨⟨Z920,Z4721,Z920,Z920⟩,⟨(R (R Z1761 u66 66) u97 97),Z5839,(R (R Z1761 u66 66) u97 97),(R (R Z1761 u66 66) u97 97)⟩,⟨(R u48 Z2359 48),Z7397,(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z3323⟩,⟨⟨(R u32 Z1203 32),Z4972,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R Z1945 u54 54),(R (R Z6814 u4 4) u68 68),(R Z1945 u54 54),(R Z1945 u54 54)⟩,⟨(R u113 Z2604 113),Z7578,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3568⟩⟩,⟨⟨⟨Z308,Z3799,Z308,Z308⟩,⟨Z1410,Z5223,Z1410,Z1410⟩,⟨(R (R Z2131 u73 73) u97 97),Z7001,(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,⟨Z2847,Z7740,Z2847,Z2847⟩⟩,⟨⟨(R Z643 u9 9),Z4241,(R Z643 u9 9),(R Z643 u9 9)⟩,⟨(R u32 Z1573 32),Z5525,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2249 48),Z7167,(R u48 Z2249 48),(R u48 Z2249 48)⟩,Z3125⟩,⟨⟨Z990,Z4774,Z990,Z990⟩,⟨(R Z1812 u97 97),(R (R Z6721 u4 4) u68 68),(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨(R u48 Z2402 48),Z7435,(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3397⟩,⟨⟨(R u96 Z1245 96),Z5032,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z1968,(R (R Z6831 u4 4) u68 68),Z1968,Z1968⟩,⟨(R (R Z2651 u50 50) u51 51),(R (R Z7637 u21 21) u85 85),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,Z3632⟩⟩,⟨⟨⟨(R (R Z379 u4 4) u16 16),Z3852,(R (R Z379 u4 4) u16 16),(R (R Z379 u4 4) u16 16)⟩,⟨(R u96 Z1446 96),Z5275,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2167,Z7066,Z2167,Z2167⟩,⟨(R (R Z2970 u50 50) u57 57),Z7794,(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨(R u74 Z703 74),Z4411,(R u74 Z703 74),(R u74 Z703 74)⟩,⟨(R u96 Z1605 96),Z5575,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨Z2302,(R (R Z7332 u21 21) u85 85),Z2302,Z2302⟩,Z3168⟩,⟨⟨(R Z1038 u68 68),Z4866,(R Z1038 u68 68),(R Z1038 u68 68)⟩,⟨Z1856,(R (R Z6747 u4 4) u68 68),Z1856,Z1856⟩,⟨(R u112 Z2436 112),(R (R Z7505 u21 21) u85 85),(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3460⟩,⟨⟨Z1311,Z5071,Z1311,Z1311⟩,⟨Z2000,(R (R Z6855 u4 4) u68 68),Z2000,Z2000⟩,⟨Z2680,(R (R Z7656 u21 21) u85 85),Z2680,Z2680⟩,Z3663⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3708,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u74 Z1352 74),Z5137,(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨Z2028,Z6897,Z2028,Z2028⟩,⟨(R u118 Z2785 118),(R (R Z7683 u21 21) u85 85),(R u118 Z2785 118),(R u118 Z2785 118)⟩⟩,⟨⟨Z531,Z3878,Z531,Z531⟩,⟨Z1508,Z5339,Z1508,Z1508⟩,⟨Z2205,(R (R Z7114 u21 21) u85 85),Z2205,Z2205⟩,(R (R Z3025 u51 51) u57 57)⟩,⟨⟨(R Z773 u80 80),Z4633,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1723,Z5766,Z1723,Z1723⟩,⟨Z2336,Z7373,Z2336,Z2336⟩,Z3253⟩,⟨⟨(R Z1170 u21 21),Z4929,(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨Z1897,(R (R Z6797 u4 4) u68 68),Z1897,Z1897⟩,⟨(R u118 (R u113 Z2549 113) 118),Z7565,(R u118 (R u113 Z2549 113) 118),(R u118 (R u113 Z2549 113) 118)⟩,Z3528⟩⟩,⟨⟨⟨Z247,Z3761,Z247,Z247⟩,⟨Z1390,Z5182,Z1390,Z1390⟩,⟨(R u112 Z2070 112),(R (R Z6971 u21 21) u85 85),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2818,Z7720,Z2818,Z2818⟩⟩,⟨⟨(R (R Z590 u4 4) u16 16),Z4119,(R (R Z590 u4 4) u16 16),(R (R Z590 u4 4) u16 16)⟩,⟨(R u96 Z1546 96),Z5397,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2230,Z7142,Z2230,Z2230⟩,Z3080⟩,⟨⟨(R (R Z933 u66 66) u81 81),Z4737,(R (R Z933 u66 66) u81 81),(R (R Z933 u66 66) u81 81)⟩,⟨Z1770,Z5849,Z1770,Z1770⟩,⟨(R u48 Z2364 48),Z7421,(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3328⟩,⟨⟨(R u32 Z1212 32),Z4994,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u118 Z1953 118),(R (R (R (R Z6818 u4 4) u21 21) u68 68) u85 85),(R u118 Z1953 118),(R u118 Z1953 118)⟩,⟨(R u113 Z2614 113),Z7594,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3589⟩⟩,⟨⟨⟨Z315,Z3823,Z315,Z315⟩,⟨(R u32 Z1418 32),Z5234,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2136,Z7007,Z2136,Z2136⟩,⟨(R u118 Z2867 118),Z7765,(R u118 Z2867 118),(R u118 Z2867 118)⟩⟩,⟨⟨Z654,Z4299,Z654,Z654⟩,⟨(R u32 Z1577 32),Z5541,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u112 Z2269 112),Z7171,(R u112 Z2269 112),(R u112 Z2269 112)⟩,(R Z3130 u57 57)⟩,⟨⟨Z998,Z4791,Z998,Z998⟩,⟨Z1821,(R (R Z6732 u4 4) u68 68),Z1821,Z1821⟩,⟨(R u48 Z2408 48),Z7483,(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3428⟩,⟨⟨(R Z1275 u9 9),Z5040,(R Z1275 u9 9),(R Z1275 u9 9)⟩,⟨Z1977,(R (R Z6838 u4 4) u68 68),Z1977,Z1977⟩,⟨Z2662,(R (R Z7642 u21 21) u85 85),Z2662,Z2662⟩,Z3641⟩⟩,⟨⟨⟨(R (R Z400 u68 68) u80 80),Z3856,(R (R Z400 u68 68) u80 80),(R (R Z400 u68 68) u80 80)⟩,⟨(R u96 Z1456 96),Z5290,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u74 Z2172 74),Z7084,(R u74 Z2172 74),(R u74 Z2172 74)⟩,⟨Z2988,Z7814,Z2988,Z2988⟩⟩,⟨⟨(R u74 Z715 74),Z4457,(R u74 Z715 74),(R u74 Z715 74)⟩,⟨Z1624,Z5586,Z1624,Z1624⟩,⟨Z2312,(R (R Z7336 u21 21) u85 85),Z2312,Z2312⟩,(R u118 Z3189 118)⟩,⟨⟨Z1107,Z4885,Z1107,Z1107⟩,⟨(R Z1868 u68 68),(R (R Z6768 u4 4) u68 68),(R Z1868 u68 68),(R Z1868 u68 68)⟩,⟨(R u48 Z2461 48),(R (R Z7510 u21 21) u85 85),(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3488⟩,⟨⟨Z1325,Z5080,Z1325,Z1325⟩,⟨Z2004,(R (R Z6860 u4 4) u68 68),Z2004,Z2004⟩,⟨(R u49 Z2698 49),(R (R Z7660 u21 21) u85 85),(R u49 Z2698 49),(R u49 Z2698 49)⟩,Z3670⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z127 65) 67),Z3715,(R u67 (R u65 Z127 65) 67),(R u67 (R u65 Z127 65) 67)⟩,⟨Z1362,Z5153,Z1362,Z1362⟩,⟨(R u48 Z2038 48),(R (R Z6934 u21 21) u85 85),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2790,(R (R Z7687 u21 21) u85 85),Z2790,Z2790⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z3882,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R Z1516 u85 85),Z5359,(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨Z2212,Z7119,Z2212,Z2212⟩,Z3035⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4647,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1733 u50 50),Z5777,(R Z1733 u50 50),(R Z1733 u50 50)⟩,⟨Z2340,Z7381,Z2340,Z2340⟩,(R Z3261 u128 128)⟩,⟨⟨Z1184,Z4935,Z1184,Z1184⟩,⟨(R (R Z1919 u69 69) u97 97),(R (R Z6804 u4 4) u68 68),(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,⟨(R u118 (R u113 Z2553 113) 118),(R (R Z7569 u21 21) u85 85),(R u118 (R u113 Z2553 113) 118),(R u118 (R u113 Z2553 113) 118)⟩,Z3543⟩⟩,⟨⟨⟨Z289,Z3765,Z289,Z289⟩,⟨Z1401,Z5194,Z1401,Z1401⟩,⟨(R u112 Z2076 112),(R (R Z6975 u21 21) u85 85),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2830,Z7729,Z2830,Z2830⟩⟩,⟨⟨(R u74 Z607 74),Z4199,(R u74 Z607 74),(R u74 Z607 74)⟩,⟨(R u96 Z1556 96),Z5404,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2237,Z7148,Z2237,Z2237⟩,(R Z3099 u128 128)⟩,⟨⟨(R (R Z959 u3 3) u51 51),Z4745,(R (R Z959 u3 3) u51 51),(R (R Z959 u3 3) u51 51)⟩,⟨(R (R Z1791 u3 3) u51 51),Z5871,(R (R Z1791 u3 3) u51 51),(R (R Z1791 u3 3) u51 51)⟩,⟨(R u112 Z2378 112),(R (R Z7426 u21 21) u85 85),(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3337⟩,⟨⟨(R u32 Z1219 32),Z5000,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z1957,(R (R (R (R Z6822 u4 4) u21 21) u68 68) u85 85),Z1957,Z1957⟩,⟨Z2626,Z7602,Z2626,Z2626⟩,Z3613⟩⟩,⟨⟨⟨(R Z323 u3 3),Z3827,(R Z323 u3 3),(R Z323 u3 3)⟩,⟨(R u32 Z1425 32),Z5250,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2144,Z7032,Z2144,Z2144⟩,⟨(R u118 Z2878 118),Z7774,(R u118 Z2878 118),(R u118 Z2878 118)⟩⟩,⟨⟨(R Z668 u69 69),Z4339,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u32 Z1581 32),Z5549,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2279 112),Z7309,(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3147⟩,⟨⟨Z1016,Z4819,Z1016,Z1016⟩,⟨(R Z1840 u4 4),(R (R Z6737 u4 4) u68 68),(R Z1840 u4 4),(R Z1840 u4 4)⟩,⟨(R u112 Z2428 112),Z7493,(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3434⟩,⟨⟨Z1281,Z5052,Z1281,Z1281⟩,⟨Z1990,(R (R Z6844 u4 4) u68 68),Z1990,Z1990⟩,⟨Z2671,(R (R Z7646 u21 21) u85 85),Z2671,Z2671⟩,Z3647⟩⟩,⟨⟨⟨(R u74 Z497 74),Z3863,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨Z1466,Z5296,Z1466,Z1466⟩,⟨Z2179,Z7092,Z2179,Z2179⟩,⟨(R Z2993 u121 121),Z7841,(R Z2993 u121 121),(R Z2993 u121 121)⟩⟩,⟨⟨Z737,Z4523,Z737,Z737⟩,⟨(R u96 Z1643 96),Z5680,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2318,(R (R Z7341 u21 21) u85 85),Z2318,Z2318⟩,(R u118 Z3202 118)⟩,⟨⟨(R u118 Z1134 118),Z4899,(R u118 Z1134 118),(R u118 Z1134 118)⟩,⟨Z1874,(R (R Z6773 u4 4) u68 68),Z1874,Z1874⟩,⟨(R u112 Z2472 112),Z7515,(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3496⟩,⟨⟨(R u74 Z1336 74),Z5087,(R u74 Z1336 74),(R u74 Z1336 74)⟩,⟨Z2014,(R (R Z6871 u4 4) u68 68),Z2014,Z2014⟩,⟨(R u113 Z2718 113),(R (R Z7665 u21 21) u85 85),(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3680⟩⟩⟩,⟨⟨⟨⟨(R (R u67 Z139 67) u68 68),Z3724,(R (R u67 Z139 67) u68 68),(R (R u67 Z139 67) u68 68)⟩,⟨Z1374,Z5166,Z1374,Z1374⟩,⟨(R u48 Z2047 48),(R (R Z6959 u21 21) u85 85),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2801,Z7695,Z2801,Z2801⟩⟩,⟨⟨(R u67 Z547 67),Z3886,(R u67 Z547 67),(R u67 Z547 67)⟩,⟨(R u32 Z1520 32),Z5376,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2218,Z7126,Z2218,Z2218⟩,(R Z3047 u121 121)⟩,⟨⟨(R Z905 u50 50),Z4681,(R Z905 u50 50),(R Z905 u50 50)⟩,⟨Z1749,Z5826,Z1749,Z1749⟩,⟨Z2345,Z7393,Z2345,Z2345⟩,Z3319⟩,⟨⟨(R Z1197 u85 85),Z4950,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨Z1924,(R (R Z6808 u4 4) u68 68),Z1924,Z1924⟩,⟨(R u113 Z2557 113),(R (R Z7574 u21 21) u85 85),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3559⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z3773,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,⟨Z1406,Z5201,Z1406,Z1406⟩,⟨(R (R Z2107 u9 9) u57 57),(R (R Z6980 u21 21) u85 85),(R (R Z2107 u9 9) u57 57),(R (R Z2107 u9 9) u57 57)⟩,⟨Z2837,Z7735,Z2837,Z2837⟩⟩,⟨⟨Z633,Z4223,Z633,Z633⟩,⟨(R u96 Z1560 96),Z5414,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2242,Z7159,Z2242,Z2242⟩,(R Z3104 u128 128)⟩,⟨⟨(R u67 Z970 67),Z4761,(R u67 Z970 67),(R u67 Z970 67)⟩,⟨(R u67 Z1800 67),(R (R Z6717 u4 4) u68 68),(R u67 Z1800 67),(R u67 Z1800 67)⟩,⟨(R u112 Z2388 112),(R (R Z7431 u21 21) u85 85),(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3384⟩,⟨⟨(R u96 Z1238 96),Z5017,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u118 Z1962 118),(R (R (R (R Z6827 u4 4) u21 21) u68 68) u85 85),(R u118 Z1962 118),(R u118 Z1962 118)⟩,⟨Z2647,(R (R Z7633 u21 21) u85 85),Z2647,Z2647⟩,Z3617⟩⟩,⟨⟨⟨(R u67 Z344 67),Z3832,(R u67 Z344 67),(R u67 Z344 67)⟩,⟨(R u32 Z1432 32),Z5269,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R Z2161 u10 10),Z7057,(R Z2161 u10 10),(R Z2161 u10 10)⟩,⟨Z2962,Z7784,Z2962,Z2962⟩⟩,⟨⟨Z680,Z4389,Z680,Z680⟩,⟨(R u96 Z1601 96),Z5566,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2286 112),Z7319,(R u112 Z2286 112),(R u112 Z2286 112)⟩,(R Z3154 u121 121)⟩,⟨⟨Z1028,Z4860,Z1028,Z1028⟩,⟨Z1846,(R (R Z6742 u4 4) u68 68),Z1846,Z1846⟩,⟨(R u112 Z2432 112),(R (R Z7501 u21 21) u85 85),(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3446⟩,⟨⟨(R (R (R Z1305 u73 73) u81 81) u121 121),Z5065,(R (R (R Z1305 u73 73) u81 81) u121 121),(R (R (R Z1305 u73 73) u81 81) u121 121)⟩,⟨Z1995,(R (R Z6850 u4 4) u68 68),Z1995,Z1995⟩,⟨Z2676,(R (R Z7651 u21 21) u85 85),Z2676,Z2676⟩,Z3656⟩⟩,⟨⟨⟨(R u74 (R (R Z506 u66 66) u73 73) 74),Z3870,(R u74 (R (R Z506 u66 66) u73 73) 74),(R u74 (R (R Z506 u66 66) u73 73) 74)⟩,⟨Z1479,Z5309,Z1479,Z1479⟩,⟨Z2183,Z7099,Z2183,Z2183⟩,Z2999⟩,⟨⟨Z761,Z4559,Z761,Z761⟩,⟨(R u96 Z1649 96),Z5689,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2328,Z7351,Z2328,Z2328⟩,(R Z3234 u64 64)⟩,⟨⟨(R u118 Z1140 118),Z4913,(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨Z1881,(R (R (R (R Z6781 u4 4) u21 21) u68 68) u85 85),Z1881,Z1881⟩,⟨(R u112 Z2478 112),Z7523,(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3503⟩,⟨⟨Z1340,Z5113,Z1340,Z1340⟩,⟨Z2018,(R (R Z6882 u4 4) u68 68),Z2018,Z2018⟩,⟨(R u118 Z2768 118),(R (R Z7670 u21 21) u85 85),(R u118 Z2768 118),(R u118 Z2768 118)⟩,Z3686⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u9 9),Z3704,(R (R (R u1 Z18 1) u3 3) u9 9),(R (R (R u1 Z18 1) u3 3) u9 9)⟩,⟨Z1348,Z5132,Z1348,Z1348⟩,⟨Z2025,Z6892,Z2025,Z2025⟩,⟨(R u118 Z2782 118),(R (R Z7676 u21 21) u85 85),(R u118 Z2782 118),(R u118 Z2782 118)⟩⟩,⟨⟨Z518,Z3875,Z518,Z518⟩,⟨Z1502,Z5333,Z1502,Z1502⟩,⟨Z2202,(R (R Z7110 u21 21) u85 85),Z2202,Z2202⟩,(R (R Z3020 u51 51) u57 57)⟩,⟨⟨Z766,Z4587,Z766,Z766⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5707,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2333,Z7360,Z2333,Z2333⟩,Z3250⟩,⟨⟨Z1155,Z4921,Z1155,Z1155⟩,⟨Z1893,(R (R (R (R Z6794 u4 4) u21 21) u68 68) u85 85),Z1893,Z1893⟩,⟨(R u113 Z2507 113),Z7538,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3512⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3758,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1385,Z5177,Z1385,Z1385⟩,⟨(R u112 Z2064 112),Z6965,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R Z2810 u51 51),Z7703,(R Z2810 u51 51),(R Z2810 u51 51)⟩⟩,⟨⟨(R Z561 u73 73),Z4067,(R Z561 u73 73),(R Z561 u73 73)⟩,⟨(R u32 Z1533 32),Z5393,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2227,Z7135,Z2227,Z2227⟩,Z3054⟩,⟨⟨Z922,Z4725,Z922,Z922⟩,⟨(R (R Z1762 u66 66) u97 97),Z5841,(R (R Z1762 u66 66) u97 97),(R (R Z1762 u66 66) u97 97)⟩,⟨(R u48 Z2360 48),(R (R Z7399 u21 21) u85 85),(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3325⟩,⟨⟨(R u32 Z1206 32),Z4973,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R Z1948 u54 54),(R (R Z6815 u4 4) u68 68),(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨(R u113 Z2605 113),Z7588,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3572⟩⟩,⟨⟨⟨Z309,Z3800,Z309,Z309⟩,⟨Z1411,Z5225,Z1411,Z1411⟩,⟨(R (R (R Z2133 u73 73) u97 97) u121 121),Z7003,(R (R (R Z2133 u73 73) u97 97) u121 121),(R (R (R Z2133 u73 73) u97 97) u121 121)⟩,⟨(R (R Z2864 u54 54) u64 64),Z7755,(R (R Z2864 u54 54) u64 64),(R (R Z2864 u54 54) u64 64)⟩⟩,⟨⟨(R Z644 u9 9),Z4243,(R Z644 u9 9),(R Z644 u9 9)⟩,⟨(R u32 Z1574 32),Z5530,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2253 48),Z7168,(R u48 Z2253 48),(R u48 Z2253 48)⟩,(R Z3126 u57 57)⟩,⟨⟨Z991,Z4777,Z991,Z991⟩,⟨Z1818,(R (R Z6722 u4 4) u68 68),Z1818,Z1818⟩,⟨(R u48 Z2405 48),Z7440,(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3399⟩,⟨⟨(R u96 Z1247 96),Z5034,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u118 Z1969 118),(R (R Z6833 u4 4) u68 68),(R u118 Z1969 118),(R u118 Z1969 118)⟩,⟨(R (R Z2652 u50 50) u51 51),(R (R Z7639 u21 21) u85 85),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,Z3633⟩⟩,⟨⟨⟨Z382,Z3853,Z382,Z382⟩,⟨(R u96 Z1450 96),Z5285,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u74 Z2169 74),Z7067,(R u74 Z2169 74),(R u74 Z2169 74)⟩,⟨(R (R Z2971 u50 50) u57 57),Z7804,(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨(R u74 Z704 74),Z4415,(R u74 Z704 74),(R u74 Z704 74)⟩,⟨(R u96 Z1606 96),Z5576,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨Z2304,(R (R Z7333 u21 21) u85 85),Z2304,Z2304⟩,(R (R Z3179 u54 54) u64 64)⟩,⟨⟨(R Z1039 u68 68),Z4876,(R Z1039 u68 68),(R Z1039 u68 68)⟩,⟨Z1858,(R (R Z6764 u4 4) u68 68),Z1858,Z1858⟩,⟨(R u112 Z2437 112),(R (R Z7506 u21 21) u85 85),(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3463⟩,⟨⟨Z1312,Z5072,Z1312,Z1312⟩,⟨Z2001,(R (R Z6856 u4 4) u68 68),Z2001,Z2001⟩,⟨Z2681,(R (R Z7657 u21 21) u85 85),Z2681,Z2681⟩,Z3665⟩⟩⟩,⟨⟨⟨⟨(R (R Z61 u4 4) u10 10),Z3710,(R (R Z61 u4 4) u10 10),(R (R Z61 u4 4) u10 10)⟩,⟨(R u74 Z1353 74),Z5149,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨Z2029,Z6898,Z2029,Z2029⟩,⟨(R u118 Z2786 118),(R (R Z7684 u21 21) u85 85),(R u118 Z2786 118),(R u118 Z2786 118)⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z3879,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨Z1511,Z5353,Z1511,Z1511⟩,⟨Z2208,(R (R Z7115 u21 21) u85 85),Z2208,Z2208⟩,Z3030⟩,⟨⟨(R Z774 u80 80),Z4635,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1725,Z5768,Z1725,Z1725⟩,⟨Z2337,Z7375,Z2337,Z2337⟩,Z3254⟩,⟨⟨(R Z1172 u21 21),Z4930,(R Z1172 u21 21),(R Z1172 u21 21)⟩,⟨Z1899,(R (R Z6799 u4 4) u68 68),Z1899,Z1899⟩,⟨(R u113 Z2550 113),Z7566,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3531⟩⟩,⟨⟨⟨Z257,Z3762,Z257,Z257⟩,⟨Z1395,Z5188,Z1395,Z1395⟩,⟨(R u112 Z2071 112),(R (R Z6972 u21 21) u85 85),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2819,Z7722,Z2819,Z2819⟩⟩,⟨⟨(R (R (R Z591 u4 4) u10 10) u16 16),Z4159,(R (R (R Z591 u4 4) u10 10) u16 16),(R (R (R Z591 u4 4) u10 10) u16 16)⟩,⟨(R u96 Z1547 96),Z5399,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2231,Z7143,Z2231,Z2231⟩,Z3081⟩,⟨⟨(R (R Z934 u66 66) u81 81),Z4741,(R (R Z934 u66 66) u81 81),(R (R Z934 u66 66) u81 81)⟩,⟨(R Z1787 u3 3),Z5852,(R Z1787 u3 3),(R Z1787 u3 3)⟩,⟨(R u112 Z2375 112),(R (R Z7423 u21 21) u85 85),(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3330⟩,⟨⟨(R u32 Z1215 32),Z4995,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z1954,(R (R (R (R Z6819 u4 4) u21 21) u68 68) u85 85),Z1954,Z1954⟩,⟨(R u113 Z2615 113),Z7595,(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3593⟩⟩,⟨⟨⟨Z316,Z3824,Z316,Z316⟩,⟨(R u32 Z1419 32),Z5247,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2138,Z7010,Z2138,Z2138⟩,⟨(R u118 Z2869 118),Z7769,(R u118 Z2869 118),(R u118 Z2869 118)⟩⟩,⟨⟨Z660,Z4301,Z660,Z660⟩,⟨(R u32 Z1578 32),Z5543,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2273 112),(R (R Z7295 u21 21) u85 85),(R u112 Z2273 112),(R u112 Z2273 112)⟩,(R Z3131 u57 57)⟩,⟨⟨(R Z1010 u4 4),Z4793,(R Z1010 u4 4),(R Z1010 u4 4)⟩,⟨Z1824,(R (R Z6734 u4 4) u68 68),Z1824,Z1824⟩,⟨(R u48 Z2409 48),(R (R Z7489 u21 21) u85 85),(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3430⟩,⟨⟨(R (R Z1278 u9 9) u57 57),Z5041,(R (R Z1278 u9 9) u57 57),(R (R Z1278 u9 9) u57 57)⟩,⟨Z1984,(R (R Z6839 u4 4) u68 68),Z1984,Z1984⟩,⟨Z2663,(R (R Z7643 u21 21) u85 85),Z2663,Z2663⟩,Z3642⟩⟩,⟨⟨⟨(R Z403 u80 80),Z3857,(R Z403 u80 80),(R Z403 u80 80)⟩,⟨(R u96 Z1457 96),Z5291,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2176,Z7085,Z2176,Z2176⟩,⟨Z2989,Z7827,Z2989,Z2989⟩⟩,⟨⟨(R Z721 u80 80),Z4471,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u32 Z1632 32),Z5662,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨Z2313,(R (R Z7337 u21 21) u85 85),Z2313,Z2313⟩,(R u118 Z3192 118)⟩,⟨⟨Z1112,Z4887,Z1112,Z1112⟩,⟨(R Z1869 u68 68),(R (R Z6769 u4 4) u68 68),(R Z1869 u68 68),(R Z1869 u68 68)⟩,⟨(R u48 Z2462 48),(R (R Z7511 u21 21) u85 85),(R u48 Z2462 48),(R u48 Z2462 48)⟩,Z3489⟩,⟨⟨(R Z1328 u10 10),Z5081,(R Z1328 u10 10),(R Z1328 u10 10)⟩,⟨Z2007,(R (R Z6861 u4 4) u68 68),Z2007,Z2007⟩,⟨(R u118 (R u113 Z2708 113) 118),(R (R Z7661 u21 21) u85 85),(R u118 (R u113 Z2708 113) 118),(R u118 (R u113 Z2708 113) 118)⟩,Z3674⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z128 65) 67),Z3716,(R u67 (R u65 Z128 65) 67),(R u67 (R u65 Z128 65) 67)⟩,⟨Z1363,Z5155,Z1363,Z1363⟩,⟨(R u48 Z2039 48),Z6946,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2795,Z7688,Z2795,Z2795⟩⟩,⟨⟨(R u67 Z543 67),Z3883,(R u67 Z543 67),(R u67 Z543 67)⟩,⟨(R Z1517 u85 85),Z5361,(R Z1517 u85 85),(R Z1517 u85 85)⟩,⟨Z2214,Z7120,Z2214,Z2214⟩,Z3043⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4659,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R Z1735 u50 50),Z5784,(R Z1735 u50 50),(R Z1735 u50 50)⟩,⟨Z2341,Z7386,Z2341,Z2341⟩,(R Z3262 u128 128)⟩,⟨⟨Z1192,Z4940,Z1192,Z1192⟩,⟨(R (R Z1920 u69 69) u97 97),(R (R Z6805 u4 4) u68 68),(R (R Z1920 u69 69) u97 97),(R (R Z1920 u69 69) u97 97)⟩,⟨(R u118 (R u113 Z2554 113) 118),(R (R Z7570 u21 21) u85 85),(R u118 (R u113 Z2554 113) 118),(R u118 (R u113 Z2554 113) 118)⟩,Z3553⟩⟩,⟨⟨⟨Z293,Z3767,Z293,Z293⟩,⟨Z1402,Z5196,Z1402,Z1402⟩,⟨Z2083,(R (R Z6976 u21 21) u85 85),Z2083,Z2083⟩,⟨Z2834,Z7732,Z2834,Z2834⟩⟩,⟨⟨(R (R Z616 u68 68) u80 80),Z4211,(R (R Z616 u68 68) u80 80),(R (R Z616 u68 68) u80 80)⟩,⟨(R u96 Z1557 96),Z5406,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2239,Z7150,Z2239,Z2239⟩,(R Z3100 u128 128)⟩,⟨⟨(R (R Z960 u3 3) u51 51),Z4749,(R (R Z960 u3 3) u51 51),(R (R Z960 u3 3) u51 51)⟩,⟨Z1796,(R (R Z6713 u4 4) u68 68),Z1796,Z1796⟩,⟨(R u112 Z2385 112),(R (R Z7427 u21 21) u85 85),(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3339⟩,⟨⟨(R u32 Z1221 32),Z5013,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u118 Z1958 118),(R (R (R (R Z6823 u4 4) u21 21) u68 68) u85 85),(R u118 Z1958 118),(R u118 Z1958 118)⟩,⟨Z2628,Z7608,Z2628,Z2628⟩,Z3614⟩⟩,⟨⟨⟨(R Z326 u3 3),Z3829,(R Z326 u3 3),(R Z326 u3 3)⟩,⟨(R u32 Z1426 32),Z5251,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2157,Z7054,Z2157,Z2157⟩,⟨(R u118 Z2879 118),Z7780,(R u118 Z2879 118),(R u118 Z2879 118)⟩⟩,⟨⟨(R (R Z669 u69 69) u73 73),Z4379,(R (R Z669 u69 69) u73 73),(R (R Z669 u69 69) u73 73)⟩,⟨(R u32 Z1582 32),Z5559,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2280 112),Z7311,(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3151⟩,⟨⟨Z1017,Z4824,Z1017,Z1017⟩,⟨(R Z1843 u4 4),(R (R Z6738 u4 4) u68 68),(R Z1843 u4 4),(R Z1843 u4 4)⟩,⟨(R u112 Z2429 112),Z7494,(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3437⟩,⟨⟨(R (R Z1301 u73 73) u81 81),Z5053,(R (R Z1301 u73 73) u81 81),(R (R Z1301 u73 73) u81 81)⟩,⟨Z1991,(R (R Z6846 u4 4) u68 68),Z1991,Z1991⟩,⟨Z2673,(R (R Z7648 u21 21) u85 85),Z2673,Z2673⟩,Z3649⟩⟩,⟨⟨⟨(R u74 Z498 74),Z3866,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨Z1472,Z5301,Z1472,Z1472⟩,⟨(R u74 Z2180 74),Z7093,(R u74 Z2180 74),(R u74 Z2180 74)⟩,⟨(R Z2994 u121 121),Z7842,(R Z2994 u121 121),(R Z2994 u121 121)⟩⟩,⟨⟨(R Z747 u16 16),Z4531,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u96 Z1644 96),Z5685,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2319,(R (R Z7342 u21 21) u85 85),Z2319,Z2319⟩,(R Z3207 u128 128)⟩,⟨⟨(R u118 Z1137 118),Z4904,(R u118 Z1137 118),(R u118 Z1137 118)⟩,⟨Z1875,(R (R Z6777 u4 4) u68 68),Z1875,Z1875⟩,⟨(R u112 Z2473 112),Z7518,(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3498⟩,⟨⟨Z1337,Z5107,Z1337,Z1337⟩,⟨Z2015,(R (R Z6872 u4 4) u68 68),Z2015,Z2015⟩,⟨(R u113 Z2719 113),(R (R Z7666 u21 21) u85 85),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3682⟩⟩⟩,⟨⟨⟨⟨(R u1 Z195 1),Z3733,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1375,Z5168,Z1375,Z1375⟩,⟨(R u48 Z2048 48),Z6960,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2802,Z7697,Z2802,Z2802⟩⟩,⟨⟨Z548,Z3983,Z548,Z548⟩,⟨(R u32 Z1521 32),Z5378,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2219,Z7127,Z2219,Z2219⟩,(R Z3048 u121 121)⟩,⟨⟨(R Z906 u50 50),Z4709,(R Z906 u50 50),(R Z906 u50 50)⟩,⟨Z1752,Z5827,Z1752,Z1752⟩,⟨(R u48 Z2349 48),Z7394,(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3320⟩,⟨⟨(R Z1198 u85 85),Z4951,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨Z1925,(R (R Z6809 u4 4) u68 68),Z1925,Z1925⟩,⟨(R u113 Z2558 113),(R (R Z7575 u21 21) u85 85),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3560⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z3774,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨Z1407,Z5202,Z1407,Z1407⟩,⟨(R (R Z2108 u9 9) u57 57),(R (R Z6981 u21 21) u85 85),(R (R Z2108 u9 9) u57 57),(R (R Z2108 u9 9) u57 57)⟩,⟨Z2838,Z7737,Z2838,Z2838⟩⟩,⟨⟨Z634,Z4227,Z634,Z634⟩,⟨(R u96 Z1561 96),Z5417,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2243 48),Z7160,(R u48 Z2243 48),(R u48 Z2243 48)⟩,Z3105⟩,⟨⟨(R u67 Z979 67),Z4762,(R u67 Z979 67),(R u67 Z979 67)⟩,⟨Z1808,(R (R Z6718 u4 4) u68 68),Z1808,Z1808⟩,⟨(R u112 Z2389 112),(R (R Z7432 u21 21) u85 85),(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3385⟩,⟨⟨(R u96 Z1241 96),Z5019,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z1963,(R (R (R (R Z6828 u4 4) u21 21) u68 68) u85 85),Z1963,Z1963⟩,⟨Z2648,(R (R Z7634 u21 21) u85 85),Z2648,Z2648⟩,Z3618⟩⟩,⟨⟨⟨(R Z350 u69 69),Z3842,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨(R u96 Z1440 96),Z5270,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R Z2162 u10 10),Z7062,(R Z2162 u10 10),(R Z2162 u10 10)⟩,⟨Z2965,Z7785,Z2965,Z2965⟩⟩,⟨⟨(R (R Z694 u10 10) u16 16),Z4391,(R (R Z694 u10 10) u16 16),(R (R Z694 u10 10) u16 16)⟩,⟨(R u96 Z1602 96),Z5568,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2287 112),(R (R Z7320 u21 21) u85 85),(R u112 Z2287 112),(R u112 Z2287 112)⟩,(R Z3156 u121 121)⟩,⟨⟨Z1030,Z4861,Z1030,Z1030⟩,⟨Z1847,(R (R Z6744 u4 4) u68 68),Z1847,Z1847⟩,⟨(R u112 Z2433 112),(R (R Z7502 u21 21) u85 85),(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3447⟩,⟨⟨(R (R (R Z1306 u73 73) u81 81) u121 121),Z5066,(R (R (R Z1306 u73 73) u81 81) u121 121),(R (R (R Z1306 u73 73) u81 81) u121 121)⟩,⟨Z1996,(R (R Z6852 u4 4) u68 68),Z1996,Z1996⟩,⟨Z2677,(R (R Z7652 u21 21) u85 85),Z2677,Z2677⟩,Z3658⟩⟩,⟨⟨⟨(R u74 (R (R Z507 u66 66) u73 73) 74),Z3871,(R u74 (R (R Z507 u66 66) u73 73) 74),(R u74 (R (R Z507 u66 66) u73 73) 74)⟩,⟨Z1485,Z5312,Z1485,Z1485⟩,⟨Z2189,Z7105,Z2189,Z2189⟩,Z3005⟩,⟨⟨Z762,Z4563,Z762,Z762⟩,⟨(R u96 Z1652 96),Z5691,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨Z2329,Z7352,Z2329,Z2329⟩,(R Z3235 u64 64)⟩,⟨⟨(R u118 Z1141 118),Z4914,(R u118 Z1141 118),(R u118 Z1141 118)⟩,⟨Z1885,(R (R Z6782 u4 4) u68 68),Z1885,Z1885⟩,⟨(R u112 Z2481 112),Z7531,(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3505⟩,⟨⟨(R u74 Z1341 74),Z5114,(R u74 Z1341 74),(R u74 Z1341 74)⟩,⟨Z2019,(R (R Z6883 u4 4) u68 68),Z2019,Z2019⟩,⟨(R u118 Z2774 118),(R (R Z7671 u21 21) u85 85),(R u118 Z2774 118),(R u118 Z2774 118)⟩,Z3697⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28406 ok28406)
