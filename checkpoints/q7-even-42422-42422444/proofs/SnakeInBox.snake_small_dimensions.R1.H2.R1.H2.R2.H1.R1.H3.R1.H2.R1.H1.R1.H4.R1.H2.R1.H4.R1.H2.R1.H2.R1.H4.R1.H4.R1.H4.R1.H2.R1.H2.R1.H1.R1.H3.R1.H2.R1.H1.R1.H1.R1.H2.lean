import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1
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
private def s32589 : Store4 := (node (node (node (node (node (node (lf 1138823) (lf 3375485) (lf 1138823) (lf 1138823)) (node (lf 1342130966965354539) (lf 270358) (lf 1342130966965354539) (lf 1342130966965354539)) (node (lf 121509793849485) (lf 1098968476816801814) (lf 121509793849485) (lf 121509793849485)) (lf 68727329415253)) (node (node (lf 1215997190170869775) (lf 1080953531370700830) (lf 1215997190170869775) (lf 1215997190170869775)) (node (lf 1098981675520925844) (lf 738665112659066888) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 14832804037) (lf 1125990074983727140) (lf 14832804037) (lf 14832804037)) (lf 68727329366077)) (node (node (lf 3691241495) (lf 954865386523361338) (lf 3691241495) (lf 3691241495)) (node (lf 8389107765) (lf 738667311950757900) (lf 8389107765) (lf 8389107765)) (node (lf 14698504347) (lf 7248609322) (lf 14698504347) (lf 14698504347)) (lf 3490077)) (node (node (lf 855771900802187406) (lf 7379454321087469649950) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 1468220762757857351) (lf 78072573673486) (lf 1468220762757857351) (lf 1468220762757857351)) (lf 1876131) (lf 3195211))) (node (node (node (lf 1188989886728896521) (lf 837759150552727568) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 96768634421388) (lf 13288128545) (lf 96768634421388) (lf 96768634421388)) (node (lf 14027448519) (lf 16778215446) (lf 14027448519) (lf 14027448519)) (lf 1135043461982617780)) (node (node (lf 1187857) (lf 783720904101576748) (lf 1187857) (lf 1187857)) (node (lf 135252682408119) (lf 107761266884616) (lf 135252682408119) (lf 135252682408119)) (node (lf 12617996333166656798742) (lf 9224281854147646013476) (lf 12617996333166656798742) (lf 12617996333166656798742)) (lf 2023647)) (node (node (lf 2080612379) (lf 1135019267223158860) (lf 2080612379) (lf 2080612379)) (node (lf 4228341815) (lf 107761535320076) (lf 4228341815) (lf 4228341815)) (node (lf 14832853197) (lf 13288407110) (lf 14832853197) (lf 14832853197)) (lf 3260711)) (node (node (lf 29140078370853) (lf 7822347321140702724136) (lf 29140078370853) (lf 29140078370853)) (node (lf 44535120437257) (lf 78072574181390) (lf 44535120437257) (lf 44535120437257)) (lf 62129453998121) (lf 3539291))) (node (node (node (lf 10403029131) (lf 918823944382414872) (lf 10403029131) (lf 10403029131)) (node (lf 1450033) (lf 630578721601978376) (lf 1450033) (lf 1450033)) (node (lf 7583965263) (lf 9076545766473557393434) (lf 7583965263) (lf 7583965263)) (lf 16577650871)) (node (node (lf 7674566190327676371080) (lf 900815593925050414) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 12416639145) (lf 9224281838754483224584) (lf 12416639145) (lf 12416639145)) (node (lf 5973385241) (lf 135251071254566) (lf 5973385241) (lf 5973385241)) (lf 3178761)) (node (node (lf 981886983952629915) (lf 6346391609265000529936) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 1056825) (lf 1098955282677858316) (lf 1056825) (lf 1056825)) (node (lf 6375989279) (lf 16778215532) (lf 6375989279) (lf 6375989279)) (lf 3277113)) (node (node (lf 100617059377319) (lf 8043618180232095678508) (lf 100617059377319) (lf 100617059377319)) (node (lf 972891882211819656) (lf 9002749779680795328532) (lf 972891882211819656) (lf 972891882211819656)) (lf 68726792478797) (lf 3211625))) (node (node (node (lf 112710479093899) (lf 963859940924637212) (lf 112710479093899) (lf 112710479093899)) (node (lf 16174686381) (lf 81372987424776) (lf 16174686381) (lf 16174686381)) (node (lf 16174948497) (lf 1125984577426128922) (lf 16174948497) (lf 16174948497)) (lf 2056315)) (node (node (lf 46732801155093) (lf 981883685752750132) (lf 46732801155093) (lf 46732801155093)) (node (lf 11584834534455803985946) (lf 9224038646573628030988) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 67626206978123) (lf 852010) (lf 67626206978123) (lf 67626206978123)) (lf 3440913)) (node (node (lf 103914386137229) (lf 6641602569237720039448) (lf 103914386137229) (lf 103914386137229)) (node (lf 1459212463857270853) (lf 6125057700878335901710) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 1827037) (lf 1107996566927245386) (lf 1827037) (lf 1827037)) (lf 3195205)) (node (node (lf 57727112224777) (lf 7896107285733515526202) (lf 57727112224777) (lf 57727112224777)) (node (lf 1053955576194228362) (lf 7305793440084505690132) (lf 1053955576194228362) (lf 1053955576194228362)) (lf 1695919) (lf 3178869)))) (node (node (node (node (lf 9597689991) (lf 3473789) (lf 9597689991) (lf 9597689991)) (node (lf 59926672416811) (lf 10335821850) (lf 59926672416811) (lf 59926672416811)) (node (lf 936861435992506508) (lf 91266713174038) (lf 936861435992506508) (lf 936861435992506508)) (lf 68727329169461)) (node (node (lf 87420906365063) (lf 810740302842593320) (lf 87420906365063) (lf 87420906365063)) (node (lf 1499191) (lf 7231871349203642138632) (lf 1499191) (lf 1499191)) (node (lf 14295802005) (lf 11006705700) (lf 14295802005) (lf 14295802005)) (lf 139105067245789)) (node (node (lf 13745439023113) (lf 1116994973108994106) (lf 13745439023113) (lf 13745439023113)) (node (lf 12685107381) (lf 91268860657676) (lf 12685107381) (lf 12685107381)) (node (lf 1810525) (lf 137447141638186) (lf 1810525) (lf 1810525)) (lf 3440927)) (node (node (lf 999903581619609742) (lf 7527046288075924013086) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 118211393167559) (lf 9530310670) (lf 118211393167559) (lf 118211393167559)) (lf 16443547813) (lf 3457357))) (node (node (node (lf 110510650499207) (lf 963859940119330832) (lf 110510650499207) (lf 110510650499207)) (node (lf 26941189349391) (lf 852001) (lf 26941189349391) (lf 26941189349391)) (node (lf 13893198023) (lf 1107994367903711254) (lf 13893198023) (lf 13893198023)) (lf 66528440377399)) (node (node (lf 44531361882121) (lf 900814494413422636) (lf 44531361882121) (lf 44531361882121)) (node (lf 3825655861) (lf 9127690248) (lf 3825655861) (lf 3825655861)) (node (lf 14967038151) (lf 882796790993469478) (lf 14967038151) (lf 14967038151)) (lf 1056893)) (node (node (lf 6107144219) (lf 1135023665269669972) (lf 6107144219) (lf 6107144219)) (node (lf 4228309023) (lf 9396125708) (lf 4228309023) (lf 4228309023)) (node (lf 16980353237) (lf 137452242026566) (lf 16980353237) (lf 16980353237)) (lf 3162411)) (node (node (lf 99517413531813) (lf 6862999537914772619308) (lf 99517413531813) (lf 99517413531813)) (node (lf 99135754527527676485877768) (lf 882786895388655636) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 13282160193960348811304) (lf 3440993))) (node (node (node (lf 13624369291) (lf 1116982327987077144) (lf 13624369291) (lf 13624369291)) (node (lf 7583703087) (lf 639585915353808904) (lf 7583703087) (lf 7583703087)) (node (lf 7583965257) (lf 1125984577425588250) (lf 7583965257) (lf 7583965257)) (lf 113643749955258445950943320)) (node (node (lf 188437) (lf 963865988708352046) (lf 188437) (lf 188437)) (node (lf 12416622745) (lf 6124958620587021942796) (lf 12416622745) (lf 12416622745)) (node (lf 14564384981) (lf 882796793678037030) (lf 14564384981) (lf 14564384981)) (lf 3178765)) (node (node (lf 15944730714125) (lf 6862963493724590800912) (lf 15944730714125) (lf 15944730714125)) (node (lf 1564857) (lf 6124985643284297842702) (lf 1564857) (lf 1564857)) (node (lf 14967070879) (lf 891820485338775620) (lf 14967070879) (lf 14967070879)) (lf 3473723)) (node (node (lf 819747502366670982) (lf 8855337969871575646252) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 58829174317131) (lf 747678908983590932) (lf 58829174317131) (lf 58829174317131)) (lf 68727060930605) (lf 3309933))) (node (node (node (lf 112711552868493) (lf 756694358199435294) (lf 112711552868493) (lf 112711552868493)) (node (lf 1482805) (lf 738665108095549448) (lf 1482805) (lf 1482805)) (node (lf 1753300) (lf 7231871364596804927524) (lf 1753300) (lf 1753300)) (lf 67627683373115)) (node (node (lf 117110136316053) (lf 837769597188259894) (lf 117110136316053) (lf 117110136316053)) (node (lf 104466222637210) (lf 6125012663782550487052) (lf 104466222637210) (lf 104466222637210)) (node (lf 12765696389844770185242) (lf 16778215466) (lf 12765696389844770185242) (lf 12765696389844770185242)) (lf 3358995)) (node (node (lf 8117288054694580748428) (lf 6346391615862070296604) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 117111747322053) (lf 7305649321597894688782) (lf 117111747322053) (lf 117111747322053)) (lf 1810649) (lf 3342661)) (node (node (lf 101716168335525) (lf 666609719321985036) (lf 101716168335525) (lf 101716168335525)) (node (lf 59928820162635) (lf 909808495837659156) (lf 59928820162635) (lf 59928820162635)) (lf 13577380161132188991536) (lf 3252619)))) (node (node (node (node (lf 13355835527) (lf 734170311808974864) (lf 13355835527) (lf 13355835527)) (node (lf 59927477723179) (lf 91266444738593) (lf 59927477723179) (lf 59927477723179)) (node (lf 1695823) (lf 137447141097494) (lf 1695823) (lf 1695823)) (lf 13724936101522781667380)) (node (node (lf 113810124955783) (lf 918826693899681832) (lf 113810124955783) (lf 113810124955783)) (node (lf 65425170161703) (lf 9002758780282980319240) (lf 65425170161703) (lf 65425170161703)) (node (lf 134705007206597) (lf 137449960325156) (lf 134705007206597) (lf 134705007206597)) (lf 139105000128700)) (node (node (lf 101715094446217) (lf 1080973872671359048) (lf 101715094446217) (lf 101715094446217)) (node (lf 12685058221) (lf 747674511205515276) (lf 12685058221) (lf 12685058221)) (node (lf 6241869853) (lf 108864805060676) (lf 6241869853) (lf 6241869853)) (lf 3178789)) (node (node (lf 270353) (lf 7379535385880762466334) (lf 270353) (lf 270353)) (node (lf 117661167575174) (lf 137448483930126) (lf 117661167575174) (lf 117661167575174)) (lf 7047274567) (lf 3539279))) (node (node (node (lf 110512261177481) (lf 734173610880778264) (lf 110512261177481) (lf 110512261177481)) (node (lf 34637770743823) (lf 107762944901188) (lf 34637770743823) (lf 34637770743823)) (node (lf 14966972615) (lf 7231862351899992031258) (lf 14966972615) (lf 14966972615)) (lf 13798705064518622167126)) (node (node (lf 82209907429036952849072136) (lf 963864889196724268) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 3825639465) (lf 7305793433487435923464) (lf 3825639465) (lf 3825639465)) (node (lf 1108007568621101254) (lf 91266713206822) (lf 1108007568621101254) (lf 1108007568621101254)) (lf 3219847)) (node (node (lf 50031738740763) (lf 1135024764781297750) (lf 50031738740763) (lf 50031738740763)) (node (lf 12819325087) (lf 882782499758440460) (lf 12819325087) (lf 12819325087)) (node (lf 16980353181) (lf 135253487173706) (lf 16980353181) (lf 16980353181)) (lf 3309867)) (node (node (lf 1026915284316102818) (lf 7822230229749414133804) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 110514274869385) (lf 7231817312605183361044) (lf 110514274869385) (lf 110514274869385)) (lf 7315742795) (lf 3539297))) (node (node (node (lf 42333143965709) (lf 774708756574732316) (lf 42333143965709) (lf 42333143965709)) (node (lf 3288670225) (lf 78074452492296) (lf 3288670225) (lf 3288670225)) (node (lf 14027448521) (lf 10335617050) (lf 14027448521) (lf 14027448521)) (lf 136905775554777)) (node (node (lf 1220629) (lf 1135002774548742190) (lf 1220629) (lf 1220629)) (node (lf 16711622809) (lf 639588119879991308) (lf 16711622809) (lf 16711622809)) (node (lf 14564368585) (lf 909818391442309158) (lf 14564368585) (lf 14564368585)) (lf 3293453)) (node (node (lf 85837127663781805736280084) (lf 8043555114444149587984) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1548465) (lf 747675606019391502) (lf 1548465) (lf 1548465)) (node (lf 1827023) (lf 1126007667170312260) (lf 1827023) (lf 1827023)) (lf 3375425)) (node (node (lf 31338833174565) (lf 9298113870836938735660) (lf 31338833174565) (lf 31338833174565)) (node (lf 1486246157188972619) (lf 107762072190996) (lf 1486246157188972619) (lf 1486246157188972619)) (lf 13429788193594314407980) (lf 3408241))) (node (node (node (lf 918828891648401546) (lf 819744752982736926) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 11363716799950966136852) (lf 891787497707847688) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 64327672045637) (lf 11006197796) (lf 64327672045637) (lf 64327672045637)) (lf 16980599003)) (node (node (lf 954862087519273109) (lf 954863187500105782) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 137451705688218) (lf 693631315676971020) (lf 137451705688218) (lf 137451705688218)) (node (lf 14832853147) (lf 1126007667169984554) (lf 14832853147) (lf 14832853147)) (lf 3424537)) (node (node (lf 1302559) (lf 8043492070646436053020) (lf 1302559) (lf 1302559)) (node (lf 116561924391109) (lf 91268994875406) (lf 116561924391109) (lf 116561924391109)) (lf 1777825) (lf 3260743)) (node (node (lf 6789194545579406164104) (lf 9396297740) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 59928551710733) (lf 747682203089190934) (lf 59928551710733) (lf 59928551710733)) (lf 16174948529) (lf 3449251)))) (node (node (node (node (lf 22541666230281) (lf 774708755769425936) (lf 22541666230281) (lf 22541666230281)) (node (lf 97318390243469) (lf 1318954) (lf 97318390243469) (lf 97318390243469)) (node (lf 12322848423588720623630) (lf 851990) (lf 12322848423588720623630) (lf 12322848423588720623630)) (lf 139104664461525)) (node (node (lf 7600842263877932630150) (lf 981877088682983464) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 135802102669479) (lf 909801896485928968) (lf 135802102669479) (lf 135802102669479)) (node (lf 1761367) (lf 7453376408669798318116) (lf 1761367) (lf 1761367)) (lf 2056439)) (node (node (lf 972878685320454292) (lf 954875282128011340) (lf 972878685320454292) (lf 972878685320454292)) (node (lf 16980091053) (lf 909804095509184524) (lf 16980091053) (lf 16980091053)) (node (lf 8389369933) (lf 134153572876356) (lf 8389369933) (lf 8389369933)) (lf 3309861)) (node (node (lf 1319057) (lf 8855211866882985787432) (lf 1319057) (lf 1319057)) (node (lf 48933166964805) (lf 9076680867865308987406) (lf 48933166964805) (lf 48933166964805)) (lf 6912794663) (lf 3539285))) (node (node (node (lf 900812294115631238) (lf 810737553325326360) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 11879702671) (lf 6051162634893771505672) (lf 11879702671) (lf 11879702671)) (node (lf 8191291231262545068174) (lf 747682203357724698) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 13798700558169410289718)) (node (node (lf 114908697059465) (lf 1135001675037114412) (lf 114908697059465) (lf 114908697059465)) (node (lf 8120639529) (lf 891787500258377736) (lf 8120639529) (lf 8120639529)) (node (lf 8120901719) (lf 111061815083046) (lf 8120901719) (lf 8120901719)) (lf 3449251)) (node (node (lf 120407060603019) (lf 1135039058432458864) (lf 120407060603019) (lf 120407060603019)) (node (lf 1564855) (lf 9002902897670079692812) (lf 1564855) (lf 1564855)) (node (lf 6376087631) (lf 16509747304) (lf 6376087631) (lf 6376087631)) (lf 3391797)) (node (node (lf 30239724216359) (lf 9150395803058917769260) (lf 30239724216359) (lf 30239724216359)) (node (lf 972891882211819716) (lf 738671705568083988) (lf 972891882211819716) (lf 972891882211819716)) (lf 7181262891) (lf 3260771))) (node (node (node (lf 1207006483456327693) (lf 837759151358033948) (lf 1207006483456327693) (lf 1207006483456327693)) (node (lf 11879702697) (lf 639585921125171208) (lf 11879702697) (lf 11879702697)) (node (lf 16174948557) (lf 137449289236506) (lf 16174948557) (lf 16174948557)) (lf 136905708437720)) (node (node (lf 5704491029) (lf 918833290969448500) (lf 5704491029) (lf 5704491029)) (node (lf 67624059232299) (lf 6124985642184786214924) (lf 67624059232299) (lf 67624059232299)) (node (lf 14564270233) (lf 1125991174495895590) (lf 14564270233) (lf 14564270233)) (lf 3293455)) (node (node (lf 103914386186389) (lf 6198817661073102192664) (lf 103914386186389) (lf 103914386186389)) (node (lf 1450145) (lf 6051225688587089690638) (lf 1450145) (lf 1450145)) (node (lf 761937) (lf 1098987168515031110) (lf 761937) (lf 761937)) (lf 3506497)) (node (node (lf 26940786647049) (lf 8043618184630142189620) (lf 26940786647049) (lf 26940786647049)) (node (lf 129207314800843) (lf 9932996628) (lf 129207314800843) (lf 129207314800843)) (lf 1974447) (lf 3506545))) (node (node (node (lf 25840603766799) (lf 927831144039825438) (lf 25840603766799) (lf 25840603766799)) (node (lf 134702859460757) (lf 738665108498317320) (lf 134702859460757) (lf 134702859460757)) (node (lf 102762974726248130400518164) (lf 90166933143588) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 1135045110511911098)) (node (node (lf 5838675991) (lf 1116992774085738550) (lf 5838675991) (lf 5838675991)) (node (lf 4094124061) (lf 7231862344203410636812) (lf 4094124061) (lf 4094124061)) (node (lf 16846151899) (lf 1126008766681628714) (lf 16846151899) (lf 16846151899)) (lf 3375389)) (node (node (lf 86441664369572614550798350) (lf 8043591149838238384156) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 1630279) (lf 9076545759876487626766) (lf 1630279) (lf 1630279)) (lf 942183) (lf 3457353)) (node (node (lf 828759099802173576) (lf 9529729038) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 114912724082885) (lf 11006148630) (lf 114912724082885) (lf 114912724082885)) (lf 8255365235) (lf 3187075))))) (node (node (node (node (node (lf 1335431) (lf 3391869) (lf 1335431) (lf 1335431)) (node (lf 1342130966965370923) (lf 1318934) (lf 1342130966965370923) (lf 1342130966965370923)) (node (lf 114912724033677) (lf 91262283989014) (lf 114912724033677) (lf 114912724033677)) (lf 68727597867093)) (node (node (lf 1216014782356914191) (lf 1116982328389730334) (lf 1216014782356914191) (lf 1216014782356914191)) (node (lf 1098979476296204436) (lf 9002749773083725561864) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 16443482325) (lf 107763145932836) (lf 16443482325) (lf 16443482325)) (lf 114852675792889672658288700)) (node (node (lf 5838725143) (lf 963872585778118714) (lf 5838725143) (lf 5838725143)) (node (lf 4094009373) (lf 9002749775282748817420) (lf 4094009373) (lf 4094009373)) (node (lf 16846119067) (lf 134148204068906) (lf 16846119067) (lf 16846119067)) (lf 3522845)) (node (node (lf 999887088878043278) (lf 7895963155152276619294) (lf 999887088878043278) (lf 999887088878043278)) (node (lf 1468229558850879559) (lf 107761669537806) (lf 1468229558850879559) (lf 1468229558850879559)) (lf 1925283) (lf 3244363))) (node (node (node (lf 1188989886728962057) (lf 900809545336029200) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 103365905588364) (lf 13288611910) (lf 103365905588364) (lf 103365905588364)) (node (lf 114912858267791) (lf 891820483057057814) (lf 114912858267791) (lf 114912858267791)) (lf 1117027413064843444)) (node (node (lf 9346855575561) (lf 810742501865848876) (lf 9346855575561) (lf 9346855575561)) (node (lf 135252279746726) (lf 108860778528776) (lf 135252279746726) (lf 135252279746726)) (node (lf 14564384967) (lf 90167202086948) (lf 14564384967) (lf 14564384967)) (lf 2023615)) (node (node (lf 32437673631771) (lf 954876381639639118) (lf 32437673631771) (lf 32437673631771)) (node (lf 4228341807) (lf 108861046964236) (lf 4228341807) (lf 4228341807)) (node (lf 16980353243) (lf 13288439878) (lf 16980353243) (lf 16980353243)) (lf 3309863)) (node (node (lf 160531650773029) (lf 9298275998224501112872) (lf 160531650773029) (lf 160531650773029)) (node (lf 48933166948361) (lf 1107963581578412046) (lf 48933166948361) (lf 48933166948361)) (lf 66527500509225) (lf 3318163))) (node (node (node (lf 13624254603) (lf 927831143637172248) (lf 13624254603) (lf 13624254603)) (node (lf 3288719405) (lf 630578721870413832) (lf 3288719405) (lf 3288719405)) (node (lf 5436465169) (lf 10335109146) (lf 5436465169) (lf 5436465169)) (lf 136356019486902)) (node (node (lf 7674638256168252850316) (lf 918829992434565166) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 12416639129) (lf 74774039298056) (lf 12416639129) (lf 12416639129)) (node (lf 8120901705) (lf 137450094542886) (lf 8120901705) (lf 8120901705)) (lf 3211529)) (node (node (lf 981886983818403978) (lf 7526983229984559317008) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 1056817) (lf 1107962482066817036) (lf 1056817) (lf 1056817)) (node (lf 14967070935) (lf 135256305746036) (lf 14967070935) (lf 14967070935)) (lf 3309881)) (node (node (lf 100616656707719) (lf 8855274919476792344620) (lf 100616656707719) (lf 100616656707719)) (node (lf 972891882211803272) (lf 747678904822841364) (lf 972891882211803272) (lf 972891882211803272)) (lf 68726792478765) (lf 3309929))) (node (node (node (lf 112711552835723) (lf 981874339434151964) (lf 112711552835723) (lf 112711552835723)) (node (lf 11879653521) (lf 7231790284410349322248) (lf 11879653521) (lf 11879653521)) (node (lf 8855378520966094717072) (lf 9224470999834437779482) (lf 8855378520966094717072) (lf 8855378520966094717072)) (lf 68727732068443)) (node (node (lf 46732801187861) (lf 1080962877555081268) (lf 46732801187861) (lf 46732801187861)) (node (lf 11585104751533025091610) (lf 738667307118805004) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 67626341195851) (lf 884778) (lf 67626341195851) (lf 67626341195851)) (lf 3457297)) (node (node (lf 121506572181645) (lf 7527046284777389129752) (lf 121506572181645) (lf 121506572181645)) (node (lf 178125984563269) (lf 738668407033200654) (lf 178125984563269) (lf 178125984563269)) (node (lf 1827033) (lf 1126010965705195594) (lf 1827033) (lf 1827033)) (lf 3227973)) (node (node (lf 89464347790445215167578120) (lf 8855355991966666555450) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (node (lf 1053962173263995018) (lf 882786897804951572) (lf 1053962173263995018) (lf 1053962173263995018)) (lf 131957100495022) (lf 3277173)))) (node (node (node (node (lf 11208302727) (lf 3506557) (lf 11208302727) (lf 11208302727)) (node (lf 33538124898341) (lf 891797397272313882) (lf 33538124898341) (lf 33538124898341)) (node (lf 990906280989769868) (lf 344086) (lf 990906280989769868) (lf 990906280989769868)) (lf 13724936103172250681428)) (node (node (lf 96217938927759) (lf 819747502097350696) (lf 96217938927759) (lf 96217938927759)) (node (lf 31339772698647) (lf 7305658325498614562824) (lf 31339772698647) (lf 31339772698647)) (node (lf 16443416725) (lf 11006738468) (lf 16443416725) (lf 16443416725)) (lf 139105067049149)) (node (node (lf 84628054252200188107210772) (lf 1135009371618508858) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 12685107373) (lf 7231871351402665394188) (lf 12685107373) (lf 12685107373)) (node (lf 6241869909) (lf 1108019656671526954) (lf 6241869909) (lf 6241869909)) (lf 3473695)) (node (node (lf 270367) (lf 8043555122140730982430) (lf 270367) (lf 270367)) (node (lf 118211393151111) (lf 9530343438) (lf 118211393151111) (lf 118211393151111)) (lf 15369543845) (lf 3539277))) (node (node (node (lf 110511187370119) (lf 981874338628845584) (lf 110511187370119) (lf 110511187370119)) (node (lf 26941189316623) (lf 16375881844) (lf 26941189316623) (lf 26941189316623)) (node (lf 113813078204559) (lf 135247849914390) (lf 113813078204559) (lf 113813078204559)) (lf 66528440279127)) (node (node (lf 82208726765350394861289480) (lf 918828892922937388) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 3825655849) (lf 134149546344456) (lf 3825655849) (lf 3825655849)) (node (lf 16577716439) (lf 891803990382428198) (lf 16577716439) (lf 16577716439)) (lf 1056889)) (node (node (lf 50031738724379) (lf 981902377450422358) (lf 50031738724379) (lf 50031738724379)) (node (lf 4228243487) (lf 134149814779916) (lf 4228243487) (lf 4228243487)) (node (lf 14832803997) (lf 13556842570) (lf 14832803997) (lf 14832803997)) (lf 3195179)) (node (node (lf 125905692598437) (lf 7379508371979579588652) (lf 125905692598437) (lf 125905692598437)) (node (lf 99135754527527676485861384) (lf 6051225691885624573972) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 13282196222757367775272) (lf 3473761))) (node (node (node (lf 909811796654784651) (lf 1134996726496591896) (lf 909811796654784651) (lf 909811796654784651)) (node (lf 3288703017) (lf 6051171642093026263048) (lf 3288703017) (lf 3288703017)) (node (lf 5436416017) (lf 107762474844186) (lf 5436416017) (lf 5436416017)) (lf 113643749955258445950812216)) (node (node (lf 221205) (lf 981880387217866798) (lf 221205) (lf 221205)) (node (lf 16711622837) (lf 639588115719241740) (lf 16711622837) (lf 16711622837)) (node (lf 14564384969) (lf 9002893904764476096550) (lf 14564384969) (lf 14564384969)) (lf 3195149)) (node (node (lf 33537051025421) (lf 7379472327789397770256) (lf 33537051025421) (lf 33537051025421)) (node (lf 1564849) (lf 81373390077966) (lf 1564849) (lf 1564849)) (node (lf 14967038159) (lf 9076689904751377694788) (lf 14967038159) (lf 14967038159)) (lf 3506491)) (node (node (lf 819750800901554310) (lf 9150485875051465343020) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1486237360290627659) (lf 747678909252026388) (lf 1486237360290627659) (lf 1486237360290627659)) (lf 62129722466349) (lf 3342701))) (node (node (node (lf 112711552966797) (lf 774708756708950046) (lf 112711552966797) (lf 112711552966797)) (node (lf 64325524299813) (lf 747672307484508168) (lf 64325524299813) (lf 64325524299813)) (node (lf 1786068) (lf 7305658340891777351716) (lf 1786068) (lf 1786068)) (lf 13946297033705831350362)) (node (node (lf 117110136348821) (lf 900819991971561526) (lf 117110136348821) (lf 117110136348821)) (node (lf 137451705696443) (lf 693631311247785996) (lf 137451705696443) (lf 137451705696443)) (node (lf 104576584825608357357895706) (lf 909834881834975274) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3522835)) (node (node (lf 8117414157133615939732) (lf 6641539521041959993372) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 125907840344261) (lf 738668411193950222) (lf 125907840344261) (lf 125907840344261)) (lf 1810641) (lf 3162439)) (node (node (lf 92919941079177) (lf 738678858970333196) (lf 92919941079177) (lf 92919941079177)) (node (lf 59928551710789) (lf 1098959680724336660) (lf 59928551710789) (lf 59928551710789)) (lf 13577380161132188794928) (lf 3277175)))) (node (node (node (node (lf 13356032135) (lf 734172510832263184) (lf 13356032135) (lf 13356032135)) (node (lf 59926403964941) (lf 91270270484518) (lf 59926403964941) (lf 59926403964941)) (node (lf 44535523139655) (lf 13153894422) (lf 44535523139655) (lf 44535523139655)) (lf 139104933028053)) (node (node (lf 113811198828687) (lf 927833893154439208) (lf 113811198828687) (lf 113811198828687)) (node (lf 65424633159703) (lf 9127149576) (lf 65424633159703) (lf 65424633159703)) (node (lf 121510330671253) (lf 7305793448880598712356) (lf 121510330671253) (lf 121510330671253)) (lf 1139548161054572732)) (node (node (lf 119307280490633) (lf 1117002669690388552) (lf 119307280490633) (lf 119307280490633)) (node (lf 12685058205) (lf 9395585036) (lf 12685058205) (lf 12685058205)) (node (lf 6241820749) (lf 111063828348996) (lf 6241820749) (lf 6241820749)) (lf 3195173)) (node (node (lf 1319071) (lf 8043618172535514284062) (lf 1319071) (lf 1319071)) (node (lf 117661570228358) (lf 882783599270068238) (lf 117661570228358) (lf 117661570228358)) (lf 7047274535) (lf 3391829))) (node (node (node (lf 110512261243017) (lf 756694357796782104) (lf 110512261243017) (lf 110512261243017)) (node (lf 34637770711055) (lf 108862456528966) (lf 34637770711055) (lf 34637770711055)) (node (lf 122609439662223) (lf 7305649328194964455450) (lf 122609439662223) (lf 122609439662223)) (lf 13798705064518622167094)) (node (node (lf 82209907429036952849055752) (lf 981879287706239020) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 3825639449) (lf 882780300735184904) (lf 3825639449) (lf 3825639449)) (node (lf 1777753) (lf 1107976775717437478) (lf 1777753) (lf 1777753)) (lf 3252619)) (node (node (lf 6107389979) (lf 1080983768276009050) (lf 6107389979) (lf 6107389979)) (node (lf 1564859) (lf 882782500026875916) (lf 1564859) (lf 1564859)) (node (lf 9298154428528259072156) (lf 137452510462026) (lf 9298154428528259072156) (lf 9298154428528259072156)) (lf 3326251)) (node (node (lf 1026919682362613922) (lf 7896017206044386557996) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 114912455614601) (lf 693635713455046676) (lf 114912455614601) (lf 114912455614601)) (lf 7315742763) (lf 3162467))) (node (node (node (lf 42334217707533) (lf 783715955829489692) (lf 42334217707533) (lf 42334217707533)) (node (lf 7583703081) (lf 7231763262812585050120) (lf 7583703081) (lf 7583703081)) (node (lf 16174948559) (lf 10335649818) (lf 16174948559) (lf 16174948559)) (lf 136905775554745)) (node (node (lf 1946361877) (lf 819754099167117364) (lf 1946361877) (lf 1946361877)) (node (lf 9150418326558640242840) (lf 639588120148426764) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 16711885013) (lf 91266713714726) (lf 16711885013) (lf 16711885013)) (lf 3326221)) (node (node (lf 85837127663781805736280076) (lf 8855211853688846254096) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1548449) (lf 9529638926) (lf 1548449) (lf 1548449)) (node (lf 14966972575) (lf 909835983359918150) (lf 14966972575) (lf 14966972575)) (lf 3408193)) (node (node (lf 22542605918217) (lf 8855419034664868462636) (lf 22542605918217) (lf 22542605918217)) (node (lf 120410416455883) (lf 108861583835156) (lf 120410416455883) (lf 120410416455883)) (lf 13429734148749316948012) (lf 3441009))) (node (node (node (lf 918828892453707914) (lf 837759151492251678) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 101716973625493) (lf 74773770190856) (lf 101716973625493) (lf 101716973625493)) (node (lf 64327135043605) (lf 882795691481841700) (lf 64327135043605) (lf 64327135043605)) (lf 16980598971)) (node (node (lf 116560313385109) (lf 963870386754863158) (lf 116560313385109) (lf 116560313385109)) (node (lf 1548349) (lf 6125057699778824273932) (lf 1548349) (lf 1548349)) (node (lf 138003542139083) (lf 108858631045162) (lf 138003542139083) (lf 138003542139083)) (lf 3473689)) (node (node (lf 17044242358287) (lf 6641602571436743295004) (lf 17044242358287) (lf 17044242358287)) (node (lf 125358017413317) (lf 7231871352502177021966) (lf 125358017413317) (lf 125358017413317)) (lf 1712289) (lf 3293511)) (node (node (lf 828759099802173604) (lf 882782501436162060) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 59928551661581) (lf 10334978070) (lf 59928551661581) (lf 59928551661581)) (lf 16174940336) (lf 3473785)))) (node (node (node (node (lf 40133852274697) (lf 783715955024183312) (lf 40133852274697) (lf 40133852274697)) (node (lf 103915460010125) (lf 1056810) (lf 103915460010125) (lf 103915460010125)) (node (lf 12322848423588720590862) (lf 884758) (lf 12322848423588720590862) (lf 12322848423588720590862)) (lf 139104664330421)) (node (node (lf 7600842271574581174410) (lf 1080956280485314600) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 135802505322663) (lf 74773770354696) (lf 135802505322663) (lf 135802505322663)) (node (lf 48934106488855) (lf 891802893152731172) (lf 48934106488855) (lf 48934106488855)) (lf 16846348511)) (node (node (lf 972878685320454280) (lf 981896879892283468) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 16980091037) (lf 76973062045708) (lf 16980091037) (lf 16980091037)) (node (lf 6241755165) (lf 135253084520516) (lf 6241755165) (lf 6241755165)) (lf 3326245)) (node (node (lf 1351843) (lf 7896026211044618059816) (lf 1351843) (lf 1351843)) (node (lf 57729259987013) (lf 891790798524825614) (lf 57729259987013) (lf 57729259987013)) (lf 66528037642343) (lf 3424599))) (node (node (node (lf 900812294652502150) (lf 819744752580083736) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 12819226791) (lf 6124949611188743929864) (lf 12819226791) (lf 12819226791)) (node (lf 1712209) (lf 91269800181786) (lf 1712209) (lf 1712209)) (lf 16712130775)) (node (node (lf 114910844559503) (lf 810743601377476654) (lf 114910844559503) (lf 114910844559503)) (node (lf 8120639513) (lf 9002902895471056437256) (lf 8120639513) (lf 8120639513)) (node (lf 5973401625) (lf 11140923430) (lf 5973401625) (lf 5973401625)) (lf 3482023)) (node (node (lf 120409073901723) (lf 1135043456478969976) (lf 120409073901723) (lf 120409073901723)) (node (lf 12819226783) (lf 909804097791148044) (lf 12819226783) (lf 12819226783)) (node (lf 6376087583) (lf 16778215528) (lf 6376087583) (lf 6376087583)) (lf 3424565)) (node (node (lf 1324114368627277863) (lf 9297969755648862617644) (lf 1324114368627277863) (lf 1324114368627277863)) (node (lf 7969930299079227113608) (lf 90169885884436) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 2056427) (lf 3309923))) (node (node (node (lf 1207006484530069517) (lf 900809546141335580) (lf 1207006484530069517) (lf 1207006484530069517)) (node (lf 11879702673) (lf 9002650693891923230728) (lf 11879702673) (lf 11879702673)) (node (lf 14027432081) (lf 891797395594592282) (lf 14027432081) (lf 14027432081)) (lf 1121531563521802424)) (node (node (lf 5704687637) (lf 927840490224205876) (lf 5704687637) (lf 5704687637)) (node (lf 34638576050203) (lf 81373255860236) (lf 34638576050203) (lf 34638576050203)) (node (lf 16711884953) (lf 13153894442) (lf 16711884953) (lf 16711884953)) (lf 3326223)) (node (node (lf 121506572230805) (lf 6715371531134182948888) (lf 121506572230805) (lf 121506572230805)) (node (lf 855787295642878112) (lf 84671925010446) (lf 855787295642878112) (lf 855787295642878112)) (node (lf 729169) (lf 1107994367903989830) (lf 729169) (lf 729169)) (lf 3522881)) (node (node (lf 57727649128485) (lf 7822338320538517733428) (lf 57727649128485) (lf 57727649128485)) (node (lf 120410416439435) (lf 134150351650836) (lf 120410416439435) (lf 120410416439435)) (lf 16174932143) (lf 3539313))) (node (node (node (lf 43432789811215) (lf 954852741804097566) (lf 43432789811215) (lf 43432789811215)) (node (lf 134702322458773) (lf 90169080578056) (lf 134702322458773) (lf 134702322458773)) (node (lf 14564368581) (lf 90167201579044) (lf 14564368581) (lf 14564368581)) (lf 2072701)) (node (node (lf 30238650343447) (lf 900822190994817082) (lf 30238650343447) (lf 30238650343447)) (node (lf 8389107771) (lf 7305649320498383061004) (lf 8389107771) (lf 8389107771)) (node (lf 14967070875) (lf 111057654333482) (lf 14967070875) (lf 14967070875)) (lf 3391773)) (node (node (lf 86441664369572614550765582) (lf 8043618171436002656284) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 47834058006599) (lf 9529802766) (lf 47834058006599) (lf 47834058006599)) (lf 942187) (lf 3490121)) (node (node (lf 828759099802157192) (lf 9530515470) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 114912724082829) (lf 882795691481792534) (lf 114912724082829) (lf 114912724082829)) (lf 1666398940256174195) (lf 3219847))))) (node (node (node (node (node (lf 1335435) (lf 3416479) (lf 1335435) (lf 1335435)) (node (lf 1417261) (lf 1056790) (lf 1417261) (lf 1417261)) (node (lf 121509793800333) (lf 11140382742) (lf 121509793800333) (lf 121509793800333)) (lf 68727597867061)) (node (node (lf 1216014783430656015) (lf 774711505823563816) (lf 1216014783430656015) (lf 1216014783430656015)) (node (lf 1098981675319459988) (lf 747672307753074696) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 14832803989) (lf 108862657576996) (lf 14832803989) (lf 14832803989)) (lf 114852675792889672121417788)) (node (node (lf 47832447049751) (lf 981886984287633466) (lf 47832447049751) (lf 47832447049751)) (node (lf 8389107757) (lf 9224110704167666089996) (lf 8389107757) (lf 8389107757)) (node (lf 138003407790235) (lf 135247849914410) (lf 138003407790235) (lf 138003407790235)) (lf 3359007)) (node (node (lf 999903581619609754) (lf 6641602572536254922782) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 1468229559387750471) (lf 108861181181966) (lf 1468229559387750471) (lf 1468229559387750471)) (lf 15705342114) (lf 3293515))) (node (node (node (lf 84122371432583) (lf 918823943845543952) (lf 84122371432583) (lf 84122371432583)) (node (lf 103365704188044) (lf 13556596769) (lf 103365704188044) (lf 103365704188044)) (node (lf 14027448463) (lf 107759119400982) (lf 14027448463) (lf 14027448463)) (lf 1135041811574325428)) (node (node (lf 26939175854093) (lf 819749701120606252) (lf 26939175854093) (lf 26939175854093)) (node (lf 135252682399910) (lf 111059801817096) (lf 135252682399910) (lf 135252682399910)) (node (lf 16577667287) (lf 1125990074984267812) (lf 16577667287) (lf 16577667287)) (lf 1827007)) (node (node (lf 50029859676187) (lf 963886879429279828) (lf 50029859676187) (lf 50029859676187)) (node (lf 4228341791) (lf 111060070252556) (lf 4228341791) (lf 4228341791)) (node (lf 14832853149) (lf 134153707094086) (lf 14832853149) (lf 14832853149)) (lf 3326247)) (node (node (lf 160532187643941) (lf 6641611587432091074604) (lf 160532187643941) (lf 160532187643941)) (node (lf 57729259970569) (lf 747678904554274836) (lf 57729259970569) (lf 57729259970569)) (lf 13282196226605860044872) (lf 3375457))) (node (node (node (lf 10403045515) (lf 954852741401444376) (lf 10403045515) (lf 10403045515)) (node (lf 3288719401) (lf 9002641686692668473352) (lf 3288719401) (lf 3288719401)) (node (lf 7583965261) (lf 84669375004698) (lf 7583965261) (lf 7583965261)) (lf 2039929)) (node (node (lf 7674638256168252850312) (lf 927837191689322542) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 16711622839) (lf 1125974681821478920) (lf 16711622839) (lf 16711622839)) (node (lf 5973286937) (lf 7305793449980110340134) (lf 5973286937) (lf 5973286937)) (lf 3293449)) (node (node (lf 981886983952621706) (lf 7895918111459421437968) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 96718788214909369626001440) (lf 1125976880844734476) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 14967070927) (lf 137455329034356) (lf 14967070927) (lf 14967070927)) (lf 3359035)) (node (node (lf 819750800968704162) (lf 7896107278036934131756) (lf 819750800968704162) (lf 819750800968704162)) (node (lf 1663051) (lf 91269397528596) (lf 1663051) (lf 1663051)) (lf 59930564993069) (lf 3178861))) (node (node (node (lf 95118293082253) (lf 1080953531236483100) (lf 95118293082253) (lf 95118293082253)) (node (lf 16174686377) (lf 7305577260705321746440) (lf 16174686377) (lf 16174686377)) (node (lf 14698602709) (lf 747687700915863588) (lf 14698602709) (lf 14698602709)) (lf 68727732068411)) (node (node (lf 99516339658901) (lf 1116991674574110772) (lf 99516339658901) (lf 99516339658901)) (node (lf 138001394393243) (lf 9395421196) (lf 138001394393243) (lf 138001394393243)) (node (lf 67626072629275) (lf 16375513130) (lf 67626072629275) (lf 67626072629275)) (lf 3490065)) (node (node (lf 121508719730837) (lf 7822194189957278826520) (lf 121508719730837) (lf 121508719730837)) (node (lf 178126521434181) (lf 90169483231246) (lf 178126521434181) (lf 178126521434181)) (node (lf 1827025) (lf 135247849947240) (lf 1827025) (lf 1827025)) (lf 3260741)) (node (node (lf 89464347826477860678582280) (lf 9298077849736501100602) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 1053962173398212746) (lf 882786898073387028) (lf 1053962173398212746) (lf 1053962173398212746)) (lf 1974385) (lf 3342709)))) (node (node (node (node (lf 13355786375) (lf 3539325) (lf 13355786375) (lf 13355786375)) (node (lf 24741897609229) (lf 90170758856740) (lf 24741897609229) (lf 24741897609229)) (node (lf 990904631520952460) (lf 111055640805398) (lf 990904631520952460) (lf 990904631520952460)) (lf 13724936103172250681396)) (node (node (lf 113810124972175) (lf 837761900606865448) (lf 113810124972175) (lf 113810124972175)) (node (lf 65424767508519) (lf 7453232278088559411208) (lf 65424767508519) (lf 65424767508519)) (node (lf 134704738771141) (lf 134151425392676) (lf 134704738771141) (lf 134704738771141)) (lf 139104664395965)) (node (node (lf 84628054252200188107210760) (lf 918844286085726280) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 12685107357) (lf 7305658327697637818380) (lf 12685107357) (lf 12685107357)) (node (lf 6241869901) (lf 1126034055449444394) (lf 6241869901) (lf 6241869901)) (lf 3490079)) (node (node (lf 270365) (lf 6862999530218191224862) (lf 270365) (lf 270365)) (node (lf 117661570236615) (lf 134149948997646) (lf 117661570236615) (lf 117661570236615)) (lf 134155788124324) (lf 3359055))) (node (node (node (lf 92919001391241) (lf 1134996725959720976) (lf 92919001391241) (lf 92919001391241)) (node (lf 34637770743847) (lf 16778215457) (lf 34637770743847) (lf 34637770743847)) (node (lf 14966972619) (lf 137447141638166) (lf 14966972619) (lf 14966972619)) (lf 66528440148023)) (node (node (lf 82209907356971112272592904) (lf 927836092177694764) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 3825655833) (lf 135249057988616) (lf 3825655833) (lf 3825655833)) (node (lf 16577650887) (lf 909818389160345638) (lf 16577650887) (lf 16577650887)) (lf 1056881)) (node (node (lf 3959676955) (lf 1080981569252753494) (lf 3959676955) (lf 3959676955)) (node (lf 12819325111) (lf 135249326424076) (lf 12819325111) (lf 12819325111)) (node (lf 16980353229) (lf 13556875338) (lf 16980353229) (lf 16980353229)) (lf 3244331)) (node (node (lf 125906229502117) (lf 7527082324569524437036) (lf 125906229502117) (lf 125906229502117)) (node (lf 114912455614661) (lf 6125012668180596998164) (lf 114912455614661) (lf 114912455614661)) (lf 1925227) (lf 3490145))) (node (node (node (lf 1155085) (lf 734173611149213724) (lf 1155085) (lf 1155085)) (node (lf 3288702993) (lf 6124958618387998687240) (lf 3288702993) (lf 3288702993)) (node (lf 7583965201) (lf 108861986488346) (lf 7583965201) (lf 7583965201)) (lf 113643749955258445145505848)) (node (node (lf 221207) (lf 1080959579020197934) (lf 221207) (lf 221207)) (node (lf 12416524441) (lf 78074720927756) (lf 12416524441) (lf 12416524441)) (node (lf 16711885015) (lf 891803992664358950) (lf 16711885015) (lf 16711885015)) (lf 3244301)) (node (node (lf 85835946946058649289785356) (lf 7527046280379342618640) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1564833) (lf 666610817155891214) (lf 1564833) (lf 1564833)) (node (lf 1827031) (lf 909834884116725828) (lf 1827031) (lf 1827031)) (lf 3522875)) (node (node (lf 1384489) (lf 8043708252224643252268) (lf 1384489) (lf 1384489)) (node (lf 1486246156383649867) (lf 9932455956) (lf 1486246156383649867) (lf 1486246156383649867)) (lf 68726792233005) (lf 3285391))) (node (node (node (lf 774704907479523466) (lf 783715955963707422) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 64324987297813) (lf 9126985736) (lf 64324987297813) (lf 64324987297813)) (node (lf 1786070) (lf 747687705076613156) (lf 1786070) (lf 1786070)) (lf 13946297033705831350330)) (node (node (lf 98966516727957) (lf 918834390481076278) (lf 98966516727957) (lf 98966516727957)) (node (lf 1126004373065261210) (lf 84671790792716) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 14832853195) (lf 107759387836458) (lf 14832853195) (lf 14832853195)) (lf 3375385)) (node (node (lf 8117414157133615939724) (lf 6862900449926877265948) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 125908377215173) (lf 738668411462385678) (lf 125908377215173) (lf 125908377215173)) (lf 1810593) (lf 3211591)) (node (node (lf 97318121824393) (lf 9395511308) (lf 97318121824393) (lf 97318121824393)) (node (lf 42336231399437) (lf 1125981278891245588) (lf 42336231399437) (lf 42336231399437)) (lf 13577380161131920359472) (lf 3408249)))) (node (node (node (node (lf 891803995215036551) (lf 734173610343907344) (lf 891803995215036551) (lf 891803995215036551)) (node (lf 59926672416781) (lf 91268123000870) (lf 59926672416781) (lf 59926672416781)) (node (lf 44535523139599) (lf 13288128534) (lf 44535523139599) (lf 44535523139599)) (lf 139104933028021)) (node (node (lf 6420178585566483398790) (lf 954855490918711336) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 11437512784544570728470) (lf 882780298319052808) (lf 11437512784544570728470) (lf 11437512784544570728470)) (node (lf 134705007206549) (lf 882795693897973796) (lf 134705007206549) (lf 134705007206549)) (lf 139104999932092)) (node (node (lf 828750302635262088) (lf 1135017068199903304) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 16980091061) (lf 882782497342308364) (lf 16980091061) (lf 16980091061)) (node (lf 8389369941) (lf 13154189380) (lf 8389369941) (lf 8389369941)) (lf 3227941)) (node (node (lf 1319069) (lf 9297996769550045495326) (lf 1319069) (lf 1319069)) (node (lf 1646665) (lf 882783599538503694) (lf 1646665) (lf 1646665)) (lf 7986798663) (lf 3424597))) (node (node (node (lf 756688309946753158) (lf 774708756306296856) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 11142112670088899641358) (lf 5239505895649074839560) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 13893165199) (lf 738675008532152346) (lf 13893165199) (lf 13893165199)) (lf 13798705064518622036022)) (node (node (lf 79724190736521) (lf 1080958479508570156) (lf 79724190736521) (lf 79724190736521)) (node (lf 8120639541) (lf 882780301003620360) (lf 8120639541) (lf 8120639541)) (node (lf 5973401685) (lf 107763280150566) (lf 5973401685) (lf 5973401685)) (lf 3318163)) (node (node (lf 102815008792731) (lf 1135026963804553306) (lf 102815008792731) (lf 102815008792731)) (node (lf 12819292335) (lf 891789699013197836) (lf 12819292335) (lf 12819292335)) (node (lf 1826911) (lf 884840) (lf 1826911) (lf 1826911)) (lf 3359023)) (node (node (lf 1026919682631049378) (lf 8043591158634331406380) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 114912455598217) (lf 693635713723482132) (lf 114912455598217) (lf 114912455598217)) (lf 8255266891) (lf 3195235))) (node (node (node (lf 42334217805837) (lf 810737553593761820) (lf 42334217805837) (lf 42334217805837)) (node (lf 7583703057) (lf 7453124191697502322696) (lf 7583703057) (lf 7583703057)) (node (lf 14027448465) (lf 134150754304026) (lf 14027448465) (lf 14027448465)) (lf 136905775325369)) (node (node (lf 5704458261) (lf 837768497676632116) (lf 5704458261) (lf 5704458261)) (node (lf 1531963) (lf 5682263784414951669772) (lf 1531963) (lf 1531963)) (node (lf 14564368537) (lf 1107976775717945382) (lf 14564368537) (lf 14564368537)) (lf 3211535)) (node (node (lf 85837127663781805736230924) (lf 9150359758868735950864) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1515697) (lf 882783596853772302) (lf 1515697) (lf 1515697)) (node (lf 1826975) (lf 9076707920249398837318) (lf 1826975) (lf 1826975)) (lf 3440961)) (node (node (lf 57727112241189) (lf 9150666019036560490540) (lf 57727112241189) (lf 57727112241189)) (node (lf 129207314784459) (lf 111060607123476) (lf 129207314784459) (lf 129207314784459)) (lf 13429788191944845393964) (lf 3457393))) (node (node (node (lf 918828892453732493) (lf 900809546275553310) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 134702591025317) (lf 84671522357256) (lf 134702591025317) (lf 134702591025317)) (node (lf 12544200349672429617172) (lf 891802890870800420) (lf 12544200349672429617172) (lf 12544200349672429617172)) (lf 139105067163867)) (node (node (lf 116560313417877) (lf 981884785264377910) (lf 116560313417877) (lf 116560313417877)) (node (lf 4094124085) (lf 738667307521572876) (lf 4094124085) (lf 4094124085)) (node (lf 121510733373595) (lf 108858899480618) (lf 121510733373595) (lf 121510733373595)) (lf 3490073)) (node (node (lf 86440483642843358226989070) (lf 6862963500321660567580) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 125358554284229) (lf 7453232281387094294542) (lf 125358554284229) (lf 125358554284229)) (lf 999920078052524192) (lf 3342663)) (node (node (lf 792726454291169416) (lf 88520082128908) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 100344237589254090412032012) (lf 882790193923571734) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 7986913395) (lf 3506553)))) (node (node (node (node (lf 40134926016521) (lf 810737552788455440) (lf 40134926016521) (lf 40134926016521)) (node (lf 846773498580074636) (lf 108860308766762) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 114912858300615) (lf 16375513110) (lf 114912858300615) (lf 114912858300615)) (lf 1135043461982748884)) (node (node (lf 7600842271574581174406) (lf 1116985077504344104) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 104465954168998) (lf 74774038790152) (lf 104465954168998) (lf 104465954168998)) (node (lf 65427317907527) (lf 891802893421166628) (lf 65427317907527) (lf 65427317907527)) (lf 2056415)) (node (node (lf 7969822190145161560200) (lf 1080976071694614604) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 9298010295745849426076) (lf 1098955282677317644) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 8389369885) (lf 137452107808836) (lf 8389369885) (lf 8389369885)) (lf 3162407)) (node (node (lf 1368227) (lf 7600959370658021179432) (lf 1368227) (lf 1368227)) (node (lf 40136939708425) (lf 9076689875064563744782) (lf 40136939708425) (lf 40136939708425)) (lf 66528037642313) (lf 3359067))) (node (node (node (lf 900812294652559497) (lf 837759151089598488) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 11745419407) (lf 630578717441228808) (lf 11745419407) (lf 11745419407)) (node (lf 5436465229) (lf 7305658335394219212826) (lf 5436465229) (lf 5436465229)) (lf 16712130743)) (node (node (lf 114908697043081) (lf 819750800632234030) (lf 114908697043081) (lf 114908697043081)) (node (lf 94300641405253634983526424) (lf 9076689871766028861448) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 5973385289) (lf 11140956198) (lf 5973385289) (lf 5973385289)) (lf 3514795)) (node (node (lf 837756402579759242) (lf 7526956208386795044880) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 1564847) (lf 76973062553612) (lf 1564847) (lf 1564847)) (node (lf 6376054863) (lf 16375513196) (lf 6376054863) (lf 6376054863)) (lf 3473717)) (node (node (lf 1324114369164148775) (lf 7379535393577343860780) (lf 1324114369164148775) (lf 1324114369164148775)) (node (lf 936859236700815496) (lf 7305649324896429572116) (lf 936859236700815496) (lf 936859236700815496)) (lf 1925323) (lf 3342691))) (node (node (node (lf 1207006484530167821) (lf 918823944650850332) (lf 1207006484530167821) (lf 1207006484530167821)) (node (lf 11879686313) (lf 6051198663690790535176) (lf 11879686313) (lf 11879686313)) (node (lf 16174948553) (lf 1098962979259219994) (lf 16174948553) (lf 16174948553)) (lf 136905708208312)) (node (node (lf 29139004497941) (lf 954862087988478004) (lf 29139004497941) (lf 29139004497941)) (node (lf 67624193450027) (lf 7453151215494289850380) (lf 67624193450027) (lf 67624193450027)) (node (lf 9150562459341049888920) (lf 13288128554) (lf 9150562459341049888920) (lf 9150562459341049888920)) (lf 3375377)) (node (node (lf 103914386186381) (lf 7822176175558769311768) (lf 103914386186381) (lf 103914386186381)) (node (lf 1613893) (lf 7231817309306648477710) (lf 1613893) (lf 1613893)) (node (lf 1056857) (lf 9076897071433748742214) (lf 1056857) (lf 1056857)) (lf 3547567)) (node (node (lf 31338833158153) (lf 8855401024664405458996) (lf 31338833158153) (lf 31338833158153)) (node (lf 1053962173398221003) (lf 135249863294996) (lf 1053962173398221003) (lf 1053962173398221003)) (lf 1925327) (lf 3391859))) (node (node (node (lf 43433863553039) (lf 963859941058854942) (lf 43433863553039) (lf 43433863553039)) (node (lf 846777897163456660) (lf 7231862342004387381256) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 16443449557) (lf 1098968476816850980) (lf 16443449557) (lf 16443449557)) (lf 68727732084845)) (node (node (lf 47830836387863) (lf 918836589504331834) (lf 47830836387863) (lf 47830836387863)) (node (lf 4094074925) (lf 7453223273088327909388) (lf 4094074925) (lf 4094074925)) (node (lf 138003676356811) (lf 111057922768938) (lf 138003676356811) (lf 138003676356811)) (lf 3440925)) (node (node (lf 105014032031887) (lf 7822338307344378200092) (lf 105014032031887) (lf 105014032031887)) (node (lf 56630151028807) (lf 891790796242894862) (lf 56630151028807) (lf 56630151028807)) (lf 194621209395302) (lf 3539273)) (node (node (lf 32438747504683) (lf 693635715132768276) (lf 32438747504683) (lf 32438747504683)) (node (lf 121509793849541) (lf 891802890870751254) (lf 121509793849541) (lf 121509793849541)) (lf 2007157) (lf 3244411))))) (node (node (node (node (node (lf 10872766598) (lf 3441021) (lf 10872766598) (lf 10872766598)) (node (lf 26941055131685) (lf 10805788698) (lf 26941055131685) (lf 26941055131685)) (node (lf 990906280989769924) (lf 891803990382395414) (lf 990906280989769924) (lf 990906280989769924)) (lf 66528305913909)) (node (node (lf 1216014783430770703) (lf 783718705078321192) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 9002857885867424645268) (lf 91268592222216) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 16443416773) (lf 111061680865316) (lf 16443416773) (lf 16443416773)) (lf 114852675792886373586534460)) (node (node (lf 1253401) (lf 1080966176089964602) (lf 1253401) (lf 1253401)) (node (lf 8389107741) (lf 747674506776330252) (lf 8389107741) (lf 8389107741)) (node (lf 9224371956933029609626) (lf 134148204101674) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3408159)) (node (node (lf 8191210140627843104910) (lf 6862963501421172195358) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1468229559387799623) (lf 111060204470286) (lf 1468229559387799623) (lf 1468229559387799623)) (lf 16443547845) (lf 3342667))) (node (node (node (lf 92918464454791) (lf 927831143100301328) (lf 92918464454791) (lf 92918464454791)) (node (lf 1433647) (lf 13557309514) (lf 1433647) (lf 1433647)) (node (lf 122609439695047) (lf 108858631045142) (lf 122609439695047) (lf 122609439695047)) (lf 2023543)) (node (node (lf 26939175837705) (lf 837764099630121004) (lf 26939175837705) (lf 26939175837705)) (node (lf 1515577) (lf 9127657480) (lf 1515577) (lf 1515577)) (node (lf 135804250415303) (lf 11140415526) (lf 135804250415303) (lf 135804250415303)) (lf 137455464071358)) (node (node (lf 3959660571) (lf 1117009266760155220) (lf 3959660571) (lf 3959660571)) (node (lf 4228309039) (lf 9396092940) (lf 4228309039) (lf 4228309039)) (node (lf 14832804045) (lf 135253218738246) (lf 14832804045) (lf 14832804045)) (lf 3522857)) (node (node (lf 160532187676709) (lf 6715425585324827770924) (lf 160532187676709) (lf 160532187676709)) (node (lf 99135164195684672269221896) (lf 9932292116) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 13282196226605860044840) (lf 3408225))) (node (node (node (lf 13624270987) (lf 963859940656201752) (lf 13624270987) (lf 13624270987)) (node (lf 3288719377) (lf 5460875831733246869512) (lf 3288719377) (lf 3288719377)) (node (lf 5436448785) (lf 84669643440154) (lf 5436448785) (lf 5436448785)) (lf 66528440393833)) (node (node (lf 7674638256168252833928) (lf 954858789453594670) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12416622761) (lf 6051171644292049518604) (lf 12416622761) (lf 12416622761)) (node (lf 8120901657) (lf 882796793409601574) (lf 8120901657) (lf 8120901657)) (lf 3326217)) (node (node (lf 1286173) (lf 6641602564839673528336) (lf 1286173) (lf 1286173)) (node (lf 1564861) (lf 6051198666989325418510) (lf 1564861) (lf 1564861)) (node (lf 1827035) (lf 137455463252086) (lf 1827035) (lf 1827035)) (lf 3391803)) (node (node (lf 783718705347707014) (lf 8043681230626878980140) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 50033081294923) (lf 7305658332095684329492) (lf 50033081294923) (lf 50033081294923)) (lf 68727060930637) (lf 3244397))) (node (node (node (lf 112710479126669) (lf 1134996726765027356) (lf 112710479126669) (lf 112710479126669)) (node (lf 16174686353) (lf 666607518621007880) (lf 16174686353) (lf 16174686353)) (node (lf 14631485652) (lf 91270471270436) (lf 14631485652) (lf 14631485652)) (lf 68727731871803)) (node (node (lf 117108525703317) (lf 1135006073083625524) (lf 117108525703317) (lf 117108525703317)) (node (lf 138001528610971) (lf 76973061881868) (lf 138001528610971) (lf 138001528610971)) (node (lf 12765570287955624935450) (lf 16509747242) (lf 12765570287955624935450) (lf 12765570287955624935450)) (lf 3522833)) (node (node (lf 121508719730829) (lf 7822338305145354944536) (lf 121508719730829) (lf 121508719730829)) (node (lf 178126521466949) (lf 7231862345302922264590) (lf 178126521466949) (lf 178126521466949)) (lf 1826977) (lf 3293509)) (node (node (lf 97318121824421) (lf 9127862280) (lf 97318121824421) (lf 97318121824421)) (node (lf 1679437) (lf 891794097059708948) (lf 1679437) (lf 1679437)) (lf 62129722695729) (lf 3211639)))) (node (node (node (node (lf 11208351879) (lf 3383707) (lf 11208351879) (lf 11208351879)) (node (lf 59926403964965) (lf 882796797234806822) (lf 59926403964965) (lf 59926403964965)) (node (lf 990906280989720716) (lf 7248101398) (lf 990906280989720716) (lf 990906280989720716)) (lf 13724918087124272185396)) (node (node (lf 113811198713999) (lf 900812295390167080) (lf 113811198713999) (lf 113811198713999)) (node (lf 34638307581975) (lf 747672311913824264) (lf 34638307581975) (lf 34638307581975)) (node (lf 119311307415701) (lf 135250937036836) (lf 119311307415701) (lf 119311307415701)) (lf 139105000128732)) (node (node (lf 84628054252200188107194376) (lf 954873083104755784) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 16980091067) (lf 747674510937079820) (lf 16980091067) (lf 16980091067)) (node (lf 8389369947) (lf 1126035154961088554) (lf 8389369947) (lf 8389369947)) (lf 3522847)) (node (node (lf 270361) (lf 8043591150937750011934) (lf 270361) (lf 270361)) (node (lf 113263121064070) (lf 135249460641806) (lf 113263121064070) (lf 113263121064070)) (lf 7986815079) (lf 3457359))) (node (node (node (lf 110511187435657) (lf 734172511369134104) (lf 110511187435657) (lf 110511187435657)) (node (lf 25841409253391) (lf 16778535034) (lf 25841409253391) (lf 25841409253391)) (node (lf 13893197967) (lf 90170288537626) (lf 13893197967) (lf 13893197967)) (lf 65428660084791)) (node (node (lf 82209907429036952849072140) (lf 954857689941966892) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 8120639543) (lf 137448081276936) (lf 8120639543) (lf 8120639543)) (node (lf 135804653068487) (lf 91266444771366) (lf 135804653068487) (lf 135804653068487)) (lf 3187075)) (node (node (lf 6107160603) (lf 1117010366271782998) (lf 6107160603) (lf 6107160603)) (node (lf 12819325103) (lf 137448349712396) (lf 12819325103) (lf 12819325103)) (node (lf 14832738461) (lf 134153975529546) (lf 14832738461) (lf 14832738461)) (lf 3260715)) (node (node (lf 810742502202319010) (lf 7600869300864496861228) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 119310502125765) (lf 84672327663636) (lf 119310502125765) (lf 119310502125765)) (lf 8255283307) (lf 3514795))) (node (node (node (lf 24740957921293) (lf 756694358065217564) (lf 24740957921293) (lf 24740957921293)) (node (lf 7583703085) (lf 639585916695986184) (lf 7583703085) (lf 7583703085)) (node (lf 14027448525) (lf 111061009776666) (lf 14027448525) (lf 14027448525)) (lf 113643749955257345633878072)) (node (node (lf 150634838016020) (lf 1116988376039227438) (lf 150634838016020) (lf 150634838016020)) (node (lf 16711622825) (lf 7231763265011608305676) (lf 16711622825) (lf 16711622825)) (node (lf 14564384921) (lf 9076689888258703278118) (lf 14564384921) (lf 14564384921)) (lf 3260685)) (node (node (lf 85837127537679366701088780) (lf 7895981161854204739600) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1548473) (lf 738668406630432782) (lf 1548473) (lf 1548473)) (node (lf 14967038111) (lf 107759388131396) (lf 14967038111) (lf 14967038111)) (lf 3350935)) (node (node (lf 26940786663461) (lf 9150539918246993887276) (lf 26940786663461) (lf 26940786663461)) (node (lf 1486246157188956235) (lf 909808493555695636) (lf 1486246157188956235) (lf 1486246157188956235)) (lf 13429788193594314408012) (lf 3375473))) (node (node (node (lf 918820095555379338) (lf 810737553727979550) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 11363464596172608667668) (lf 882780298318888968) (lf 11363464596172608667668) (lf 11363464596172608667668)) (node (lf 1744981) (lf 9076545771971115532324) (lf 1744981) (lf 1744981)) (lf 114248065300118170422165562)) (node (node (lf 116558702772373) (lf 927841589735833654) (lf 116558702772373) (lf 116558702772373)) (node (lf 137451571470490) (lf 693631315408535564) (lf 137451571470490) (lf 137451571470490)) (node (lf 16846135515) (lf 1098986069003108394) (lf 16846135515) (lf 16846135515)) (lf 3408153)) (node (node (lf 8117414157133615890572) (lf 7526983236581629083676) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 125908377247941) (lf 9076536752677232869390) (lf 125908377247941) (lf 125908377247941)) (lf 1777873) (lf 3227975)) (node (node (lf 101716168335497) (lf 10805673996) (lf 101716168335497) (lf 101716168335497)) (node (lf 59929625469003) (lf 738675003700232214) (lf 59929625469003) (lf 59929625469003)) (lf 111225898279994892218925104) (lf 3424633)))) (node (node (node (node (lf 1122313) (lf 756694357259911184) (lf 1122313) (lf 1122313)) (node (lf 59926403915789) (lf 344097) (lf 59926403915789) (lf 59926403915789)) (node (lf 43435743043599) (lf 13556596758) (lf 43435743043599) (lf 43435743043599)) (lf 136905641074869)) (node (node (lf 7600770206283894702214) (lf 963862690173468712) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 11437512784544503480342) (lf 891787497708011528) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 9003002018649834291348) (lf 882795694166409252) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 139104597278908)) (node (node (lf 972865490711117960) (lf 927853684363739212) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 12684992669) (lf 891789696731267084) (lf 12684992669) (lf 12684992669)) (node (lf 6241820701) (lf 13154222148) (lf 6241820701) (lf 6241820701)) (lf 3260709)) (node (node (lf 1319065) (lf 6641602578033813061672) (lf 1319065) (lf 1319065)) (node (lf 44535120453701) (lf 9002893891570336563214) (lf 44535120453701) (lf 44535120453701)) (lf 7986798631) (lf 3490133))) (node (node (node (lf 900803498022609030) (lf 783715955561054232) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 11879702695) (lf 5460866824533992112136) (lf 11879702695) (lf 11879702695)) (node (lf 14966972559) (lf 9224110711864247484442) (lf 14966972559) (lf 14966972559)) (lf 113038991888536552793096246)) (node (node (lf 114908697059469) (lf 1116987276527599660) (lf 114908697059469) (lf 114908697059469)) (node (lf 3825541145) (lf 891787499989942280) (lf 3825541145) (lf 3825541145)) (node (lf 5973401673) (lf 108862791794726) (lf 5973401673) (lf 5973401673)) (lf 3350935)) (node (node (lf 120407194837147) (lf 1117024659922944112) (lf 120407194837147) (lf 120407194837147)) (node (lf 12819292319) (lf 891789699281633292) (lf 12819292319) (lf 12819292319)) (node (lf 6376087639) (lf 16375513192) (lf 6376087639) (lf 6376087639)) (lf 3457327)) (node (node (lf 1368103) (lf 8855247897879028072492) (lf 1368103) (lf 1368103)) (node (lf 119310502109321) (lf 6125057704176870785044) (lf 119310502109321) (lf 119310502109321)) (lf 8255266859) (lf 3228003))) (node (node (node (lf 1206988891270283277) (lf 819744752848519196) (lf 1206988891270283277) (lf 1206988891270283277)) (node (lf 11879702701) (lf 639585920856735752) (lf 11879702701) (lf 11879702701)) (node (lf 14027432137) (lf 135250265948186) (lf 14027432137) (lf 14027432137)) (lf 136905641107641)) (node (node (lf 3557007381) (lf 900818892459933748) (lf 3557007381) (lf 3557007381)) (node (lf 33539064422427) (lf 6051198665889813790732) (lf 33539064422427) (lf 33539064422427)) (node (lf 16711885001) (lf 1107976775717978150) (lf 16711885001) (lf 16711885001)) (lf 3244303)) (node (node (lf 86322065875085) (lf 7526974227183351070744) (lf 86322065875085) (lf 86322065875085)) (node (lf 1515681) (lf 78072305074190) (lf 1515681) (lf 1515681)) (node (lf 1056863) (lf 108858899759174) (lf 1056863) (lf 1056863)) (lf 3473729)) (node (node (lf 57727112241161) (lf 9298276000423524368428) (lf 57727112241161) (lf 57727112241161)) (node (lf 120410282221707) (lf 9932963860) (lf 120410282221707) (lf 120410282221707)) (lf 1974479) (lf 3482023))) (node (node (node (lf 1171471) (lf 918823944785068062) (lf 1171471) (lf 1171471)) (node (lf 103915996881045) (lf 6125057697579801018376) (lf 103915996881045) (lf 103915996881045)) (node (lf 12544308438262711230484) (lf 909817289648717860) (lf 12544308438262711230484) (lf 12544308438262711230484)) (lf 16846119099)) (node (node (lf 2080579607) (lf 1080963977066709046) (lf 2080579607) (lf 2080579607)) (node (lf 4094124077) (lf 90169349013516) (lf 4094124077) (lf 4094124077)) (node (lf 14967070923) (lf 1107994367903711274) (lf 14967070923) (lf 14967070923)) (lf 3522841)) (node (node (lf 86441664369572614550798358) (lf 6862999529118679597084) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 125358554316997) (lf 747675610448707598) (lf 125358554316997) (lf 125358554316997)) (lf 876647) (lf 3424585)) (node (node (lf 828755251310133384) (lf 738678859104550926) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 100344827939109294114947084) (lf 90162772344854) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 8255348851) (lf 3539321)))) (node (node (node (node (lf 40134926082057) (lf 819744752043212816) (lf 40134926082057) (lf 40134926082057)) (node (lf 103365905588388) (lf 13154656324) (lf 103365905588388) (lf 103365905588388)) (node (lf 14027448523) (lf 16509747222) (lf 14027448523) (lf 14027448523)) (lf 1135043461982748852)) (node (node (lf 7600842271574514024582) (lf 1134999476013858856) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 1107989974287311014) (lf 1125974681820938248) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 65426780905495) (lf 909817291930681380) (lf 65426780905495) (lf 65426780905495)) (lf 2056383)) (node (node (lf 1269787) (lf 1117004868713644108) (lf 1269787) (lf 1269787)) (node (lf 1564735) (lf 1125976880844193804) (lf 1564735) (lf 1564735)) (node (lf 14832853205) (lf 111063962566726) (lf 14832853205) (lf 14832853205)) (lf 3211559)) (node (node (lf 1351717) (lf 7896107275837910876200) (lf 1351717) (lf 1351717)) (node (lf 57729259986953) (lf 909805197302775822) (lf 57729259986953) (lf 57729259986953)) (lf 66528037642281) (lf 3391835))) (node (node (node (lf 9597722763) (lf 900809545872900120) (lf 9597722763) (lf 9597722763)) (node (lf 855780697969049742) (lf 76974940848136) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 5436465225) (lf 747682207786909722) (lf 5436465225) (lf 5436465225)) (lf 136905775308983)) (node (node (lf 114910844559497) (lf 837765199141748782) (lf 114910844559497) (lf 114910844559497)) (node (lf 12416639157) (lf 909801898767892488) (lf 12416639157) (lf 12416639157)) (node (lf 8120901717) (lf 134151559610406) (lf 8120901717) (lf 8120901717)) (lf 3547567)) (node (node (lf 981871590655615114) (lf 5829873768000938803216) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 1564831) (lf 1107962482066784268) (lf 1564831) (lf 1564831)) (node (lf 6376054815) (lf 16509747308) (lf 6376054815) (lf 6376054815)) (lf 3359031)) (node (node (lf 1324114369164197927) (lf 7527109346167288709164) (lf 1324114369164197927) (lf 1324114369164197927)) (node (lf 972888033719779464) (lf 738671709728833556) (lf 972888033719779464) (lf 972888033719779464)) (lf 16846250187) (lf 3178857))) (node (node (node (lf 95117487743115) (lf 954852741669879836) (lf 95117487743115) (lf 95117487743115)) (node (lf 11879686289) (lf 6124985639985762959368) (lf 11879686289) (lf 11879686289)) (node (lf 14027399313) (lf 1125984577426096154) (lf 14027399313) (lf 14027399313)) (lf 136905573990584)) (node (node (lf 46731190542357) (lf 963869287243235380) (lf 46731190542357) (lf 46731190542357)) (node (lf 67623924883483) (lf 666609717912698892) (lf 67623924883483) (lf 67623924883483)) (node (lf 1794139) (lf 13556596778) (lf 1794139) (lf 1794139)) (lf 3408145)) (node (node (lf 121506572230797) (lf 7895963151853741735960) (lf 121506572230797) (lf 121506572230797)) (node (lf 46734412161093) (lf 693632414920163342) (lf 46734412161093) (lf 46734412161093)) (node (lf 106390194915959185433296928) (lf 111057923014730) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3178821)) (node (node (lf 57728185999397) (lf 7379535399074901999670) (lf 57728185999397) (lf 57728185999397)) (node (lf 981897982156300426) (lf 137448886583316) (lf 981897982156300426) (lf 981897982156300426)) (lf 1925295) (lf 3473779))) (node (node (node (lf 43433863667727) (lf 981874339568369694) (lf 43433863667727) (lf 43433863667727)) (node (lf 1098981675520925860) (lf 7305649318299359805448) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 14564368533) (lf 1107975676205809700) (lf 14564368533) (lf 14564368533)) (lf 68727329366109)) (node (node (lf 47832447000599) (lf 927843788759089210) (lf 47832447000599) (lf 47832447000599)) (node (lf 4094074909) (lf 738667311682322444) (lf 4094074909) (lf 4094074909)) (node (lf 16846119115) (lf 1126010965704917034) (lf 16846119115) (lf 16846119115)) (lf 3473693)) (node (node (lf 122606218076303) (lf 6715371534432717832222) (lf 122606218076303) (lf 122606218076303)) (node (lf 12027736550504854519879) (lf 909805195020812302) (lf 12027736550504854519879) (lf 12027736550504854519879)) (lf 1925349) (lf 3162443)) (node (node (lf 1342130966160048171) (lf 10805739540) (lf 1342130966160048171) (lf 1342130966160048171)) (node (lf 112713566560397) (lf 90166933094422) (lf 112713566560397) (lf 112713566560397)) (lf 66528306159669) (lf 3277179))))))
set_option maxRecDepth 524288 in
private def p32589 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x68a3d9c7b30af91ad635a83d109be11b424c8d7c9d9f39041c24d979b2e0f42766ce4307053b2e72083628db71d3c36d46d98f461b62759c5991d653b261cd876b1b1a0d82763c6470c6d3b160eb81bc9d8714041f247eb8f9a1faa3ffc7cd0ffd3b060068006928b01f403f89449d7f0fac6d64e2f834e1c462be8e2f0e213af66b687609d771d7c1b34d778b6a13941e847fd9aee1ff275cc72d070d3ade280846c8f731ee42be4eb59b6e06f2759cdc5037d1ef63de857c8f6b1ed42be4eb187ce36aa6f9c5b91be525d64df897500a22522757c39b06c535ee2be8d7b07053a0e0c680df056e043a37bc10f07523a0c37b4ead8c3216121dfc46104ce03121dec3bd0ade0efa755c31b0d293aa622b85210ae917b635685ec9d4f065c0c44ea588be030a751c2490bd53a8630d85290d2505be0ca816e9d3f0c1c34246ed8e0a1bb274ec2c31d0d3a6e2b0856508153a3e265854b1cc311442ba4e238abe39840bd475386021aa412185cd1c461d4c7474e9982623a5e3338c589cbf063417c812b02a11c3e0bb84e91cbe1c3a74ac4bb01fa042a749c19100a2146c0aa4e91831a0c0c02781549d1f1aa428a86090d0d3a361368bd29d17122c23546e38576131c2af86e302153a2602183de9d0f133c08c47258b321c940de4e8588160dc237dc6fb06c91b9e3738e838eba1df272ec0df0a2e3972740c7d90dcb1ebc3724e7f84aa113405743f58a1a0fd273ec50107c5139e407879d09cd1e36407878d08311dce2c487729cf7147473386871cf3202c380c7af0e011d4e40187529bbf0da420746bf8d7e1c3a2f7c59f0572377c2f74e77876200e273ac5870b0939ce16f82009ce312241bb46ef831a1bba737c4bf031a0aec06f86ef821e1bbc0a84e6d8b160dd2735c047000d39760c78e5c8eab0d1408687550de31fc43784797831e043c05986f10fe21b8235ec6bd0f2d39a62de83e48e7f203c39f46f58f5e1bd2725c0471c95399e18381549ccb12642344e3d8c0a38f2731c55f02f2398638287a48dc71bc43f887a88d771aec3714e5f8d7e1e82382c80f0e09201e0158dec8d93201c3ca46af8efe1abc364805c9cbb043c37781548fcf1fec3f34e5b851218e239dc73b04e1396602180069caf066c2c481b29cab03ac30e4e538d7e1b9a728c00b000d393e6bd857c9ae315f46b883cc9c9b0d8c37dce3503451bbe37d88050ddd1f5635d87d48ef31fcc3eb87789c97003c00347278d7e1c9a724c049000d391e2cc8e45870a390e1b28e419b1a1daa71fc255089a17ba71ec3010d0d38ee3f68803900a200a6bacd75040138e638d81a69c6f1c740de4e358e321d9e3d187668e771cec403c7f1100d38ce35f86f69c630d8c3afc57d0ebe38be3fc87b29c5b0bac0a24dc38082001a6d0c3ed1b4125361f6820d01462532360c7f90d811c963928dc3070938ae02280069c5309b40d34e278aa215d2712c525027205b2711c32705520d12710c5110a6e387a70ec4571c39387e70281549c37010403849e1832a149470d47ef866a1fba4efc9df020a27826b4c355069235a270ec3690775386e2a285749c3311742f94e178a3e14841bb4e158ea60d12706c4511c1a15d2709c3d3081538460cd819d03e1383e38082e30d7a1d2a706c3af0871382e020806c9c1312e47024e078d7e1ec23f7c1c105391ae635c87ee9c0b157c37d88050f4d05366fb814c84df0c84137406b832a14bc035816c8f27157c23a87a7100a1e4a3d6c6bd0f5a157a701c563087109be17a82a9068a380c1374739900a1ce2701c739100a1d4a700c569078537fe12e8311035208726fec1a91bf70c4413f4115832e04520c0c193030137e622b8369078537de38083450d7a1d626fac0ed01ea13546f64df3879a37c66ce82009bdf149c24b411b832e136408d4ded832e046a6f5c5b3193d1b5636a87fb0f011c7e2be871f037537a66b687809bcb0c1c6f246d78fd21b5a3a2c80f0e89379e2dd858487eb0f1c1fa4de58d5214741a281550ea6378e40286fa9bc31ab42f68ddf868a1f543eb87569bbb1aa435685d09ba337443bf4ddb891211aa6ecc7e90ff9375e2c485849bab203c3c64dd38e521f163fc87c49ba31abc3e285d48ee709ec0da472d8f461dca359c6b30e59373e11782028e3b36cc38e4733891212c423446b78d6e1cca6e6c73306c61adc3b44dcb8b720f446ce82029b93365c1c14dc78d6e1c926e2c725070e370e35b87749b831fec36a4dbf882e16c46d3cda70af91e0e3f487828e371adc38d4dbd841e36ee0d38db99b661ca26dbc57d0e3f1c7c3fd87b49b6b0fc46d64db38ff21c426d8c7f90d9136be24480f49b5b16c46d5c6b5079d35c66b887829b5302d4004803f0131369e3dd8da58f0a0f426d1c3eb1b430f3c6cfcd8f06c5367639887858f461e1235ac7850afa1ad43dd4d9b807e00440034d99870e365e3b687809b2b0fac6c9c3cf1b230d9c6c7c77f1b1b1fe43af4d8b807e02d404c4d89839a06ea358c72b0d621c7c0dd4d87852606f26c2c14900b9360e01f8009000d360601f80069aff0fac1b34d7d8afa0e1c6bdc7b50edb1fec3b6472d8e5a08026b9c57d1ae6080a6bcc7e90e5935de35987b78f6e15f26bac57d1ae71cb46b8c7e90f6d35be3958d6d8ff61c7a6b5c47306cd35a60ce823e9acf112412985a10bd9) (ReplayFast.packedGroup 6 0x152c1c484110b76083c10081ff05aa128c7c48f8b0f6a1f9c3188a0f045e2e0a507ccc70c8e283a7c5c5970b1e331a7c4c20f04020b540ff8f89079a0f441f384df0cf219ec7c687b70f6a1ecc3dd87e71b66174431c86311f1608bc7c7c29316a53e2e0d1859f1f153e362cb858f1f17284c2ba848106e13e263c187b70b2e163c5098f878aea13bc706c48108d5332e1c983c51c1a10443db87831f01283e6658a0f0aea13bc77d44e989320f1470687b70f0613a41e68f8588220e4a7c1c48708d13e061e887a189be11b2274c3ef041e0f1424c8e0d0f6e35e410081ff06461ecc6d987830cc20e4c20883d10a6e04cc0d384e905ea1e843a682e295a32b441178b0e9c1b165c2c783930722284c6638431086a3834277848108cd3dfe1098af69d7315f420b8eb89efb1cb41c24e058b7639d21d1c3a31c093d3e16a8e1e8c6b083c76d83cd08223bfc14486610b763c1438a81a3034e07340e3822703fe1ca43e285d30baa17941298441060218d42f686051e9d3dee09f819502be15d27bcc6d90e613c2e3db8f0b0f653dde1b1805b1eeb1b4c3b44f738d6e07fa7b8c3b106e93dbe15d875a9edb0eb41c74f6b83a6068a7b4cb0f1e2e28ea76aced504693d9e6668f1715153cee1078f3a949b2ddc78b8a4c9ecb08bc14981be9ec7165c0df4f61882210d47ab8b669adf35bc0ff4f5f8fce18e27aec22f037d3d6e148828d0eb53b8e77186388f4b1e3c3d24f599c9e0e127abc3eb1ae13d563af8ed69ea7133432d4f519ace3d3e34188030fa13d361f583631e0a1d8a7a5cd8f07993d26008800d169e29a411781d70e3d3d1e3db822f1af207fa7a2c011001a2ffc5ab8a73045e074c38f4f4384260fc479dcf3b1e83137c1e74f3f845e07fa79ec39f07093cee10085d51dcf0b547734f3987d60f342088f37871e0e5476b4f318b1608147988f35839a06c2799c289039a0722798c3e70b960dcc1ca85a89e5f07ac0d74f2d8c8e183a2d2c58f0b493cae20b8d9907993ca616082a085cf0b94173427584ea07a472b4f278b1606d2792c45b01890b9e173835a9e4707a41504f21846e079c0e34f1f880a0dda78ec269035d3c6e1f88f198146016a78bc20f1e1d3c561f58ee89e272d644028c329e2307fc11380131cb7396c0e54f0f83c2068a786c20f07e23c1438a81a69e1735e46d98ea29e1308f40e34f07871e0e541b14f059af21e0c3dd8e0783fe0f342e982271c0d3c0e18c86969dff072c0e48227039a3bfa780c39508220e3a77fc1ff1dfb36e40d14efb8d1219e277cc7bb03fe174c77bc2270bca178a31ac5e3044e07fc31a87eb0e5d3bd638c87311d453bce1f58ef19b3e0f32777c20f07d63b6c1e64eed8ec61eec2ea4edb8efe1e1c6d98ec38d6e3a8e0d18e9f83fe3a560e68227038d3a0e32387b50fce18da73dc5bb1bad39be18582228bcf179c10485d29ccf162c1bb4e5d84260fc42ea45a58c8e182c2e385a49c7b066c6e14e21879a0e541f383729baf066c6eb4e1f8082055c0a14de587e20f32407c269034d201620b83868ff7055c07a47f989be3b9a37bc4c50ded1c3e0c5870e8bdf094c2f747f1831a387a0a6c18d02991fbe0c68e208fd3164c76d46e3831e1b8a3f1c18d1cf51f8616087ee8fbf130472e47dd8a2e39ba3ebc18d1bc91f360248ec28f8f130474147c18d5a3a8a3d7c18f1d291e8e3548e9e8ef71aac71e475d831a399a327c6ab0c9d1936355864c8c931aac3244153831a054a0a8c18d02a1053e0c6814e82ab06340aa40ab832202aa056c1910159192e355864a8167064405940af832202ba2f4c6ad0bd1043e0c7810e8217063c085410d831e0432341c6a90d051a1e35486868d0b1aa434245eb8d5a17aa375c75d0dd51d363ae874c8e071d74381474f8f5e1dea386c7af0e191b4e3a786d28d8f1d3c36346d18f461b42362c7a30d891e3e3eb878e8f131f5c3c447378fae1cda3cdc7f10f351e563f887948eef1fc43bb47a7900a1e9a3cfc8050f3d1d1e4028746819f203c067479d901e1e7215ec7cd05791efe3e687e28f771fa43e346cd8fd21b323d8c7fb0f811b0e3fd86c28f571fe43f047a98ff21efa2fdc7df0bf51e9e3ee85fa8afb1eec2be455f8f62157a3d2c7ab0abd1d663d4855e8eaf1e9c2af47438f4a157a1a2c75906891d063ab8344857b1d0415e46e98e860af2067c6e9019d1bae37580ce82ef062c0bb4179831605e20bac18b02e902c60c880b082f7062c0bd4ea78a9e3a9a775c599037d3a960cc8ea49d0f065c7434e7f832239fa72fc5111cbd38fe3568e3e9c3b134470e4e25832a38926fec2c71bf9031e0cc80c68183066406040c5833203120b5c19502d5030e0cc80c282d306540b4416d832a05b20c4c193031106160c981849dd316e41e74d678d5a359a08ec1970239045e0cb81168233065c08c41c7833a071a0e4c19d0391072e0ce81ca838b06740e241b1833606c20d9c19b036506be0cd81ae836b066c0da41838326060a0c3c193030d0efe0cc83be9d3b065c74e406b862e01aa773c67b0cf1381e2f284110bc51d6e1a2855f1c0e1d6a772c20f1af93b8e0dc81a29dc30a4c5fc47518ea20d1276fc3450eba1d6a76ec43500220e4a76dc1d503793b662da85b70b5e33f276bc3eb06c53b563e78735901e1cd2769c3831da31db43894d7d8e22)) (q (ReplayFast.packedGroup 6 0xa8a1f7ce2107050dfe5b985970f6e1e0c1bf83eb079e137c2cb857d0ece39da1bfc4e919062dcc1f784e906fe16ec00185970f6a1ec46b6857d0e5a39d42d28d8b15060a4c5a7800917fe30045348647073e075c2d54a838fce165c7af849f0c662ffc3238c008b4b165c64d85a505262ff22d2c1bd037e075c1178a7f00122da21bfcb7309d23e042cb87b71af21e0c3dd8f4315ee3b842dd85970afa1cb43db878306fe1ed464487b30f561ec46b68eeb037a3d7c11381d7093211a4236846f08f6121c26f8ee907a20f9c208837b1f16178c2d28ad11ed22a0a7afc5971ebd0dfe2dd839506fe0e14208849908d211b4240847b06d20db427c8f8b0b0a15d4002845d08be178c038806f04ae3e2618b821e9f030fbc2748c849e8716ec7a14a3789f23aa21bfc395146e0dfa1f7cb730b2e0fbc7b3c3eb1ec31edc2be87831ea31d9c7a4c3cf1e8b137c73bc46b08de0d9a1f7c4e907de2dca4fbc48706e90fbe1f78e770b2e1ed46b689f69cef165c3da8d6d001a00447a48293037a06fc0eb822f149527de00885971e8a3d945b543ef8b2e1ed43f3866113ee0fbc1c98bfb09320a4c31c43ef8b2e1ed46b687b70f0635e436b84111ec20f341e8822f1b9e0fbc0df808705220a4c098870f8a761c3a4fbc5970f6e1e0c6bc87bb0b763d0c3da87e71ada27dc1e683cf0822137c1c78393075e0eb41d88499095239dc31886471ece3d441b4846a9ecf165c5718a3905263b127a8cf8b141e15d424083770b0e3c0660080c9178139de5068aff1e0210142ba49f78b2e1edc3da8d6d0dae0f9c7808f51071e10444fb822f0e3e06fc04281cd03ae0a4c0508e7714d127de1c7843513ee2c2a7a8c5970f6e1e0c1f38f010f6a1f9c3d8839507623c1c1c984990c62191c7a885cb0b52075c5a48a829ea316ec2cb87b50fce1ec43db8d7903fe089c2f185e50c7206e42d44f0788220e247c04f01941a283c77ccbbf01922ffa5b9c4e918cd2d5e7ab857d08221d9c7834b518a0611aa5a6c48508d52d262c3848706ed2c2e1c7843106e20e3c240847b084215d2507c48908d211ac1b884a3075a2b42274c661041e13a452d8597141d296e1f587b70afa1ecc3c187bb0ece36cc1e785d50ba60d8c1b381a70346142c18086091ea1283e27483eb041e2c2c2dd8a5b141d2a463988a4d8ece1e141b18f010799283e7ab87b708223be2274c4e9149a083c54885970f6e1ed43d98d791ada36cc0ff822f141e2d240048b4d17252d261078f6b16922aca507c20f0b2e1edc6bc81ff045e1ed46b687bb0f06189c5078009169a29cc2dd8f6707ce3cea5a6c20f03fe08bc7c787e894e72d5c0648b4c941f165c10787b31b663dac3da8d6d141e29cc5a4c20f1ed61fa41498a6c94e7165c5398293093e3d7a507c20f1ed629c45078ab695232934509857d0f661cb46d98a91198e331478b8d8b151200245b94a9194261edc6bc87b31b661ed43f387bb0f0615f454885bb1e752a463968a130c4e0f9c54880091ece2f1c6c58b5101922d225e3cc0701922f1a7b3c48908d20dc42358543076e12c2548c3e70e5a284c7b38a911dc73c5c65d4a91951e29ac24f8385072a0dc431884870c8e2a426c5c4171b7e1e841c34a4d80060044006820f149a165c3db87b50f6635e46b68db303fe3dac1178a49141e295a526ca4d1b66296c3d94a4d949a331c78b8a88961735e43db8a5b8b1e32ea526c20f0b7639d465d858f1e2e1ed454887e70c8e38a452f84891cca18c251bc3d10f4312643d044e989d228dc5264a45899612c251bc20f0b2e1edc6bc81ff045e089c3d98db30f6a1f9c3dd87830b763cec7a183e7146e291426f83d10822296c1078f6b154129162cb87b70f7635e42dd820f03fe080416a857d0e5a19e433d85d10bca291252dcb211b162e0a522c5bb044e178c208846d0b2e12641c38d10946f16ec1138f6b1616137c1e884110bc63b8c1b8848908f6121c51b8f690be60d645684a37948e28dc6c0858106e528de51b8e291489291e52d8e29148d3b8e70c845d06b23e245684ccb83aa2902585c59708da12647714ad189de13e42ba4a4d841e13a450987b71af207fc113820105aa1ecc6d987b50fce15f439687bb0f0616ec79d8f43149a331c6628b0b1e2e2a2456884df078e19e433d85d108da1264318859d06fd2b463db878307a236fc2088d8b16e529361078a130f6636cc3db87830b7635e43dd8f431e760f9c0ff822704020b543da87e719960dcc1b885810b0e120423d8a4d0cf211b434e867b0d2e12642e8835306360c6431885e50aea068c2f1842508aa167c03a8ad0949b11ec24085bb09be13e41e884110bc629347b4857506b217ca7b4c4610be200e401b82cd03e529367b38417149a36047b44f8b86b20d4c0ca8199043e01d2665c5bb14261edc3dd8d790f06083c10081ff044e0b542be872d1996178c2f28e1908ba1a742e883590cf619e427785751f1311ec7c3c4cb08d1332e1ca841107a2137c236849906fe32da509c5950b1e3332507c2930fd113a666584e9141e0e3c2658f891af21edc2cb858f1f16284c25483ad1f0d3e2666584e9141e0e3c26585bb041e08040ff82d5044e178c70c845d0d3a0d642ba84ef0cf214a42354a0f88220e242a58421141e1cc46bc87850f6e0f347c583e709463e32507c4350842) (ReplayFast.packedGroup 6 0x2c0c56787310f0a3d4238bc3eb0b760b5433c867b0e2e1752567c59503fe080c38bc20519761c5c6904ab1818a01c238bc2d507d616ec6eb8ab10efe0f341e7841109be0e4c1c7867908d6128c29486970e2e125c1a7831b035e03b40f5811a956336342f08f36946b324c68a44e9966213a4117858f0f6e1e0c2be87671cb628d2541c2051e6928d6143819b1926163c3db87831af21eec7a18acf13ea360459044e9850e324c2c78e7b0f6e1e0c6bc87bb1e861ed43f387b10afa1d9c11385bb15062ac427483eb1eae2bfc70383cf0822081426f85e30d3e17942e7867b0cf228d4174835106120c342f981af08b211840e680750b520e6c5854a35833638ac6e18d89146a07ac0e344e98b1e1ed43f384e919692b3e7158dc3159d2ac611382871926163c73d8a830f6e1e0c6bc87bb1e861ed43f385bb033601dc55883eb1eae0f3c208841700fe01f426f85e30d3a1a7c2f285cf0cf619e45858dc3030e0ba41a885f308b211844a14b0b8b1e2ce45858b0c9563163c3da87e70afa1cb466284e989d2191c68c4a838b1e1edc3c18d790f761ed43f38c930b760a1c5418cb507d63d5c70383cf0822081426f85e307260e3c558869d0946386422e81af06a20d541ac8e209b1338ac6e18ac8998b362c6624b319662362273bc30905d12cc6649822f050e165c3db8d790f061eec7a1857d0ece066c5988e5b87d63d22598cb311b022e4a541c1c71cb607ac558849915060e42710c575169a0a02558c5e315620e3a6c4c22716072c0c0e38cba96071a7c1438627160632ea649c2871867066c2dd858b0b0930c6338846a9803191c2d54bff839a3c725fec6470c192fee3db87b51af235b40ff82051b1206c25dec4590be52dce2b68573032a0664203806e96bb0fc41f58b2096b3135408c43ef8f6e15f43c1872d07dd1c863f5872096af2e0c1ce8a5096ab105c1e64b4f89be3d3a5a3c453071d2c0e79181ca95ff0e9476b4ae38bc6099c04c4ab184ca3862518c14700b928362398d7e93d708140d849458426016a31cc2131e3118d67b987868c57126431c45a585263d8a1bfc3eb16ad0a1e143837f0c4e18d40078013001627ac2be872d0ece18ac4a28d8b16ce1694525494597fa324c1f58ae31ced18ae2be872d0f6e1e0c3158489128a11b42818ab1177a362c5a3462b88d628c431546358c6a0dfc1438a0d13d61ed43f3857d0ece1cb457f846f1606362c6bf8b67047a396c24f8bfa960735fc6494aff8f6a1f9c2be872d0f6e1e0c235846909be12641e78e5b07d608f46498d8b16cd2b8e28180cd186529ce61980cd17f9283631a837f033a16ec1438e7513d61edc2be87b51af21e0c3dd872d0fce3d0c506848914e62bfc55880c91b862b8a57fc19d047a36045818aff1617191c2744ab18e5a032c6198d8b16b129ce5de8ad71b1636045a34a0d86fe0a1c31a89eb0f6a1f9c2be846b08d2137c28184991cb608f43968f13019a2ff46df8b4e93d716542c78c9a8c6b0dfc0ce85bb0b0a27ac2c68a0d0f6a1f9c3db87831af20a1c53986190c6a19e423682d50932080c1138e5a94e71edc3c1846b09be140c1e783eb186203345fd49eb86fe06742dd8585141a1edc6bc87830f763d0c1438a7306de0db44f58b0a94e7291c23584df079e0f9c52d89eb9f1627aa506c58f06fe06742dd8585050e29cc64a858d141a122c77c4a0d87d628342358a5b09be10841e7838f0efe0e546c68ed694e7163c5068a4714e60dbc1b68b0a94e7163c5068a5b88d611a42518ad0948f10847b64a45841e3c2a4facb5d13bb03345aa494589921a742584717862a1a5a31ac4df08ca3e141e84633858a196a307cf8900dd142e51983d0850f16ec1bf820f033a19843138287001e004c005860f14b61edc2be87b31af21e0c3dd872d1b663cec1f3850b0c663c5c5588d8b14a518ce5c98d8b1a91142e396820f1cea18ac244850b1e2e291c6c58a651c522aea285c72d14e6362c2858c268c5711ac234837109f22912307c5950b1e3482285c0c917cd0a1e1bf820f1e1618cc1bf85bb041e16542c782871a923b6c1f58f05079e1d8c1b3846f0a1611a424c8634850f163c2ca86330b760dfc107819d1cea356476d89f5128a3bfc5b9846f09122f9c714826d0e2a1c5c6bc8f050f7e08040ff860f0c220b54113862b0cf6171c0e38679058207ec232835104ca0a1c4ee49458b1e16542dd820f128a2dcc237846509122f9c714826d0e2a1c5c6bc87bf04023b9c3084b7386e20f9c1e78a3389be11aa4a2c5950b1e28cc2dd820f08d211bc244847b17ce38a413687150e2e3c346bc87bf166a08040ff860f0c220b54315867b0cf2137c28184f915a21a7c1e88d81017a061c4a28b9a94630f9c7a049f58b7606742c2862706da11ac27c8a4508d118ce1bf820f0c661edc3da8d790f061f9c788849907263c1c1c8463386fe06742dd85850b1e18cc2c68a31072a27d468a4a83882210841c483d10786137c26884669463083c76d838f07221044210843109463bbc1e88a3109be15d451bc48308d527d61078f4c8c6706742dd8585041e3b6c4fa838f08220f341f383f10c6527d61d783ad06d60db423584df15a23ba47c583f113e918ce5858f8b13e916961ce8ed687df105c1f744e983960a2431942a586ea0ddc2358469099628da151c2a50692))) (q (q (ReplayFast.packedGroup 6 0x25c4094896c92e304bc090c9710241264e3ea903092e3049c0c98195025a25c214ac7510e7e0a524bdc6ab0576131c7bc864c8243064c4c98195024225ea836c52502d541ae10681a29eb30e6c7ac4057831a064402b5069859203a426a811ca0cf04dc832c52502d9418e2a78184a0c312dc29e855ea0bf0b2c30b865e891b12342488574a0bb0e4c7f0838ea0b70e4422883928b87170c30850599c860e0282bc3e3089e0f9282acea7099e0d2408c50538a42102a828c21307e237c2738c58b1ce13c361d88f0ca09f11bc07a504d844222aa825c5550d4d404e2908e6d08ae404a1edc3ff07bd0f661ec83d307b63982824c3af06e93f362278fad08da3f3423543c98aee0d8c1e48382a08f085c0d150458332064c821c0110856025a38ec71d034541061ce81d31c9940fe0018584a07b19f42fb8b03960617526f8cee90b7237c281dc15102ee1c1437c5039860e1a0a81bc323068900f600581ef203e00f2815c2c7057e072204ec3a50c8e0d9481585aa8137026c000809c844b14940b7422184420d441124f7787da3dda81ac355069e0afc11181aea06700ec01a84cb08be15d2818c255089a17b20e0c2c104b207040fc502f8aaa0622816c4d109920e4210cc21904360d6a750c3151d4140ae3b387c2a053011c21583e0a0230e2480883730a4e39b270cc3930bc616ec7dd4b479c322d1c2f94f09801e3c22813c3ed162540962de842f07c1408e2c581b2a043002c7a1901f858607227a1c0351d4a3d0a80ec33f0301406e29186949c03115c700840e9f3f002c79782bf1f3d40663028c1ca02f151c33b86a6a02b0ce435350138a8615d426584c91cd94046747854b1cda13242ba4e618b16399c1f1837309a2151428f8e609fc3150c7f0500f87da0d8a806c00d150d3d2e1f68f4b06cd402e297816ea01314ac0b75007836a0b1c0d850058da61f2a801c3a506c54006236846b099212c27ffc013071d3ff605180209feb07ac7fa4ffb801e08f40e54ff99a420e7468a4ff78a4e15d27dac2771f693fd60d88311036510360098392881310342b584089fe72d745924ff1899a197a7f7c6c70ed13fb61ce83629fd704240114fe98a8a152c2364fe78a8e1a9a7f2c4ff08d93f8e2348bfb08d93f862658ea89fbf0cdc2a781889fbb0cc40c44fdb8e5a3f427ecc25d06160d6a7ebc47306c93f560cc8197001607ac01a4fd385d604f27e8c59507093f3e2c8839b0b520e0c39687c29f9b13247e5c54b0ae93f2627f83e29f8f35b43b683850c5a06f2319c63f0c653f16266865c9f870b3c32f4fc186420aa470a4fbf8a3a01542e681531cf21a120a7c051029d3eee2a68fba9f7b027404c854f066e3bba7ddc3390c821a9a7dcc5b303fd3ede26d81189f6b05840764fb389b6197a7d8c4ff08d53ebe292852b08d53eb6290852708d53eae039806f04be03127d4c56902c63e9e24282f181ea03bc1648dec85df0b7c5d7428585de0d1c1784283850a0d3c1414fa587ce3e8e20883e09c73184471c87e49f43002c7cfc1eb03913e7644f889b0b9222124f2c503027d278e4f289e2930f25a44c5812b130d3e6e05a80369f3303240a84f9782a63cce73f87e78d761bfa31bc58f0f621f9c2d58f330c6d1fce15d84c70c9a17b43ea87f29f2b075c0dd420385be080a392c49f05261c927c9c59903753e462fc857c9f1f164c3db4f8d8b261c7a7c5c2130c693e2610783eb1c993e163c287188dcf1b9c1d44f8187da35c27bcc6b90eb13dce020815700e53da62c88382998b0e6c6624f638f76174a7afc1cd044e388273ec0491cf93d461018f79010d3d3e02183ff07c127962e585c913c91e5e00d87969b93105c6e44f4d891211a27a4c01307213d0e00581eb00753d060b7813c9e7700247154f378f561eca79ac1d503753c8e0f581b09e3b09b40d24f13841a38a231ac5b90c6a0f32788c19d0b091cbe3ff872e9d8f17d47634f0d801a0e4277ecefd040138fe71f8e811cfd3c2e3ea86fe9e0f1d7c1b24da59b4a1cc2600c58f18013c1671b81a29df31ed43d885aa9ddf01140c24dc99b920f32775c19d001e360276dc7b705be3b6a773c5f70e3d3b860f58e209db735e41014ecb87363932710c00b038d35f61068d7c9c0f1c6c0d14d6f9ade06ea6c5c39b1af5362672083829af73b2c1c14cc58b2235ea649c16902da0c4c0794bff89aa133c2344bfb8a3e141a59cc31704452cc600981ca961b00cc166811c96171344264838c96071eec3db4acf84b6031a51ac335054128a636987868e2f200c70a4631845e2fea2d3c3cf02560172274c49906c311bc23441bf89d2324c0df82870b76163c3db87830f6a1ec43f387b30f5635e40ff820305aa169c3dd857d0ece375c1b08d188b4f08142c786470c62137c77485cb0b9a169c5ff8bfc86c30fac1e784df0cf219ec1b085ce8c63163c323871686c3163c236846b093211bc318859d06c11c5e33c867b0c62110630582918932084623784668413140c23641bf8e2e165c2748c930b761edc3da8d790f061eec6b681ff0406082410882d51a2a0fac7ab83cf09be19e433d85cf088206fc148828d1452378238bc4e919260a1c51a83eb159e1edc7ab8d790f061eec10183cf09be10442dd83eb05aa19e433d85cf0bca178c38b8417197608f45c44acf946a0fac1438c9309d2) (ReplayFast.packedGroup 6 0x43c27fac2df1b9d3ce62d887690f0e3ce27eac38f1fea0e4a2e8c7c50ba13c8e7ea8f229feb4114215909b205135be13d8773036608140e68d6e9e473fd477081eb1e4607240d98257066a40ac1ad51858bf234ea8c1cce70bf233a28c0cb910bee2e328bcd179183d386621a823d1c323fea8bfc6250c3a0b2c7e243e58b7e0f928bec3f306cd41762de905ca2f7323c2fc8c90a2f317e46105177998617e4660517598ae45ce2fc8c589b2b16c46ca4ea38b663a8a8b8c309050145be1498bdca2db17d40df516b850206ba3bcc64d0ef20ea28b4cdd30ba5458e8b18ef4a2cf083c0ff5165869e04628b1c3eb14991e663818798a2c310cc2118574a2bf293438c515d8696087a8adc4310725456628283e29d47083c7515157842e05261f98149228a0d9a8aacf6306cd43e62d98cde87cb0f9427e84f321f1109e1138411010d0f961f2842707c5454e19a823ea2a337dc7494d97882e365c402514f8ac6062250ac7350469284650881e5142a1c9c2af514d8b22449a8a5c6d10e3145261098200a28f084c89551459eea01728a1d133179945062a98184a27f0fcc10b805ca27b2bdc2c58b20a277075483551399916162c68b51379a2a162c644471d83aa1c7479a513584da34f2899c2171c51449e89387b28ffb1ff4337513184c217ca897cd6703ca1c9c3ed512d87e63aba895c5b3040144a60fc81aea24f363475745c188e609b42e0461188e609b42fb8610a24b14141f24d89873a3622891cc490b5e311a77ac20f1de93e8e1f38fa3070544861078e28a23f072c16081c6a23b0a640e54d899b123fb288dc39b150107ee0e381cb058207ea88ccc8903ae319a88bc1d51e3938e60f08e38a22b0e741c15113874a07847265111891e443e1db8370a21b0e747eb510b8e363c7279ec5911e7931b62cc859118d9438e88590e31e393d8e7b18762a2170e7c0f08feaa2130cec0c25107822a046426c8038a20b15145fd5103818a01d2880c39508223ffa5bccb7921ff165c2c98ba296f32ddc2c78b78a1fb17ac2d450fb82ae03ba87cc043131e15d420e83e0a1ef16c43af4ec18b023b0287ac9d904fd43ce130826700e1109e213898e9e4b01b47928072a1e30c4410f50ef84fe0c4c07750ed859243ae2678deca1cf06540cc806c93b30c4c18889d921cd43a623590e508d9439e1a883130622031403650e58992125a871c6c50e314386184827ea1bf08dc0e2466f8cfa19ba86ec16301dd436e0d390d98baa1eec38a509d817a01c21e6c37d07993eae2b784b09e53101c7d549d980e6116c036498f87f642724c6c39d1fa125e60e58f29038d25de1a38351069e0a840fd81c892d725dc4bc896b0256263a4bcc13112f125de4bb89d9024a263286bc30d02d54356251902d08d13d562d8839d1ea9415e2728daa9f970f9482b8fcaa1a701040a150d18ad615bc24b50cf8016370a308c5af0c214336037831700e1432e19d8188a19312140b180f4a18f065c0ca80eca18b149c2908466a187096c06250b5a16a2e32860c46908da147c24b50bf8ed20d9a85ecb53019a2d6a85dcd7f0d661d8a85cc4550bc542de291868ea16b09b45a5505d88520f9482e83e0a1670e741b250b18a3e149c1f150af83aa1c82856c4d30cb142ae2dc83d08e43165c14981bd0e423b1a854c4a308d1429e1cd908c9f9b010c20f83fb07c1391e1ce8e469f9313fc7e48fcd07c942962698468a147147c2ba4e5b895a11a271cc1a50c0e16aa3b2c7670f0a17162d88e5a8b8708147b945c18c2217041b387690eca1c6c3df85c3034d17062e285c11c7118463dc87bd1d761efc38d86110b9a069a850c5b11ecd427e3228642a13b10042ba509b9fc20f9284ccded0236425e267838ca12b1eec3b150858b7218c231bc5f50c6d3dbe0c78f6e9e8707ac7a14755831e1d527acc5911eb140060089000837f16c40df4f578b623d5a7bdc0411ef51bde0c786f68bdf1aac2f7507b864241ea4bdc18f12f5418621f9060a04307ac81050118b1640427e0c2f51f81398673083e097fb17d45fe4f2d8bea3cb2143c5b1050d39762d88e5c8dc71aac37147e3860e1f8a2f5c2550bd541fe2ca9084a06b0b0481a504d833641320a7c51b029d3efe1828fbe9e6b164c79a4ec78b1e3b1a152c5810549179e2d985e687eb10f41fa5039859e41fa0fbc51d207107d60fb835503e9410e023904287b7010c1ed5093858604627e4c5bf1f9142461098fb8a11f16e41e6508d8b320e12509c59714251e8e28e87a28ebb14743ae505f89a6417a822c0472089412e19f904aa05f0cfc8174fc389ae3f0a7d9c2d11f6518ce26686329f6f0b447db50178666405a586c4d91619422e2c583729d5714c4755477383361dca7e3cfc70b5542261d28364a10f0d2c1aa829c8bd711340578e810bd5421624f8384a107130c2ce864ca103095c11f507f89a6197a83ec2490bd941ee17a82a90e8141e61aa835104f91d5626382bb0ea941de22685ea92f3048c4bc507580860f8a31bc6470c6d1d363a6880ca0e712b42365071885e39a22f5c2550bd53dbe2638f6ea0df121c235503b81f640ea090c193032a05040908a06a07b1f9c05949bd803626f2287c50f0cce13aa765c1d51d953de62d7903c9e173c2c0a8496d81a20542090c96d026604824b8c6970cf125b60908193032a)) (q (ReplayFast.packedGroup 6 0x6c4a7428186a20d54140502585920452809c48900c54046206905b1fef15142ba405f80be00d27f0c0051bcd3f6610681a69f9704fc18682ea83df16448f741ed83da07bc1ad4fc98a620c6c0b54f8b94f63dee555826d14c13d462a58373089e389a7a5c469220a11b267fcd631db241142d88cfe9d53164c84249e3845e3d424dfc9e3137d018e03184689d1f16446df4dc58b3237147c94e67921a1612730c4f30ae9018e03191a89c4f018c7fb448f80c6123a6ddc06323b92b460318e6694b7018c7e54a2f80c646f21ecc06307b128ae03191c4944f018c8db4a1f80c645821f2c06307c928660318fc8931f018c4c74a0f80c6464a503c06320b91236031848c8433018c10c4a0380c640ca4ffc0631fc127be03190129313018c808497d80c63f624b7c0631cc125a60318a0e854b018c152496780c6296a4b1c06315a10b9e03182e692af018c754494380c63a3a4a0c0631c4d15d6031857486b7018c1ad493f80c60e4c2a2905b08d24354851493d8b5e19f42fb87b90ffe19aa337c3ad07f20f84000838e8ae7011c83843578b1e3aea0d6c57b1e9506660d38121a2963c62031c12100c63e2c4ff4197895a08220cac5af0af9064e2fb866e80c7018c4be8a0680c715cc50f80631ef6064c0cc8195035a01d44f74193940606b40c9835701ee065a1abc3ed144d064e0c98356832f06540cb89570332065c4b1804f1279064e0cc8193032a24fc4b7804f128524fe0cc8193032a0154029893e8ae3011c81243578332064c0ca898912d201444a0435387da3ba21a6cdbb1e7d04860648a0280c70d4c1a682eb143e28bc50c85b706ae281c09084df032a065c4be8063144e27bc07783ed0adb11bc6c94357943e47dc51583530ae20d5c2b68281092e27fc2398967140e25f40318a2707da27ba8fbca03032a065c06489ff091603ba4edc787211d25f60c9819523ed259e0ca819713b625f406e8966a3ef1404024813ea3eb0e5473646ed8dda05d2873c7191ed537962d88de4a18f36cc78e4ec783a606923b8c7710fd63b1a7e9c20f1605018e0208199032a439c031806e9ef70d4c1a684ff02420ba47bd8353069a01241744f8b832a065c24480ee9d07163c7414dad8bea36b22b3c3f1045e3e2a1acc3f104263de2176c5b903fd06b68fb835905da066c2dd8585035a431c8fc42ed8ace0d4c2b6834d05d90d661a983591ef601041114f7b832606541a9834d13ca3f4a176c2ed0a0e04826d2cda503fd1c76117871c8ae715cc2b684069af70e742cc8d7a940f280c0668a0696e708bc7c9406380c6064c0ca8353069a47d45b981211ef627941744f7b824215c42b3819306a615cc1a68f7a96e70d745b9850123f327fc0658a06a3eb018c8fb835d16e647d40cd90c7035a16128fac5710ace064c1a98573069a0f542df91f4a3ef0d4c1ac821ea3eb04847bdcf7b05d9123e24784930ae947ce167825d03f139ae0048e6aa3e30b3474351ef873639128f6c3ed1b2547ae5ff8118a3d3150c23551e7808e027a8f2c65d1f8a42928f1c691203628dc34a51e1891603d2074c4d501d106ae13180c6835306a40d58624a3bf0b7c61751dd899214a42ba51db8082010c28351d98c861a9a8ebc2c901ca04628eac6730d4d09c615482708f3f039c74346e7898600742d186e7016113ae1e3850d0eae1e7c27551d38a9211b220dc37b08351d363a682e2a39f20f48e7800683cb079439387f6838f022c0e351d1833a0a728e7c83503fa20da41ec83d000d473624c84668363162c0d851cb90e6001a71dce3b0c9d43ae24580f2838f071c14e4b3984ba2ce27e7c31302dd1cf616190ea837b07542c9839b1b163f3c8e583831d9a11143b587751b661ea46e381a50b5606f40dd82fd055e181c06d82710e7a1f063ea87c0a397362c2e58fcea393075c1cf8724a2d345a40ff51c78d8a1d9c0118365020e11bc07951c58a3e151c2ba40e981d204628dcd0e508d5399e85891b887b3470c1ec8bfb1ccd470e29083d30a0d47062b484b0a28302548a0809885630bd415851bf8aaa0612158c2b10ea146f62348587235146ee26b8658a37313247e551b78a3e13242a18574a35346a41ba51b5924241342e4891ca3670fb41e751b18c3e18743218313057e03ac13e51af850a46b61758331027d46ae2c88384a3530ddc7f0846aa34f151c23651a591ae236c1bd88de9fef0dd41b984c91fed468e10b88a8a1ef43dc76b51a1827a15240a1519f833a329a8cec3ff06e5234646688a10b922342728c19d1ca1395e13d8e56a31f164c8c7519b82ae3c9204ec58f01393d0e0058f429b1716446c54f658b2e3d92791c00b1e453f262df8fc8a0430d548105013a026399a3f1c6a90fc53b162c98ec49ce716dc7394d638b66358a70cc00f1c31433e0ce90ce840716dc1014f9b80123e6a8acc04922b1449602491249f9b16f47e6509789b2425a8ccc1570279465e164827ea32b11bc3fd4cd18b6633428c9c04320b946461328b469ffb0e940f08ffca31f07547824fd588520e4a562c5b3158910ae023842b00223f52725c19d1c9545662df9158a24b16fc892518d8992190a336c6a90cd9462e2de85848cdf16bc33751898b6e16bc67a518785820a7a84dc03b006e098c0f950459ac63b646844d638b6e16e46b1502b87da08346f8502984be) (q (ReplayFast.packedGroup 6 0x4ac72f8a091bed0c7e28f81cf03a20c7c00281430b0619e4125880111ce219c485893504da120c4e04801800a147c0a185270496142438b818d060e200446a88e1116f04ac74b48018d5207540e881cf033a09b43438801101220346ea87d51dbe08b43eb890511fa22fc84080770bd2241c2ed88ff0a7220ae21e83c708311f5e16d82dd18b11c5e28f824b10aa2164431826d0cce120c6a2431f8b0619e41258509063e261c02687d710561aa445b885510b2218c180826d0cce28b438b8686916f1aa41258509031a0c1c70a88031bc61a1c3d1815304da0b7c46a482b800a050c125850911ce219c485893505fe06340958a091bee054a3ebc0050286160c33c824b0fae239c433890b126a0bfc0958a0902991f5e12585090d521f5c42a885910c60c043f7c6670d0a20345168ede8f13092c07a8bd90f12092c136885501b223723c4c24b0b02189469e475d8496236447383070a1219847df87a31146202c4c38701009a054a299c19d197913d6241862484973eb412542679cf207da125c78912a21d744a7856b0b0200141bb853300e620ac45b88ab11722144453824b00a2206427a85c7116a099c3f744f5938e345c1f68ce31a8234b416f84f518a5271e27989bd1387345c1f68d2c937b0fcc1f88d1284971d744a888b711721e2442883071056229c4a788af1156160400280730a660ddc125861d0bfa14244de866103ee202c380815501a2037c7db8834937b2ca4589898b09ea3fca4c5cb2f05be2bb247ac19b11ea083c58a83eb163123d657c83eb15f922de3ae80050f1201cc0cd88b71652338c1068c8a916f1e24002875d00e6066c4de8217042631c242dc19b165222dc652482b92a21e244a78533105613c4142482b92a2253c3c484ef0a651e264a783ba8497253c12583bb8a4a11aa125c19b050625444a7858301de0b2413f8309049613bc33c424b8776270c0cd894f050603bc164827f06120bcc1a8834712a21d742c080050f12385c78f8935028622cc48286a9049620ac0278b291316216a3c4cfad0f11092e0c680d10ad61584284819d018e00b414e8185113223d443f824b06420aac09189c5868a213638081508f130eec0cd89510eba00140398789109a26f402a82170426248463e867d190126f60cd8b13041e2bda4c5c67d1655216e0cd8b05041e2c7a426c7890eba25440cd894f050603bc164827f06a215ac45588b90b8e17cc45a47ef915601441f983f11032030c2b88d128f131d7400280730776066c4a7828301de0b2413f83510ad61e2445588af1652014440c80c7005e22a41af8d168f131d744a8800500e6253c29983bb03360a0c07782c904fe0c241a3878911fa015459447898ac22ca402a8789023e048c0c288768777270c0cd894f050603bc164827f06120bcc1a8834712a21d742c0800510a2218c43388590a42385c35480730fde0eec3c4c4f10f110eee08f83ba8f13066c4cc8c34877721740778d17137a216c1dd83f792922ca21ddc3c510ba14240ce898b109e092c4e2884d03160c941dd802f053a204c42b844700a60aac1fb87890e810eee426856b0ad2067406383bb1026410c029823f15a601e442949c58ac206124e1c94f146527060958c5492a3148c4a849bd90be0d7c42e49999332085c1068c4693332bc41078aea931700cc7084955809e0144455475d8336262c3ae852d0a6225524c5c311129e066c1418dfb06aa0b2486e821c9267160c2f1475d929e28cc3ae89330a5e1484431493383360c444a785810c3a0b2c13e898702c6254a3aec19b0622253c2c0861d059609f406885fd028e1d7449a852112a6261a3aec14713160c442b0800503361d7437f8701044243c435d880b12a60d2c12f825704c207dc290882b119624cc3308e7f05d601dc03c8143030e21fa4c5c04d130f066c110495592a60882275c539087a13aa4a9c005033601bc814807292a3066c5a68a370505253e0cd8483090a0a0a4a4c19b129208344a5ccfd07da33b24a4cc9707da327a45bc20d1a111fd60cd90788fdf219c2e6885c8dc70cc473b464d833606740fa8885106a22dc45785811146188c079860701c23e2c5e081e117d5127615c859f0c990d061249036856712cc2b1856f031e126415980dd01be26d44d489b1135626dc29b812b09a61ab42af875913721c0c71986b90eee0aec2ce815321060134371810d093e0ea2159c4b30ade127415980170682274c4e286ad018a031c02687f10a7e14f44c5808d13990d0600b84b30ade063c29b83410fde157c0268703018e397c4de89488683005c2b781070d5a270c4ea89c90256134c00f801b01e226644a989fd21a606aa159c4b3031e1fd429b82b30abe1ab41a089c302561bba159c7031c66397c08782b313511fd62598563031e27044da89c713a60acc35686ef021e047c09186f31c66261c35d9061030e273403b808d12a21bde12a80b0893b12cc0c786ab0576252c08786f50de21fd43ac8537138e274c2ce9083093a1bda4a5c6ab0c8a126425985630ade005c371804d0fe21fbc29f853d131627144e6808d01891b8e0c78017018e253c4a589c50a2214dc4aa86ab0eae378c37180dd1356006c4a346e38dc603f40a8811f030a261a4aac9cb003625524e2c9c7003625424a5c9c5139211344a549c5803611244a9494f938a) (ReplayFast.packedGroup 6 0x66c23784730c4a31f2248c4910776124427a86b309de124423546b3850a13c423544f5849602ac0cd88d509ea13bc2788531a3be14260cd8c9089eb092c46a885511ce02ac0028583033623840a186790256199c61b44918496147c29584910927092c473824b0a56215429388d9015600140cd8935114601cc2e680551601058e73c8150815702ac12580050b06066c0b1849309ea14b429185290a621acc1f180f50442337c5ea820f0a11124e7d681630156092c00285830336124c29186b307c6088466f820f1145124e12588d902c602ac0cd88e70b8e173447188a304c2087c18b830b10aa124428f88dd01ea03642768bd482c702ac12581630eba3eb446c849307e2228c58985cd0d66239a3aec1630156092c2c1819b041e228c24983e70a4214b4297849105aa0c2c6f9821f0822095c13085e28927066c110824b0b02236435983eb11ce171c4718261043e0c5c18584910a3e385c3128d190cfa13bc68e449191aa215447380050b0623840a18679116d058e05585811f5a058c3448b13041e41345ae83770922124c595871784da2b6a344c21707e241320b1cfad000a066c35981630d1214ac039806f04be087c18580d70e2d1a1627286848e2f160c28f86790a561c5c43346b3800a066c298807300de0c6440046899f5a16041bb80ab0496058c312826d1a320fac48c80e307762172284c8af01c6214227acfad02c6092c2c084f50a111a1616f89048a1309b400285831a5e13b41f141638156092c2c080050b061424312868501ea058c2978525130e0ddc1f1868916ba344c1f98b248d13248448c88ab0c12083c67246858496160428486250156066c5e68bdb041e1a2433e860917be22bc1108f1f17a21acc5ea868507d6148448c46b38ad215840028583131e13cc1f146898b02066c45c82211e3e2f447d6846b124213b41f58bd48a1302ac002858308de42c4293851f0a123b642428bcd17aa1a2410783eb1afe248448d87630cce1aca342c5b10b062f345ef8bd1041e1a12284c51f0b060014858846f0156142410785b3090a2f545ef867905aa080439887671afe1a262408bd08d0b19e416a90ba8a1312145e6449599ca09b45e640ab8156338a246c24b0b0200142c1848d092a03d40b1852f0a4a23641bb83e312962c6a24ac24b091a160424a8d070c4a1a2434691e2892b092c24688dd0b02018c66d84731799123612580050a4e14a4295851f11b22154094848d114601cc02a8b1a8253238442a88e7000a160c46a8679028604ac3338c4881573ebc1258581000a066c05585090a6604a434280f511ba1d7412e8221043e3c7c1a7830b1c22125429088d900de1e8c018883911ae037c1af8be48ebb092c094868511ba03d42c085330c4a228c1068fad0b0200141bb807316662d042398ade8d0b1424299824b0252149c28f8495091a228c10687d6892b238447380050b06235433c81430256199c630448d86161fbc199875c8253092c24a80ed0a1214cc055856b0ac200142c1819b0d0a074485885270a3e12343c4807304ba087c1858efb0286035c09444958a6602ac125856b0ac2160400285830f2220343128495091a42c429387a317ca2fa44048ade901b14cc055824b0ad6158400285830d0a07448588527091e1e8c3c44809841a0fb482647a3859a0014039806f04ba00b4708479181560b342b480d102311e26594820d138641323bdcbd704da34da284c0ab0a1209942b585f28d0f0ad43bd86051c75142612588550a6602ac0ce819b0d0a149c2848351069e07ca342c5810c4a03d40e845098496215429988670602219405585090d0e03b407a82cd0a3e218c34287ef10b2199c6a0468590ba111443385830cc219e434283330f222022343c86510ba111412588550a66219c18080ab0a1216042c181d10bfa189430f86870a3e0b3c40487890cf20ccc3c8c35b04b21f0442947898a3e160c00290b10fde050c38b8128815714cc05545e98632066c130821e8a6714a4116c52308d5074689a8bd882532ed45f48bed09ca0bbc48240ab8496142400285830a661e2485885270a3e04a416a879111ce215444488d911c20c1c0c681cf03a2074c0ea822d050a1fbc08f813f061605c403988a319fe083459d8153078e1bfc4f188db0d7602ac569808d103908b612588e70d5214243308685101220343ea8edf045a22ec2ec85e911c51d76174811f0eb91e4609487890a3e149c2c18005216214cc28487a3039e07440ea81a1126a22e442888ab1166063418086a9129e22d42ec85d7114222b4117822d0a7210f41e38edf0f2210624a7c301088a378411688a10bc222b41e38d2c926b00140cd830b130e01bc400c25f043d1e8e44f884f06021e8c3eb830b0fde1984342833310160ba4380811f02a51fbe00291ae8faf00140398b288f4701341068987110904a63c4851f0a6600142c18679028604a444f884f111a22dc44c4129800a147c0a185830cf2149c125812900e61e8c0d088b910a2229c45b88b28f47228c18fc20d165104a60e881cf0a3e092c284831f0252239c42a88d5060e1e8a094c31f0a3e073c0e8800502861f5c4828129090a2eba094c12910b11f5e28f850905ea1e8e00281430b0619e43eb88010d521e8c3f788628f471aa40c68e151006378c3d182df02a120064338935031a))))) (q (q (q (ReplayFast.packedGroup 6 0x29b2582c003000a473a57cc29315592026404883a9493153c8e94901852a0b4416782c50cb3000c01a845f00750a564e382948cab20ec49a801908be207a162c951052b144c32a8659052a0b3c00182c505a2133426b803b1201195632a82cf0a2602ac001800505a20d3c1a48af9149200ec22f85750d36151c2aa869305d62264434889f111a051474c4a49852a0b3c16282d114912be6167829500060b141688035149318ec4804915902e000c01a88931066222c0028869012e03ec03d8a48920320cc4808a6c852b0b3c1688833031e0b2c44482c511160a9c1a7834915f229a444989150c4e2c1422f845708ba205c448889b04aa1ab431d8897120212ec58d888d06420bd414a4b1b85d20bac33b811f0cc213ac44c4b05906629a40018581071e223c00d881708b60dcc4ea4915922a144c32c4af9922a144c32c89150c7602ac56bd1a70ae9245600b82cf05a220cc0018581058a133426b84d31202223c1c88375122a29ae1ce839f184929a622a845113c7205c406c01b111d1f8e448889b102e0014038888500a6172c5214653833a066c3294657833a066c4e38653954e29a40ea8a6a8a27144c32b865301562502329c80d05a20b3c32b85130ca6115422887e3139625423f1c513089e115416887e31081194e05585811066250422a84510842113c40b888f06e6278a289c6530b020b3c16583490a2614d457c88930a7a14e444b8ad711312be64068af1938e254256bc6a70ce2119431249c7833a066c431d11903a6078465d451383360b441a783550a26218c4e349cd803a20fa431c2d10a26218c3f18841059e20cc1658839101a195c001858103422b5c3128df9071e273441f4ad7859e0b44289883310c620443f18841101a195c30989510156007441f84570a6120be5db81d7177d1f8e16882cf10660b2c41c80ab000a066c1a7835507ce1f8c30980f3108a20bc4e4883500e206840b7849115ad27260cd821e8fc720440cd834f06aa212c3f189c7843e20d23f1c3e7000a066c10281a100a617340388b008a27218c406865703360b3c16582d1069e0d544e387e31112224c40b84431392087444282fd15e2224402985130c26227c2e68b288a27222405580f3112a05bc26080e10a26213c4f487f095e302ac00184570aea0f042a6839293930b3c3f18863138e203432b858113922bc444849c9800a066c1a7835507ce2c123f1c7e3138e218c4068657000a066c165834f06aa00644e48af9160b087c0384af98b022bc622b83c306d2018a4e4c81d033a066c10e89c9103120b622b840a8fc7271c43182cb05a243ac3f1450f878e143a3f1c80d0cae0b3c165834f06aa1f8c3098951111222540708a608fc717f40558581000a160c0cd8625090e20b422b845d07c2087c038816f12a2222444f88911136221442785c712921f8a4e3c94f138d28b60ea8a7a938f000c1c78863101a0b3c4e38a2d102e278e00d89e295d72a841cd8aa295170754544839b1515297e0ea8a5e95bf29fc88d8a7c938f20340cd82cf111e272c4e38a7a9467224c447837b112d272e00c801f1045218e406865700060b3c1688863071e253c4e5883f106628b64e689d5138d272e0cd834f06aa087c4e5427185ea09c23f1c0dd0fc5272e16582cf101a195c4318003071e253c4e5888911ae27f600f8950938f06744e349cb9396223c4fbc9d513c72a84551839b154d27567fc89d3873e0e9468849cd833629ec642839f1911272e0ce819b12a2007c45489c9834244624a8c19d12a2271e54389c183aa2a9a4a8c19b14f5218e055845f10c60f024a7c58113ed252e0918bf2926b222c00f88ea922b2194480801f1545240644580ff112d22de456837b1161219e43388f301f621f2433c0fd01fe21c2432cc23184e0e94538485f81c2037442f480d8cae000c16782d1006a00ec22f880d10ca121c1dc482f8156066c026821d02de20d402a882e90cb02ac001803b006a117c431c5090ae920b605585750a120ee2406c65701560b4400182cf007600d422f85318a6215d2404c833037220da400c19d230d1fbe10786348faf0014142832f1f951e4623f84688f1313243aecb5103091ace055800307220e3c2a58533884215d2298d1e908d1142600184a922b513d62548574892713447c3449181c6038441743bb927624a430388e6824b000c0028905024a472a152c89b113a1674447424b84ba3842116c003006e16040ce819b21e2087c076834f063207c441689150c3e239c44f801d1f1504a618782ea815702ac0cd8c71054a02ac0cd8c8b049608b42c18005025242c429380ab0336084c45583f1190d0a960948527049608b4002852b00e602ac0cd8af6849704a428f80ab0336092c15283bb0d0a31c21ddc1290b06001485880ab0336321a152c1290a3e160c294867901561422125c1290a3e001429581430156066c617422d825214ac2938934825308b40cd824b077603d42c0862501563c041528129015611ac27884ef050a12344858609120112360cd8530854b02ac0cd8c70825302ac1258581000a160c0cd853309221234094852f0a4a14ac46c837707c631cc1f58c76825314cc248848d0496239c0558581033604a431288dd01ea31f45dc867d09ea32041528c72825314cc248824b0a3e124c09444f58a661244055824b0b02) (ReplayFast.packedGroup 6 0x12f4224818d025614e43d6855f0fb21c0c6b390311cbe054c4cb894701c6013401681aa821f0c5418c86ad136e02961a885f280e70c5418c830f13520c6c4b981770ac614d42b080291356063403989470aaa2614052810f022a157c21f8180822b0c5418c830f13520c6c4b981770ac615844d589410a8e15344d7814113660dec1c68a0a821f0c6418a84b70a9a26ca052c2f306a21c0c35f81530d16013403b80c280e70c5418c830f13520c6c4b98177005226ac0c6834f089601cc0528961098a043c2b185350ac20c940c381790e161c1435d8743068602c2052c2f306360c6418a8973061e26a40bb8029135604540a880d1069e01cc29a83510aaa261405281c102aa1c2a0e0c5630ac2061a08ac5630ac20452039c563002e006c6f6896080530c6c18c831512e60c3c4d4834f05e6111c014894700e615d40bb81c702a2054c068804d00a226b40e08017023a377c07141c1862a0c6418789a9063625cc2238029128e01cc2ba8177038214d42aa8941130a26bc192817908861c2c35d86f7133626dc2ec89a4838307042ba41c78aea045608a81c18aaa26140c3c07b030325044d741158df21c144d4897302ee14d4345810f8aaa2612039c315063200a44a3831b12e60c3c4d482f306a20d1c2b184b309ae132c26c8993137226cc4b082bb022a01dc039810f0de6055635d86f70be626da08ac0a902a21bf437887af03122612054c11f022901ce18a831909b2258426b89b905761aac26589b3063625cc4c984b30ac6063418789a9069e0bcc1a8834700ee01cc05380a902aa00c6018815082ab1bf43808de30de20d143ab87af064614f44c289a5012626ba039c4d912c200644cb801709ae26e415d84cb1366264c25981550df21bf439a86f1021603fc4d381c103f226940db8323048e08d2014c31b06320c544b9818d061e26a41798351068e13044b080290ac612cc26b84cb132626e44d986ab057601cc00b80c7018a01340aa86fd0e021c0c37887af130a022c04689a5135e0d0429e89b70abe10f40c3407385761bbc018c11f024606144c24029862a0c642608961088e0c6c4b9830f05e60d442ba80291d4a031c03b80170062265c15b818101a201cc0714181935225cc0bb86ef02a212ec37c89b30e0a1f1a0bbc123025626142a489b480e70c6418a83510052031c0188997002e3a9400484470aea13044b0830f06360d3c1a38073092e0da44d6865f13721aac2638177132e0adc03b853512e606343a1855f0e0a38cc3e3810d136603fc07e89a7038e2612039c315088e15d418d831912e606341a782f306a20d1c30984871372103c03989ac82ef10f421b89ae80e7131c35582b70a6a0ee42f98433095226dc206844504a6167c14e8a1112f63d6c4d34029888e15d418a8319114613044b0804d00e6005c0148031016a265c15b8dc306320c54179831b12e61f7c4d8830f13520d1c08a81530df21c140bb8181130905de29a8319061e0c544d4832502ee03f461189b280e7111c2ba8535062a0c642608961063625cc18789a9069e0bcc1a88347018a00fc4b5800f01120044039829d130a38744d38123064a038c81d496b807e228c00347c78a6a26a42a78543130a25ac345c32502f113061a7802f0235111e18d8319062a25cc18789a9069e0bcc1a885690a5a1a2c2948523135a26d40958beb0dfa1bfc6f186f10d76111c260802f01ea0472260c9731362258426080c7018a00fc03944c1802e00c43e38996888f25cc4d68b0d135226d409589b1031a01d44a38051088e3094078896115aa2b844f484c10eae138c56e85bd1cf9309608d8017006602cc1288996961b0344071811d161a005c0178997128e0144223825101652fae0a9815100a203440718947005e04724c9c4d109b2038a383c319061e0c544d48325063625cc09185650ade1c1c28d8511135a26d44ab845b08b2113c4d58947136e26bc2ce807b02f2264c385470788760c64187831513520c6c4b981230d5606341a782f3184a1c1c3828de30e86054425c84c701a22fac4d94c25887615ac4d4832502461aac0c68179184a378c3ab84c3097226ac4d9894308be26bc03d8946984b26a4192812302ee0bcc7cc4c238a9a36ea5f5ce8712c1061e5de89ac822b048c0958985136a15240c340a593520c94091818b069e0bcc1a8817702f201dc08c81151f6e3a1c2b784b309b226e44d989ab0d5604144d380a5128e00b40618997009a0ae40a987010e060d14830824512cb26bc2f089a4814b1aac4d483250246062c1798079089626943ab8de302a602943ad82b90fc2265a071c0e312c2037c4d840e381c603744b2499b80f2091c058498381f60ab4086497f8a82388a4afc2d109b637b24adc52708ae15d232dc4db05a2196a4acc95912fe257c082895a92ff03ec07e899a92b3260c4ac80ff12fd106e29e841a97d318ec7e24be58666475237bc44d0ded2bee57d8b3719ea085c58b4afb993a2bec1098c74966f083c1068b369783133c2ba4bbf889e384a5dbc4ab08d92ed687680ee963711ec2ba4af984263974517c667040125be2de83ff12dd27362438a2e9397032c5dd4513833a144c480caf9150d144e41d886714d90b3e4a882c593962734408429585a2240428980ab00060b3c14a803b09ae46ec3508574852b0a541624af995f2)) (q (ReplayFast.packedGroup 6 0x167c0f2849c82a715345f2414d8a3a0c1c0a94141867a1a9a08ec34b0d4d04563208ffa821f0f742bf837681e3084c2d881a70e321c543c28d790f762be41e740ad8b0a3f840018a068153132c2ba40a5a0623a0437b4051891611a2018c2b50c9d00a618c831506360d3c4b980290ade02940788319062a00a4018894708be26ac05289b108b626b41af8461136e1ab41a7831b12e602b428b843b031a1e4c18c8315005200c44a38455135e117c4d58461136e0c6c4b980a51362145c2b2843b031a0c3c4d4834f05e60d1c29e85390a8226cc4da89850ce22fa47dd86a71372269c31382af0b3a0c848418de10fda09246f189a502a2022c0544031814a00a418a8319063625cc18789a9069e0bcc1a3810f0062155c08a89ab08ae114422e89ad135e26dc0288e930a7a14e412a86ff136626d435d867117d239fc7dd89b900ee269c15780a90642053208ac34705e60d3c18d831506320c3c4d48029014a043c0188973015a26c428b81150152054437e86b90f2a04744db8141135e113c4d6835f08e905060148565062a0c641a783470a7a14e42a089b3136a26143388be91fbe1a9c4dc89a70c4e0abc841411d85e60c6c18c831512e602944d88517061e00a408783471352045405481510dfa1e541a78031015a114c22c89af135a14e41af89b508f219c42fe90b6822b0d1c179834f06360c5418c830f135200a4052810f0062155c2b2843b0ad625cc0c68077022a26bc29e8539136626d43388be91f7626e44d382af064204744db84590bb226b42b889a500a2141c123811f0299047612a859d1bc104562278453135a26dc0288f331d2500c64b980ad1362145c2b2843b031a04544db86ad0061045605089731362145c21d845d08b226ac4d6807506be01443f8837113e5043e1a789730ade03c6068811901c502b64d884bf096a26e45f489b2814b00a418d8319062a25cc0c6830f13520d3c17980a5136e117423084591356251c4d680ad0aba130c25b84c5137226cc4b086130c6640e45ac89a7132e0344190825105564542056c31b06320c544b98029014a26dc22c89ad0a36114c4d78461128e11744d5843b031a0bcc05680d11d261bfc38186bb021e0c6c18c831512e600a405289b708b226b4230894700a211744d5843b0d560d0c4dc80b30c2640e400e8996815b0c6c18c831512e600a405289b708b226b428d8461128e014422989af08ba26ac2b7843b061e26a41a782f3068e0454056878b023a1df41ae83a707ea0dec078411d868e0bcc18a8319061e26a418d8973005210ec05289b708c2251c22c89ad00a2146c1a7856f08ba26ac08a80ad08a626bc0c690d10c2626e4355810f8abe418429c80f1936611944da40ad8e06394c0a980ad00ee02a2052c0290ade10ec18d8319062a25cc0c6830f13520d3c35680a5136a1444078845b08ae113c4a389ab135e14e408789b320c212dc1bd87030eb2397c3bb80d1022a0e9c1d4835d0b3a434430989b8822b005c00d811d12c1043e18c8315014a26d401480f1089e26bc29c84571356116c4a3831b12e61444356843b031a043c4dc84c30b3a1eb43ec9030821f0d3c5f440f186320c3c18a89a9063625cc05289b502561444014843b05e60d1c4d680f10a6e14e429d89b3135e261422a8451128e26ac028825502a63e5c37f80770d763a9c059801b12c103c618c8315135a0c3c4d4831b12e602944da812b0a221ab4014856f0aca10ec0c6834f05e60d1c07889b90e0e26140878141128e014408a81531c1226ca0a0c31506320c3c4d4831b12e600a421d86ad014a26d40958511031a117c22a89ab135e130c1e384e70e850456356818d00a2054c7cb8de300ee1d5c82a84c712c1043e288818d1146034472f8de30eae130c25c84c7135626cc4b088071d4e3bbc00340f1814a0d3c5f4846c814b19c4014856b0d1e0c6401480a508b615942b5831b01e2141c2438e0b081103c618c8315014a228c1ea8eac814b0c6418a80a5063625cc4d6851b01e218642328319062a26e435680290ade159421d856b063625cc0c688a3061e26a41798347136612e48ec85850b7a17742ef8507135e269408f853d064609242af8f6f0e0625844b6909281e300a42b5868e814b0d3c014856f00e7184c32f402986320c5418d8973005214444da851b135a145c4d883511456134426984d5135626e44b08073177a26da039c34706320c5418d89730a2226d42a386710d4e189c28b89b10ab2228c2ce87f3049226942ef8ead216d00a618d8319062a25cc18789a9069e0bcc01489ab00e6043c05289b701e215d4294868d0a46197c4da89b90b3a055408a89ae81e30c6418a8029135602944db844900e60c6c4b9830f05e60d441a3856901e2133426d89b312c20acc33886a70ca21a3a078c319062a00a44d580a5136e26e42ce8141063625cc73289b3099e038c0788bd682830c6418a8029135602944db844900e60d1c6dd84d3028213544d989b90ce225842ce86a70c4e1fcc4bd82490a7a2592018c55f0e0600c20aac319062a00a44d580a5136e1124039831b12e60c3c4d4834f0aea14b429489ad13620d7c25e85e1134a41f43ec87010e9e397c1d580d101c6005c08e414186320c5401489ab014a26dc2248073063625cc18782f306a20d1c6dd89b309aa0acc4b041159362) (ReplayFast.packedGroup 6 0x3a4338892a81d319140ce82a311e6160449880e911be187c3028e3481d324c443e819d054623cc07d88470c8a240c2c0800501d21cec492861d027a2184301812318a922c632280351c66240c43e800504a619c4458873b027a252c43048b1926219142c08e3b11bd1cee2c0819b062609f472a827e84a70674151892b11e500d643e8e3312060c94001819b06aa0d3c14a892f1c6e211c39d88df057e0b1c433889704a6390c17c82f710c222c410e8065006a195a129c24504a623242ec892c9c871aac3aa80170cad1cee0ce873b04d238dc4238295125e38cc2c088f310ce190c4958671126238ee30f90189c6f0a544978e330b02067416182c911e6190c46f892b0ce224c430f8605183a38d665f82931a8524ae481887d033a001449581450262315c5f98293187538ce33b846c9273067439dc6990545135e0ce8c15052632da180c0030722135c49c42a981a217f4309861701ce24c446f886105520c0439d81f69c4f0cbc3f882e89c470c2413e49398156000c82d8ff707250cb619691d08b9b172c2e6893883a3066c0e88c8a9793115401c4b3b8336438243fc4250ae904ae2c0858303360fcc47a8b3b003a2062092c1250256048c43f4181924222ac0c0885c95bf1ab435589369517066c0ce8c69151607840e98cc6951706740cd8ab314bb2a2c56f4653858a194a417ca5d179220ba70ec1710932219c082883a9c2f14842a185749c2b135c1dc4bf581962fd2709c0cb18ad14c62988574849b14541264e09895a0e32701cfdb15c137f65038dfb89f615d26fcc543096215a42834df7873a42325dacbb508d12db62df84ff07b92b1e563821316d903a616480e8881b0e6c2c8840c97e3032c5f84df384f603d26efc5a1225d36c66f283f101461dfc6d889449b9300441c74d878b2e361a6ccc009007e02d48a04d67a21a38d478e46b1845e1ac479f4d5b82ae382a684c0cb15d9341e56d80c915c9329604b91090131327e6d88d8d00ba0d9c0a3904e993b085c78d4c97841e0bb25e4c1d303c22f2264ac1e10ef52e761bd807b1739278e60c80cd18a124561368c1c84cf0c541334531899a11a2039c531214a14c414a807308d114c614a80ab099a01cc29840dd81ba037c46e4107820e278c48a426584ca07ca649c29523c931a66348adf074a0e7464d4c6994fa32540eb8c6894bf41fc3968ae094bb299c52f8a5c967728e452081d51e2228ea4aec4bd098a257257ec61321590b4626d82d10cb918560e981d515350b2e58c8b3b041e2bf2133c2cb0c2a09fa0a6c2670299255e4ab84fd1d3530de4ff85430806389a1e5cd9907951f961368f2d03aa442c3f24c358b32467c2c24c2587f215d2611c39b1fad2fae54b835d14f2467c0ce8a9b03ea0ef40ea8be98736223a5f2c5450a92027a586c1c720250f7e02484f70aca158420783de95c316547c8466f883a19ba56ec27b0ee6395c8f9862295ab0e6c83f4ad182ae03b2508c3651c823f42505c0471431281e236846b13e712a4240857493d317d479b8f2c930b19f44c249b78b7a3f54000838d12b60f82416c82d1cd926d62bc8e4493670e6c72190a6935f15fc31149ad86920d3c17549ab88a2117c04b49a985263ad21e4c39b097e429a108c39d07920e041e8849909be08441b249a78a0207924d2c54f1fb9265e7ba8366932b16c46cb496f89f62eda299c04312dd10c621885328eb311543ac46c38d861d847f649939bfa07120cac5f7032926262728ebe930b05cc4ca497b8a86141a4b9c32d066e04f24b6c23b0672072a219c5b1086525ae1f88f2a92cb15bc7014961895a0eaa4a3c39320b6151428f902d0ae91b2617a8fc10e8e0b8a126c6830d9211da0c0c24d0a3a06021f2c04307c924fe2a2844f0ae924f60218a18900f162c79147fd89a646323f9c5f5050d1fc61a38351047d0da62fa83688fbf0fcc10985d48f8f105c1c147af8b5e17dc3fe47ad88de47d23cac46b08d213b43c9c4a50ae91df628083ff07f20ff4024848908f615d43be878b8a9e3ada3bec145027e0c34805477787e63fb23acc08f21851d5e2c785f50c8e3be23a7c20d05d91c5615f829f068e09fa383c5b520ad07e60fc81ba8e0b0a6414d82188e070e7c7698f0e8dfb08bc0eb86f38d62373a377c3ed1de11afe7ff8f49089e262235ac0f3057e15b2346c52f01dd1a2e7278f688c9f26347208fec8c670fcc75d462b807600d422f83b88c3313fc6ed456da1de03ca2aece3703491566232853c8aaf11b423484df08de365229ec13f1fba050a29bc04102ae387c6cd8fdd027d14d60a085e28a5b13042be4529882e1ad228dc5931ab5139e2c990a089831cb43b38385097f12641b08364896b16cc23cc2131ae911d624c82b6888f11a426f856c888b0d441aa827e879b1d9c3c283cd06c5110e2d883eb229910ce1f58dc888371cb43b383831f4a0d8a206c7b5229a1db47d144098d861db41cf81f90705071e28081c708d90fd626f893c87ab122472d43ab927e11b21d4c48916a10ade1cd82b71d5d0e9e2458b5086ef324c07743698b2a15f21a1c57d073e1cb48d541c78afe140402481c686830e6c89682b79c8246aa15ac4cf01dd0ace2c88f2a83f301f401041e588da071e568846a83830fc47bc41ab8c560e4a0c3c33f237d0606748804f207905de21f841a82ab))) (q (q (ReplayFast.packedGroup 6 0x1244440804e898f06740cd919f14ee083451d404f800600dc0cd888f1066205c427801b009e0884442404f809e28fa248c003029a00dc167433b833a066c3fb425b8a72096a0c0c295006606047f842e78c3603ba172c19b044220d4419884100a620420a6c0330a9e02ac4a1814d069608e40c441818336185c133867701dd037624880dd10a9054e02a81810b8e2ca2029c05311ea1e3a0a6c0330a9e02ac265857508ae11744a18499000616040ce80050336198434c84b1076607d48178099194a0cec08f850310e2054c172813505ce01bc14a821f00aa131c30f8829029a171c5738b4316821e3c59e87211621053648f885d029a2482263c29515be06740cd81f505922bc4263889290e32d44281819d033607d449c80050b0619e40a18afd10e20d6c47782d301d6186c14148ef81ce045a458c00308460e3a019c209030e00ca441cd251d1a3212421c19b0506211c4248839107e212c421860506f63492174c2e9061a0c240764881833a066c0fa487d8322063c4084871863619da430c003000a097c12b80988473000c002858304722b8a42fc8891f3a074206ec49101ba20e2406c851058b0b1440b880d1065215e0ce819b003e31a464a883890a3066c7c58951111121360ce819b13aa218c447482b800600ec419888f054a205c00d8aa68b97172c44844918922217c4224829800a01b445188551112238c473881d009e17243c74813833a066c7c58109105d202e48a8ba68e2f2cac38b8af68fef28ec6658a388b9b066c1a3915c80ab173402a88aa89d7000c2288455007213ac41947a59da2068a2cfc59f126e1684489459f8b3e168c48844eb889e29a43f144c7913a205c41988911132131c27545cb9136172c44240558b9a0154428479b973e2e541f68ad2829b18140a645cd8f36013c2e6479b9026014c42e44eb832213aa33bc583026e19da2e6c0551049171e2e685c68f1f06740cd8b111602074c521405592aa015440c46c992aa3e5a0c0c181104900b60ce819b04c600b40f846879586083c54d45eb80a6172c2f54645800606740cd864482ef224c0bb888e8cef04d433c4645859a00dc0fa45c7916a171c45c441988c2106207fc829103e205c40880ff0cad127612c85e28833160c22a832b0116178a15cc3210d9106e612a81b905560ae2195c19d0b0611543a585e2857300746ef42af8d761e3c3ea80af08320fc483b425b905614343d241a1884a000c0028583013211842f140bb884a000c0028239017602620b1c1f70a3a058a019c6450ade00cc14a86990cb905ee0bd886d00fa20520bdc07f00f6206a0aac295034100d6001846108ba00e2019c6990f3619dc0bd80030c8a416c2b78035033a0a8c2828155059a37b4019802d04b60414475881f055e114c5ce88ee855f23ac47c819d033623dc0f9859d04b233545d18d05045e22f212dc88310ea0684440859d1a7106860ce819b04c905560ce82a30d0e202c00b81a110e2220c15784b904b621b40dc824502aa335444085a308ba21d212dc5d91102167c69c41a1802e067408288f90972068415c88bd067a08fc2f085d904b623bc47b881f0b3e01ec05242b9802e089c15c82f30006160c34f835b0be202fc2f1845100710ae6122832b05721aac0c5843b0e823b7c35d87f71336127440f846111ed06860ce819b06aa0d3c1648d690341202e0ce82a30d0e15bc0cd8ded06aa0d3c1648d69101604140d0c8bd11a6272445281a118de2dbc1178c7e901706740cd887110da25440dc8c6f03c233523cdc67702f6000c322905b0ade00d42c0819d000a066c4d585190d32109411c82a319ce025c28280b908b602dc6f681f506e60d3c10f86871016041443a88790f3621aa405c19d033623bc47588a50f370dec59b8c688d0f222c08288688cef05ec29fc699183d14660018005012a115404f44d788b2178a25bc5110a1a2172250c59d0d0d0c9628a8519123105ee31380030c8a416c01a819d054608247f2846d08d219dc0bd8505093e0c9426b8c4d10e223a40918856864b039c836834f16b105ee313817b0c5e066c6058c17050e306a0bdc19d0546000c002887111d205ec47785e108aa22f440f809500f22d4a0bdc871064a06740bd8b5300fe202a0bdc8710a7e000c0028077135605ec4758709096e0dec3cd84a0901701ec45e881f067a1d2e12d823e8c8b1914386cbff0d3702ac338c69d0ae9191649c80ab0c8a324c34d85750ffa11a232dc003033a066c84d4645806a24e4282819d0336190c322865b03ea222c44e862d183d196e49c80350a0a067460289390c8600d42828c1f0cb611b424989628cb724e432d80350a0a000c2c0819d033600ec01b826303e60b1c60c846d08d219c44b1846f0c3e1e4460e87e5174d196e01a850503362fe2322c939006a141400181cd0cae00ec055849315ad141670e886710610aa643680fd106d094e30a8a7903ae31e2074c19d033603a40eb81e116c103a60ce819b16d6074c5bb40358d3219847198035125e094c33880e9120624c417d8301033a21f460f8c0b180a30542cb812d09be0c943308bf305c614143a58c170e1a16e46cb817481d3240c49882fb033a0a8c479887d0b0203ec423865b09b63edc2fe80d105522494312851523ae1a0c430880b0246213201ac19d054623cc01a8e331162) (ReplayFast.packedGroup 6 0x3dc2a682d3099e132c2f7c65b1101129e31d83bb0c062392169c0ab0b0615d425382d28bd3132423545c9809e00cc055854d0d3e1a642e48574856b132415a444980661124055804f01ee1a7c34c85c90aea1324267819b01de12640ce85e88b93160c2b78305094f17c412c84a70bc50c162b780ab05ef000c0ce80050b0617bc35984b085a706740cd81f2849f1aa4355893a81ef00cc0cd8003009e0b4c14180f70b0609fc18a8b3b0cf2093c267834708921114055819d000a17bc3cb424f88ca15b207bc2d30892066c14180d10e2a111402780330156000c0ce80050b060d2415382950592280c2f785c9049e222c41d80f70cad093e0c5806906522bc44478885113a20cc26186ab01f6042c37a824f068a0c1417b889f0ce62232127c24f0486226c2ec88868b93172443445ef9286132c0bd8575012e117411f85e28b930b2441889fd10e90bf607d865685a7112401982d3099602ac4a18069009e000c0ce80050b0615d40bd843b08ae26ac22e869907c201c42f1869f0fe235a434b829f1ea61d740e88877115623b448f891d124222440c5832905fa17242f741d18b02171c0e8901313862ca23aec86f1146207447188db11b201ec2f5463b8c120eea169c0ab05a60d441aa875d089215d401980ab03361324267863b0ada05aa3aec5650ade1e5a3a5c003007200d42f9c0b906550b4e1698033099e1d2c01942d3927200cc0cd82d30be61d742b645f3806611243cb84a30d3e24e4169835b0066112400187970c760c6c2c0803b0ade1e241ba8069033a066c42885f310be20bc32b8857021220fa3cbc0330d6608b2169c29505a51e26019875d89921d2e3598699089212c20b5cb5102d51c56019819d0336190438a470d90d601e440c46e38072280c22a8bc08c771324267819b01de0a0c06e8499033a12942f4c63b17b505ee265845f0ae901a601980ab02f601a4265845f01bd01a60bd825f033601a42f4865b069e087a31dcbdd17ae2eec5d390af178917a64c3817b00d202f4386459f889215d206fc54d0ae901a6440898702f6167c37180b700d216041b98065006602ac2f4884f111e224431d854d0aea132426684cf01de2254152883301be0d7c5f1463b930e05ec2cf86e3016e097c2f945e98dc6261c0bd80b700ca01a401980ab033a066c2a685750992133c077863a8b3f05ec2cf898702f60194034804f006602ac001819d000a066c28c809f0a9615d426484cf01de22042f4863b905e254c06e45e981de16041b9884f112a20cc447889101be0d7c5f18a63073e10d45f0459f84be160c1df90b9018905ee0278003000a05ec1138095006617a426584cf006e15bc2668881058a167c31d9131054918ee54d822f14ad167e01985e9099e132c001803711020b14266819d151e0a942f4856f22610a962cf82a482f7000c01985e90996133c01b84cd009e0014440817b0e9618ec33b859f0bb6025c371474b800600cc2f484cb099e00dc440861682f700cc2f484cb099a000c26780371102013c0028411012e1b8c443817b0cee0ba2371c19d067a420233bc8c1119e168c443463b9126221c2ed82a48c3716e46d24617858a2a9a21bc097086e21fa307ca5917420e945ca45e9930e02ac002819b089215d42f4845921e6183a2f4c0ab089215d40278003033a00142c185cd0bd2113c04b90810bc517a6002819b130e11240378317043e095c05585750066160c2f18699094f10842584497894e15d2224c54d00650c660bd8879104e01e4462431390e6208403c88be85d303a452b42e78aea133c173404f809e40ba173c0c30182098c501414d833a1d2a045c8090299013e019804f0a9e0cfc3c4404f809e022c019854f015606842ba414d960a467a027c0330a9e02ac0a6804f099e15d481788b1045b1a6425841818c7612c2027c04f030208b418980ab033603ac0b582830c3619da116c33f045909864a882a5154d08b6019854f0eb906061168b51009e060418d80ab0d2e00cc027822d0a9e06046dd833f026a0c6c0a689390156184c13083a702dd098608f831b000600dc43e819d000a066c33082e700e2116456f81f505a60d6c120826085cf000c01b887d033617a410f8adf04820974130c2cf1116222415c888c845b0cfc4084181809e053401985810cee060426482e7006619dc2c1822d08ca19e419f82e8845b00cc26480ab0b02160c0b490d7092e19e461b83728303000c01b80ab0b0206740cd80f30c4a05ac1a8834f03e22032027c14d0066153c2c08005009e01bc036818101da08b418c8625089209845de444981ba03b43fb4319806602ac2c084c90aea100c86882e78c3e0a5430b422d83020014027806d00de01340a689390066153c2c1819b0bd20c6410f824104ba095c1168dbb089e178a116c0ed000600dc0ce819b01ba20bc419888b1136223c40b895d055a11243cb4181800a013c036806f029a02ac0cd81810cf6099c1168f0305ce1fd20c0c0330a9e02ac3718181105613242ba8829205d20ae2c0819b10551b8e019854f015616042c1819b0dc619e480e88290aea289c266882b81de187414148298336113c43090f08fef1fdc14a8ff09023418c01947f7800600dc0ce819b110220bc41546178c7619720c0c19b03020a0c30b8b508e43000c248c0371101013e001814d006e)) (q (ReplayFast.packedGroup 6 0x1ef43da828902021b6c31b8b31072a109a04ec1e10139204627b84ed163611a2406c1d50b2608bc38f4801834a03e67688f3c804703e401147f795ca033457647df8bee16dc3d9479797fe43023c7c1bd06091e262d88d7f07d63bb23aec5b30f691d562fc87538b6e19e238ac04914311c367c1906f0e17126426f8d968e0700cc6f346f59d2a1d3a373c7190e6241ac7af874e8d670fb48af906a8d571da42e246a988060dc234fc4d511dd1a6e2678e168d2f1334348c45b1c2d1a2644380068977131425d899e8d0f011404f41ed83da388233cc5971b6e3d72339c04123311956244848b0b1918ee2df8e748c1f0ebc2518390805300a4348460787fe15c2301c42d0ae9172e2e58603139e18244eb46038c0e18144e845cb937626e430189b083f70b3480f41cb8396447c0fd834b0541109e213838e880b10141b845c98e0a072208dc58b20d24094139811b06e9167e5da80f48abb13b42ba45418bee1c1a290c39f03ae16543d88fc68a3f074c2ae450f89a228aa275c5211d36141a263c98b16250b2e28f902d059506960f081a4879b15dc1e644098b221022253c5b322d111262fa8e828843114c27543d9885226da192c5b11b450c4e29c850e860b164438142f793a62baa174c44b0dcd0b9623784a682c70c1c0b142d38b66459a168c5b30fbd02b62df80ac8597004c80842b38a8a0f62157c521177d0ab62a291c2853f10d46e442438a4224fa120c4d112b507f62c48d6e82f716cc77a416f845e105c7c98de9211d05362c98f9481ef085c7b5407f855a0aec47c404f8d0e2a02019c033009e13342c0807f099230c430e40b5819a306a034c0cd1809014e0668b52809f01a402780330932000c2c080050b06066c2e480f700a602d40a683e10d36118401a845d00e20e3c1b9817915f605bc03d894905961e3c20b889280f7245c43b807b104905be0cd8afb0b0600141f0816f042e084c63b8c790b620fc4159417990d622b403d881882df160c00283e103362bec47a82cb082e245a0a6c0b5006602ac0bc40b5806602ac06f80330aca1a640a680b5076612c205ac00300a601fc34c814d08ae05ec5238069000a03dc03b85830d3e0cac03883e1033a013c0b78d69053e1fc42e48ded05ca02d402a8a3f1652172c32b80190caa03ec40a40b580fe02ac05a417b96920ef20a6c0530aca1a640198003071e12c2029c0f703fa17240348033093202ac4a1854b0aea1604227837308a6000c22a8039000a01c42088421083e014c44288a9103222d44558a8b003a16840958ac280a716040018039000a01c42c1819b15f60534029919f186a185463d8c7715ea16c44b5414d800600e40028071033a223c40b87e31b8a028c1cf8b0e80a7066c57d858106e605344868053104505360ce819b151631a41ce839b041a290207bc5c900d200cc05580030b0200140cd80f71286152c2ba8455089e01c401c83730842107c21280e9049e090a07bc033015603dc0a6817988b2037a0a6c0f707ce172403f804f006612640558003000a153434c85750d3e115c22d838f0e9610dc0bc894f054a295c5cd8ba30c9e2e4a07bc04f006602ac0018005029a10dc2a686990aea05ec07b4179852a3f120a6c5c90156167c0348583000a0f8402780ab033a066c21d82d10d32178c34f8d690fe2053411f829f00e20904121824f10d622b440c88b5115622942a082af159a0ca4385805502f2047c0b6424f849e2b1a168c583000a0f840018581006a1174230838f06e601c412182d101d2093e0b5820f15a503a60ce819b110a22a417480e914b907f62e48069009e00cc05580030b0200142c1822703fa0b4c04f854d0bc615d401a845d08c211641c7837300e20f8412742d383fa089c2e480330156152c2ba80ab0066250c2c0844f06e6000c22a803900d20014038804f0a32160c210841f049f090c168824f0f36183c733424f848601a40ce820f049e221452a81d316e90b460cd8b67158e2da4525839d1151093e1218069033a083c34488851592074c51f424383362d8c5bf8b810d122b2a0fec2270b9201a402780330156000c2c08005033615342ba816f1286108422a844f007201c434c837303fa090c5f58a94848716041b9884c83fb013c034870d000600e4113807f0b0208bc0fe84c706260b1433982d10c3a41a430f416f8b06178c230831882d7083410b8b8082d32b640658ae881ef22c425840b582de0e9c0b6407f806603dc03f854d0d3202d41aa82d2816b01fc02780330156153434f869905ed01fe0cd830501a20a0c07b80330156000c0ce84c9099e132c06e869f048600dc131807f047e02d45a8816880ff01a4182819b01a20a0c01984c9099e0c94027824f0486005c06e80ab00fe0bcc0b54325914620d407088ae849f062c0c788308487220407b407f8d3203dc34f88010066133c266819b060a0344141804f00fe21bc46988e5107222ec19480fb0d56090c3aa407f8006013c01984cf0d3203dc34f880103360c1406882830992037426584cd096602ac0028f8b006e28642518b5102d23f246cc8067049e259403f883b109621144208753106d01fe070887b11e2243c49188c712520ca407d843f00fe0c944bf4305889203dc02780330156153434f86990c760d541a782cd058e0c142ba84c901e605aa31dc0330d32) (q (ReplayFast.packedGroup 6 0xaa646482a917e5198e6218005024a160c1dc8547098e0f842f08509025a21b2263c03300060ee4234894708521234092819b07a60904331898f0a7223dc2638221042e22da331c03300060ee423489470852066c3c8847d050612548d245398066066c4c788f7098e08848d14509885e40721dcc125000a160c0f24125922200cc14281250772142429c8f4b0cc631343428cdc8cc711ac26480ab086114e601980ab0a8a141a284c3b9006602ac68f85090a0e198a1dcc3b9189e0f1e0668c168773049405580331e96250c2c0854b0a0e11ac2648575089e0dcc229845508de126420889111db20a143368599070e1dac3b78d8d1af21e0c6bb8c43189642ac84789b31afe14e41f68821120e373c71f41258772244476c8033050a000c49b892508d60494331866d0cd223fc48284e5078e313447e850904820e3a336c91100660a140ce8c3b0d0a467a334c46d08d613242378911006602ac001819d033610a44708509071e164c0ea8575072a0ecc78381f50cd22262331c033050a067465c8d1f0cc641cc60b82a31a620a4c4744125926e0ee4236849908d611bc09285390cc6244476c846f0066364c1f588f68cc7244462782df19bd14e64888ed90cd2248c2cc857d1d761cb41c383c70266313a092c93708d611bc1dc89111db200cc14288ff120a049449185990a7224443dc87b71d763c1c3ff8d79087a0f1c28683990cda289466f87431b9e1e32092c033050a2414235846f08da12644888003000a17dc331890b030e3eec2a68dbb239623a421d8329136a0e644948c4f1a5e04947458fc910b124a60c58539082e13842728a091cc5248e488819d1972139461d48e19222338416f8c50877323844888033050a02ac1b58c4b1a26336c47f86850a0e150c2b285630a12240c688837b077223ea24ac48d1222125446ac2df12720bba246c03303361234638483d83360a0c001800511aa472c481883d01fa239e5d3891517f123864948937125e244401980ab0b02066c809906f12460a0c49d893f11c2199c34788e6927f248c4888033050a09b4672868518a924ee4888033050a241446a84e5127309b462a492f922200cc14285810336313c66f82df202641bc5ea8283125e34ba49bc033015624c62a38506925f09b446a492d83360a0c01982850852220c46a492b9886032c5e649298b02066c6179013139524964888033050a066c6178c710d0a321a491c91100660a145d786851799245e62c891381962f7a488c033121f3164486c0cd1841169e1f882130b62068c38c8efd0da21e142d348f799c6350416f8c5291e716cc33c466f85a636e478b43af875a0ebc33747958f2a13dc23543dd8b7a0f74301c41f0c0523c67a6848912860dc21d7c57f06e50e262448f4d06e20ec41d7848909520dc41d68389140e15d4292824e823b10d4008811d0bc523be2768e0c91db11ec88748c58b7a0f841f1841f0ab90ebe23d83af06e122c610f90cd044122be52a8a8d045e2a62293c527163510a666e8c4d05be34a2140c2810622088a048c08d012200da20ecf27200e45c2087c4a3095221cc20e88af0afe043a20ec4a3083a27cc214410f8952128c439810f075a0dca087c4a9094621cc4f9855d021d22be337855d07b9229612e8e6e913f250c8ce489389d6376a291c58722fe148c8374887876212bc1b88fad1d0921f610b826d21b510162ba83c10902101243dc4811e3d21e610786b086eb0eb41ba44af875a00341b8844f1ed9125e257849690ef0ed42ba487387fa3092438ce0d0ae91e663cc81508d571e1c3554447895a111c83942cb88d20b2c236486ba0e612b41658468823b04745a348618b2e0652127c0f5049e03ba428c1d71f191a361f988508c770fcc7b183628a6b053477b868c89e73af480144298aba11aa1ecc67d05a102b60568429161614d40008e6909ee11941ec40ad815a10a42de863b0aca21841c78e09000213cc1f048618aca02b421485bd08ba178c23484ad028118ee31d846a8abb13dc2ae463b89ee13b485485748a6b10a42de838f1faa12a4232824107b913ce22c8534881f34741b5ccdb05be312a0b2c1410d4e178c1a58bbc815b2154214838f006602b42de8a0f0c763f54265836b076605942798a3686d710a41c78033015a283c31d8e0116d905962ba840f0a860f72056c429071e3f5426585bd015a0594337836b07ba1a74730416588520e3c7ea84cb02ca3ec46f78b6c90bb45141b14857992a3dea428cdcd212105962148b6d127a0592427ccdb170608bc65a468d83ae164c2d44671952629441178a8689fb30141f2c0cd1875059642a8164849f0b2484c416587ca059421491251faa213c876868d06ed05ae1278acb02d62d8a1f2c429001a3f544278fb082cb10a41f2834f10a203cc07a909702ca13f46f6800d071e115c33844fd8852425c2de83e107ba000427e838f0aea0ecc6f648518852215442843e587ca21560008a1887cb0f9421488519faa2db4427c38f095209021f2c429224a16f407980f5212e0f940b690650a5e0f72425c1e703d20d6a422c20d0e363b0a420c20d07da20a43a7483187d61752414c7310e521b443b38db300b60d8c00e81a2904f100c70d482383aa3ad240ec5b3102b083c77e42cb80260b2a3b8c293093e1dc485343c98ece0f22213c5b90892) (ReplayFast.packedGroup 6 0x219200fc01f0cae03ec43a4065833a20fc42488091066168c663839d1999013e0c7801b00ee152c05582510aea12cc26684cf09920bcc4408065009e023c07e832700fe2bc4419407f910203f4033811f033601fc578889510d203ec0ba87090de2042c06880e11c46222207ec9351075023e063814e80cb063c055854b04a215d426682f31102133c00d80770b023d4404682c500ca0de4063888b048a023a063c19d1201023e47588f911160ba440f4065899a220426484cf00ce066c2358137056a03f406e827d062a20aa027c2f30156152c12885750992133c266818f0036089c0198003000a0254353800500ce04f42c08881006602ac0cd83470696031c2eb90fb00ca0a9413e864d0116188c047868f009e217c084865685e702ac2a582510aea133c32d818f831e0b3e1a4854b00661a9a147c13708d5023e0ce819b105e222c049808e84a3152c2b784230961063e00d82270a9602ac0d08792829f2544445413b852a175c21a82a5109a2a9a049d16f174d023e0ce8c05150e04245e2401b811e006c049837b106e2204460854b0156000c0ce80050d1204ec00f84cd0aea114c46685a1151d04ee4608003033a00143448677003e2a3a086c3b90659024e04788c100ee019c08f80170126024441b886d098a039421588bc81cb0ca407d86ed1305024e00b808f00ee152c033811f0156000c267813b0aea22fc2158453089e115445e88cd1186206c01c86ad04aa1bdc0c891f10dbe1aec0688de320f6053c45d80e510a5006e00d854b0932104405580031b8a073437184990822006c6e28eb3011e23041bd88370126023417e886c8127007c262818f055601dc03380330006001404a881b02fa112c12880b10dc21b94378810d051e2abc54989e7068a0bcc16c82eb117d023e00d84990822000c04780931b8a073401c837b059d024e047819d01260dec44082c5150d0dee2a580ab06f50ee601989ac827701dc2a58067023e00cc0558003099e15d404f8453089e11540be813b026a233401c881b05d6232c42984b7059a25f417986c8812702ac00180050126023c01b84cf086d0ab61a791d080370674156801b0546421c31f83d308561254229845511020b141dc4495833a0a8c2a580ab0f2510ae0ce908707a6000c0cd803b058207ca1e9c54b0156000c0ce819b099e1cf41618575017207cc01c401b8a9602ac00d837b899e21fa00dc54b015621fc1568c15000606740cd84cd06f622f4475883b011e00dc40f85db03ea006c1dcc2a5156d0dee1bd808f011a20dc07d886c86f7000c01b8aa311020b12156c0ab0553128c50f409f8156000c002809f0a32152c2ba424190ce141442341878aa6060a092cbff0ae9048e0ce908722a503f60ce819b105e299c5328be914c5019e0198285015600142c181250772019c1138123030e03f41f085e308b2151c80e8575098e2ffc3c8846908fa20f207ec067030e048c1dc812500660a140ce80050336151415688c508d22ffc3c8847d03060a0c41e849511be20e443780fd180a302c1178b52830f04942178123077202ac0198067044e061c23481250b0610ac1428003000a0f8404c84c70482116c47d88ff120615d41bd879108fa24b20c3c003000a2f92091c067044e0ee40928003000a0aa41e98123030e027a091c12507720aa41e980670066150c0918465044e16042c1819b0bc6116434d8e170f2a1a9c1a383490c2e09fc13e861d1d560ad230bc0670c2e0ee2154c3b90156150c232858100c6019c09280050b060f844a182a90aea2ffc25185710d0a220432d834f058e185e079906d0c2d1a160558003033a280c42686708c2f037430b466d988619a60668c0a8c2f06745e68bc50a7308bc5a544d7800606740cd803703ea12361528616855300142c1841f07c1048e00284cd118a02ac2a184cd0aea089c2c183d309ad019e1dc812500660a1400285830336019c091854305520f8424684cd131e14e2246c06700660a141dc8123000a04942c182a907c227fc47d8543033624243348e17131e11641108907114e16742468c888cd30ee409180330a860a1403388bf094a0502331cc570bb3033460f42a980660a1403385e1117d048e1dc81250156048c1548545083e0c068528574855300cc14280670772048c1808125000a160c1f082a908ae38540cd83ff0a730884453848d18e23dfc645448d863e338c10b8b12863f083c18f42a980ce00cc14288ff000a04942c183e112060ee40918301122223ec1bd8c4d19ba080c398876708d20f9c23784d306ce34441fc855c824700cc1428067120622fc1dc8125000600142c189090a8e17842ec83e1072623fc4838469048223ec1bd859d1a41019e24683b9024a244401980030b0200142c1854705521194031836b0cc60f844ff838f0852019c0a084a50a720e6c4704067800a04942c183b90552244405585470b021194031836b0cc60f840c3800323ce21b43348c4316f6048c18c885308b6019c173466992220ee405580330a8e1604154846500c60dac0018663000a04942c183e113fe0e3c21488c1073a061c8f388c705be0b645ad831908b60b9c34b80670d36233c42987dd106d198e055803308ca0ab42f089430a13230c463835f11810aa61dc8547024a24440028583098e0f842f085090cc60b7c1548bff1189)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xd1c804409180ce0674002810d027a0244804409f80e600c423480670006006c1c98581033a00140cd809f021a0a8c843813d2362057419c850f10860d6c160803b0166195c417810912a102ce0cd82830036000c1c988891466220a04fc067000a190c04f90170279027e1208073006211a4033800300360e4c0198581033605742a3850f23b20d2413e861f182a006c0cd88e72349024619c834f053900c60398033015616040cd80910062027c30e80f30ada0afc1a480a90c863f9a054c5430151027e018850f012100c60338031012204dc0ab80730036000c002809f007602cc04b82c514a20c646b4873b01e6289c09186430a2502ce00d8067000603045678686813f019c0188091026e055c039801b000616040cd872104c6030c343809f144e187407982c70ad9027e01987e10c86151c0a04091812202ac04a85750bd21e4204ac067000a29240a2409180ce00c40ac803301170ccc1754031815603b40458575011a0ccc018408d80ce00148d0408b88fe03ba039c07301160234055857500661a9c25280910c860ab43494091892612945ff847d09b902362aa85470119023e019800500ce023c755813c811f00cc094408d80ce00cc002813f028a0c6c175408b806602ac1a3869480ff019c002854706660512032ca43156a0fb455f402d85ca00b446e404f9f960512018c03306120baa016c2e507761814493401f8336094c8cf401b8036114405589410926006e00f8bff0036007c2a8802d00620d2405580030aea2f246f64031806600c48ec82c323a100c605584db12be1d2c2ba402d8aa2007c00d803301560674166802d1282136c018829d23b100c60ce819b069607ca016c02d003e0b3400d8067000a15bc08c8031067e04f407384688063007c166856f023200b401985e10aa2006c033819d000a0a748ec81a10312027c073813c805b007c166802d0066154400d806701560434199897d23b2175c17584db1f6e0c3418785751ab6113c02a80e11651007e00f807f00621154322403180ca006c00f807f0582190c163803108da019c28084691fd2000c1c880ab033610e42ba879108fa022c063804e81170ee41a78067015600147cd80911e8101fe2f7801e80cb00c400f8003003600cc0558005052a0554045844f08aa00dc708824b06a201c434a80e1155100c600f80171101007e03f80310036023400f82950116474419a8518803f006c234807f021a007c0ce82a30062000c01d80ab00ca15d4351847b02760a72046c07f033a00c4033817d011a0a7414a85d709ad01fe0188077000600ec00d8067023e01fc22a808d0482195c419888b10d212ec072808f0116190a047c01b112e223c0018391011e18b4045889c811f30ac1cf8c28811702ac7f4830080ff0b1401880030076006c03380ab000a066c07f85e1012a05fc03f8643052a175c0d085750ffa19442b682831f16234c44488d7117606e4471407f858a000c01d808e809f3e2c46940318bae000c01d8031058a006c1c8858109ae2a9c14a8551009e15bc227865d06e601fc31e902f048101fe16280030076194c5388be914dd013e001803b0062135c00d80ab060100c6001801b0722019c019800508aa03141a5835105d6007c21c81890a02051200fc067000a15142a981448037019c01980ab000616040ce854b0036013c0188575099a133c264803b00fe1d6417380c5077e43ec1a5835104be421c3fa82a503120bac0458623154e1a4c07e801f10bd01fe0ce801b009e000c055854b006215d4267803b099a0b1426b85db154e19c433b4031809e006c2c08f510a96000c002819b0ade114c227845501f600e403f82c5006201bc0854031809e11542a585811ea2006c2b78453089e03ec03f82c5000600e421d806700660674002819b029e01340ab90cd1c36081405980310b9a087c0c4908105d60d543fa814508ca1894284865f1f1622bc15288d907d62b0a018c033015600c434940b3833a066c5298ab315122a5438e8a7c80630b14001803912a217f41628033111e20cc44d8891102e131412a835f016622543708ea10c261ae444482a5006222720a7c04f08aa152c2c08f51003615bc229844f01f601fc16280030072066c085c22112a2108203fc003007216040338033015600140cd8ded12be43b408b834906aa0d3c1dc82a5031204f4339869f043a188c34980e116522b0c5d08d5f1a02328c4a68d4e809f006c2c08f510a96019c01980ab033a00142c1819b009e133c166802d0aea114c227807f01f6027c0f9834b06a209740c482eb00e204f475591d70c420384594810b1cce236448c8921123e247425e85150941042e4a481d11145027e1668ded002e046404f91d70066160475586251f6503ee0558067000a160c2808a5a81c3171c8da409f889e114c21d80d1059a00b40cd87a301ea099c6ff815280ff152c03380050f3e1562027c54b0156000c027857508aa1242027c5ef094a0b3a00dc19d0336006c113804f0546421c1e9807f058207c404884a5013d01fe0ce804f054618fc84383d30a9602ac3c98065800600ec22984550919013e027818f0a9602ac2128575099e196a027c54b0156013c266887e809f220402785d704c1013e2c0888106f6013c00d82271ea202ac16280fd08aa023424b8065003e223c43480fb14d6) (ReplayFast.packedGroup 6 0x16aa030c2a9071d015623e8794807700342ba843107660e3a01cc591006f0e6c219403580063962019c3eb088d00b62088534803f0edc43b401d8b663d1a00dcbab01922fba00cc7751b8e1dac3d4857903ae3b1431485aa800f14bc030816c800b001c001c0050036007c0018019005a00d422b845b006e15bc01c82cd02320074033819b1652356c12e821e803f000c00c802d006a115c22d803908b200ec01980ab000a006c34a801f04b20974468401f815600cc002801b0d2a000c00c802d006a115c22d803700720b3422c803b03360d6c10f833d11a1006e01a819d0fe2007a002c003003200b401a845708b600dc01c82cd00360674002819b013209640f94035803200b400d80330156000c0ce8005033600d403d805500fe08e4039807101c21a5418a8eab0d1e0d3c0f9865923c2441a03fc07b00aa006c01a85830bc60cf401980ab033a00143f890810d2a01c4070407b803600d42c185e3067a00642f9802c80ab006c01a85830bc6015412b807280ab001400e8071165100d601a8018803f006c01684591265007600c802d0036000c0ce8583033600d400e845708b600dc01c82cd093a07ca00ec07f003200ec016819d003a230c02a80bf0172007a02ac04d209a066c110801b00ce00cc001800500aa3aac490807b012e04d409b88fd1236199c42d407ba09a00ec461802d0aca006c0cd90cb00f605aa03fc04d033608841f3801d000a006c2c183e1009a006400b802d00ce047c019800300fe118c02a83b51d56252445c88ad103222d40458077012e1bdc09a81370dba229c459879d0625022e01d88a1000a006c2c183e707c200b42b2879b219605e203fc5830b020f9c00e800500360f8400c803b005a067422f80bf01720dcc4a488a1003f0cf411f401d809a0064016856500ce00cc05580050336088407086951d560c3c1a38055027a02e40c44019805a006c2c080050b06006422e845907c20dcc03f801d137a007403f802d0032118422c85f100e6066c0ce81f5112222ac109801e803b00b400c8461000a11642f8807300e2066c0ce81f508ba16042c1808b104a2244733801d0675022e03f802d0032118400284590be201cc038819b033a07d422e858106e6006c2c183e100060e3c47a88a9110a04ac545407f805a0064230800508b217c403980710036160c1f0819b033a07d422e858106e6000c1c7807e8033220400d85830bc60cf401680030b0200140cd80190832117c22d832b071e0f841b980b7130e023c070807f95e2223c448888500ca252457d839d1665006600c895f005a15bc6f682a707720b24161811701a2006c2c185e31ad201dc5788adf005a10ec033811f1136205c445888d113a22240c8825506420bd47e082b920f609bc6f087390e8e1aec2cd827105c202bc8358db30fbd006600d85830bc60cf40168565033a022c8658123210200644a88833020e115c3f1401980ce006c2c185e3005a15948658005067a00cc0ce87f1210202ac2c0819b058a006422b83e100fe386c0b58695202601ec07083f68117022c4e38951011700b405d8077003615bc2b2843b0006226c40b82550116029405886dd1baa023422b838f054a05dc0c08896811b01cc3f1408b902e226c01682c508ae22442f5801900e700140cd88b0807700b411381a1044e006c2c1803b0bc600d60168003033a066c22e8461006a00dc16682648077089c045819b033a07d4016856f003616042c185e30be211742308459205e0b141b983191bda00ec039834f0439022e0ce8670803320d440c8019110901fe00d80670066067400285830bc61fc419e82eb2102051409e8e1b044901ce001801b071e066c0b580e88063105c6e5402d806200b40558073205e04942b1916500fd01ce0558073005a044c2ba8067000a022c0468547027d02360558073005a044c2aa8574811702ac039802d022615d4033815900fe04d42a4809480ff019c019800500fe151c7164073805a02ac03984d50aea135434f8ded07720232039c469015600b426780de806300b400d8067006602ac00180050062133c2ba854f0a861a1c3eb81448077019c6f68117077219ca018c067006200b4055800517fe15d40bf84fb028900c6018810d0c86006c03380330006412c80b87d70d0d00c6016801b00ce00cc055800309b615d40bf86870fae019c055802d09b637ea016c02d015600c401682950ac600ec32e40318aea134c018403b92de019a018c067015611ac27d8530805b01cc00d80670156000c2c0819d033600c40458091066e0a8c14e862705820afc30f902f02fe15d425980c3005a1324268902d007602cc421882f0cae042440988e511ae168c06040c38b02187c00d800317b6030c26484d1205a00ec05988430cae042440991a51575030e033828f01b9030600d91a511b6239446b82bb087e1de2048c08b006201cc03380ab0b02024409b85490aea030c30f80c1011600cc82540c38156022c04885490aea019c09b803100e6066c141847d1055024604580910a9e11b2060c7fd005a03745ed4091815615d42f4846c8117019c0198005012204fc0a2830d011502460488a2700e6066c01885810c3a0a0c0168bdb00e600c40488a270b0218740cd8283005a027e0648c1c812300c4234809f0122190c0338033000a405c2a3813d23b2)) (q (ReplayFast.packedGroup 6 0x27544ce87c70ed61dd43608dc7004206ec03c8187130106f62cc8aa5154e06f455084891bb611a426f82e71551099e0668259025e094c1338c1704a230642c987030602376c4b483d50b0e137c1f38c1f183a36b460d43018e06306460983a50b1a0bf67458c1b09be0c9217ac5f51a4d0bce2188e0885d3339c6c38c0a85c316c417042cd8bea3462097c2cd025e0b92173c499132906f60ea84170b320e6c0de87a50f8d04be20b812e85cb094c1e342e187d63cac24c8556859b094400682cd04b10b4e1f690be859f338460c8f651a710b1e10e800d058d0b3610e82c7a1aa0eac254803a8267032c5e9412f8cd204b611781331b82021c096812f1b9504ce2dc872b0f0204cc6e742c58b621ef207dc5b101f50a3e11787230e620a3a099c13321550b060e9881c857716c41bf42b99ffa3fbc8014253857228640248253185d0ae612982a9819a2fe2129ca0b127a1c5412982a916b62bb4156c24118a10aa61298c42854f02b462642a58b661ef2151c39d08350a562d982131e8d094e49e8252851f3cd41698d3484fb2a4c0e98d6684f3002455342539416094c13c89dd019618645a5427984a609e413e828f0196186456d428f8482032c30c8bd684fb032c30c8bcc84f3336c59082411a2909c60658b4a803b083c00e4267819a29b2129c253019a3f947d8849908de26cc60c426588de11aa131c59303aa09862d9887884bf165c28d425d8b663b92004c0090009096606580cd174d095e0668c1884a702b4128c0cd1829092e1b7848107b90906106871c84730fb41ab41d18046019a0bcc5b90afa1cb43d987a91b661b040f0839f1e2e00846be87c721f903962438f70817f0ca438740b98bea0312057c39d01c9001e0e88c4f0172001c05f80af17e63134120817918aa161c8098238848331442c880c9175e12246ed846909be314c08a8dbf16b5008e362872d073e07840118f3c83a3001c43580ae81bb12242348ddb095612942778963003e1aa205cc699000f315c05c8c4f01ba02bc6218c2f000e07448b98c5918a231345f9849f15c2380c396839f070e201453a841116b608f47848da9039a35f457640078172313c06e8c43015e313c8b980bf18a2163c3db87830472004c1c48123091200141f38977000e423c208824e817302fc62782410496091405c40f981f23c3a125c587024a121c7c1906f09f219d425884cd0c39090605f80730482091604b8c56848302e4627423f948e27cc4b340b98172315a0cdc0131c32464478440bf9896066c11f80af189e03746178241017e3144621839b0af2039420b8b5b1e12314c0e68f8881cb3b340728382848305d4626423f8d32066a05fc0bf0b223142060c7a1215502fe06080be844b1adc35541a5844e072a0cdc19b18ad019e0f087190f86019c0d2421d89de2d320cdc0af189e30bc625819b18a60fac6288bf3189a127c15b419b8182066a0f8cc4d15aa2fca0e8c5950b1e316a0cdc01318a6458c6214159a2561cbc0c940af815e30ea08ccf691d9a03963b7846f0f06142a057c0af01ca07440ac40e5843a066c0578c4f044a07c406e823f185e313408c8017189e03740ea8c5518a605e43d98db301ca411c6ed80ab09be3a3a11fcc4f01ba30bc628823f189901ee2448ddb08d2167c255807a847f315453a81790f6a1ecc3b68db31e7a039424c8f4c847306745d74225939a066a10ec0af03e207ce256907308d2151c5fd41f18d3202ba08ccc4f18be317462d85f70f6a04643b684891bb611a424c84ab070a141c1ca8fad06e10746256907308d2151c34c8bfa8373100c1b941a18d6e44aa0cec0c917e5066e6258c4f185e314c621820f0d561c6c0d181d518a1063e10b90d90345060662a81798bee31620bbc1d3073a3faa0bac4ad08da11a47a58bfb128e38245858565001a0f0a0acc5990b26316a001c0031e750556001853682a7000c8c5414f800639aa09dc0031c9104d60018d9a8257000c6c14129800638aa092c0031ce9045e0018dc2821b000c6c040e180061612057cc3b015e315a059c10d022d02be61780af0166038462740e598a2315488b8bae81c30374070859701ca208c628412387121224786800d095e43542548e1710e104663de871b18b62ecc62e81190a522d7a08cc0031b062bbc7898c44822f122407ec0fd1bb504361c484891bb63eb423484a90a0d02ce057810d0165033e06787508227075c75a410d890e3e0c837852312f502be0578c568213003478683b11ea20e3a057cc2f189e042404b80ae82170e7c3ab410980063814059410783a635f207fc0031c0901ce0398f8281fb37e423440fb87d62d52055c003015503b61d281a503c203a613491c681cf17e47b340e585262fca070c5f50bf2318a06fc3eb041e3afc58186671ae903762da85b91891031e107918e818b0fb47b040c38bea4282030c01100c20e42060c5b10b72311a05cc0b9188502fe3d9857d1b1a1e142e28c528167315c6258c2f016630ea05dc20f1c0e1aaa05cc28718a502ce6278c5118a62fcc14980910fd102be2cb8c5118a62fcc0ea85b1135102ae5ad8a751b062bb204bc5f518a902560e98eb48123371c355408f8d7e422a046c27901e9022e1a78df480ff1d7c886407b8a4a141a039c4ad0952128c2c384870a460dd42ba4071a1123af40a640678bfe) (ReplayFast.packedGroup 6 0x7d45438eab1f66218c4d140ed98ce1ecc6d9857d078a03e460280cd000e10640768a868833003408b8a4d07da2c22166c2cd1a350fde6f283f1212201f44a243d38b72338a062c0c515990f2e52383ab06fe259a1e1c06121c90efe2dc85b519d10eee2dc8a9e87730ee42fb85f51a8d0ee66a185f91a890ede6a085f71a790ece33e866a87630ec45f88ba4876303240668bac875f083c38c873103463a5464b43918b16107212dc43d04b5056e2b4815a849711ec12542958b260a520bcc59102f10e3e020919a81e30fc4078437f88f627ca0cec0cb033903962c380e484bf166412f437b8b1230ba1b0c3f9075d00860cf802086bf16d457c418d831a27121abc58915b9019e0338ce0868b32d46ca8cbc867f2fdc0648bb8867b085c0e0433b819a300a187c0cd18110c3618f8efc8517291c6fe84f1140d056e0ad8fa6845715d427884670a5614f2033cc89078a019c12b800683972d4c0d2c0c91695057e60f813581922f7207bcc2101922f7a033c06710d632ea033c3c500ce003408b80f71e1a183c4438a4713e503de00681170b7232ec5938d1507da0c3c54886f480cf019c55340df8b72037a033c06701ee16e40398b271976306410680130396032477f8977046e08ec5eb835b09120b0c35a40f7822e004c65d40679a2a019c07b40f9980a03245e240f7964e32ec42080130349019e1e2804100c230640648bd7022e055c0098cbd041e0fac03384df02aa02e62b28f2880cf16e41e78d930efe11bc6d9880f0ff50186020856102be13c429e40239b3e423a010c0610b3203e41298661017203dc11581d500420e7c8e48079026a05e401187190e461f0c0338f170fd23cd42d585a90f4e17ec14587ed0f82156c3254135939a34bc871834517a901e634c8d1a804302e403c80f90042094c17e8345026a04ac0648a60826b28fc193813485fb2c840958aa0845702e4115412181922f5a07bc0b900c203e41298ce103aa03dc66d89cd19ca438c1a28bcc81ef01e40908020817301e4030859901f200841298661017203dc0ea839b0e4a0bf4095830d0f1e0cec7c481790826008c03387230f8617ec79a87c10b510cee39283398d3234c2186c39b03aa2a947c48aa885fb0e6c0ea835f164903de1958d2b03a60e747c48d3480f3018407c802104a601e407b82fd22761c6406680c90046001c0018aa10752298217ec079045703e41298d1501920d145eb40f780c203e467083571526008c38c80f719c501e603080b9041a08ac89d8ed100f108ae05c820d00c203e401082531a560fb4820833f154d04d600180068173018407c8ce103aa0e6c392822a80c30bf405c80f90042094c19d833900220c3419e821d026a0d5c51f83611642376c4b490d512ae01821b0c1d5074a0d7e7c48b2886af008407c8253067f000c11f433d819204d456d433986760bf405c80f90042094c68f8339067a0cfc6888345875208fa19fc1d5074a3e24691433d81922f4a19dc2fd0172075407c802104a6083406680c9231e001c149833b0022065c0498d3107520c3c68d433b85fa094c19d8d1e85fb337405c80f904a603245e6823f0412065c1d3849919ce42bc67240b981f200841298d211a560bf45eb8135164e33842dc80cd000e065c1d483a71a72345469b859701710bf606480f8847f033400340f9847e00841298c1901f2001c281820916a2126423782fd00060ea45368e4718250bf64d98c13000641bc536880b100103e660c8253182e08fc0108c0b0b720cf4572812b14da096417e8c13091211a460d8499041e03e217ec39f03aa0bf460e87570a7d0cf660b81d50b4e306a193c0cb15b501e60ea839b00f21bea14fc6eb0abd08fe1938021182a004460c81d5053e3b74265823f1826302c187813515c90cee2dc8d210b260754129913b1afa1c6c34c8d270bea349419d8d1120de140c69185a7000d0cee3558d2286732c8c0958aa2866f032c5eb432d8f8614d2195cb2702562a9a194c1d51af90c9e1298c16864b0324536431b8192304a18ccbd3062b032460a43138202305a187c5b90d650c3659281351a3d0c061028d5a85cb0fac5ec428f824e0172146cb251e2634ba097c72d0ece04bc6fb4267878e001a0a5c14b04990486589812b1525033e0ab80410a0608244f289a51c3d02fe1f681210345008605f8b7b04a602fc5c38b8b171207540108007041e068c38c87670f0a1a645c787f3171a2d442e28487170502fe1298021000e099c14780cf0e3a098c18f80bf0a06082469184a918360554119c0c917b1033e671820916a212641808ce5019e08ae34c8ce6819f11bc2d88a171436164c1728233045611244f487e5215e0a3413580ce86030e9c173cbcd0192302a172c5b10b26075479a871f1b8e17d43558ce5090e336a147cd2d04c6337a133c2530042001c6958b5119c2061e2378d35045e0a3c0c387671afe345424384890ef504060648bd4817f105c2cc866119c6082411785b9093220146cb8f2b1d661dbc28686d7010e040405f41bd83a62aa20ddcd91211d061e6de8c96825f12641b090b280f313a4853402180a604bc08f8253036e096410e82670b3206f40e982e5082e07d401084891bb6404c2c3846909be12644028d9707961dac2d883e71b661ea469a8d3d11e20e7c71c89a08043105c2cc8379077a))) (q (q (ReplayFast.packedGroup 6 0xec08482bb183e304c60e80c31835042604880330e06162c01d810903760b1c09a41bb846e198c69f8d391a362ab45a883eb03ae1aac1d2846f19ce06ec3638dc703f1042604880330e06162c73d803b0b2e0a4c0848f6503da003416383ab01ca12642248ce483db00cc0488e7b0e06162c01d8597049e04266b68dc70f6a17d469e86ab1a31023e5fa8ba88067023c048803b021212b40f68c210066304c2c58f83183a306460585f71d5104260478091007604242c48c21183e302c2fc859721090426047809100760efc1dc8a01140a308460e8c1b183e08fc33e85970ece1ecc3d487ab053e304c2c5810914da306432381d70c161eb4600429f87d63afc7ab8d7f0e0e0d8c27184e1082a12f4239829e847f308460e8c1b10c2307a047c08f047e12b4167807300a21062167c091047e0efc047803b059e0b94809810901ee03241738bd714c22f6c117859303ae3b9a172c23f0076024404782cf1a3a346466d85f7210a164c68a42cf833e162c89b913920e6347468c859307e906ce0d98b39036908fe11f803b0122023c1df81b700e6346c66d884f0b2e07f420c423f8076024404783b9071208fc68d8ce70b16421211fc03b0122023c1c483b9077e0a4c11f858b021236dc127c293036e16941678ec50ce108fe68b88f319b5023e01d808f095a25848398469001a137c2378d9519c62aa469a822f00e1031e35b8f3e811f00ec048823f19ce033462b815f045e0efc1ae83c51a7e1aac35b8f3f2122081459680c7011e3dca11fc3bf0b2e08fc1dc91830bf208bc0fe80f6847f0a4c2cb83bf214219e467141758bea3232048c03b012200845fc83c5047e00ec048802105ca02445a886550e0505562dc85b5190104860908d0d0bea343a090c5f90bee342a063c4a9022e05540ab800d071611941274091818e02442568f83077e04840ba42e581922eea0bacc13006700cc60d4121895a3e0c0288419095a014406482e5088d03960908c18812302445c78b910bf216d401d859716ca031c5a98293012a2944072817517050a2e307828a8123031c1df803b0122323c6488c8b0b2e17e43db87b30f0636342e280731905024606383bf00760e241b681d500e60ba40488d3f04c6460a048c5f91842350468e80911b0d0ba60ea87b5101a35b4174436d86da461469c436d86da00ea1c4c597046d0db660c8d391a760a4c2da867919c1031e063803b16a6306460d8bf91816164c1fb801c8577165c2c98c2a83db16c42da8c2c830f34ec2fb8d36818f0aec256803b036e0f141b680e1018e0a243218fb3205e177470483931f8600340f68958818f0aec256803b030e2e245c58b65018e2dea0c3c3c519fe061c1c483f7876e0e3413183cb99ca17dc674438d991a17dc64843898b261ef475a8dc703aa3d74638418799c232240c3846886db1634256907308d207cc278847b06da0bca15dc03b07120a4c15d4389878a33fc1dc803b07120aee5c783c519fe0ee464782bb1a710e2601d85971d6a0e2433c8b8903aa2d921c4cc711d6a075467042bb901a339a11bc5931a7107b64318a2d154d05d65bd8b8b01be2d92047d0c5011d03b633e8830811f101c22b844f0719019e1ad823703d900ee03381750076067412c803b002621ac16584a909460f1410e857501da10cc0478287032e108c0038f39019a1c6c35b8bf91d4619a2143c6630bea09140dfc0cd183903b61c48ddb04863db2047c03b002621ac0df842b0cc500ee009886b037e00ec04780ed07961062076c2e716a211bc435801301da0aec2dc801307da0d9c3b488451cf6048e5dd80c917f103b65a8846f022e048a047c2e70b7221ac0af85030596128c0768419140e0eb4047828706e903b6435815f0b1e004c07682bb822e341a01dcb5108de004c43583a9022e0e9c01d82cd0247048c2fa8b8f19ce2cb41f683670ec61b346bc878307ee34fa091cb8d165633941f683670ec61b346bc878307ee34f201dc3a70752004c43581bf0596126401d8c131706346c68c8cdb0b1e109a01dc013043a21ac0df82cb0952128c24c8123171e00ec20e4123874e004c08b821d16a211bc2c782bb16520fb407683670b721d846728123072a18da0dfcc191a7203240668bd718a20e9c6708d370bea06fc69a425984b22eba219cc1308630334625442b8b1e0aec211c0b518a509d660e80c917b5065e6eb848b04ea065a210c1eb20423b840e4823b054110764358ce70026045c5968aad074a028c7bb82131a7d106618d8bd086eb2f641a2c0c9183508e668d85f91a3907d61f68b2882eb019c4358174832f09ec8f289ae82eb004c1d5896d09521a9a091cf491ffe128c21840ed87da1ecc6c68d7122020d8a033c06701da33040cb84fc81db32ec03380f9180a033461d8b51074e0ea4067846f194e32fc65a8b090b7217d411c406780ce12b4839846909be03e423783d50689019e0338cbb22ee330460280cd187603e40918cb50b16042407641238b1e330c2da87b31b1a32f415d8aff201903b6244815b20920dd427a846880cf0f1403380ed095a25848398469001a137c07c846f091205d46338cc3150e32d42da8863074a111c8f686fb07ce170c58440ed80ce32f48bb8cc10b62163c3d987ab1986319c0768cb500e632fc323867d17fa182c134826d08de2f140918daf01e6) (ReplayFast.packedGroup 6 0x337a04cc00f0252038c04c8f09039a04341008b2101762ca2100c5b9032e34741868d16832f0b4c422846f0f0e065c235409981c604a40078c83047a043457b8c8b07da2fe435582130da60dec1bf805b008a29ec050839d04020262071c129084e003c775823d1e1244740e68221022a47ac09180e3046603dc683830d8b720ebc40a83f10f0a063c3338ee881c70c7c6108ae518362e9c1d780f107e21b44134880b00ba121c07141158912045423441299c96358c6998e4b190e3c240e6800f1dd60c34094800688971c44823442b88da10ac23544479a7e17d469e443f965a17d4595443d9eaa338a21dcd1707162aa221ccb13208e338a186c2df061910de592820d1d3e35f20f8c1f1189510d61ce820916a210ae24c846f1369109e007823d12da25e2210c4211aaa163c6a944218b2a16446b041f183e2314220ec1e11801101e18f81fe83a316440e8817887ef083c2ea43f5908a0fb44ed42d3908a0b4a1f2c5910b2a34e21efc5b91bd5068e0d18857034d068610781a105490f566bc912a86130bac184808a878f2bfc1f587630f063ba21d6c00b00690eae03d80b2874f17dc1c543a5873612fc8d542ed89120bb46d742a9873a0aa20b8c171010508463ba87870ed208421c9c5f518f90e2e1ce852c87130fb48a6437f80060a4a1bdc0cd185d0db6280846b08da1324258854b07bd0d8624c846f1421006e28089cb00350d5e20883e71b110cd6727911486531194258854f027d0bce007812885db43ec16490f485d3161c80942cf8fbe19f42e842c78a0241ba092cc8718ce04941298c910b5e322a092c125193216f404e8a72824b0494643402d873e00b2092cc6d18ce0b3c6448253024a15f4641839b0b7a0ba41638b6485d3322412981251eb2126475b8c2f0f6e35e41748c90859f322412981250afa1edc6bc82cf16ca15cc2b886070a0213b427b83f910e630bc29380cb17762ffc1bb42cf8e5a094c64885bd059e30bc174cff518e10b9647688c4859f14043e68e7d08221df48e68386824b32442de838d0bf2323c09280e11906071c1bd8c8b00aa2bdc1a0849900a2272a02ac5bd00863f340f280550ab90b2e2ae847f0f290b1e023841a851b0e6c1468f58805b00b47b442bb873e1a2a15cc39b0553106c2be429f88223a22149c2a9185d0a362748f06810305c4040428b87da0ae2048c091075d093e36a808483570fcc0d5423f8b260ca2100c411004506ae117859304261a3425385a10d610506106820081231e146f24011845e080a006c00d00222584048408f811e03240668bb0823b139416f9050821f13cc76240959d6a02544e04091821e003400880ad0122301460b8c1f18160aec0a08129183e30842fc80ad182e2fcc08e8c1309ca3afc60d41418e0600845fc8589183a45b460d4091801a00440948663015a024408780ad0cda050408e81ab0b7208fc2fc890e847f04742cb857d0ece1e1421985c5084506ae6608cb5197630ec65c91771986163c2728ebf1979050633180ad07ca02440a0800d002210d42dc82870b2e0a4c3dc87eb035505060108703019a0dea08ec00d1dba12a411f857f0282047211fc00d1dba0044523837f00c508de2c790f68377055463b419b997e2c245e28f1318cd065e26f91b2821f066c00640738d6e0bb2038c3ed0e0d00ee2fa8ce4806717d455540138bea2e32006c0ad00e600cc60b8033001a01c42c590130201003601d801300660034689403b8066305c019801300760a4c699875519bd00ee0198c17006601c473d80130456337c14988f31a59004e0198cb910d600cc6988033032e32e43138071021e0ee400980330076344c6958d331a5e2a9466f858f0fbe0e942db8d8d0f6a0d942748636821f00cc60b80710066189c0874197806632e401980711cf6189c009803b059612641158d131a5634bc6968aa519be163c3ae83a50c6d043e0cb810081230334627407380662e1a038c071021e00cc6438071021e06ec01080710066024469881bb00e200cc60b80730b2e0a4c11b8f0d1a5e2a9428f826d1e9a2f5211bc073093234ac8578d2e821f0d84087881108d906ee05681ba845717d469741bb837600cc65c807100260a2a0fcc78b03110276280804903c901c601980ad170e027465c8d1303f2003669884ad12c211a4006846f154a34ac038822f19bd07e60568033182e321c04e8cb9004234cc5c385f905261d4c66f409d806602b40fc8cdf1a2621ac6988013190e305c04e8d330bf216dc115858f1a5508ae3de8845022e2c9204ec033015a34ac5a8846f015a21ac6988101058e0e9c04e8aa483f70a345ea41f9806602b400380ad078d07ce2db8eda83db0334621409d813a34ba0ddc00700660f1a084c34f1bd9039e2d885b919d902460f984ad12c241cc234800109e213ec23d822b075a0bca01dc03b001a0242061c48b06ad024679181eb1dc23b0402fc1c9066a0a847cf81fb00bd00ee0068420806700cc5a9803300762e2c25680c920e611a45a584df08de0f546ca8b828077039c0198091007606dc3818e7b0b162de45c78b8b171a030c5c140e78066042407341a58b16404a084c5b51721039e019809101ce162c80981a481cf04240198b91171e2e0c0738b8a821300ec87f803380661a6408481358b7216c46714109812200cc381858b1cf6)) (q (ReplayFast.packedGroup 6 0x2e3a0c6c00b027642f2009c013171d040605f802901ba2e242c889fb171604045c385b1058a1ecc369871b0d6e1f140ed8007219e2734566816b16f62e341f88d7d0e9e11e47178e5d226609ac2f3805d03be0c8c33f818c83b70374029410181ba121c0808b5a82072b3486790bc820303745c580bf00522e242c889f913f606dc1d68b7b159a05ac2d982a504ba11e471786b703b60b6c1588a151f71037606e82cf0052002c05f8103219e27340808229076e0f2c1828259965617dc5974229939a433c2bc820907521264402876b0e5a1a646d9843f0dce125a080cd2f0bee34cc60b83a902010376167802904b2001c16c80cd139a067460e828701ba08a216cc259061a00a212cc2cf02a6161c08a81bf830208a40df419d833a0962167c2cf0052002c05f82d9219e04d4192852905b90c962c88d2b19c234d45938305882e024216ec7b71af210dc66f42d98052040c167c2d9000e02fc09a80cd182e0b3c2944135826a43e469642d9805202fc00583ad022a039416c899918a2310c2c8821085b30394014800b017e0334334831f04220b3e2c88c188423291447b8d7483bb42d40d341d9a24616cc2db8c608207002c09d4029866202fc0148a51020607645ab8b8303ba2e442da8b8b07d63b5c3b18d790f061eec5bd820f1dd228bc1fb41dd886a2dec0bc8b8883b300a405f8b8b03b216445c441d9817e0cc40148a510422040c5bd89cd041e2e442da89f9171a46047bc82cf02f209740d083e903ba076416c82dd1bc1084607f82090752126485a8801171107860648b52820700a41988487170d00a601480bf0662078420b8325060a345c1ce82110db60f4c3778ef116520f9c020839d183603245ec81570b3e01bc23780a120b2040c0414305817e00a40f083250b620e3c182432595422aa401c8aa683c302fc1988487154a34b466f81e11a550c1668a81e119b508b669785f71a6500a64e6802881cb0e8467485af19c500a611680bf0052105c198832501ca0edc1e581e1060a0a0a072c0bf0052105c1168325077e0cc415d8305017e00a420b822d064a0efc20b82bb092a0392192c33115262aa41078324860b0bb422a40e5882e0c140724325877e2aac5578aa914da19f40648a6105da28fc1f88dd11bc90a0e07b826d8bee09d2116c331017e2d4423d820906f21a741164199864a2982014c331017e09b4014849d03320a0c69681e1066202fc1368029093a066414183fd1a590a0e586821f0506088418f83e287fb0ff410f82ed06250ff6107822107fa2c3469543fd85060c4c1f1c0490a0216f473483e3085a1df41fe887308ce1a3c26685ca833334bc0248501161a087c2de83e317b62cac1f381990192245224ecce919ca337c671867d00921404586821f0b7a16bc1f18bcd16260f9c43e449799ca338c8a18b12892b33841078d348577164415d402986622aac5528aaf161a087c1418f7b044228fc5548217005109b638a8209075234bc552849917aa09b44008d2a88ab34d422a8b2689270834592449180a21c2c74543f78b660fda246c5b90a51121e02484818b7a269a0ccc20d033100a6014867d1375118e02182cb9f9a079616581e488c31ddc84a82d086630cc453a866d18a602fc5ad81e118a110762db838a881313fc7f28fb11d1612642378bd103de2f5a1d7c58702a50e862db85b31a810cc61988052871f105c1ce8ef2866319b405f80cd066229b21b0c58d0e0634ea147c6d1051d0cc621180cd183207860f08f170cde102438942d3873e1072145cfb106c23f92118c5ad071508a62fb890e82e315fc809413397fe37b205fc00d190a003405f82d3001a04cc22e80bf02e2347c69482291a2208c4100815708a6348c0ab8d25078619f41c7878921e24652118c00d19ba083c691422999ba0ba46928d23041e0bb466e8d29189a10a4272815882e30eb40218c15019a31340a2c1570a02050c09f80f186620c2205fc45d026600346948cdd170a2c8c0a28d1f017e2a8c00580f101c63442078c00b1a46083407883f1075e09a43688a311b5d02fe10685b71442028c0b88d1107da3ddc420828b017e20a478c83a1045208c40ee81410da20b643e48d231bc2174a0b8c2e91a4a348c2db8c9d07e219f436887c907ed051600684610b7a003466e8b23041a11740998d290b6e2e1405184630a022c340248e7d0f9a34441f3841110523c640a086cb05aa37040b8814488c70034100446195463944024820088bb003418c4457a1f6465c3fd42ed80820bb222acde514523272229c48b0b3d0bb60ab89cd05d9113e1f385c287b704fc3c5853c843f14040e38eb71c1a227c1ed408b843e43c404543c386aa11146fa437f8b1e35721bdc21707e6016a125c4d9078104ce0998233801a3212099c00d026634440868d210466092c60a80c917a603340678c4c8497347c5c28b230516092c551846f16a20c360258e5085a7433c100424b8b720a2c169800b154508ce0068715040309446264133801a348c00681331a3e043407f8d250fe6065e34c8d268267003438a861902663132094c20907862d4208ac70309fe092c7d8410d801a3372071c5b9032d02662138699001e0264071810d1625038e2138c0b1c96337c78481cd18e2038c66d83ed019a001c0018a93073a393410b8ce281c7045417340bb808e) (q (ReplayFast.packedGroup 6 0x33fc1fe87b70f661e0c6d98ee900e902ce01580a91e9a12641748cff005e1224006807b0772097c059839511260dc2059c7b70f6a1ecc6bc876d1b66423466e84291646451c202402f805604ac244800301520ba40068cff016603d42348ddb07c60e3424c84ab09d61ed428383710eda14941ca908d01de00bc09c40f585d2122401580a919fe04ac0018007001a11a46ed84990956137c275850706e214941ca80f501de0444017827f068e061409c8599211a1dbc3ba876d1af21e0c6e387b5045a0f44208809b044e3cd469d85f70406340a09cc221050a10a457d897516450426213842d1a3d02a60b8848911de2c340a7844b015202fe1ff88f11e9d02a61a7837702da0b2407a402b817e00ac054856b0aca15bc08482ed0a0e376a084c1b70912003400a82f1000a012c09c846a815300ac05f80a905da0eaa054c489049603bc00681b70152005400240a9809604e46ed402b817e33fc1748037091200347a6849900560ed41b886a907ce376c26f83bf015246041168d9701e710e469440a999fe1ecc6d98dab00eb33fc69581d5164a08fc8238cfc805702fc01580f31e9a01d405440f385d2122408b90fb08ae1fec0ab802506a243c470540a9817e02ca03ac2e9091212942558ddb1c2e15d41b88525219203bc22290f1005e01d2015c489001a00ac7a680b301e6376c1b884f1015103ce74d91c1081500ae24484691bb6129425590530aea0dc42788525009603bc0158004817f00340db80bf021203cc2b2856f0e6503ce58688ef05d21224125856d01e60ddc1aa90f100860ffc558424b891200341258f4d08aa0dc2084cb0d11de122400687951bb6167c00a856f000a00d41bb81091c4902fe58682e9006e122400683f90f2a0ee412f8f4d081a09c43da876d08ce34840ea80be881b12241fc817107fe3d3c01a84371bb502fe12f80bf081a348a233c499161a23bc0b88489070a0e1c1ca841106e23d3c1bb84558d36376a114c0cd04510fe61da83f906e109c6138822888970ba424481330ad910e62fb8d24886f1514888848f13c20dc401580ee885b393c84644278b2616646a9440d803a16cc5c4823f159910262c9859919e5101657d8f6b15710ff630a87b31b6610e21e9c3d316f50fde3188b8687eb18c45c543ef836a408c0d988a502850f5e0eb839f1e7a0f5c2d543e987e21c1a1f1c5930b32326a1efcd251a6e350c2908aaa87af126484f43d38b320fba1dfc5930b3234821ddca831e7d0ebe2c581b5204608140e686b081db16bc07643a5801a10121d0cf4300510e4e810802881330264014437b884e00a21b7c3eb08ea155a01bc03716c90d8633e85b70bee19aa19bc64717fa036c30540b98ac202e2198cebf169e35ca192c86314f5093e12790aa861b42446e982d0860b16bc31942db8b7231c2167c4171b4d00de01b823283bf16f407081df0f2a15bc1fc88c483bf11ec1b788c4806f00dc1e2800d0052049201bc03700520b3c34c82db005200dc00681250b3205540ef42cf801a0ac40aa82cf024a0c1463f85290e1a0e4a182cc8f19161fcc3868c8c859f055415882cf190d0b765db853c85b700a463342d99b8e06ea167d17b0a510b162da8528806f0034642802918da00a401b800d024905d60ba8c8e806f320c644803719150ac62cc859518dd0a1e1b4849f073e3df208cc417023109c606681d884d717d429442678aca12c2114c2290b6e16cc6164229982216bc6074211842216d41dd4211958216dc54c40ff8a92062205fccf9017e2c5c67a9189089502fe67b858f19e500a60148211190e03fc5b280bf191200e464541198b220e6c08c42118052121c14941db871629ea07fc02916ca02fc0ed8c87190631c42dc8211190603fc3818c8d22721fcc34c8c8e842332242c881df8e1a0e3429441db8052320c05f83af191604546488c710b6e0e3464485910f7a1adc0ed8a7b00160eb409d8af723be45220edc0291906322405f85bd022a32441d78c8d1916076c396839f1ed210443e6829283b706542c88c8883771da43ba83a482ab0f7c0aa8c76831b105c6d8415587be16c463d410382aa06ec2db8ca081bb03742db85b31aa1037667685af19e100f62ca8591167d00a6014800b01ba00f45c1818d170e040c5bd417b81be2e2a0b5c27116b5040e071810282032f7c2db8bcc812334dc2fa8d38811b0cdc628403d81ba00a400580bf007a345c671808d026a34b420b83f51652433c211408d890e108a01ec0dd0052002c05f803d011a02440bd87670f0a03ec0808b25219e099a080d12d1a55024666f803919c102360058cdb1a26105c0488b21219e10ca01ec0dd017e00a400583ad044204040b585b3041e05ec3b3803d0af2121c260839b011a0a1448787f707e6211472883670f9611bc16885d308d619ec33285e507ae26fa046c3ad0cc23ec41b0846f164e31448ab8408807b002c0bd87670b66083c2de81db011a0eb4005896d007a2c9a046c591081a0124108403d801605ec3b386d10b660fcc422837b227e44b41b183670f9602840a380d91a760e5423782d1007a2f5c60c867d00ce121c066808d18a9076e1d687151f6211bc1b383f30fed05ae243866c8203121c21940e781ce33ac2d98d4c81bb04042bd802901ba002c85e90cf139a05ac5bd8b8d23023bfc2fa82090c82) (ReplayFast.packedGroup 6 0x3b46928d29182a33743ef85f70afa1f140668785189a348c0068cdd1a5219f41688b23076a0eec19a84df1e2a347a076c1b70186039c18b80ed045a02fc1c4c3b703fb0fac7f687610ec61db43c18df70f420f3a076c1fd076a0c5c0db80c301ce1edc3dd838b15562abc5548aa501da0fac1028707078229d2110c38919bd07f607383170f7a15f43db86b70ece1eec0fe838904422abc5548a3f06be36d2110c39d04410e2621e8a92866b14041dd4317802a011c00283038b7a40fa110cf55201e2ca20a6c5ad0f9a39f4088c41107ce35ea032c5010ae5005600683bf002a162400680e700560394088814d00ca088466e8d2108521bf4551422184421ef41c586b7152629d40088aae829b00345288b8523020e2a088cd1d1a3217dc0884065802a071c07380e50b12003401581b700ca0f8c1dd84df080e08bc0a68d211546348c1e38d1e829b0534294838b15490196072800d06e20194110c3cb045e0532032c57d0ece019420b81fd954a34b43bb8b2480cb07f46b883351eae01920fecd131a3e0cd45524015801a00ac00a81fd0b3234420fec01501ce00ac0db8cdb1a3a2e0c42785b703fa0c0c68c4015801a0efc00a800d01ce088418b8429154634a45c28d2103ae16dc1d54317844206dc06180e7062e29445c8918108390c5e0db80c301ce08bc0a680e50c6105360c3814d017d092e2db86308443039c54980e501ce092c0d4c48b0ee6395c745822103520c5c80d424b801a337407383cb071508c611882a280f70034205405981ce0eec26f8ebf0b720fd200ac059022e06dc006801480b306dc061811f001a039c068807b04ae33fc0518059074606dc06180e7049646045c483891599092e0db80c301ce105c318824b04b1095e00683be80b30f2c0068059080a095a205c015022d101e67f8cdf079633741678a4f1eaa2e021d1cd251a522e14181c5f70c6102fe55585f7155d028e0738cff045a02fa02cca1707962df458b8a1d19f22a5c1f680a31b5635c43de857d09c2138c20a86d30ece3c6402c900f06060e8c0a842578796293c12b8a3c880b0e74057857d082e1d9c8078aca836709ec0d9822080f7003403d43fd9a3a345c3d78d1887f335145c6801118a90a5669e8b2b171a0a5469b43e386a20d3c13b821b22510f7654f85af15390f462dc83ed0d5e46ca1e0c3bb1ee6137c75843bb82ae01048d68e1e876b09dc10d81b4875708bc379432585be13946f84257882e3e02073c02b01ce15ec381858904ae003449e8a0b05e20c941b8ccdd1a422c8c5c281ab1a450c962c482f11fca12647d8846f064a0d560f78d36864b17d47f284991f6211bc0f7832485e334642fa807884af095c381858901ce0b6600681979a4a17d40cb4267801a34420a6c2d90299095e12b835505e2099c381858901ce1a641b880330256004c01c8446806700cc5564371873615fc2bc857b003202bc0dd8d3f0822371c3b2832c84af0d54026826701ce095c62880cf086a0caa1aac2f104ce1c0c2c480e70af60d541768699087d0d5638180e70b1234dc19cc5f5064b1a6469c42f18e061624073822b84560ce2133c7030b1200ac68c80e70bea00ac03c40198736099c00c862f13190bb61f6839b056e1e846d0421d88de2d4462140e7836e087407385bf09fe282c38a8fb11fca3a2c23f854d0aea0f7420f84590bc61fc4713897085d33b2485342af83de3382133c2d91d89039e073800d0056344468f8d2109ce348a073c0e70b3200ac1338135071614a413f804d0406449c1f58b8b025610ea13fc59901fa449c8508d3484cf039c2cc813502ab0a3469540e78b321c0c2bf819f0056039c3da876d1ada1ec4133852919b644e489b81551705099e0158d12844b0894848424b87da362c6c48aa68443122c6f9420386562e220fac3ed1e8a0d4a0c2c3eb224d05d60568d2082e302b409a416d96f603ec671415581de00b417e413999b644e45c1913d052a3452088c1b7109e2a844288d148213336c2d9913881fb0fac0fa402b8056008417490130b1603f4081c69902e903f601580212026162c6ed84f909be18642448469093208740b8800d036e04941f181550f7a1ed46d38dab1b8e1db43d8841107ce0dc41ca801f211a326c29a8a7e81eb094c0108c8681df1ef435b914705aa16ec3db87bb07e236ac3fc8e5c817f0fdc66f40b38b16166484240a99b8e1adc1dd8b7280f7005409d402b834a00aa03ad0fb02361fea035ce710b1606d40358dae805f23bc0b880be80570ba4244800d005602a4017807508960d3c22b807b01f901d6017802b015212240068f4d0756056c077802b015200bc225834f001a01d41f182e9071a040c3da876d1e9a126424484a51bb6167c83380b306e20e548468c848167040c0db8691055e026c11383250e3d01d6017802b015212240068f4d0166056c1df807501df03bc2658267078103be1b88e851d363eaa03ac02b016600bc225834f1bb612242cf906702b602a47a684a5095615d403a837108be23c404d8227072a137c1748cff01ea08b4077825907e20eda07acf4d0932003408483fd0f6e1ed43d98d790eda36cc64b908d080901d6015802f08960d3c6ed84890b3e419c26f80a91e9a1294174800d07ce1a44157809b044e03bc1df807481df33fc11683cb1dd21e1c35b840680eb))))) (q (q (q (ReplayFast.packedGroup 6 0x17dc6ba41b98b6e0e9a084cb1f0bee2c7200fc01f037215d2080cbe7001a16642c980c9184d008e011810081870b1c0f8402380460424061858b0b12052617880ba82130034061858b0046067c89c81091a22336c68a875d022614843b687b105120f5c68d40c38e06030c0118015029210640f28bcd03e203b20f2c0e5002a07940f8816b075e0a040d881cd0d620eac47b82131315079602381e5033907c602481e591de14041f782811f9e0e440a14149802a052417341d79a462c8c1ac8d288293030c0a441b59a5e34940598b8c8293005413a8149062505b65768c5306b231620a4c0f71a0e0d641ba410b83ae042a061c9cd0185039e2de8dd68187008c00a84188047005406185890046039c0068a93147e29845558aa9154e2a8c239821307e60ba40a48499041229d2073c0230186162400a80e7001a05b456d8b23086a34220b6c35d13aa15ec16c842b02da137c6d0822a81cf003401180c3002a039c5e68cdd02220882073c35d13aa162400a81b30b6604d46918bd901ce0a2c34c8e12836715f41c587671a4a3f5c5e940238186162400a8023155e02fc51f8a6115562aa403fc4730609008e06185890afe005400680e500460f2c5e6807f19b9008e1ae89d501ca06cc1db83b9030e0964109868d03ae0fcc31d86b1044e400c08785e523021d8414485e30eda1ec41eb8411085e008c68f41b387160c620c9c0150631030e0618155802a1172061c101018600540aa81930af62c940fe8b2883270e7456d814d1a11061600a819c82db0e7427f842a82ab0e74061857b002a055421584df1b420c4a0aac39d002a10ac280819c829b140421540c38e06030a088c71501d9030e00a80c3022228fc1088a9314c22a941f68aa90c660a9410980d90da60172088c0c319fe0e2a061c0c3020300540cc40c381860054088814d0b6e04040658c588223030c088801501d6011c318816a8223012407540c396262a4c00a80c3029a24aa076c0cb1885030e0618ce281d708c42be40e7a24a04448ac40c38ebe1dda03fc07f19c900b667885f719dd005612b80e7035200ac0168015017734742fb8d18802b00b4006802b1a2200b400a80e7005602ec06e80c3025603aa061c02b017600b4073819f1a3a030c00a40eb9706304c2948d13038e10c2061cb212272336c09c84b500060daa05dc02b005a336c015802d0176344c0738d1d0b6a00543188b83000610ca05dc02b005a00540a78b8301ce34741258cda805b005400680e7005a162405d83b7030e03cc1dc857f0186096409591810072118c11640c3873615ec1a0849908da137c6d0822d038e06fa05dc02d002a003407380bb1a52348c69085af1f1e35e4061812b170a003469485af19ba08bc6e78429038e0cc468f40c3805a039c00680bb1a52348c2d787b90f7e16246928d211f1e37643dd81950ece19f45118a2101a2067c591863307e60d8c2378f790b9e11ac10a859d0b42137c306819304de3ad205dc02d0b12005407380e50f7a1adc05d812b018603b429480eb19be34cc0088c4e81db2e1c5c58185171103ae2948cdf1a563d1c2279126818704ac07287b71bb21ef435b857f038e01c40618b5b16f62e444fd89f917162e245a982df198a3d6489381930936096a061c0430f6a1db43de86b71b8e003401580c31e8e081407581e501da00446a38f65184103b60f88c5681d7010c1fd909c8187010c6058ce1059607e205dc02d01ce03943db87bb0f7a005413f80c3029e02ea061cb2501da337a05dc6b70b12039c0e380710cda088c02ccb2f159a0044576402d802a0034073802d0256030c1da80bb00b2460411680f301470f2c1178417014604b40c040a38776137c127861b01420c0202cc0e7002a00b405d8cff025600340da80e7002a00b405d8cff0afa1e1402c80c30256028c0b6863116b62e444c48b8a80b3039c00a802d017633fc2be8785076a030c09580a300b205b205dc02d060600d2038c3f919c900b607581b301ce06fc07581b3005a039c00a80090176053c67f8077002e1edc03887bb02aa088e48783d9084505565978b29164a262405540ed8afa1e143b381f502a901c66a28d2f165601c462a40bb99d22c4c6218071017500b607581b301ce06fc075802d01d907e6672877119cd03b63368631217903ae0d980ed002a000c07580e701460f2c12c9181045e08941db40ed81ce03ac67f80150006003407681b5970a18c466e40ed802a000c07581b30146039c67f857d0ece1e140768b7b03ea2b32076c57d0f0a42148138b5481d7039c00a800301da0d2c1a3802b044606d40248501001a0db423580eb05b903b6024850103f2013a061c3b51d16406c245827b0c49005612b8015005b039c0724015801a039c015819f036e030c0768cdb1a222a8468e8d190bee00542bf91370fbe1ef43da87a91b8e1db40164015805606dc06180ed1a32039c68e85f719b6345c3ef87b70cfa1f146ec80151a26397459083b5062e312c20784e503250c5e2fb87b71bb219f41dd84df0cd5005601580ed002a019421940ed836e030c006801501ce00ac07683171a4a2a8c6948c151a4627542fb90f7019a347c0e38c4c862f15fc18b80bf076e061c0dd8dc7065a07f4116432d873a011c151842f06590c5e1c587b50afa2a9c3b683c881db06dc061800d01ce) (ReplayFast.packedGroup 6 0x972054c9cd003e04ac04280a9005602141df87bd0e360c6418981a3041e34d40bc8aa8815300ac2bc83b7017e083c0e98f6b1e0a1c4c18c82890eda1ec41eb8186810b00ac03fc0150245008e1cf81d0803f005400f89cd1a2634445908d171a3a320c2cc8b5d023a089400380031542074c40e8665031d007e00f8d131a222c8468b8d1d0176008a00fc02b04da341c00f807f041a0c4c18c80f704ea16640e081bd1af901fe00a8c91190a321c64580238b32089200fcd07002a15e41c683b7045a08341f880f71ef209d200cc68f216e2d3200ac01f01ce040400c801517b20214011800d002a00645e98bd107d62f5c01c8b4b02562984087822b0125008e00a8019010a2f44082801517b201fc56d4019801a040400c8e7b003d00660c98019018233fc011812b01522dec08c8ce08153007c2cc858901922d4c054809e8033030467f80c90b3229b460c8c1b071608ac00c8c1e8183021418d409f882e1dd43c380c11009008e0c981010b32021400f85890046093c065809f19c6270c62980031716105c0b7822f039a27ac31a409f802a06740428b5d049e166401181350b32000c0f0826f082e3cac66d8f5709d206b2042c9cd003d01fe5eb85b105d9007e0068085003e00545e6401f810a10240428cdd003e16f4042807f008614cc66d893d0796039415c8ce080ff021400f8111010a2c4c672801f079633a403f80150b16030c0764085803e02142cc859302e9021604f801f002a02145ec8bdb0b66044c00a858b17a2003449e81c717a62f7c0dc85f705de29846b9814f0a71021604f801f02160214006893d038e039405987b31b1a032c6268c5518463142042c01f0b1615fc00a808520ea11ac236840121c9042e04f801f0046053c08581130af603940b885b3052a348c69a847303de12647f24113813e008c00f814f0216005400681c706e2044c296839b0119044e0898fe51f621264237835513660ce2089c25923020edc0d581868217162c0cf8149027104160068bd281e7018487440ef94ea01945ab409f82a6007a042c4df0a0213fc20783fc803f03bc0aa801f020101e62dc87b70f061ed46e082cf1d72105c5aa8085010e0f9c0508131020a386c5f9401f80f2027c00f812b0b1600342dc801501e61ecc6c68113091a34946888bd3141a348a079c12b0b16005407981290309007e04f8079003e16e400a810b210a1ecc6c6812b02272e0c5a58b8d141a2e2a085c01f0e0603ce00680f301760edc085812b2301042e01c8186803f30cc2dc810b0f721efc8428017001a013400a812b040606d45a58b8b172219f419b801f171d042e1dc801f90f6018c110847b003d027e04f810b0b1600342dc80150226275409b81b317a205b46884137801a065c2c5800d13aa005409b811f019602340478bd903030f1c26f842a826f162c00a8419086a0234122822b18a5044e0068aa915462a841b78aa68217162c2dc800d002a042c09b80c901c227540d98c12813f1c0c04f801502262f5a0b6c57d0ece03246098f55221a34f2070caa9155e2aac0708aa0826f005400680bf076e02ec0fe83188227027c0648c188167032c0c0409f813e02ca085cbd917a62f7c5308bdb17a217dc7aa40b3801a00542dc8bd917a62f7c5308bdb032a17dc3ef811302161cb43d4828907ae2f7204fc09f001a16e40598d231a4a34a468880e187d60822059c00d05ee16e4059857d0e5a46ac24c85b90f721ffc236852d0876137c68e83611a3102ce1dc80bf076e08ac05d409f801a16e4059809f0c4e0ee43dc87b50f7e14841ef8aa904462aba059c00d0629027e04f801502be01e42dc816d0166018c23d857d0e5a3e3c6ec887b01c208841d2840306e60e54228845f2356126423684df0a0e476c2ef806f026e026c1fa83b3172105b600a85f701ed040600a831280f3095c03c80ef802a0b9a03cc015062605b400a8101026a093c03c857d0ece1e140778bd10b8a2f62077c57d0ece03bc68b89c31ad634f203cc023001a093c00a807917a62f641378b4b04db000c0ce40798046003409a816d049e04041a280150196032403c8318812f0bd4692407984de025c03c82ed1831025e31380970006004a127c0151a0d05b6619810182aa093c0808cff002a09b40eb816d07962f346728ce900ff338c03f8cda84db2c946998bd5045a344c697807f1a5905b600a800d03ae09b45ef8d291a8a350413780cb1722000c0b6426d802a075c13d83ed04da089475d8d3d08e62f6213dc0bb04b7089468b41d795b62cbc5958b2916422d7410441018202003420481d7001a0f2c2c58cff19be33745898ce919c60f4c1f480031885075e006840900450406127800d002a075c2c985990201075e0068cff04b6347c0eb8d2484b7003400a827b0f7a1ed435b87b104fe000c189827504b605b40658bdf07d22f6213fc58b0c622b341fb81b507ea0d645c8427b802a096411683b704de46040018181023a244a137c4170acd096e5978b2716562c945948aed0a823cc4739424f804605562cc8154849716dc2d98bec8463084c3bb84610ec619941ea422b873616641f58ed7021e1d84144876d0f620f5a112c3f10f661edc6d587c51af20d7a111c67d066d08862a38bb6842b1b4c35b821180ba049c8a3420988e617dc75d41f98bee0b120f2c5b705be)) (q (ReplayFast.packedGroup 6 0x2e22039c3130102166403980c7171502061f580ed1d962e22039cd2d013e2e2a038c031002e006c03f807100420212038c02100e2014474580f70a8604ac7d4850680e301c404680a080e304ac0cc4031803601fc00b803100e63a2c28080710fee3a2c2808081019a014c1208c1881030ab45ad40718042011c00487f7041a01c40508aae80e3011c00480710462108a039c19d00fe006c00b8487006101c653680cd14e900c62fe803101a23a2c26f807300e202045c382411a5501ce0188e8b09be03442fe8073041a020460b80cd189e000c55280a1825e439a040c20d1b420f4481591ed0732145c17c812700f31e6423b4073964a0c7c59483eb03fa3b2c19540718b322c94566822f013e0c7c039403180622f5456d83ed041a3b2c5eb40319a0e00c438c87670f0a03240fa8c168063083489d81a71a560fb406180db132d005e00d807f0042166401880790afa1ecc6d9801700e202c4040801d8b32024c85e801d0845024e02181570a020f6a040c043029e29b4066814514e901c603f8599003601e4018807101020236107837480e3005c2cc802100e1021e2cc80ea80e3010c09580eb155e2aac53086111551005e2cc8017010e02343db8d79004201c402c820d1e8e2e440f28b5a811b16643d98db3011a08340d382690b7a39f41f38c9e811b1664566831f1e8d021e02380770b3215f4010835d001203ac5578aab147e08340f285bd01de106a00bc599002e0c7c040c7b31b663d1c0ee40178b32023400b802100ee01943d98db30f6e35e4040820d0282069c46a891681032b6c06580aa80f300c400d807f00420ee403c8087010206fc021850102ae0b72040c021010206fa043c02106ba021c04980f30165024e01080810165021e5ef85f717b502060a6812b073a02fa03cc07f004200c400d8259041a028403c91811e7e0d343948269193e0fcc1db40798042011c0048093017d00c600d807f00421664018857d0f6636cc03c8087014634cc0088b87007e00240588aa4802316643db8d790022313c02080808147006c03f80310b32008400a80e1000e030405140e1803601fc03c85990062021c01080410102028e051817b1721028e00d807f00f2166401887b31b6615f404380b1004204ac55780df1551021e2cc87b31b661edc6bc8021010e34cc592820d1e8e3dac7398b87154a000c627408781a21664010808700b62cbc06f8b2880f3006c03f8599006201e45ea8d2f0b8234b203cc01b006201fc05185990f6a35b43db8d7901c2072c1178f471b9e3d74102807881c3006c2cc812b0716006c03f859900420d740708a60814716643d98db303f6028c043c5990f6a35b43db8d790afa1e1436c872d045e3d1c20b82cf0f8e2d546e78f5d16e61d3c1058207010e143429d8399072e0c8415589f113da1d6a051c5990f6636cc2be86d10146030c02d40a38b3200841ae81d68063006c03f8021045a028408180bf037e00841dc810104b201040ab800305ba460426f84fb045e028c018834705aa0624339410380420e22080c021041a0fb482080bf00060edc13791808183105c09640a180fe0084141407f80fe166400a801b052600dc00181da80ff0054149801b0142030403f8015006e03de0ab800308a5030600a8037071a094c643812b14f607f464540a1802a06dc05083c50249028600d801515ee028464383ed00fe0a4c00a803700a2000c24c80c114f5028600a8103071902060ab85990f6e35e42be86d9045e3d1c6e7820505aa01b433980a10101021602a808481e71404079409383a6011c00a82530b3216f42b882a307ce1c64820906b041e024a074c089016e37ec09f40b183a60e740748ec680b716643d98db30f6e35e42be87850da208346be8f8107da016c02e91b302823dac0d381cf082602c4093851105fe1f9c0a840ed845e105c3f740c3841a0fb402e80d7034d03067f68e411bed006e00a801b006e03045c18d111a2e166413081d51a290306060802b0631030600a801b006e166406180c1003a00ac1ba40c38182006c00a8037139a00841db8263030d030600d80a98056072a04ac04301d9024e5a285f71681007e1ff804305c9006e00f801b04be27340498015190600840424093802a320c01082391a260054641809305fa074c12e8d1681270054641802104b63472042c5bd0ae610bc2b884f702c9006e00f801504be006c68d82cd19061ef438d8dc70d6e021417e81d31b0e304a042c0151906008410681411ed6103c0018aa08037007c042814f0036181c015801504a602a200dc0150056006c2b9408d8f7a1c6c046820d1ed63dec0d3408d802a28fc38b8ec6810b007c0428021077200ac00a8093000604ac0038327047e0232049c01f010a00841dc825f0f7a1c6c3da802b012a0f7c04980c91e3a075460c40a98772097c0cc81d31afa341a00fc0c1003e02a4023801504a6320c20c8e8b00121404550840f03a6207468b40c1803e011c004801f008e030406180ed8b7a0b2a061c01f015200541298d111a3a320c68c8aa117a216643ef81d3218d030600f80a9002a094c0608d1101762a845908599020d030600a83c5036e0492054c04703bd007e34c801f0256007c05480c1002a030c68b8c831542103c16040c38832055c22940c18256005468b8d11190602ec550859903a6) (q (ReplayFast.packedGroup 6 0x33e6908d251646349c6888d1f05ee17d42c780ce81d3003c01440cf87da01fa05cc3791426164466a40a1802a03e2034c069075203e2034c3c507620694034408b939a32fc5b8808b01371a6466040938932137c077408b8b2a049a044c1a501f101ee5e2809917a501be0088cde80db03246034027802232da012c71b0189005e0ab8041002e1c5428080931c3e04fc00180f0802f045c0ab8025090a11fc013806d1c1601bc0bf80171c3e0c2c1dd86992001005e0ab8117004a121423f802700da01bc0bf817d1c16003c001848b0a06119400b815700f608641398ad112be476203dc3c3011501be0208157022e0094242847f004e01b403780030ce6279409f824301360cbc184406d808203a2013c06d004e033c81780b90ce501b6020802508fe12140068157014215d427d8bb7065211b2013c04100da009c0678157011101b6036807a81730c2c8ae82ea80db010472880cf004a122c23f84850912055c05c857500da02866ad845b1ee501b601481570082086c036834912e608ec4c98df4804b1fec87d82c9022e055c02080a11ab63dcc012845b027e1a6c23440a18142055c2cf40a196a21fec1888157008204ac044c06d205e0ccc339406d85d60282012c1570082356c01280891e4a37b41a5914e804b01046ad80250009009e0b0834f068e086413b81af00da009c002401782ae01044b9829d05860afc5684011802e0042004c017001104b600b82ce8253005c1a140eb802e03aa093c01704d502be00b80ae824b005c1544119802e0aea08ac0170a51044e00b838e8223005c7e9410f802e297a085c017224d041e00b852c820b005c6d04103802e18ca080c0170c7503fe00b8ae081ef005c1b440f5802e35d2079c01722a903be00b8d9681db005c8a640e5802e3d62070c0171605037e00b8eba81bb005c6d540c7802e3772062c0170f79030e00b87b28183005c3db40b3802e174a058c0170cd502ae00b81fe815302a40568a12815302a40a780368153005c2fe85f50f7a1adc38d8ca700e6330c0cd8e73161a30ea053c0170715028e00b821322aa0d9c3b186cd1af2251478c81ff228e029c81883231da902860a180ff0279027e00581eb0b923cba046c0170b220a1a043c0170af901fe00b8e3080eb005c3da407180ea004c0068b8514a22e0c7aa8071230101d685e807f010e01d40e5408780fe0f140e580819ce212240ad882c80ff00a40548b7080eb122403a4071802606a40e54059939a2c3410f81f0802700345c28059005216ec6eb80710d32004a038cb8900e201de2c8804280e3016401487030b1601c428189f480e3005c01487030b1616ec5c985911bae2e5c34c846d173212642fa844906860a247d08a5280b300c45b84043802e0a32018c015004200da00bc017002a04d41298058802f00c400b804300fe01dc2d985b7026a3364664839d0d320a2c66b405b819630fa018c01700ee16cc2db813500b601dc09a801504a600ac038824a802f04d47258029006204d4021807f0b5a020406e801704e1020609a8699003501fe03b85b3026a02b4691407781ca04d438a866c80e732f410b8b0880d301a4003404380860054072802105b6010c00a80f501c901662d6822900b101c667f85ad0196016604e81d88087010c09a805900e2002c09d827080e301641ee85b71589016602c8a930b662aa202cc135008601c4014800b006a0e4c02c4071826a392c021405980163b8411d81eb03921a641504043808601642dc8cd080b3010c2d985b700b2336438a8c3e80b7045466c4059808616cc1874043808616b4029c33b013a30e2021ccad0b6232c2018c58b02a500760658c40803713fc006846d1f6213242a684b0802f15dc73e83570f9900460068009801200440a981c7040100260088d1f077e004400b80211a52006c00480df1a4500260088017004234a42fb8d250012007468f40098022005c0048b85004234a42fc8d270bee3494117801b0022305418c80cd091601447458c4d094a12ac26f84f10aea00c459190fb0ff609a4876834d017a0c02018c3531b3a1d3a004c011002e008469485f71a4a002400ecc15063203347458501189900260088017004234a42fb8d251a3e00245918c150632033407b8c4c8013006c0088017004234a42fb8d25041a0fb41928c4d008a0c64745800909be2a8c1a98f851ed5005e0088015190900462cc801b00fe005c00880310086014c00e819c80a715f4396850108d611b423784991d7601c41c340438b321edc6bc80210a5a0e6c2438059041a3d1c5c440318036004400b8047010e1664296839b008e09e2008c599003601fc00b80210062010c029820f171614a469980110625014e2be87850ece3d1c5c385c51715010e2cc80431e8e14a42494043818a2e1a018c01b00fe166400b857d0f0a1d9c1c5803102562a942e28aa8806301dc00a8031000e032c18f85990f6e35e40108d751ce6262c02d8d328063000c2cc838b00ee066451f8aa501a2016a00bc031002e01fc0298043004201548ba80cd22f1010e021848080e30f9c14f405380e2005c2cc801500e6001c066808100a6124460b4081819605ac0608bd480e700c400b807f00e60814107837500a23a2c0ab8f731ab60ad4348407380e200c400b801b00fe01cc24587fb04d20d340d3871b0376) (ReplayFast.packedGroup 6 0x39c028407d86fe356203ccffb0052212c86f835a80d7338c66d8079162501660bd805900d6067202ec11500e100ee01d8ce6809318640498cb8808b01e402480b5008a1644051847108e60174848807d228d017610983f30e621ca436887c5128a017416880b320621a04785407d808a164403c821300920fcc05a832301061b3436887630f920d8c16880b3072e19f4340824900fa17b2041c323044e012402280a308e611c42c8859900f2084c1f980b5128a017412382f902a21be437f87350faa08d4818863901661f241e680c1018e32e42438082818f3b8404c40c1954a121c53a40a38b2201e4109804907e602d41b380f30ec61b346bc87bb128a0174848914705a240c418383230cfa01f60c787ce808b01e4109804907e602d47bc8045036e0304051836701e61d8c3668d790f76251402e9091228e0b44123830706460b8c3a487370faa08d4226807d1b1641f2051c21307e618042388473061a0b443e487cb0da21adc02e914705f2028a060c07904260fcc0248f79016a0a9407a810301c21b4c35b847108e61a0402e9091014705441918e0e808b01e410983f300923de405a80111986020c2818079009202d410983f31ef200446618083008a1a640bb4083802230ea022c21307e63de415280f50206053c36982d508de01745a881471986050c00a8045006d01e602485fd016a01e426f808301460fcc06e8d95043a0f2a051c079016a028a041c59119c101e6235846f08da1264157404980ae3394041848308fa015c05a80c1073631140bc807919f611b402485bd14b503060bc8057016a030467d8487188903061f980570b22042c05a80a58856028e621850119bd020e02b83f3016a020c235846909be126408282b700f1020e02b8ce5073602d42358123188901e667d85011889015e1f9821300ae01e442e805d073a0e641cb839b0d961b3c36686d11b821cc43e49091228e0b4405980c705f60c8c28a82490bda1f3c3ec87db0fa21f4c3ea87350e7e1af439388030d7211dc341866501fe00440608649046a0df406d8155019203540f18297057a1d040c58191010501e602b83f3016a028c16887c90f961d9c35b8363228e0e6417c80788147028c06c816281470c1c10983f301a6251405180a50201034e18383f30d9a1d8c06940a3860e0fcc05180d386c602961cc807981b2145c03c40a3860e145c1f987631af2451c33280ed20621f6438080d902a1015e10983f3016a0d9c07987610ec61da43b3876d0d9a35e43dd871b128a015c02e9091228e0b4412a844d060e1474191814b01ee199400880ed2062028c6f087cf0fb21f6c3e980a50e7e1c0439386b900fa054406480d701a60a5c7ec81e30dd2192425c84c3070103de18380f6831f1d14171414b860e03fc07bc74d03ed02d633480b504260fcc07b83670ec61b346bc821081ef19a40c980b507e616540c7846f08d2126407b8ecf06c503de07b83f304260e640ca87cb05a2052c3688731228e0b5c065824c829736140a5805c832b084c10a40f787e6084c2ca85f501ee0a3c07a41938326063c48641938d3217620c7c66905be033460d91470e621d9c8968c18821f0e7c087406d801a01b2075c04701d5061e0468c12830b067c04c800d030301ec27e4135805616640088ce9179a2a4c67281d3026905fe809831882fb0224633417b801a05020bcc3c500a105de2fa8cc0824b049453a8a9303e62aba05cc25f017104e62b48507027105d602a805080bf07ac0058e5100be3b820b9c00b03d63b840e49035146905be0b989908237326c2c58d488103005c040406b91de1224035802f02360dda0b5ccb91416330a0afc58f1a96422455e41238a02014207cc16b1895038e0068bc680a3057c0b78175001a0144071816d190a0264074c01118cd038e02889cd001a048c18c80150b1203e479180e9019210641ba819901c62f5a074c9cd1826003418c837518320664071c443073e0602028c00d033e014418c8099002203e2028c19f139a00340088051196a026468840518022014424c801701a2067c00680e3013201ec1f682b71975038e0cf800d004e2c8c07480e282eb05bc0af89cd05ce005c66d80510932003466e8b1307da0adc6704171801a33742cc83eb05c22dec0958a930d8605da0b7ccdf02de004465c416f82de003404c8d1e82df05b4189415f82be037a0b6c5890e0606a20afc58902bd05ae68e8d17023a2c820afc7030352067206fc15f0052037a013c00d004e33720afc00d01be3c2404c837b039a1a6421482330132003466e881d1a45037e00380cd026101d603a876d0f9a39f4280841107ce0e1c14880de82b7003412882a682af00345c24025804a38a209ac5f70269055610b80db01b2069c8a5913e829f030c6d9821707e6040c0d3860901c105362c881148293057c2ca845c828b04540e54141982e2a946958d311a5e023468f413f890a2d34292859e80e301c45c5407b9612005c03d413d950e444c65d408b96e2022c0fc8cc28277003465b41398ad211ac236847f21c902b66208595015a30f205cca130172333a02cc1c700b104a62c881288173166405c4137802a32e2049c48908d2024c235412f825e32a209ad0c7018504c66028011181504be4e68cbe824f003460a40f19dc62a1a004c015001231c2077c72d010d)))) (q (q (ReplayFast.packedGroup 6 0x400c8023197100a6252847b08d1008e4e68001197e04c40138a8718ce329c0118cba80332734000800d0d32009c09a80088017002c06f400f802200040068027001233945e6827d19b5002e00b804d00160004006807b019204c2005c001001a0044098800900de336c671817117990016000801101d232f45e29121197d00060028eeb001e0004002802900320a6c3828221001600f40f381c3109600d40208043006500f6005804f000200140ba802900321c14110804b036206bc1a8804113b21a6401e400b8002006414c804f23d600140ba80290442003c006800b100e07ac1d6862b0d3204e2027c00100320a6414d8029000a013c04f827700cd013e0008005012a0064110800f1f521a64019c50700ad00660148001000a3e84027801903d2079c351835b02663ed200cc001000a05d40148fa1009e06947d48095001a1a84007901d038a089c11d869913ee0a1400c85070066034c235807908de09cc1b281af0ec608146bc80ab0cd9013e007819c807b00148ed803d08d90106002856b02ce3eb4881403d800200140ba91db2371003e000800502ea005c867800f08d200f401480410d46016402586430ffa417c81190c080970a64382916a801f00044b78005094a012c2788575009e3fec11e800f084a02dc7de404f8096119424c8005002e003401489ef063200040028175002e018c243869900ba017c027841880c70014867800102ea1a640068aa3154e2a8405f807680bf08b40948d2a80bb0edc0948d34809f0004002817502260fac8c080ed1711010602083510436013a02cc029008207a40f3884b0432013e0ae8f24809700044b780050d32010401e86a30312013a01eceeb000b00f4179803d008600047258221000a12647f14005807a08f402580c70002392c1108043000a141c09f819c800b00f411e804b018e392c021805900d60174002800d13ee10ac09489e280bb03e46894059807a012c04c80430002392c1108ffb0b16018c1798bfb00af1904236404b807a392c006810d1a462c8c68f80431a5204741798c4c80871a64000403d80021a640148083007a010c035804b01762e0c68b8b211a2a16440a684b51a26121c207404b807a00a4041804b076e01dc69a404b807a00a4041804504b201dc5934043807a00a4041858b02a6012c02183cb19c22dec0a68cde809700a42c5815301060edc69a8b8b029a34b2021c0290b16404c403803d1a0e00a42c58153202606640e5818d062500f6014800d007a162c0bf403d801a348c69480290106349433e8b23021a00f46888ee1044e0c3201ec00d1a522c8c66e8aa31a4a348c0ab8d1107e619f431c900505a100ce6098c4b081e2e0c68e8d17130a3462009cb13008a338a002ca3f008a2aa2000c37b0106003400087030b1600140198013009627dc1f28043007a01fc14580a701fa2a92021c0010e060dec041858b002600cc5508d191a2a061c68d403d80ae011459f803d0085015e03b8d64809700ec21f804b0bea34f402b8d18809734fc0228d1a802700cc1bd8083001a025c0094033800a023a009c0010e060014009803306f6162c1338083001a033c0438767001a3ec423789f706c900ce002837b00021c0c2c58083033e0034210807d10aa3ec47f2846f093200cc0af8d57166a45f408d40338ec227dc69386371a41004e002837b00021c0c2c58083001a0f14067400586f60004381858b0106003449e800502f627dc0098d111a4e34946918d210bea08da009c001127a0dec3818eeb0026020c002817b0b160f9420b805d006602440578c131a36023468c400580be0dea000c37b0002017c0b9400180020034002823d001e25e4236846b09921a94258400586f6020c00083b9001a00146948d271a4a348c69086470cfa163c06187ab04ca182a002c37b010600041dc83e500ba05ec2de8005155a34e408c84110f9a198a002c3b907ca021c0258005155635140878c1c80971cb40068c19154e41fc02c89d4800b0ee41f280c30f56021c323800514da306c61081290cfa1102002c72d001a41fc02c82f680030dec04183b909be0004002800f001605ec02583e5025a01c2025c37b01060004002800f001605ec025800d024e033462680c9002e2f4a025c3b9001a028c05a8cdc800b00040028093010202cc4b6804b047a25e2040c96d0126001400084df06f6020c1dc800d02e625e40a0823d0096020406783e501ba04b4060409386f6000408b805f01263ea4498409386f6020c000805f1dd6024a069c21b04ee058418e40c196ba1e6a047c17306f500061bd8001075a05ca000c00106f611944f784990a0213dc00683bd1c960dec04183b913ee060c04783e501de0e12047c285001a10a4093815702de0a9a000c501050a13dc725837b01060ee4006808f044e3b84060800101a6060c20882b313ee0ef480a80d50852049c4ef899081ab0f940778382811f0dec0a9858b08d214041bd808307720034047803502e627dc0ad83e5020e10ca047c50109da13dc2de837b01060ee4000800b01a6180c23f815b011e0f9409240d38b7a05941f040c192da1a9a059c37b1c7a3c8404182f30166201c0f583a103923a743cb40b59a52349c6928d231a422c8c2c7835881670bcc1bd808301270ee4049817a81470f9402e4093829200340a283188107) (ReplayFast.packedGroup 5 0x3e004800100d90026000800d196e000465e8045030a001e0078003006e000400a8cb5000600dc00a80010046014465f8cb9004200245b88bc5000e32f2011c5bd013a00040018037002a00241d84021801200040018037002a038a007c003006e0054000817c801300040018037002a05f40048001002a05b465f800d02ee04c465a8cb71982127c0728cba80170b7c61d40098002005465e80150002000c5b8800d001632d465b8095197200e465d400781f6363c50640038006003c00380150046002457a800d18ea0114639802b067d000e0018033001e001c6218035019600ac5e640038076001c0198021007a000c09a403d80ca00ec00380330b3200840078023001200f458a8cef19e20cf4675403d8076001c0198599004600840078009008a2c6408490a0807700cc4e68035801e00240354033801e0432011cce3001f0044003c001197a00d400480010066273465f800718ca01cc0118cb902d615c402385f70cfa0f9c0ef800f01c1008e0008035000e31940048b0700e600346558033139a32fc0118cc3038216446574023801200040038b0707e200d46328073001a32ac01989cd197e32bc2c88699196617d46d6802509be376c5e14007800200cc01a8009000e008c01d8069198500ee0008af3001a31ac4e68cbf18da0d62011c009006a00040038af3042600346358033139a32fc65c816b0ae2011c2fb867d07ce077c15880e0800f000401989cd197e00240398007197205ac2b98571008e14042fb867d09be0f9c0ef811102b20b7c05640078002002401989cd197e00d41e28023000e2c2408e8cc30fe6026a011c033006a000c011400b8002002a01ac0350002022201ac001197a00ce0008009001732d40008b09008a009a004c0010256002c01a8009002a04dc0988089197a00cc1f58cb4801300d4005812b009a00040068009197200ec6608ca7197a319c2ca820f007a32d44e68cbf02ee00940c0403d8002329c65e820f07d604f201dc0010276002601a800b025600f42fe80090002003403780270022097c6718a9300763d5466d40098256000400680270012008409a403d806a01440088ce4806b00fc50c80850ae20f9c303800b0256000400683b90262009c019801104be336c0758a92806700040138cc1150e32d424f864e801f00040068cb30b2a32aa005c03f0002002c1e285730ae2077c7e6809500aa137c28083e70f2a11bc0078cbf02d6000401983671969003e0058055012a00fc0ef812b001d00ce2fb80010ec63764058867d00b62f2a005c00b002a00d400b8032806b002c00080a08067000427e4019802e003a005c00b0256)) (q (ReplayFast.packedGroup 4 0x7b2007c00b000e085c0078205001a002400280010b32000c018848700a2005408a801102420424014896f00c215d405e8826802b121c0048c0d01922c6400b8bce80230034004800500021664005800300620454170802c801f047c00480010006001401880071526003c58981350031003e0068009000a00042cc800b139a336c05382e1073a0292006c00300122dea000c001004d002e671800980220016000800d196e0004004800316e20014657814d197216f40294005800e00040018b71006600240028cbb0b2205340d08cb90b7a027434c800b198500260048001196a001400089cd197e17dc34c8cc2800b000465e800d000232dc006800101720024003819f000600146578cb3195204bc2fa80c30f520b4c542808b1972007c00d80a8800b00040018b71001a02e40048007033e003c062871b196a330407889cd197e001408a8049197200bc054400f800205dc65f89cd19690026000800316e2002400780150af200841cd842b004600cc1708cb90a0213fc66185f9003900ce0008cbc8047000465e800f000e0054000800316e200841cd842b0af20024068835d033e01141708cb90a02054c2c6805502d1008600a8579001e00040018b7119a601141708b0f197224f466185f70bf232fc02a8cd4802b003c00080771975) (q (ReplayFast.packedGroup 2 0x1e0078009000a00042cc8007001a004c66d89cd005633940128bcc801b0014003800f00021664062871b1ed60024549800b0b7a007c66d8c0b00ea07b2005c00d001200140008599000600c40058ce9058a01ba005c0090006001401883cb139a00340008599001601bc1708cda801f0024605800f0012) (ReplayFast.packedGroup 0 0x240008003000a00c4005800723060f2c4e6805500d5)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32589 : (runProg 6 (evenMask 217) (s32589,get4 s32589 0) p32589).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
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
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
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
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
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
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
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
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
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
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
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
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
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
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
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
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
  have Z1640 := (m.upC 31 0 [23, 63] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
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
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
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
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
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
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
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
  have Z2309 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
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
  have Z2459 := (m.upC 47 0 [46, 63] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2480 := (m.upC 47 1 [45, 15] (by decide))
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
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2904 := (m.upC 56 0 [58, 60, 48] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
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
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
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
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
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
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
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
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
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
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5987 := (m.poolC false [3, 24] [63] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [63] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6057 := (m.poolC false [5, 24] [15] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 24] [63] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [63] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6125 := (m.poolC false [6, 24] [15] 0 0 (by decide))
  have Z6127 := (m.poolC false [6, 24] [63] 0 0 (by decide))
  have Z6175 := (m.poolC false [9, 12] [63] 0 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6249 := (m.poolC false [10, 24] [15] 0 0 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6251 := (m.poolC false [10, 24] [63] 0 0 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6307 := (m.poolC false [12, 24] [63] 0 0 (by decide))
  have Z6315 := (m.poolC false [12, 34] [63] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 51] [15] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6427 := (m.poolC false [18, 51] [63] 0 0 (by decide))
  have Z6449 := (m.poolC false [20, 24] [15] 0 0 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6451 := (m.poolC false [20, 24] [63] 0 0 (by decide))
  have Z6459 := (m.poolC false [20, 34] [63] 0 0 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6497 := (m.poolC false [24, 34] [15] 0 0 (by decide))
  have Z6499 := (m.poolC false [24, 34] [63] 0 0 (by decide))
  have Z6501 := (m.poolC false [24, 36] [15] 0 0 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6509 := (m.poolC false [24, 51] [15] 0 0 (by decide))
  have Z6522 := (m.poolC false [24, 57] [15] 1 0 (by decide))
  have Z6529 := (m.poolC false [24, 60] [15] 0 0 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  intro h9 h25 h50 h66 h75 h85 h89 h105 h115 h116 h118 h119 h121 h127
  have u9 := posOk (f:=f) (i:=9) ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mpr h9)
  have u25 := negOk (f:=f) (i:=25) (fun eq => h25 ((cell (p:=z) (x:=24) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u121 := negOk (f:=f) (i:=121) (fun eq => h121 ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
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
  have u55 := (R u119 Z2787 119)
  have u63 := (R u127 Z3211 127)
  have u128 := (R u127 (R u112 (R u96 Z3300 96) 112) 127)
  have u97 := (R u113 (R u105 (R u65 Z1705 65) 105) 113)
  have good : Claims4 f s32589 := ⟨⟨⟨⟨⟨⟨(R u65 Z24 65),Z3873,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R Z1067 u5 5) u17 17),(R (R (R Z6249 u25 25) u75 75) u89 89),(R (R Z1067 u5 5) u17 17),(R (R Z1067 u5 5) u17 17)⟩,⟨Z1959,(R Z7317 u75 75),Z1959,Z1959⟩,Z2952⟩,⟨⟨(R (R Z321 u3 3) u5 5),Z4238,(R (R Z321 u3 3) u5 5),(R (R Z321 u3 3) u5 5)⟩,⟨(R Z1356 u89 89),(R Z6800 u116 116),(R Z1356 u89 89),(R Z1356 u89 89)⟩,⟨(R u105 Z2167 105),(R Z7511 u85 85),(R u105 Z2167 105),(R u105 Z2167 105)⟩,Z3176⟩,⟨⟨(R u9 Z524 9),Z4526,(R u9 Z524 9),(R u9 Z524 9)⟩,⟨(R u32 Z1532 32),(R Z6954 u118 118),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u105 Z2339 105),(R (R (R Z7673 u85 85) u116 116) u118 118),(R u105 Z2339 105),(R u105 Z2339 105)⟩,Z3456⟩,⟨⟨(R Z771 u75 75),Z5198,(R Z771 u75 75),(R Z771 u75 75)⟩,⟨(R (R Z1787 u3 3) u33 33),(R (R Z7113 u85 85) u118 118),(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,(R u113 Z2510 113),Z3663⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z4006,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨(R (R Z1144 u85 85) u118 118),(R (R Z6497 u25 25) u89 89),(R (R Z1144 u85 85) u118 118),(R (R Z1144 u85 85) u118 118)⟩,⟨(R u119 Z2009 119),(R (R (R Z7352 u25 25) u75 75) u89 89),(R u119 Z2009 119),(R u119 Z2009 119)⟩,(R Z2995 u121 121)⟩,⟨⟨Z353,Z4314,Z353,Z353⟩,⟨(R (R Z1409 u75 75) u89 89),(R (R Z6829 u25 25) u89 89),(R (R Z1409 u75 75) u89 89),(R (R Z1409 u75 75) u89 89)⟩,⟨(R Z2211 u41 41),Z7545,(R Z2211 u41 41),(R Z2211 u41 41)⟩,(R u127 (R u119 Z3254 119) 127)⟩,⟨⟨(R u9 Z619 9),Z4614,(R u9 Z619 9),(R u9 Z619 9)⟩,⟨(R u32 Z1573 32),(R (R Z6982 u25 25) u89 89),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2376 112),(R (R (R Z7699 u25 25) u89 89) u116 116),(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3503⟩,⟨⟨Z894,Z5390,Z894,Z894⟩,⟨Z1831,(R (R Z7158 u116 116) u118 118),Z1831,Z1831⟩,Z2647,Z3741⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4086,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1201,(R Z6725 u116 116),Z1201,Z1201⟩,⟨(R u48 Z2038 48),Z7421,(R u48 Z2038 48),(R u48 Z2038 48)⟩,(R u127 Z3044 127)⟩,⟨⟨Z401,Z4382,Z401,Z401⟩,⟨(R u96 Z1444 96),Z6862,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u48 Z2255 48),(R (R Z7586 u25 25) u89 89),(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3351⟩,⟨⟨(R Z667 u73 73),Z4769,(R Z667 u73 73),(R Z667 u73 73)⟩,⟨(R u32 Z1638 32),(R Z7028 u118 118),(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u48 Z2410 48),(R (R (R Z7726 u25 25) u89 89) u118 118),(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3585⟩,⟨⟨Z967,Z5459,Z967,Z967⟩,⟨(R Z1869 u116 116),Z7212,(R Z1869 u116 116),(R Z1869 u116 116)⟩,Z2742,Z3794⟩⟩,⟨⟨⟨Z282,Z4166,Z282,Z282⟩,⟨(R u96 Z1242 96),(R (R Z6753 u25 25) u89 89),(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u112 Z2076 112),(R Z7482 u118 118),(R u112 Z2076 112),(R u112 Z2076 112)⟩,Z3105⟩,⟨⟨Z475,Z4450,Z475,Z475⟩,⟨(R Z1487 u25 25),Z6916,(R Z1487 u25 25),(R Z1487 u25 25)⟩,⟨Z2303,(R (R (R (R Z7637 u25 25) u85 85) u89 89) u116 116),Z2303,Z2303⟩,Z3394⟩,⟨⟨Z714,Z4953,Z714,Z714⟩,⟨(R (R Z1733 u33 33) u50 50),Z7082,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u112 Z2472 112),(R Z7806 u116 116),(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3633⟩,⟨⟨Z1005,Z5711,Z1005,Z1005⟩,⟨(R Z1920 u97 97),Z7248,(R Z1920 u97 97),(R Z1920 u97 97)⟩,(R u127 (R u119 Z2833 119) 127),Z3842⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z3877,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1099,(R (R Z6307 u25 25) u89 89),Z1099,Z1099⟩,⟨(R Z1973 u118 118),(R (R Z7327 u75 75) u118 118),(R Z1973 u118 118),(R Z1973 u118 118)⟩,Z2965⟩,⟨⟨Z331,Z4262,Z331,Z331⟩,⟨Z1360,Z6808,Z1360,Z1360⟩,⟨(R u105 Z2171 105),(R (R (R Z7516 u25 25) u89 89) u116 116),(R u105 Z2171 105),(R u105 Z2171 105)⟩,Z3190⟩,⟨⟨Z567,Z4542,Z567,Z567⟩,⟨(R u96 Z1546 96),(R (R Z6960 u25 25) u89 89),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2348,(R (R Z7681 u85 85) u118 118),Z2348,Z2348⟩,Z3463⟩,⟨⟨(R Z775 u75 75),Z5213,(R Z775 u75 75),(R Z775 u75 75)⟩,⟨Z1796,(R (R (R Z7122 u25 25) u89 89) u116 116),Z1796,Z1796⟩,(R u113 Z2557 113),Z3675⟩⟩,⟨⟨⟨Z174,Z4026,Z174,Z174⟩,⟨Z1151,(R (R (R Z6509 u25 25) u89 89) u116 116),Z1151,Z1151⟩,⟨(R u119 Z2015 119),(R Z7368 u75 75),(R u119 Z2015 119),(R u119 Z2015 119)⟩,Z3003⟩,⟨⟨Z366,Z4330,Z366,Z366⟩,⟨(R u32 Z1414 32),(R (R (R Z6834 u25 25) u89 89) u118 118),(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u105 Z2226 105),(R Z7568 u85 85),(R u105 Z2226 105),(R u105 Z2226 105)⟩,(R u48 (R u32 Z3280 32) 48)⟩,⟨⟨(R u9 Z625 9),Z4666,(R u9 Z625 9),(R u9 Z625 9)⟩,⟨(R u32 Z1578 32),(R (R (R Z6987 u25 25) u89 89) u118 118),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2386 112),(R (R Z7704 u25 25) u89 89),(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3517⟩,⟨⟨Z920,Z5432,Z920,Z920⟩,⟨Z1843,(R Z7178 u75 75),Z1843,Z1843⟩,(R Z2651 u50 50),Z3760⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4110,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u32 Z1210 32),(R Z6732 u75 75),(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u48 Z2047 48),(R Z7433 u85 85),(R u48 Z2047 48),(R u48 Z2047 48)⟩,Z3073⟩,⟨⟨(R u9 (R u1 Z408 1) 9),Z4398,(R u9 (R u1 Z408 1) 9),(R u9 (R u1 Z408 1) 9)⟩,⟨(R u96 Z1451 96),Z6888,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u112 Z2269 112),(R Z7592 u118 118),(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3372⟩,⟨⟨Z676,Z4802,Z676,Z676⟩,⟨(R u96 Z1644 96),Z7040,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2431 112),(R Z7735 u116 116),(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3594⟩,⟨⟨(R Z986 u115 115),Z5469,(R Z986 u115 115),(R Z986 u115 115)⟩,⟨Z1874,(R Z7221 u116 116),Z1874,Z1874⟩,Z2749,Z3816⟩⟩,⟨⟨⟨Z289,Z4190,Z289,Z289⟩,⟨Z1307,(R Z6765 u75 75),Z1307,Z1307⟩,⟨(R (R u105 (R (R Z2133 u73 73) u97 97) 105) u121 121),Z7491,(R (R u105 (R (R Z2133 u73 73) u97 97) 105) u121 121),(R (R u105 (R (R Z2133 u73 73) u97 97) 105) u121 121)⟩,Z3124⟩,⟨⟨Z501,Z4470,Z501,Z501⟩,⟨(R (R Z1513 u85 85) u89 89),Z6933,(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨(R Z2318 u41 41),(R (R (R Z7642 u25 25) u85 85) u89 89),(R Z2318 u41 41),(R Z2318 u41 41)⟩,Z3401⟩,⟨⟨Z719,Z5058,Z719,Z719⟩,⟨Z1749,Z7086,Z1749,Z1749⟩,(R u112 Z2477 112),Z3641⟩,⟨⟨Z1017,Z6035,Z1017,Z1017⟩,⟨Z1927,(R Z7267 u118 118),Z1927,Z1927⟩,(R Z2862 u55 55),Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z127 65),Z3974,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1104,(R Z6425 u116 116),Z1104,Z1104⟩,⟨Z1977,(R (R Z7342 u75 75) u85 85),Z1977,Z1977⟩,(R Z2971 u50 50)⟩,⟨⟨Z344,Z4278,Z344,Z344⟩,⟨Z1378,Z6815,Z1378,Z1378⟩,⟨Z2179,(R (R Z7521 u25 25) u89 89),Z2179,Z2179⟩,(R (R Z3206 u118 118) u128 128)⟩,⟨⟨Z605,Z4574,Z605,Z605⟩,⟨(R u96 Z1556 96),(R Z6966 u118 118),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2352 48),(R (R Z7688 u25 25) u89 89),(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3488⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5258,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R (R Z1815 u97 97) u115 115),(R (R Z7127 u25 25) u89 89),(R (R Z1815 u97 97) u115 115),(R (R Z1815 u97 97) u115 115)⟩,(R u49 Z2578 49),Z3688⟩⟩,⟨⟨⟨Z186,Z4054,Z186,Z186⟩,⟨Z1162,(R Z6546 u116 116),Z1162,Z1162⟩,⟨(R u119 Z2020 119),Z7401,(R u119 Z2020 119),(R u119 Z2020 119)⟩,(R Z3020 u63 63)⟩,⟨⟨Z378,Z4346,Z378,Z378⟩,⟨(R u32 Z1424 32),Z6839,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R Z2240 u75 75),(R (R Z7573 u85 85) u118 118),(R Z2240 u75 75),(R Z2240 u75 75)⟩,Z3320⟩,⟨⟨Z634,Z4686,Z634,Z634⟩,⟨(R u96 Z1601 96),(R Z6995 u116 116),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2390 112),(R (R Z7710 u25 25) u89 89),(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3524⟩,⟨⟨(R Z932 u66 66),Z5436,(R Z932 u66 66),(R Z932 u66 66)⟩,⟨Z1848,Z7192,Z1848,Z1848⟩,(R u49 Z2687 49),Z3764⟩⟩,⟨⟨⟨Z262,Z4130,Z262,Z262⟩,⟨(R u32 Z1218 32),(R (R Z6737 u25 25) u89 89),(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u112 Z2061 112),(R (R (R Z7438 u25 25) u89 89) u116 116),(R u112 Z2061 112),(R u112 Z2061 112)⟩,Z3081⟩,⟨⟨Z459,Z4414,Z459,Z459⟩,⟨(R u96 Z1458 96),(R Z6895 u116 116),(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u112 Z2279 112),(R Z7607 u118 118),(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3378⟩,⟨⟨Z694,Z4808,Z694,Z694⟩,⟨(R u96 Z1649 96),(R Z7055 u75 75),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u127 (R u112 Z2435 112) 127),(R Z7762 u118 118),(R u127 (R u112 Z2435 112) 127),(R u127 (R u112 Z2435 112) 127)⟩,Z3614⟩,⟨⟨Z991,Z5492,Z991,Z991⟩,⟨(R (R Z1897 u5 5) u33 33),(R (R Z7238 u25 25) u89 89),(R (R Z1897 u5 5) u33 33),(R (R Z1897 u5 5) u33 33)⟩,(R Z2756 u50 50),Z3827⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4206,(R Z296 u66 66),(R Z296 u66 66)⟩,⟨(R Z1330 u25 25),(R Z6770 u75 75),(R Z1330 u25 25),(R Z1330 u25 25)⟩,⟨Z2153,(R (R (R Z7501 u25 25) u85 85) u89 89),Z2153,Z2153⟩,(R u127 Z3134 127)⟩,⟨⟨(R Z508 u73 73),Z4486,(R Z508 u73 73),(R Z508 u73 73)⟩,⟨(R (R Z1518 u85 85) u89 89),(R Z6941 u118 118),(R (R Z1518 u85 85) u89 89),(R (R Z1518 u85 85) u89 89)⟩,⟨(R u105 Z2328 105),(R Z7651 u85 85),(R u105 Z2328 105),(R u105 Z2328 105)⟩,Z3434⟩,⟨⟨Z724,Z5068,Z724,Z724⟩,⟨(R (R Z1760 u66 66) u97 97),(R (R Z7096 u25 25) u89 89),(R (R Z1760 u66 66) u97 97),(R (R Z1760 u66 66) u97 97)⟩,(R u112 Z2483 112),Z3647⟩,⟨⟨Z1036,(R (R Z6059 u25 25) u89 89),Z1036,Z1036⟩,⟨Z1934,(R Z7294 u75 75),Z1934,Z1934⟩,(R u119 Z2876 119),Z3861⟩⟩⟩,⟨⟨⟨⟨Z158,Z3990,Z158,Z158⟩,⟨Z1133,(R (R (R Z6450 u25 25) u85 85) u89 89),Z1133,Z1133⟩,⟨(R Z2001 u55 55),(R (R (R (R Z7347 u25 25) u75 75) u89 89) u116 116),(R Z2001 u55 55),(R Z2001 u55 55)⟩,Z2989⟩,⟨⟨Z349,Z4294,Z349,Z349⟩,⟨Z1395,(R Z6821 u85 85),Z1395,Z1395⟩,⟨Z2189,Z7531,Z2189,Z2189⟩,(R u127 (R u119 Z3248 119) 127)⟩,⟨⟨(R Z614 u75 75),Z4594,(R Z614 u75 75),(R Z614 u75 75)⟩,⟨(R u96 Z1560 96),(R Z6974 u85 85),(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2362 48),(R (R Z7694 u25 25) u89 89),(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3495⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5323,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1820,Z7135,Z1820,Z1820⟩,(R u49 Z2591 49),Z3715⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4070,(R Z190 u66 66),(R Z190 u66 66)⟩,⟨(R u119 Z1184 119),Z6717,(R u119 Z1184 119),(R u119 Z1184 119)⟩,⟨Z2025,(R Z7411 u85 85),Z2025,Z2025⟩,(R Z3025 u63 63)⟩,⟨⟨Z386,Z4362,Z386,Z386⟩,⟨(R u32 Z1431 32),(R Z6851 u118 118),(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u48 Z2248 48),(R (R Z7580 u25 25) u89 89),(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3333⟩,⟨⟨Z653,Z4714,Z653,Z653⟩,⟨(R u127 (R u96 Z1605 96) 127),Z7006,(R u127 (R u96 Z1605 96) 127),(R u127 (R u96 Z1605 96) 127)⟩,⟨(R u48 Z2403 48),(R (R (R Z7721 u25 25) u89 89) u116 116),(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3564⟩,⟨⟨Z941,Z5440,Z941,Z941⟩,⟨(R Z1865 u116 116),(R Z7203 u85 85),(R Z1865 u116 116),(R Z1865 u116 116)⟩,(R u49 Z2700 49),Z3771⟩⟩,⟨⟨⟨(R (R Z269 u2 2) u5 5),Z4146,(R (R Z269 u2 2) u5 5),(R (R Z269 u2 2) u5 5)⟩,⟨(R u96 Z1232 96),(R Z6743 u118 118),(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u112 Z2070 112),(R (R Z7443 u25 25) u89 89),(R u112 Z2070 112),(R u112 Z2070 112)⟩,(R (R Z3099 u116 116) u128 128)⟩,⟨⟨(R u9 Z466 9),Z4434,(R u9 Z466 9),(R u9 Z466 9)⟩,⟨Z1475,Z6904,Z1475,Z1475⟩,⟨(R u112 Z2286 112),(R Z7626 u118 118),(R u112 Z2286 112),(R u112 Z2286 112)⟩,Z3388⟩,⟨⟨Z703,Z4921,Z703,Z703⟩,⟨(R u96 Z1655 96),Z7068,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2462 48),(R Z7784 u116 116),(R u48 Z2462 48),(R u48 Z2462 48)⟩,Z3618⟩,⟨⟨Z1001,Z5603,Z1001,Z1001⟩,⟨Z1911,(R (R (R Z7243 u25 25) u89 89) u118 118),Z1911,Z1911⟩,(R u127 (R u119 Z2822 119) 127),Z3831⟩⟩,⟨⟨⟨Z308,Z4222,Z308,Z308⟩,⟨Z1352,(R Z6794 u85 85),Z1352,Z1352⟩,⟨Z2162,(R (R Z7506 u85 85) u116 116),Z2162,Z2162⟩,(R Z3156 u121 121)⟩,⟨⟨(R u9 Z516 9),Z4502,(R u9 Z516 9),(R u9 Z516 9)⟩,⟨(R u32 Z1522 32),Z6949,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u105 Z2333 105),(R Z7659 u85 85),(R u105 Z2333 105),(R u105 Z2333 105)⟩,Z3451⟩,⟨⟨Z748,Z5122,Z748,Z748⟩,⟨Z1765,Z7105,Z1765,Z1765⟩,(R u49 Z2496 49),Z3656⟩,⟨⟨(R Z1040 u116 116),(R (R Z6125 u25 25) u89 89),(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨Z1951,(R (R (R Z7309 u25 25) u75 75) u89 89),Z1951,Z1951⟩,(R u49 Z2904 49),Z3866⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z3874,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z1068 u5 5) u17 17),(R (R (R Z6250 u25 25) u75 75) u89 89),(R (R Z1068 u5 5) u17 17),(R (R Z1068 u5 5) u17 17)⟩,⟨Z1963,(R (R Z7320 u75 75) u85 85),Z1963,Z1963⟩,Z2958⟩,⟨⟨(R (R Z322 u3 3) u5 5),Z4242,(R (R Z322 u3 3) u5 5),(R (R Z322 u3 3) u5 5)⟩,⟨(R Z1357 u89 89),Z6803,(R Z1357 u89 89),(R Z1357 u89 89)⟩,⟨(R u105 Z2168 105),(R (R Z7512 u25 25) u89 89),(R u105 Z2168 105),(R u105 Z2168 105)⟩,Z3181⟩,⟨⟨(R u9 Z525 9),Z4530,(R u9 Z525 9),(R u9 Z525 9)⟩,⟨(R u32 Z1533 32),Z6956,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u105 Z2340 105),(R (R Z7675 u85 85) u116 116),(R u105 Z2340 105),(R u105 Z2340 105)⟩,Z3458⟩,⟨⟨(R Z772 u75 75),Z5202,(R Z772 u75 75),(R Z772 u75 75)⟩,⟨(R (R Z1788 u3 3) u33 33),(R (R Z7118 u25 25) u89 89),(R (R Z1788 u3 3) u33 33),(R (R Z1788 u3 3) u33 33)⟩,(R u113 Z2517 113),Z3665⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z4010,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨(R (R Z1145 u85 85) u118 118),(R (R Z6499 u25 25) u89 89),(R (R Z1145 u85 85) u118 118),(R (R Z1145 u85 85) u118 118)⟩,⟨Z2010,(R Z7353 u75 75),Z2010,Z2010⟩,(R Z2996 u121 121)⟩,⟨⟨Z354,Z4318,Z354,Z354⟩,⟨(R (R Z1410 u75 75) u89 89),(R (R Z6830 u25 25) u89 89),(R (R Z1410 u75 75) u89 89),(R (R Z1410 u75 75) u89 89)⟩,⟨(R u105 Z2217 105),(R (R Z7552 u116 116) u118 118),(R u105 Z2217 105),(R u105 Z2217 105)⟩,(R u127 (R u119 Z3255 119) 127)⟩,⟨⟨Z621,Z4622,Z621,Z621⟩,⟨(R u32 Z1574 32),(R (R Z6983 u25 25) u89 89),(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2377 112),(R (R (R Z7700 u25 25) u89 89) u118 118),(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3505⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z5415,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨Z1833,(R Z7161 u116 116),Z1833,Z1833⟩,Z2648,Z3756⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4090,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u32 Z1203 32),(R Z6726 u118 118),(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u48 Z2039 48),(R (R (R Z7423 u25 25) u85 85) u89 89),(R u48 Z2039 48),(R u48 Z2039 48)⟩,(R (R Z3049 u115 115) u121 121)⟩,⟨⟨Z403,Z4386,Z403,Z403⟩,⟨(R u96 Z1445 96),(R (R Z6869 u116 116) u118 118),(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u48 Z2259 48),(R (R Z7587 u25 25) u89 89),(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3352⟩,⟨⟨(R Z669 u73 73),Z4775,(R Z669 u73 73),(R Z669 u73 73)⟩,⟨(R u32 Z1640 32),(R Z7029 u118 118),(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u112 Z2428 112),(R (R Z7730 u25 25) u89 89),(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3586⟩,⟨⟨Z970,Z5460,Z970,Z970⟩,⟨(R Z1870 u116 116),(R Z7215 u85 85),(R Z1870 u116 116),(R Z1870 u116 116)⟩,Z2743,Z3799⟩⟩,⟨⟨⟨Z283,Z4170,Z283,Z283⟩,⟨(R u96 Z1244 96),Z6754,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2079,Z7487,Z2079,Z2079⟩,Z3111⟩,⟨⟨Z478,Z4454,Z478,Z478⟩,⟨(R Z1489 u25 25),(R Z6918 u75 75),(R Z1489 u25 25),(R Z1489 u25 25)⟩,⟨Z2309,(R (R (R (R Z7638 u25 25) u85 85) u89 89) u118 118),Z2309,Z2309⟩,Z3395⟩,⟨⟨Z715,Z4957,Z715,Z715⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),(R Z7083 u85 85),(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2473 112),(R Z7811 u118 118),(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3635⟩,⟨⟨Z1012,Z5721,Z1012,Z1012⟩,⟨(R Z1922 u97 97),(R Z7251 u116 116),(R Z1922 u97 97),(R Z1922 u97 97)⟩,(R u119 (R Z2836 u115 115) 119),Z3847⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z3878,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1100,Z6315,Z1100,Z1100⟩,⟨(R Z1974 u118 118),(R (R (R (R Z7332 u25 25) u75 75) u85 85) u89 89),(R Z1974 u118 118),(R Z1974 u118 118)⟩,(R Z2967 u50 50)⟩,⟨⟨Z334,Z4266,Z334,Z334⟩,⟨Z1368,Z6809,Z1368,Z1368⟩,⟨(R u105 Z2172 105),(R (R (R Z7517 u25 25) u89 89) u118 118),(R u105 Z2172 105),(R u105 Z2172 105)⟩,Z3194⟩,⟨⟨Z588,Z4546,Z588,Z588⟩,⟨(R u96 Z1547 96),Z6961,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2349 48),(R Z7685 u85 85),(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3464⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5217,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1809,(R (R (R Z7123 u25 25) u89 89) u118 118),Z1809,Z1809⟩,(R u113 Z2558 113),Z3679⟩⟩,⟨⟨⟨Z176,Z4030,Z176,Z176⟩,⟨Z1154,(R (R Z6522 u25 25) u89 89),Z1154,Z1154⟩,⟨Z2016,(R (R Z7386 u75 75) u116 116),Z2016,Z2016⟩,Z3007⟩,⟨⟨Z374,Z4334,Z374,Z374⟩,⟨(R u32 Z1418 32),(R (R Z6836 u25 25) u89 89),(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u105 Z2227 105),(R Z7569 u85 85),(R u105 Z2227 105),(R u105 Z2227 105)⟩,(R u48 (R u32 Z3283 32) 48)⟩,⟨⟨Z628,Z4674,Z628,Z628⟩,⟨(R u32 Z1580 32),(R (R Z6989 u25 25) u89 89),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2387 112),(R (R (R Z7706 u25 25) u89 89) u116 116),(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3519⟩,⟨⟨Z922,Z5433,Z922,Z922⟩,⟨Z1844,Z7188,Z1844,Z1844⟩,(R Z2652 u50 50),Z3761⟩⟩,⟨⟨⟨(R Z244 u85 85),Z4114,(R Z244 u85 85),(R Z244 u85 85)⟩,⟨(R u32 Z1212 32),Z6734,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u48 Z2048 48),(R (R Z7434 u25 25) u89 89),(R u48 Z2048 48),(R u48 Z2048 48)⟩,Z3075⟩,⟨⟨(R u9 (R u1 Z411 1) 9),Z4402,(R u9 (R u1 Z411 1) 9),(R u9 (R u1 Z411 1) 9)⟩,⟨(R u96 Z1452 96),(R Z6889 u85 85),(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u112 Z2273 112),Z7594,(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3373⟩,⟨⟨Z679,Z4803,Z679,Z679⟩,⟨(R u96 Z1645 96),(R (R Z7042 u25 25) u89 89),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2432 112),Z7739,(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3595⟩,⟨⟨(R Z988 u115 115),Z5470,(R Z988 u115 115),(R Z988 u115 115)⟩,⟨(R (R Z1893 u5 5) u33 33),(R Z7222 u118 118),(R (R Z1893 u5 5) u33 33),(R (R Z1893 u5 5) u33 33)⟩,Z2750,Z3817⟩⟩,⟨⟨⟨Z293,Z4194,Z293,Z293⟩,⟨Z1325,(R Z6766 u75 75),Z1325,Z1325⟩,⟨(R (R u105 (R (R Z2134 u73 73) u97 97) 105) u121 121),Z7492,(R (R u105 (R (R Z2134 u73 73) u97 97) 105) u121 121),(R (R u105 (R (R Z2134 u73 73) u97 97) 105) u121 121)⟩,(R Z3126 u63 63)⟩,⟨⟨Z504,Z4474,Z504,Z504⟩,⟨(R (R Z1514 u85 85) u89 89),(R Z6934 u85 85),(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨Z2319,(R Z7644 u85 85),Z2319,Z2319⟩,Z3410⟩,⟨⟨Z720,Z5060,Z720,Z720⟩,⟨Z1750,(R Z7089 u116 116),Z1750,Z1750⟩,(R u112 Z2478 112),Z3642⟩,⟨⟨Z1018,Z6046,Z1018,Z1018⟩,⟨Z1930,(R Z7280 u116 116),Z1930,Z1930⟩,(R Z2864 u55 55),Z3855⟩⟩⟩,⟨⟨⟨⟨(R u65 Z130 65),Z3978,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1105,(R Z6426 u116 116),Z1105,Z1105⟩,⟨Z1978,(R (R (R Z7343 u25 25) u75 75) u89 89),Z1978,Z1978⟩,Z2984⟩,⟨⟨Z346,Z4282,Z346,Z346⟩,⟨Z1380,(R (R (R Z6818 u25 25) u85 85) u89 89),Z1380,Z1380⟩,⟨Z2180,Z7522,Z2180,Z2180⟩,(R Z3207 u128 128)⟩,⟨⟨Z606,Z4578,Z606,Z606⟩,⟨(R u96 Z1557 96),(R (R (R Z6971 u25 25) u85 85) u89 89),(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2359 48),(R (R Z7689 u25 25) u89 89),(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z3489⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5263,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R (R Z1817 u97 97) u115 115),(R Z7131 u116 116),(R (R Z1817 u97 97) u115 115),(R (R Z1817 u97 97) u115 115)⟩,(R u49 Z2579 49),Z3708⟩⟩,⟨⟨⟨Z187,Z4058,Z187,Z187⟩,⟨Z1165,(R Z6578 u116 116),Z1165,Z1165⟩,⟨Z2021,Z7402,Z2021,Z2021⟩,(R Z3021 u63 63)⟩,⟨⟨Z379,Z4350,Z379,Z379⟩,⟨(R u32 Z1425 32),(R Z6842 u116 116),(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2242,(R Z7576 u85 85),Z2242,Z2242⟩,Z3322⟩,⟨⟨(R u9 Z637 9),Z4694,(R u9 Z637 9),(R u9 Z637 9)⟩,⟨(R u127 (R u96 Z1602 96) 127),(R Z6996 u118 118),(R u127 (R u96 Z1602 96) 127),(R u127 (R u96 Z1602 96) 127)⟩,⟨Z2399,(R (R Z7711 u25 25) u89 89),Z2399,Z2399⟩,Z3525⟩,⟨⟨(R Z933 u66 66),Z5437,(R Z933 u66 66),(R Z933 u66 66)⟩,⟨Z1851,(R Z7196 u116 116),Z1851,Z1851⟩,(R u49 Z2688 49),Z3765⟩⟩,⟨⟨⟨Z263,Z4134,Z263,Z263⟩,⟨(R u32 Z1219 32),Z6738,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u112 Z2064 112),(R (R (R Z7439 u25 25) u89 89) u118 118),(R u112 Z2064 112),(R u112 Z2064 112)⟩,Z3082⟩,⟨⟨(R u9 Z460 9),Z4422,(R u9 Z460 9),(R u9 Z460 9)⟩,⟨Z1463,(R Z6896 u118 118),Z1463,Z1463⟩,⟨(R u112 Z2280 112),(R (R Z7618 u116 116) u118 118),(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3380⟩,⟨⟨Z695,Z4809,Z695,Z695⟩,⟨(R u96 Z1650 96),(R (R (R Z7057 u25 25) u75 75) u89 89),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2436 112),(R Z7770 u116 116),(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3615⟩,⟨⟨Z992,Z5499,Z992,Z992⟩,⟨Z1899,(R (R Z7239 u25 25) u89 89),Z1899,Z1899⟩,(R Z2757 u50 50),Z3828⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4210,(R Z298 u66 66),(R Z298 u66 66)⟩,⟨Z1347,(R (R Z6773 u75 75) u116 116),Z1347,Z1347⟩,⟨Z2156,(R Z7502 u85 85),Z2156,Z2156⟩,(R u127 Z3135 127)⟩,⟨⟨(R (R Z509 u66 66) u73 73),Z4490,(R (R Z509 u66 66) u73 73),(R (R Z509 u66 66) u73 73)⟩,⟨Z1519,Z6946,Z1519,Z1519⟩,⟨Z2329,(R (R Z7654 u85 85) u116 116),Z2329,Z2329⟩,Z3436⟩,⟨⟨Z735,Z5089,Z735,Z735⟩,⟨(R (R Z1761 u66 66) u97 97),Z7097,(R (R Z1761 u66 66) u97 97),(R (R Z1761 u66 66) u97 97)⟩,(R u112 Z2485 112),Z3649⟩,⟨⟨(R Z1037 u116 116),Z6063,(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨Z1943,(R (R (R Z7296 u25 25) u75 75) u89 89),Z1943,Z1943⟩,(R (R (R Z2892 u116 116) u118 118) u128 128),Z3862⟩⟩⟩,⟨⟨⟨⟨Z159,Z3994,Z159,Z159⟩,⟨Z1138,(R (R (R Z6451 u25 25) u85 85) u89 89),Z1138,Z1138⟩,⟨(R Z2002 u55 55),(R (R (R (R Z7348 u25 25) u75 75) u89 89) u118 118),(R Z2002 u55 55),(R Z2002 u55 55)⟩,Z2991⟩,⟨⟨Z350,Z4298,Z350,Z350⟩,⟨Z1404,(R (R Z6823 u85 85) u116 116),Z1404,Z1404⟩,⟨Z2198,(R Z7533 u116 116),Z2198,Z2198⟩,(R u127 Z3249 127)⟩,⟨⟨(R Z616 u75 75),Z4602,(R Z616 u75 75),(R Z616 u75 75)⟩,⟨(R u96 Z1561 96),(R (R Z6977 u85 85) u118 118),(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2363 48),(R (R Z7695 u25 25) u89 89),(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3496⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5357,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1821,(R Z7139 u116 116),Z1821,Z1821⟩,Z2633,Z3719⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4074,(R Z191 u66 66),(R Z191 u66 66)⟩,⟨(R u119 Z1192 119),Z6718,(R u119 Z1192 119),(R u119 Z1192 119)⟩,⟨Z2030,(R (R Z7412 u25 25) u89 89),Z2030,Z2030⟩,(R u127 Z3031 127)⟩,⟨⟨Z389,Z4370,Z389,Z389⟩,⟨(R u32 Z1432 32),Z6853,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u48 Z2249 48),(R (R (R Z7582 u25 25) u89 89) u116 116),(R u48 Z2249 48),(R u48 Z2249 48)⟩,Z3335⟩,⟨⟨Z660,Z4722,Z660,Z660⟩,⟨(R u96 Z1606 96),(R Z7011 u118 118),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2405 48),(R (R (R Z7722 u25 25) u89 89) u116 116),(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3566⟩,⟨⟨(R (R Z959 u3 3) u17 17),Z5441,(R (R Z959 u3 3) u17 17),(R (R Z959 u3 3) u17 17)⟩,⟨Z1866,(R (R Z7204 u25 25) u89 89),Z1866,Z1866⟩,(R u119 (R u113 Z2718 113) 119),Z3773⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z4150,(R (R Z270 u2 2) u5 5),(R (R Z270 u2 2) u5 5)⟩,⟨(R u96 Z1235 96),Z6745,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u112 Z2071 112),(R Z7455 u116 116),(R u112 Z2071 112),(R u112 Z2071 112)⟩,(R Z3101 u128 128)⟩,⟨⟨(R u9 Z469 9),Z4438,(R u9 Z469 9),(R u9 Z469 9)⟩,⟨Z1480,(R (R Z6906 u25 25) u89 89),Z1480,Z1480⟩,⟨(R u112 Z2287 112),(R (R (R Z7633 u25 25) u85 85) u89 89),(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3390⟩,⟨⟨Z704,Z4940,Z704,Z704⟩,⟨(R (R u96 Z1658 96) u128 128),(R (R Z7071 u25 25) u89 89),(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨(R u48 Z2465 48),(R Z7785 u116 116),(R u48 Z2465 48),(R u48 Z2465 48)⟩,Z3619⟩,⟨⟨Z1002,Z5618,Z1002,Z1002⟩,⟨Z1912,(R (R Z7245 u25 25) u89 89),Z1912,Z1912⟩,(R u119 Z2823 119),Z3832⟩⟩,⟨⟨⟨Z309,Z4226,Z309,Z309⟩,⟨Z1353,(R (R Z6795 u25 25) u89 89),Z1353,Z1353⟩,⟨(R u105 Z2164 105),(R (R Z7507 u85 85) u118 118),(R u105 Z2164 105),(R u105 Z2164 105)⟩,Z3158⟩,⟨⟨Z518,Z4514,Z518,Z518⟩,⟨(R u32 Z1523 32),Z6950,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u105 Z2334 105),(R (R Z7661 u85 85) u116 116),(R u105 Z2334 105),(R u105 Z2334 105)⟩,Z3452⟩,⟨⟨Z749,Z5143,Z749,Z749⟩,⟨Z1770,(R (R (R Z7107 u25 25) u85 85) u89 89),Z1770,Z1770⟩,(R u49 Z2499 49),Z3658⟩,⟨⟨(R Z1041 u116 116),(R (R Z6127 u25 25) u89 89),(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨Z1954,(R Z7310 u75 75),Z1954,Z1954⟩,(R (R Z2916 u25 25) u41 41),Z3868⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z29 65),Z3875,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1095,(R (R (R Z6251 u25 25) u75 75) u89 89),Z1095,Z1095⟩,⟨Z1968,(R (R (R Z7321 u25 25) u75 75) u89 89),Z1968,Z1968⟩,Z2959⟩,⟨⟨(R (R Z323 u3 3) u5 5),Z4254,(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,⟨(R Z1358 u89 89),(R Z6806 u85 85),(R Z1358 u89 89),(R Z1358 u89 89)⟩,⟨(R u105 Z2169 105),(R (R Z7513 u25 25) u89 89),(R u105 Z2169 105),(R u105 Z2169 105)⟩,Z3182⟩,⟨⟨Z531,Z4534,Z531,Z531⟩,⟨(R u32 Z1534 32),Z6958,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2341,(R (R Z7676 u85 85) u116 116),Z2341,Z2341⟩,Z3460⟩,⟨⟨(R Z773 u75 75),Z5209,(R Z773 u75 75),(R Z773 u75 75)⟩,⟨(R (R Z1789 u3 3) u33 33),(R (R Z7119 u25 25) u89 89),(R (R Z1789 u3 3) u33 33),(R (R Z1789 u3 3) u33 33)⟩,(R (R (R u113 (R Z2521 u97 97) 113) u115 115) u121 121),Z3668⟩⟩,⟨⟨⟨Z172,Z4014,Z172,Z172⟩,⟨(R (R Z1146 u85 85) u118 118),(R (R Z6501 u25 25) u89 89),(R (R Z1146 u85 85) u118 118),(R (R Z1146 u85 85) u118 118)⟩,⟨(R u119 Z2013 119),(R (R Z7356 u75 75) u116 116),(R u119 Z2013 119),(R u119 Z2013 119)⟩,(R Z2997 u121 121)⟩,⟨⟨Z356,Z4322,Z356,Z356⟩,⟨(R (R Z1412 u75 75) u89 89),(R (R Z6831 u25 25) u89 89),(R (R Z1412 u75 75) u89 89),(R (R Z1412 u75 75) u89 89)⟩,⟨(R u105 Z2218 105),(R Z7560 u118 118),(R u105 Z2218 105),(R u105 Z2218 105)⟩,(R u127 (R u119 Z3257 119) 127)⟩,⟨⟨Z622,Z4650,Z622,Z622⟩,⟨(R u32 Z1575 32),(R (R Z6984 u25 25) u89 89),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2378 112),(R (R Z7702 u25 25) u89 89),(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3506⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z5418,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨Z1834,(R Z7175 u75 75),Z1834,Z1834⟩,(R Z2649 u50 50),Z3758⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4094,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u32 Z1206 32),Z6728,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u48 Z2044 48),(R (R Z7428 u85 85) u116 116),(R u48 Z2044 48),(R u48 Z2044 48)⟩,Z3052⟩,⟨⟨Z404,Z4390,Z404,Z404⟩,⟨(R u96 Z1446 96),(R Z6877 u118 118),(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u48 Z2260 48),Z7588,(R u48 Z2260 48),(R u48 Z2260 48)⟩,Z3357⟩,⟨⟨(R Z670 u73 73),Z4778,(R Z670 u73 73),(R Z670 u73 73)⟩,⟨(R u32 Z1642 32),(R Z7030 u118 118),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2429 112),(R (R Z7731 u25 25) u89 89),(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3589⟩,⟨⟨(R Z984 u115 115),Z5467,(R Z984 u115 115),(R Z984 u115 115)⟩,⟨Z1871,(R (R Z7216 u25 25) u89 89),Z1871,Z1871⟩,Z2744,Z3810⟩⟩,⟨⟨⟨Z287,Z4174,Z287,Z287⟩,⟨(R u96 Z1245 96),Z6755,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u105 Z2110 105),(R Z7489 u85 85),(R u105 Z2110 105),(R u105 Z2110 105)⟩,Z3112⟩,⟨⟨Z497,Z4458,Z497,Z497⟩,⟨Z1502,(R (R (R Z6921 u25 25) u75 75) u89 89),Z1502,Z1502⟩,⟨Z2315,(R (R (R Z7640 u25 25) u85 85) u89 89),Z2315,Z2315⟩,Z3397⟩,⟨⟨Z716,Z4959,Z716,Z716⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R Z7084 u25 25) u89 89),(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2474 112),(R (R Z7835 u116 116) u118 118),(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3637⟩,⟨⟨Z1014,Z5723,Z1014,Z1014⟩,⟨(R Z1923 u97 97),(R Z7252 u118 118),(R Z1923 u97 97),(R Z1923 u97 97)⟩,Z2840,Z3849⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z3879,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1101,(R Z6378 u116 116),Z1101,Z1101⟩,⟨(R Z1975 u118 118),(R (R Z7335 u75 75) u85 85),(R Z1975 u118 118),(R Z1975 u118 118)⟩,(R Z2968 u50 50)⟩,⟨⟨Z335,Z4270,Z335,Z335⟩,⟨Z1369,Z6810,Z1369,Z1369⟩,⟨Z2176,(R (R Z7519 u25 25) u89 89),Z2176,Z2176⟩,Z3203⟩,⟨⟨Z590,Z4554,Z590,Z590⟩,⟨(R u96 Z1548 96),Z6962,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2350 48),(R Z7686 u85 85),(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3465⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5236,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R (R Z1812 u97 97) u115 115),(R (R Z7125 u25 25) u89 89),(R (R Z1812 u97 97) u115 115),(R (R Z1812 u97 97) u115 115)⟩,(R (R Z2574 u116 116) u118 118),Z3680⟩⟩,⟨⟨⟨Z184,Z4042,Z184,Z184⟩,⟨Z1159,(R (R Z6529 u25 25) u89 89),Z1159,Z1159⟩,⟨(R u119 Z2017 119),(R (R Z7391 u75 75) u118 118),(R u119 Z2017 119),(R u119 Z2017 119)⟩,Z3009⟩,⟨⟨Z375,Z4338,Z375,Z375⟩,⟨(R u32 Z1419 32),(R (R Z6837 u25 25) u89 89),(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u105 Z2229 105),(R Z7570 u85 85),(R u105 Z2229 105),(R u105 Z2229 105)⟩,(R u48 (R u32 Z3284 32) 48)⟩,⟨⟨(R u9 Z630 9),Z4678,(R u9 Z630 9),(R u9 Z630 9)⟩,⟨(R u96 Z1599 96),(R (R Z6990 u25 25) u89 89),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2388 112),(R (R (R Z7707 u25 25) u89 89) u118 118),(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3521⟩,⟨⟨Z927,Z5434,Z927,Z927⟩,⟨Z1845,Z7189,Z1845,Z1845⟩,Z2681,Z3762⟩⟩,⟨⟨⟨Z247,Z4122,Z247,Z247⟩,⟨(R u32 Z1215 32),Z6735,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u48 Z2050 48),(R (R Z7435 u25 25) u89 89),(R u48 Z2050 48),(R u48 Z2050 48)⟩,Z3077⟩,⟨⟨(R u9 (R u1 Z417 1) 9),Z4406,(R u9 (R u1 Z417 1) 9),(R u9 (R u1 Z417 1) 9)⟩,⟨(R u96 Z1456 96),(R (R Z6890 u25 25) u89 89),(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u112 Z2274 112),(R Z7599 u116 116),(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3375⟩,⟨⟨Z692,Z4804,Z692,Z692⟩,⟨(R u96 Z1646 96),(R Z7047 u116 116),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u127 (R u112 Z2433 112) 127),(R Z7743 u118 118),(R u127 (R u112 Z2433 112) 127),(R u127 (R u112 Z2433 112) 127)⟩,Z3596⟩,⟨⟨Z989,Z5483,Z989,Z989⟩,⟨(R (R Z1894 u5 5) u33 33),(R (R (R Z7227 u25 25) u85 85) u89 89),(R (R Z1894 u5 5) u33 33),(R (R Z1894 u5 5) u33 33)⟩,Z2754,Z3823⟩⟩,⟨⟨⟨(R Z294 u66 66),Z4198,(R Z294 u66 66),(R Z294 u66 66)⟩,⟨Z1327,(R (R (R Z6768 u25 25) u75 75) u89 89),Z1327,Z1327⟩,⟨(R (R u105 (R (R Z2135 u73 73) u97 97) 105) u121 121),(R Z7495 u116 116),(R (R u105 (R (R Z2135 u73 73) u97 97) 105) u121 121),(R (R u105 (R (R Z2135 u73 73) u97 97) 105) u121 121)⟩,(R Z3127 u63 63)⟩,⟨⟨(R (R Z506 u66 66) u73 73),Z4478,(R (R Z506 u66 66) u73 73),(R (R Z506 u66 66) u73 73)⟩,⟨(R Z1516 u85 85),(R (R Z6935 u25 25) u89 89),(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨(R u105 Z2326 105),(R (R Z7647 u85 85) u118 118),(R u105 Z2326 105),(R u105 Z2326 105)⟩,Z3432⟩,⟨⟨Z721,Z5062,Z721,Z721⟩,⟨Z1752,(R Z7090 u118 118),Z1752,Z1752⟩,(R u112 Z2480 112),Z3644⟩,⟨⟨Z1021,(R (R Z6057 u25 25) u89 89),Z1021,Z1021⟩,⟨Z1931,(R Z7286 u118 118),Z1931,Z1931⟩,(R Z2865 u55 55),Z3859⟩⟩⟩,⟨⟨⟨⟨(R Z139 u75 75),Z3982,(R Z139 u75 75),(R Z139 u75 75)⟩,⟨Z1111,(R Z6427 u116 116),Z1111,Z1111⟩,⟨Z1981,(R (R (R Z7344 u25 25) u75 75) u89 89),Z1981,Z1981⟩,Z2985⟩,⟨⟨Z347,Z4286,Z347,Z347⟩,⟨(R Z1383 u25 25),(R Z6819 u85 85),(R Z1383 u25 25),(R Z1383 u25 25)⟩,⟨Z2181,(R Z7525 u116 116),Z2181,Z2181⟩,(R (R Z3208 u118 118) u128 128)⟩,⟨⟨(R Z612 u75 75),Z4582,(R Z612 u75 75),(R Z612 u75 75)⟩,⟨(R u96 Z1558 96),(R Z6972 u85 85),(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2360 48),(R (R (R Z7691 u25 25) u89 89) u116 116),(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3491⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5266,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1818,(R Z7132 u118 118),Z1818,Z1818⟩,(R u49 Z2589 49),Z3710⟩⟩,⟨⟨⟨(R Z188 u66 66),Z4062,(R Z188 u66 66),(R Z188 u66 66)⟩,⟨(R Z1173 u55 55),Z6713,(R Z1173 u55 55),(R Z1173 u55 55)⟩,⟨(R u119 Z2022 119),(R Z7406 u118 118),(R u119 Z2022 119),(R u119 Z2022 119)⟩,(R Z3022 u63 63)⟩,⟨⟨Z380,Z4354,Z380,Z380⟩,⟨(R u32 Z1426 32),(R Z6843 u118 118),(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u48 Z2243 48),(R (R Z7578 u25 25) u89 89),(R u48 Z2243 48),(R u48 Z2243 48)⟩,Z3326⟩,⟨⟨Z647,Z4702,Z647,Z647⟩,⟨(R u96 Z1603 96),(R Z7003 u116 116),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2401,(R (R (R (R Z7718 u25 25) u89 89) u116 116) u118 118),Z2401,Z2401⟩,Z3536⟩,⟨⟨(R Z934 u66 66),Z5438,(R Z934 u66 66),(R Z934 u66 66)⟩,⟨Z1857,(R Z7197 u118 118),Z1857,Z1857⟩,(R u49 Z2698 49),Z3767⟩⟩,⟨⟨⟨Z267,Z4138,Z267,Z267⟩,⟨(R u32 Z1221 32),Z6740,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u112 Z2065 112),(R (R Z7441 u25 25) u89 89),(R u112 Z2065 112),(R u112 Z2065 112)⟩,Z3088⟩,⟨⟨(R u9 Z463 9),Z4426,(R u9 Z463 9),(R u9 Z463 9)⟩,⟨Z1466,Z6902,Z1466,Z1466⟩,⟨(R u112 Z2281 112),(R Z7621 u116 116),(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3384⟩,⟨⟨Z697,Z4810,Z697,Z697⟩,⟨(R u96 Z1652 96),(R Z7058 u75 75),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u127 (R u112 Z2437 112) 127),Z7774,(R u127 (R u112 Z2437 112) 127),(R u127 (R u112 Z2437 112) 127)⟩,Z3616⟩,⟨⟨Z993,Z5503,Z993,Z993⟩,⟨Z1905,(R (R Z7240 u25 25) u89 89),Z1905,Z1905⟩,(R Z2759 u50 50),Z3829⟩⟩,⟨⟨⟨(R Z299 u66 66),Z4214,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨Z1348,(R (R Z6782 u25 25) u89 89),Z1348,Z1348⟩,⟨(R Z2158 u41 41),(R Z7503 u85 85),(R Z2158 u41 41),(R Z2158 u41 41)⟩,Z3139⟩,⟨⟨(R (R Z510 u66 66) u73 73),Z4494,(R (R Z510 u66 66) u73 73),(R (R Z510 u66 66) u73 73)⟩,⟨(R u32 Z1520 32),(R Z6947 u85 85),(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2330,(R (R Z7655 u85 85) u118 118),Z2330,Z2330⟩,Z3437⟩,⟨⟨Z745,Z5091,Z745,Z745⟩,⟨(R (R Z1762 u66 66) u97 97),Z7099,(R (R Z1762 u66 66) u97 97),(R (R Z1762 u66 66) u97 97)⟩,(R (R u112 Z2487 112) u128 128),Z3651⟩,⟨⟨(R Z1038 u116 116),(R Z6078 u116 116),(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨Z1946,(R Z7297 u75 75),Z1946,Z1946⟩,(R u49 Z2895 49),Z3863⟩⟩⟩,⟨⟨⟨⟨Z160,Z3998,Z160,Z160⟩,⟨(R Z1142 u85 85),(R Z6459 u85 85),(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨Z2004,(R (R (R Z7350 u25 25) u75 75) u89 89),Z2004,Z2004⟩,(R Z2993 u121 121)⟩,⟨⟨Z351,Z4302,Z351,Z351⟩,⟨(R (R Z1407 u75 75) u89 89),(R (R Z6824 u85 85) u118 118),(R (R Z1407 u75 75) u89 89),(R (R Z1407 u75 75) u89 89)⟩,⟨Z2206,(R Z7534 u118 118),Z2206,Z2206⟩,(R u127 (R u119 Z3251 119) 127)⟩,⟨⟨Z617,Z4606,Z617,Z617⟩,⟨Z1570,(R Z6979 u85 85),Z1570,Z1570⟩,⟨(R u48 Z2364 48),(R (R Z7696 u25 25) u89 89),(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3498⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5374,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1822,Z7143,Z1822,Z1822⟩,Z2645,Z3733⟩⟩,⟨⟨⟨(R Z193 u66 66),Z4078,(R Z193 u66 66),(R Z193 u66 66)⟩,⟨(R u119 Z1193 119),(R Z6719 u85 85),(R u119 Z1193 119),(R u119 Z1193 119)⟩,⟨(R u48 Z2032 48),Z7414,(R u48 Z2032 48),(R u48 Z2032 48)⟩,(R u127 Z3032 127)⟩,⟨⟨Z392,Z4374,Z392,Z392⟩,⟨Z1437,Z6854,Z1437,Z1437⟩,⟨(R u48 Z2253 48),(R (R (R Z7583 u25 25) u89 89) u118 118),(R u48 Z2253 48),(R u48 Z2253 48)⟩,Z3337⟩,⟨⟨(R Z665 u73 73),Z4742,(R Z665 u73 73),(R Z665 u73 73)⟩,⟨(R u127 (R u96 Z1607 96) 127),(R (R Z7022 u116 116) u118 118),(R u127 (R u96 Z1607 96) 127),(R u127 (R u96 Z1607 96) 127)⟩,⟨(R u48 Z2406 48),(R (R (R Z7724 u25 25) u89 89) u118 118),(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3568⟩,⟨⟨(R (R Z960 u3 3) u17 17),Z5454,(R (R Z960 u3 3) u17 17),(R (R Z960 u3 3) u17 17)⟩,⟨(R Z1867 u116 116),Z7206,(R Z1867 u116 116),(R Z1867 u116 116)⟩,(R u119 (R u113 Z2719 113) 119),Z3774⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),Z4154,(R (R Z272 u2 2) u5 5),(R (R Z272 u2 2) u5 5)⟩,⟨(R u96 Z1238 96),Z6750,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u112 Z2073 112),(R Z7476 u116 116),(R u112 Z2073 112),(R u112 Z2073 112)⟩,(R (R Z3103 u116 116) u128 128)⟩,⟨⟨Z471,Z4442,Z471,Z471⟩,⟨Z1481,Z6909,Z1481,Z1481⟩,⟨Z2292,(R (R (R Z7634 u25 25) u85 85) u89 89),Z2292,Z2292⟩,Z3392⟩,⟨⟨Z705,Z4945,Z705,Z705⟩,⟨Z1712,Z7072,Z1712,Z1712⟩,⟨(R u48 Z2466 48),Z7794,(R u48 Z2466 48),(R u48 Z2466 48)⟩,Z3620⟩,⟨⟨Z1003,Z5639,Z1003,Z1003⟩,⟨(R Z1918 u97 97),(R (R Z7246 u25 25) u89 89),(R Z1918 u97 97),(R Z1918 u97 97)⟩,(R u127 (R u119 Z2827 119) 127),Z3835⟩⟩,⟨⟨⟨Z310,Z4230,Z310,Z310⟩,⟨(R Z1354 u89 89),Z6796,(R Z1354 u89 89),(R Z1354 u89 89)⟩,⟨(R u105 Z2165 105),(R Z7509 u85 85),(R u105 Z2165 105),(R u105 Z2165 105)⟩,Z3163⟩,⟨⟨Z519,Z4518,Z519,Z519⟩,⟨(R u32 Z1530 32),Z6951,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2335,(R (R Z7662 u85 85) u118 118),Z2335,Z2335⟩,Z3454⟩,⟨⟨Z764,Z5158,Z764,Z764⟩,⟨Z1771,(R Z7109 u85 85),Z1771,Z1771⟩,(R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50),Z3660⟩,⟨⟨Z1044,Z6175,Z1044,Z1044⟩,⟨Z1955,(R Z7311 u75 75),Z1955,Z1955⟩,Z2946,Z3869⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u73 73) u97 97),Z3876,(R (R (R (R u65 Z34 65) u66 66) u73 73) u97 97),(R (R (R (R u65 Z34 65) u66 66) u73 73) u97 97)⟩,⟨Z1096,(R (R Z6306 u25 25) u89 89),Z1096,Z1096⟩,⟨(R Z1971 u118 118),(R Z7323 u75 75),(R Z1971 u118 118),(R Z1971 u118 118)⟩,Z2962⟩,⟨⟨(R (R Z326 u3 3) u5 5),Z4258,(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨Z1359,(R (R Z6807 u25 25) u89 89),Z1359,Z1359⟩,⟨(R u105 Z2170 105),(R (R Z7514 u25 25) u89 89),(R u105 Z2170 105),(R u105 Z2170 105)⟩,Z3184⟩,⟨⟨Z565,Z4538,Z565,Z565⟩,⟨(R u32 Z1535 32),(R Z6959 u85 85),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2345,(R (R Z7679 u85 85) u118 118),Z2345,Z2345⟩,Z3462⟩,⟨⟨Z774,Z5211,Z774,Z774⟩,⟨(R (R Z1791 u3 3) u33 33),(R (R Z7120 u25 25) u89 89),(R (R Z1791 u3 3) u33 33),(R (R Z1791 u3 3) u33 33)⟩,(R u113 Z2556 113),Z3670⟩⟩,⟨⟨⟨Z173,Z4018,Z173,Z173⟩,⟨Z1148,(R (R Z6502 u25 25) u89 89),Z1148,Z1148⟩,⟨Z2014,(R (R Z7364 u75 75) u116 116),Z2014,Z2014⟩,Z2999⟩,⟨⟨Z365,Z4326,Z365,Z365⟩,⟨Z1413,(R (R (R Z6833 u25 25) u89 89) u116 116),Z1413,Z1413⟩,⟨Z2223,(R (R (R Z7567 u25 25) u85 85) u89 89),Z2223,Z2223⟩,(R (R u127 Z3260 127) u128 128)⟩,⟨⟨(R u9 Z624 9),Z4662,(R u9 Z624 9),(R u9 Z624 9)⟩,⟨(R u32 Z1577 32),(R (R (R Z6986 u25 25) u89 89) u116 116),(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u112 Z2385 112),(R (R Z7703 u25 25) u89 89),(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3515⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z5431,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨Z1840,(R (R (R Z7177 u25 25) u75 75) u89 89),Z1840,Z1840⟩,(R Z2650 u50 50),Z3759⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4098,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u32 Z1209 32),Z6731,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u48 Z2045 48),(R (R Z7429 u85 85) u118 118),(R u48 Z2045 48),(R u48 Z2045 48)⟩,Z3054⟩,⟨⟨Z405,Z4394,Z405,Z405⟩,⟨(R u96 Z1450 96),Z6887,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u48 Z2261 48),(R Z7591 u116 116),(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3359⟩,⟨⟨Z671,Z4800,Z671,Z671⟩,⟨(R u96 Z1643 96),Z7039,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u127 (R u112 Z2430 112) 127),(R (R Z7732 u25 25) u89 89),(R u127 (R u112 Z2430 112) 127),(R u127 (R u112 Z2430 112) 127)⟩,Z3591⟩,⟨⟨(R Z985 u115 115),Z5468,(R Z985 u115 115),(R Z985 u115 115)⟩,⟨Z1873,Z7218,Z1873,Z1873⟩,Z2748,Z3813⟩⟩,⟨⟨⟨Z288,Z4182,Z288,Z288⟩,⟨(R u96 Z1247 96),(R Z6758 u116 116),(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R (R u105 (R Z2130 u97 97) 105) u121 121),(R (R Z7490 u25 25) u89 89),(R (R u105 (R Z2130 u97 97) 105) u121 121),(R (R u105 (R Z2130 u97 97) 105) u121 121)⟩,Z3115⟩,⟨⟨Z498,Z4462,Z498,Z498⟩,⟨Z1508,(R (R Z6927 u75 75) u118 118),Z1508,Z1508⟩,⟨(R Z2317 u41 41),(R (R (R Z7641 u25 25) u85 85) u89 89),(R Z2317 u41 41),(R Z2317 u41 41)⟩,Z3399⟩,⟨⟨Z717,Z5022,Z717,Z717⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z7085,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,(R u112 Z2476 112),Z3639⟩,⟨⟨Z1016,(R (R Z5987 u25 25) u89 89),Z1016,Z1016⟩,⟨Z1924,(R Z7259 u116 116),Z1924,Z1924⟩,Z2853,Z3852⟩⟩⟩,⟨⟨⟨⟨(R u65 Z126 65),Z3881,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1102,Z6410,Z1102,Z1102⟩,⟨(R Z1976 u118 118),(R (R (R Z7338 u75 75) u85 85) u118 118),(R Z1976 u118 118),(R Z1976 u118 118)⟩,(R Z2970 u50 50)⟩,⟨⟨Z336,Z4274,Z336,Z336⟩,⟨Z1377,(R Z6812 u116 116),Z1377,Z1377⟩,⟨Z2177,(R (R Z7520 u25 25) u89 89),Z2177,Z2177⟩,(R (R Z3205 u118 118) u128 128)⟩,⟨⟨Z591,Z4562,Z591,Z591⟩,⟨(R u96 Z1549 96),(R Z6965 u116 116),(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2351 48),(R Z7687 u85 85),(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3467⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5242,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R (R Z1814 u97 97) u115 115),(R (R Z7126 u25 25) u89 89),(R (R Z1814 u97 97) u115 115),(R (R Z1814 u97 97) u115 115)⟩,(R u49 Z2577 49),Z3684⟩⟩,⟨⟨⟨Z185,Z4050,Z185,Z185⟩,⟨Z1160,(R (R Z6530 u25 25) u89 89),Z1160,Z1160⟩,⟨(R u119 Z2019 119),(R (R Z7400 u25 25) u89 89),(R u119 Z2019 119),(R u119 Z2019 119)⟩,Z3015⟩,⟨⟨Z377,Z4342,Z377,Z377⟩,⟨(R u32 Z1420 32),(R (R Z6838 u25 25) u89 89),(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2232,(R (R Z7572 u85 85) u116 116),Z2232,Z2232⟩,Z3318⟩,⟨⟨(R u9 Z631 9),Z4682,(R u9 Z631 9),(R u9 Z631 9)⟩,⟨(R u96 Z1600 96),(R (R Z6991 u25 25) u89 89),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2389 112),(R (R Z7709 u25 25) u89 89),(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3522⟩,⟨⟨(R Z930 u66 66),Z5435,(R Z930 u66 66),(R Z930 u66 66)⟩,⟨Z1846,(R (R Z7191 u25 25) u89 89),Z1846,Z1846⟩,(R u49 Z2686 49),Z3763⟩⟩,⟨⟨⟨Z261,Z4126,Z261,Z261⟩,⟨(R u32 Z1216 32),(R Z6736 u85 85),(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u112 Z2058 112),(R (R Z7436 u25 25) u89 89),(R u112 Z2058 112),(R u112 Z2058 112)⟩,Z3078⟩,⟨⟨(R (R (R u9 Z429 9) u25 25) u41 41),Z4410,(R (R (R u9 Z429 9) u25 25) u41 41),(R (R (R u9 Z429 9) u25 25) u41 41)⟩,⟨(R u96 Z1457 96),Z6891,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u112 Z2275 112),Z7603,(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3376⟩,⟨⟨Z693,Z4807,Z693,Z693⟩,⟨(R u96 Z1648 96),(R Z7054 u75 75),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2434 112),(R (R Z7754 u116 116) u118 118),(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3613⟩,⟨⟨Z990,Z5491,Z990,Z990⟩,⟨(R (R Z1896 u5 5) u33 33),(R Z7230 u85 85),(R (R Z1896 u5 5) u33 33),(R (R Z1896 u5 5) u33 33)⟩,(R Z2755 u50 50),Z3826⟩⟩,⟨⟨⟨(R Z295 u66 66),Z4202,(R Z295 u66 66),(R Z295 u66 66)⟩,⟨(R Z1328 u25 25),(R Z6769 u75 75),(R Z1328 u25 25),(R Z1328 u25 25)⟩,⟨Z2136,Z7499,Z2136,Z2136⟩,Z3130⟩,⟨⟨(R (R Z507 u66 66) u73 73),Z4482,(R (R Z507 u66 66) u73 73),(R (R Z507 u66 66) u73 73)⟩,⟨(R (R Z1517 u85 85) u89 89),(R Z6940 u116 116),(R (R Z1517 u85 85) u89 89),(R (R Z1517 u85 85) u89 89)⟩,⟨(R u105 Z2327 105),(R Z7649 u85 85),(R u105 Z2327 105),(R u105 Z2327 105)⟩,Z3433⟩,⟨⟨Z723,Z5064,Z723,Z723⟩,⟨Z1755,Z7093,Z1755,Z1755⟩,(R u112 Z2481 112),Z3645⟩,⟨⟨Z1023,(R (R Z6058 u25 25) u89 89),Z1023,Z1023⟩,⟨Z1932,(R Z7293 u75 75),Z1932,Z1932⟩,Z2866,Z3860⟩⟩⟩,⟨⟨⟨⟨Z141,Z3986,Z141,Z141⟩,⟨Z1114,(R (R (R Z6449 u25 25) u85 85) u89 89),Z1114,Z1114⟩,⟨Z1990,(R (R (R Z7345 u25 25) u75 75) u89 89),Z1990,Z1990⟩,Z2988⟩,⟨⟨Z348,Z4290,Z348,Z348⟩,⟨(R Z1386 u25 25),(R Z6820 u85 85),(R Z1386 u25 25),(R Z1386 u25 25)⟩,⟨Z2188,(R Z7526 u118 118),Z2188,Z2188⟩,(R (R Z3210 u118 118) u128 128)⟩,⟨⟨(R Z613 u75 75),Z4590,(R Z613 u75 75),(R Z613 u75 75)⟩,⟨(R u96 Z1559 96),(R Z6973 u85 85),(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2361 48),(R (R (R Z7692 u25 25) u89 89) u118 118),(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3493⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5314,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1819,Z7134,Z1819,Z1819⟩,(R u49 Z2590 49),Z3713⟩⟩,⟨⟨⟨(R Z189 u66 66),Z4066,(R Z189 u66 66),(R Z189 u66 66)⟩,⟨(R u119 Z1181 119),Z6714,(R u119 Z1181 119),(R u119 Z1181 119)⟩,⟨(R u119 Z2023 119),Z7410,(R u119 Z2023 119),(R u119 Z2023 119)⟩,Z3023⟩,⟨⟨Z383,Z4358,Z383,Z383⟩,⟨(R u32 Z1430 32),(R Z6850 u116 116),(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u48 Z2247 48),(R (R Z7579 u25 25) u89 89),(R u48 Z2247 48),(R u48 Z2247 48)⟩,Z3328⟩,⟨⟨Z648,Z4710,Z648,Z648⟩,⟨(R u96 Z1604 96),(R Z7004 u118 118),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2402 48),(R (R (R Z7720 u25 25) u89 89) u116 116),(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3540⟩,⟨⟨Z936,Z5439,Z936,Z936⟩,⟨Z1859,Z7202,Z1859,Z1859⟩,(R u49 Z2699 49),Z3769⟩⟩,⟨⟨⟨(R (R Z268 u2 2) u5 5),Z4142,(R (R Z268 u2 2) u5 5),(R (R Z268 u2 2) u5 5)⟩,⟨(R u96 Z1229 96),(R Z6742 u116 116),(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u112 Z2067 112),(R (R Z7442 u25 25) u89 89),(R u112 Z2067 112),(R u112 Z2067 112)⟩,Z3094⟩,⟨⟨(R u9 Z465 9),Z4430,(R u9 Z465 9),(R u9 Z465 9)⟩,⟨Z1474,Z6903,Z1474,Z1474⟩,⟨(R u112 Z2285 112),(R Z7625 u118 118),(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3385⟩,⟨⟨Z702,Z4912,Z702,Z702⟩,⟨(R u96 Z1653 96),(R (R Z7062 u75 75) u116 116),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2459 48),(R (R Z7782 u116 116) u118 118),(R u48 Z2459 48),(R u48 Z2459 48)⟩,Z3617⟩,⟨⟨Z999,Z5506,Z999,Z999⟩,⟨Z1906,(R (R (R Z7242 u25 25) u89 89) u116 116),Z1906,Z1906⟩,(R u127 (R u119 Z2821 119) 127),Z3830⟩⟩,⟨⟨⟨Z300,Z4218,Z300,Z300⟩,⟨Z1350,Z6793,Z1350,Z1350⟩,⟨(R Z2159 u41 41),(R Z7504 u85 85),(R Z2159 u41 41),(R Z2159 u41 41)⟩,(R u127 Z3147 127)⟩,⟨⟨(R u9 Z513 9),Z4498,(R u9 Z513 9),(R u9 Z513 9)⟩,⟨(R u32 Z1521 32),(R (R Z6948 u25 25) u89 89),(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u105 Z2332 105),(R Z7658 u85 85),(R u105 Z2332 105),(R u105 Z2332 105)⟩,Z3439⟩,⟨⟨Z747,Z5116,Z747,Z747⟩,⟨(R (R Z1763 u66 66) u97 97),(R Z7101 u116 116),(R (R Z1763 u66 66) u97 97),(R (R Z1763 u66 66) u97 97)⟩,(R u49 Z2495 49),Z3654⟩,⟨⟨(R Z1039 u116 116),Z6114,(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨Z1948,(R (R Z7308 u75 75) u85 85),Z1948,Z1948⟩,(R u49 Z2898 49),Z3864⟩⟩⟩,⟨⟨⟨⟨Z161,Z4002,Z161,Z161⟩,⟨(R (R Z1143 u85 85) u118 118),(R (R Z6494 u25 25) u89 89),(R (R Z1143 u85 85) u118 118),(R (R Z1143 u85 85) u118 118)⟩,⟨(R u119 Z2006 119),(R (R (R Z7351 u25 25) u75 75) u89 89),(R u119 Z2006 119),(R u119 Z2006 119)⟩,(R Z2994 u121 121)⟩,⟨⟨Z352,Z4306,Z352,Z352⟩,⟨(R Z1408 u89 89),(R Z6828 u85 85),(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨Z2209,(R Z7541 u118 118),Z2209,Z2209⟩,(R u127 (R u119 Z3252 119) 127)⟩,⟨⟨Z618,Z4610,Z618,Z618⟩,⟨Z1572,(R Z6981 u85 85),Z1572,Z1572⟩,⟨(R u112 Z2375 112),(R (R Z7697 u25 25) u89 89),(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3500⟩,⟨⟨Z883,Z5376,Z883,Z883⟩,⟨Z1828,(R Z7147 u118 118),Z1828,Z1828⟩,Z2646,Z3735⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4082,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1195 u85 85),(R (R Z6720 u25 25) u89 89),(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u48 Z2035 48),(R Z7418 u118 118),(R u48 Z2035 48),(R u48 Z2035 48)⟩,Z3035⟩,⟨⟨Z398,Z4378,Z398,Z398⟩,⟨(R u96 Z1440 96),(R Z6858 u118 118),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u48 Z2254 48),(R (R Z7585 u25 25) u89 89),(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3339⟩,⟨⟨(R Z666 u73 73),Z4751,(R Z666 u73 73),(R Z666 u73 73)⟩,⟨(R u127 (R u96 Z1608 96) 127),(R Z7025 u116 116),(R u127 (R u96 Z1608 96) 127),(R u127 (R u96 Z1608 96) 127)⟩,⟨(R u48 Z2408 48),(R (R (R Z7725 u25 25) u89 89) u118 118),(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3572⟩,⟨⟨(R (R Z962 u3 3) u17 17),Z5455,(R (R Z962 u3 3) u17 17),(R (R Z962 u3 3) u17 17)⟩,⟨(R Z1868 u116 116),(R Z7209 u116 116),(R Z1868 u116 116),(R Z1868 u116 116)⟩,(R u113 Z2724 113),Z3793⟩⟩,⟨⟨⟨Z276,Z4162,Z276,Z276⟩,⟨(R u96 Z1241 96),Z6751,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u112 Z2074 112),(R Z7478 u116 116),(R u112 Z2074 112),(R u112 Z2074 112)⟩,(R (R Z3104 u116 116) u128 128)⟩,⟨⟨Z472,Z4446,Z472,Z472⟩,⟨Z1486,(R Z6912 u118 118),Z1486,Z1486⟩,⟨Z2295,(R (R (R Z7635 u25 25) u85 85) u89 89),Z2295,Z2295⟩,Z3393⟩,⟨⟨Z706,Z4946,Z706,Z706⟩,⟨Z1723,(R Z7076 u116 116),Z1723,Z1723⟩,⟨(R u48 Z2471 48),(R (R Z7803 u116 116) u118 118),(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3632⟩,⟨⟨Z1004,Z5653,Z1004,Z1004⟩,⟨(R Z1919 u97 97),(R (R Z7247 u25 25) u89 89),(R Z1919 u97 97),(R Z1919 u97 97)⟩,(R u127 (R u119 Z2828 119) 127),Z3839⟩⟩,⟨⟨⟨Z320,Z4234,Z320,Z320⟩,⟨(R Z1355 u89 89),Z6797,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨(R u105 Z2166 105),(R Z7510 u85 85),(R u105 Z2166 105),(R u105 Z2166 105)⟩,Z3175⟩,⟨⟨Z522,Z4522,Z522,Z522⟩,⟨(R u32 Z1531 32),(R Z6953 u116 116),(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u105 Z2338 105),(R Z7666 u85 85),(R u105 Z2338 105),(R u105 Z2338 105)⟩,Z3455⟩,⟨⟨Z765,Z5196,Z765,Z765⟩,⟨(R Z1786 u33 33),(R Z7110 u85 85),(R Z1786 u33 33),(R Z1786 u33 33)⟩,(R u113 Z2507 113),Z3661⟩,⟨⟨(R (R Z1065 u5 5) u17 17),(R (R Z6190 u25 25) u89 89),(R (R Z1065 u5 5) u17 17),(R (R Z1065 u5 5) u17 17)⟩,⟨Z1957,(R (R Z7314 u75 75) u116 116),Z1957,Z1957⟩,Z2950,Z3870⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32589 ok32589)
