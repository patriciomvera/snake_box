import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s13837 : Store4 := (node (node (node (node (node (node (lf 1171593) (lf 135249460641806) (lf 1171593) (lf 1171593)) (lf 128106595147973) (lf 113038991888536552793096246) (lf 7896107269240841109532)) (node (node (lf 47832447000599) (lf 107756703334422) (lf 47832447000599) (lf 47832447000599)) (lf 14027448521) (lf 3440913) (lf 7896161319033439420456)) (node (node (lf 59926403964965) (lf 1044942872669356070) (lf 59926403964965) (lf 59926403964965)) (lf 121510733439179) (lf 3539285) (lf 2105366)) (node (node (lf 4094124061) (lf 135253218738246) (lf 4094124061) (lf 4094124061)) (lf 7986798663) (lf 9297870661063897497616) (lf 78074720927756))) (node (node (node (lf 112711552868493) (lf 882786895388786708) (lf 112711552868493) (lf 112711552868493)) (lf 128657491869899) (lf 67627683373115) (lf 6715371534432717832222)) (node (node (lf 102265185861787) (lf 1062958370958917654) (lf 102265185861787) (lf 102265185861787)) (lf 14631485651) (lf 3178789) (lf 7822347324439237607470)) (node (node (lf 11879702701) (lf 115454224252970) (lf 11879702701) (lf 11879702701)) (lf 6241869901) (lf 3260771) (lf 666607514191822856)) (node (lf 8523341871) (lf 7315742795) (lf 9298239956233342550032) (lf 76968632827916))) (node (node (node (lf 11745353871) (lf 115458653700116) (lf 11745353871) (lf 11745353871)) (lf 130306155323533) (lf 115457138711704186634616894) (lf 7896134291938117009438)) (node (node (lf 270365) (lf 16509747222) (lf 270365) (lf 270365)) (lf 117112149942421) (lf 3359031) (lf 9298122883533751631926)) (node (node (lf 64324987297813) (lf 13153894450) (lf 64324987297813) (lf 64324987297813)) (lf 6376054815) (lf 3449251) (lf 693629112761401352)) (node (lf 1564861) (lf 1135039063399415980) (lf 7822347312344609701912) (lf 135249326424076))) (node (node (node (lf 417815) (lf 108856349081622) (lf 417815) (lf 417815)) (lf 113813078204559) (lf 3219847) (lf 9297942731852075089960)) (node (node (lf 22542605918217) (lf 13288128548) (lf 22542605918217) (lf 22542605918217)) (lf 5973401673) (lf 3162439) (lf 8855401042256591503444)) (node (node (lf 12416639145) (lf 1108000964973576242) (lf 12416639145) (lf 12416639145)) (lf 1827037) (lf 5756068777307456864272) (lf 9127215112)) (node (lf 1630279) (lf 8255332435) (lf 7822176177757792567324) (lf 1125977980355657742)))) (node (node (node (node (lf 1122313) (lf 81366679207956) (lf 1122313) (lf 1122313)) (lf 128106595131529) (lf 1144050661371723990) (lf 7896134290838605381660)) (node (node (lf 1253401) (lf 127550328553494) (lf 1253401) (lf 1253401)) (lf 16174948557) (lf 3424537) (lf 8855401018067335692328)) (node (node (lf 103365905588364) (lf 13288128550) (lf 103365905588364) (lf 103365905588364)) (lf 122610245066955) (lf 3539291) (lf 630578716099051528)) (node (node (lf 12685107381) (lf 135253487173706) (lf 12685107381) (lf 12685107381)) (lf 15638257863) (lf 9297915697060171284496) (lf 666609714020384780))) (node (node (node (lf 112161729937549) (lf 891794094777778196) (lf 112161729937549) (lf 112161729937549)) (lf 42336231399437) (lf 1144052860663447770) (lf 9297915704756752678942)) (node (node (lf 85837127663781805736280084) (lf 1044946171204288534) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 64327135158293) (lf 3326245) (lf 9298113871936450363438)) (node (node (lf 16174686377) (lf 134148203626538) (lf 16174686377) (lf 16174686377)) (lf 8389369885) (lf 3244397) (lf 74769341005832)) (node (lf 12819325087) (lf 7181262891) (lf 7895909108658213191704) (lf 909804095509250060))) (node (node (node (lf 82209907429036952849072140) (lf 10334978070) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 8117504253868195217548) (lf 140204578889919) (lf 8855392005370522796062)) (node (node (lf 1319069) (lf 1044919782925025306) (lf 1319069) (lf 1319069)) (lf 1761367) (lf 3391803) (lf 7822347338732888768584)) (node (node (lf 1499191) (lf 1107994367903711282) (lf 1499191) (lf 1499191)) (lf 14967070935) (lf 3391869) (lf 882780298319020040)) (node (lf 1548465) (lf 13577380161132188794928) (lf 9298113859841822457880) (lf 7305577264003856629774))) (node (node (node (lf 679987) (lf 311318) (lf 679987) (lf 679987)) (lf 936862535504150670) (lf 3482023) (lf 7896026211044618059816)) (node (node (lf 89464347826477860678582280) (lf 16778215460) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 14564384981) (lf 3342663) (lf 9372081013107238862932)) (node (node (lf 12416524441) (lf 1099005860212703282) (lf 12416524441) (lf 12416524441)) (lf 1810641) (lf 7600743184681767469072) (lf 107761266884616)) (node (lf 1468229559387799623) (lf 66528306159669) (lf 7600842270470639566876) (lf 882783596853903374)))) (node (node (node (node (lf 1188989886728962057) (lf 945837291111366676) (lf 1188989886728962057) (lf 1188989886728962057)) (lf 12175328519692063703115) (lf 66528440393833) (lf 8855392004271011168284)) (node (node (lf 972878685320454280) (lf 137447141163030) (lf 972878685320454280) (lf 972878685320454280)) (lf 7718215763) (lf 3473693) (lf 9372026945722454507560)) (node (node (lf 12752117902) (lf 15570108454) (lf 12752117902) (lf 12752117902)) (lf 138003676356763) (lf 3440993) (lf 5460875831733246869512)) (node (node (lf 1564735) (lf 137455329034356) (lf 1564735) (lf 1564735)) (lf 136905372803303) (lf 7600959357463881646096) (lf 76969169567756))) (node (node (node (lf 43432789811215) (lf 945837291111596052) (lf 43432789811215) (lf 43432789811215)) (lf 114912724082885) (lf 68727732084845) (lf 7600878300367170224158)) (node (node (lf 8117414157133615939724) (lf 1044950569250865174) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 102762974726248130400632852) (lf 3309863) (lf 9372080992216517935150)) (node (node (lf 3959873587) (lf 13288128554) (lf 3959873587) (lf 3959873587)) (lf 16980353237) (lf 3457393) (lf 891787497707847688)) (node (lf 17114325151) (lf 1941613) (lf 6715371531134182948888) (lf 1098955282677383180))) (node (node (node (lf 7674638256168252850316) (lf 108856349065238) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 52232104534087) (lf 1153061708849987774) (lf 9371909846634584522782)) (node (node (lf 160532187643941) (lf 1125984577425653786) (lf 160532187643941) (lf 160532187643941)) (lf 135804250415315) (lf 3440961) (lf 8855392028460266979400)) (node (node (lf 65424633159703) (lf 13556596786) (lf 65424633159703) (lf 65424633159703)) (lf 14967038159) (lf 3539325) (lf 1098953083654029320)) (node (lf 178125984563269) (lf 132507057856689) (lf 7600770212876601507868) (lf 9076464695083194810382))) (node (node (node (lf 46731190542357) (lf 111055640805398) (lf 46731190542357) (lf 46731190542357)) (lf 1712209) (lf 3293449) (lf 7896107275837910876200)) (node (node (lf 127555698237576) (lf 129749620178982) (lf 127555698237576) (lf 127555698237576)) (lf 14564368585) (lf 3195211) (lf 74769005461512)) (node (node (lf 67623924949035) (lf 16778215474) (lf 67623924949035) (lf 67623924949035)) (lf 942187) (lf 6198808649475800924176) (lf 134149546344456)) (node (lf 48933166964805) (lf 139104933028053) (lf 7379517370382741323804) (lf 945833992576712718)))) (node (node (node (node (lf 900812294652559497) (lf 1125981278890541076) (lf 900812294652559497) (lf 900812294652559497)) (lf 120410416455883) (lf 9445854497302812229816) (lf 9371909845535072895004)) (node (node (lf 6107389979) (lf 13153894422) (lf 6107389979) (lf 6107389979)) (lf 120410953392339) (lf 3408159) (lf 7600959373956556062766)) (node (node (lf 7583703087) (lf 1108019656671526950) (lf 7583703087) (lf 7583703087)) (lf 138003407790235) (lf 3539297) (lf 8559928836122088685576)) (node (lf 4228309039) (lf 1080992019110232232) (lf 9298059812248247402512) (lf 1044912086343401484))) (node (node (node (lf 1216014783430656015) (lf 1098959680723894292) (lf 1216014783430656015) (lf 1216014783430656015)) (lf 130306960629963) (lf 114852675792889672121417788) (lf 7822320294045380313118)) (node (node (lf 122606218076303) (lf 1108000964973576214) (lf 122606218076303) (lf 122606218076303)) (lf 121510330785989) (lf 3195179) (lf 9371873831031705026614)) (node (node (lf 33538661834789) (lf 1126034055449444394) (lf 33538661834789) (lf 33538661834789)) (lf 6376087631) (lf 3277173) (lf 1062924286098063368)) (node (lf 1056825) (lf 68726792233005) (lf 7822320290746845429784) (lf 7748515293456293724172))) (node (node (node (lf 221205) (lf 134148203511830) (lf 221205) (lf 221205)) (lf 114912858300615) (lf 2105599) (lf 6715398561528040243240)) (node (node (lf 1324114369164148775) (lf 344100) (lf 1324114369164148775) (lf 1324114369164148775)) (lf 999917878962176198) (lf 3227973) (lf 9298239987019668127816)) (node (node (lf 3825655849) (lf 1044950569250865202) (lf 3825655849) (lf 3825655849)) (lf 17114587295) (lf 3441023) (lf 909801896485994504)) (node (lf 116561924391109) (lf 7852679251) (lf 9371657643955939688476) (lf 882783596853772302))) (node (node (node (lf 116560313385109) (lf 344086) (lf 116560313385109) (lf 116560313385109)) (lf 7583965257) (lf 3326221) (lf 7896134297435675148328)) (node (node (lf 1417261) (lf 127550328553510) (lf 1417261) (lf 1417261)) (lf 14564270233) (lf 3359055) (lf 76974471397388)) (node (node (lf 138001528610971) (lf 111063828348996) (lf 138001528610971) (lf 138001528610971)) (lf 1892455) (lf 8855139796094808195088) (lf 639588116256112652)) (node (lf 57729259970569) (lf 138554908508340) (lf 9297978754052024352796) (lf 1125977980355887118))))) (node (node (node (node (node (lf 1630345) (lf 693635708220522516) (lf 1630345) (lf 1630345)) (lf 128107132035271) (lf 140204444672231) (lf 8855337961075482624028)) (node (node (lf 3691241495) (lf 108856349179926) (lf 3691241495) (lf 3691241495)) (lf 16174948559) (lf 3457297) (lf 8855392010868080934952)) (node (node (lf 59926403915789) (lf 13153894438) (lf 59926403915789) (lf 59926403915789)) (lf 138003542139091) (lf 3359063) (lf 1318962)) (node (node (lf 4094074909) (lf 137452242026566) (lf 4094074909) (lf 4094074909)) (lf 7986798631) (lf 7379454313390888255504) (lf 9002650696090946486284))) (node (node (node (lf 112711552966797) (lf 891794094777745428) (lf 112711552966797) (lf 112711552966797)) (lf 1679437) (lf 140204713140459) (lf 7600815249972386922526)) (node (node (lf 119857371906203) (lf 1098987168514752534) (lf 119857371906203) (lf 119857371906203)) (lf 1744981) (lf 3195173) (lf 9150512897748741242926)) (node (node (lf 11879686313) (lf 127550328553514) (lf 11879686313) (lf 11879686313)) (lf 6241869853) (lf 3309923) (lf 666607514997129224)) (node (lf 8523341855) (lf 7315742763) (lf 5829873772398985314328) (lf 891789696731234316))) (node (node (node (lf 13892837519) (lf 9003056024455457079316) (lf 13892837519) (lf 13892837519)) (lf 130306960629957) (lf 14093889002893577273406) (lf 9298086841542593069086)) (node (node (lf 270361) (lf 16778215446) (lf 270361) (lf 270361)) (lf 134704470319253) (lf 3424567) (lf 9298239977124063477814)) (node (node (lf 134702859460757) (lf 909835981346619442) (lf 134702859460757) (lf 134702859460757)) (lf 8523604047) (lf 3187075) (lf 8559982879317617229832)) (node (lf 1564857) (lf 1080994218401956012) (lf 8855364980474223640600) (lf 666610811652964366))) (node (node (node (lf 679959) (lf 111055640772630) (lf 679959) (lf 679959)) (lf 122609439694991) (lf 3252619) (lf 9371729708147047514152)) (node (node (lf 57727112241189) (lf 13556596772) (lf 57727112241189) (lf 57727112241189)) (lf 5973401625) (lf 3211591) (lf 9298122900026426048596)) (node (node (lf 12416622761) (lf 1126015363751493682) (lf 12416622761) (lf 12416622761)) (lf 1827033) (lf 5829855753602429288464) (lf 1098953083654127624)) (node (lf 47834058006599) (lf 8255332403) (lf 7895963154052764991516) (lf 693632411296284686)))) (node (node (node (node (lf 22541666230281) (lf 882786895388655636) (lf 22541666230281) (lf 22541666230281)) (lf 128107132035209) (lf 1144050661371723958) (lf 8855364982673246896156)) (node (node (lf 13745439023113) (lf 129749620244502) (lf 13745439023113) (lf 13745439023113)) (lf 14027432081) (lf 3522841) (lf 9298122875837170237480)) (node (node (lf 129754989985965) (lf 1126008766681628710) (lf 129754989985965) (lf 129754989985965)) (lf 138003676356819) (lf 3318163) (lf 630578717172793352)) (node (node (lf 12685107373) (lf 9224480033421971603530) (lf 12685107373) (lf 12685107373)) (lf 16577781959) (lf 7379481334988652527632) (lf 76968230043660))) (node (node (node (lf 112161730035853) (lf 909808493555695636) (lf 112161730035853) (lf 112161730035853)) (lf 59929625469003) (lf 1144052860663447738) (lf 7379481342685233922078)) (node (node (lf 85837127663781805736230924) (lf 13556596758) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 64327403610181) (lf 3162407) (lf 9371900848231422787630)) (node (node (lf 3691421747) (lf 135247849472042) (lf 3691421747) (lf 3691421747)) (lf 14832853205) (lf 3285391) (lf 74769609441288)) (node (lf 17114325179) (lf 16846266603) (lf 6198817661073102192664) (lf 945832893065084940))) (node (node (node (lf 82209907429036952849072136) (lf 2550431766) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 1695823) (lf 140204578693311) (lf 9298113863140357341214)) (node (node (lf 1319065) (lf 1062934181702942746) (lf 1319065) (lf 1319065)) (lf 65426780905495) (lf 3350935) (lf 8855365006862502707272)) (node (node (lf 34638307680295) (lf 945866977925742642) (lf 34638307680295) (lf 34638307680295)) (lf 14967070927) (lf 3416479) (lf 891787497707978760)) (node (lf 1515697) (lf 13577380161131920359472) (lf 8855401009271242670104) (lf 7748299121773691174926))) (node (node (node (lf 1220629) (lf 3355787286) (lf 1220629) (lf 1220629)) (lf 999913480378728590) (lf 3514795) (lf 9297978760649094119464)) (node (node (lf 101166882300040) (lf 1126035154961088548) (lf 101166882300040) (lf 101166882300040)) (lf 14564384969) (lf 3490121) (lf 9298239994716249522262)) (node (node (lf 16711622825) (lf 15838576690) (lf 16711622825) (lf 16711622825)) (lf 1777873) (lf 7822104113566684741648) (lf 8560235080896750436360)) (node (lf 1035945575865450695) (lf 64329148440629) (lf 7822203199355556839452) (lf 9529769998)))) (node (node (node (node (lf 10268844169) (lf 1044916484389912596) (lf 10268844169) (lf 10268844169)) (lf 1486246156383649867) (lf 136905775554793) (lf 9371900838335818137628)) (node (node (lf 7969822190145161560200) (lf 891820483057057814) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 7718232147) (lf 3490077) (lf 9372080988917983051816)) (node (node (lf 1450033) (lf 16375513126) (lf 1450033) (lf 1450033)) (lf 138003407855819) (lf 3473761) (lf 639585915353808904)) (node (node (lf 4228341815) (lf 137455463252086) (lf 4228341815) (lf 4228341815)) (lf 136904835915977) (lf 7822320286348798918672) (lf 891789696731103244))) (node (node (node (lf 43433863553039) (lf 1044916484390141972) (lf 43433863553039) (lf 43433863553039)) (lf 130306155323595) (lf 68727731888189) (lf 7822239229252087496734)) (node (node (lf 1302559) (lf 1062964968028782614) (lf 1302559) (lf 1302559)) (lf 119311307530437) (lf 3326247) (lf 9298059833138968330294)) (node (node (lf 7717969971) (lf 1044950569250865194) (lf 7717969971) (lf 7717969971)) (lf 14832803997) (lf 3482023) (lf 909801896485765128)) (node (lf 516129) (lf 68726792478797) (lf 7895963151853741735960) (lf 1107962482066341900))) (node (node (node (lf 7674638256168252850312) (lf 111055640756246) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 43435743043599) (lf 1056895) (lf 9298239963929923944478)) (node (node (lf 160532187676709) (lf 111061009776666) (lf 160532187676709) (lf 160532187676709)) (lf 122609976631495) (lf 3522881) (lf 9298113886230101524552)) (node (node (lf 93696104730989123407757334) (lf 1098989367538040882) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 17114587351) (lf 3359103) (lf 74770146476040)) (node (lf 178126521434181) (lf 1153054011328954544) (lf 7822131141761518780444) (lf 78067875889166))) (node (node (node (lf 46732801155093) (lf 115454224187414) (lf 46732801155093) (lf 46732801155093)) (lf 5436465225) (lf 3326217) (lf 8855337967672552390696)) (node (node (lf 1342130966160048171) (lf 344102) (lf 1342130966160048171) (lf 1342130966160048171)) (lf 16711885013) (lf 3244363) (lf 74775447912456)) (node (node (lf 67623924883483) (lf 1108019656671526962) (lf 67623924883483) (lf 67623924883483)) (lf 194621209395302) (lf 7379400270195359711248) (lf 135249057988616)) (node (lf 57729259987013) (lf 138555110105300) (lf 7822239228152575868956) (lf 1044913185855258638)))) (node (node (node (node (lf 1155085) (lf 693635709831168020) (lf 1155085) (lf 1155085)) (lf 119860593524939) (lf 9445854497302006923448) (lf 9298239962830412316700)) (node (node (lf 102815008792731) (lf 1107993268392067094) (lf 102815008792731) (lf 102815008792731)) (lf 119861130461395) (lf 3440927) (lf 7822320302841473335342)) (node (node (lf 3288670225) (lf 107756703334442) (lf 3288670225) (lf 3288670225)) (lf 8191345281055680184474) (lf 3162467) (lf 78074452492296)) (node (lf 4228309023) (lf 1117020816129196200) (lf 9298086833846011674640) (lf 1062926485121318924))) (node (node (node (lf 1216014783430770703) (lf 1107966880112853012) (lf 1216014783430770703) (lf 1216014783430770703)) (lf 121509793849485) (lf 114852675792886373586534460) (lf 7896107270340352737310)) (node (node (lf 999903581619609754) (lf 15570108438) (lf 999903581619609754) (lf 999903581619609754)) (lf 134705007206611) (lf 3244331) (lf 7896161326730020814902)) (node (node (lf 29140480991253) (lf 909834881834975282) (lf 29140480991253) (lf 29140480991253)) (lf 6376087583) (lf 3342709) (lf 9126985736)) (node (lf 401441) (lf 13429734148749316948012) (lf 7896107267041817853976) (lf 8707745985290935238668))) (node (node (node (lf 417813) (lf 135247849357334) (lf 417813) (lf 417813)) (lf 114912858300559) (lf 2105593) (lf 7600842277067709333544)) (node (node (lf 1324114369164197927) (lf 111055640870948) (lf 1324114369164197927) (lf 1324114369164197927)) (lf 1108007568621101254) (lf 3260741) (lf 8855392031758801862734)) (node (node (lf 3825639465) (lf 1062964968028782642) (lf 3825639465) (lf 3825639465)) (lf 778273) (lf 3473791) (lf 945830694041829384)) (node (lf 13691846853) (lf 7852679219) (lf 6715371533333206204444) (lf 909805195020648462))) (node (node (node (lf 116560313417877) (lf 134148203560982) (lf 116560313417877) (lf 116560313417877)) (lf 5436416017) (lf 3211535) (lf 8855364989270316662824)) (node (node (lf 26941055131685) (lf 409638) (lf 26941055131685) (lf 26941055131685)) (lf 16711884953) (lf 3457359) (lf 108856349040662)) (node (node (lf 104466222637210) (lf 9002920943954426413126) (lf 104466222637210) (lf 104466222637210)) (lf 7986815079) (lf 6198817656675055681552) (lf 7748272099076415275020)) (node (lf 99135754527527676485877768) (lf 2023543) (lf 9371765730346996776988) (lf 107761669537806))))) (node (node (node (node (node (lf 1630351) (lf 81366276554772) (lf 1630351) (lf 1630351)) (lf 128107668906183) (lf 136905775440087) (lf 9298059818845317169180)) (node (node (lf 5838921751) (lf 111055640870934) (lf 5838921751) (lf 5838921751)) (lf 14027448465) (lf 3490065) (lf 9298113868637915480104)) (node (node (lf 130304007577741) (lf 945864778902454310) (lf 130304007577741) (lf 130304007577741)) (lf 121510733439131) (lf 3424599) (lf 2105394)) (node (node (lf 8389107765) (lf 115462277578826) (lf 8389107765) (lf 8389107765)) (lf 6912794663) (lf 7600815242275805528080) (lf 9076437672385918910476))) (node (node (node (lf 94568470151309) (lf 9932423188) (lf 94568470151309) (lf 94568470151309)) (lf 59928820162635) (lf 140204578791643) (lf 7822176178857304195102)) (node (node (lf 119859250954395) (lf 1126008766681628694) (lf 119859250954395) (lf 119859250954395)) (lf 64327135158341) (lf 3227941) (lf 9298086850338686091310)) (node (node (lf 11879686289) (lf 129749620244522) (lf 11879686289) (lf 11879686289)) (lf 8389369941) (lf 3342691) (lf 81372987424776)) (node (lf 12819325111) (lf 8255266891) (lf 6715317487938654404632) (lf 1062926485121449996))) (node (node (node (lf 927837191354318991) (lf 9076843000750429503508) (lf 927837191354318991) (lf 927837191354318991)) (lf 130305886822541) (lf 14093889002893308837950) (lf 9371873817837565493278)) (node (node (lf 270353) (lf 1126034055449444374) (lf 270353) (lf 270353)) (lf 134704470204565) (lf 3522871) (lf 9372026953419035902006)) (node (node (lf 103366442524820) (lf 1062958370958917682) (lf 103366442524820) (lf 103366442524820)) (lf 6375989279) (lf 3219847) (lf 9224065665972369047560)) (node (lf 1564849) (lf 1135037413930401964) (lf 7896161310237346398232) (lf 666610812726706190))) (node (node (node (lf 417819) (lf 115454224154646) (lf 417819) (lf 417819)) (lf 122609439662223) (lf 3318163) (lf 7379517376979811090472)) (node (node (lf 57727112241161) (lf 14093533220) (lf 57727112241161) (lf 57727112241161)) (lf 5973385289) (lf 3227975) (lf 9298239993616737894484)) (node (node (lf 12416622745) (lf 1062977062656868402) (lf 12416622745) (lf 12416622745)) (lf 1827025) (lf 6420151563962208682000) (lf 1107960283043086344)) (node (lf 1468229558850879559) (lf 7718199347) (lf 9297915703657241051164) (lf 78068681310222)))) (node (node (node (node (lf 40134926016521) (lf 891794094777614356) (lf 40134926016521) (lf 40134926016521)) (lf 8560262142083443769540) (lf 1117028512710705334) (lf 9298086840443081441308)) (node (node (lf 84628054252200188107194376) (lf 409622) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 16174948553) (lf 3375389) (lf 9371909852132142661672)) (node (node (lf 25841409253391) (lf 13556596774) (lf 25841409253391) (lf 25841409253391)) (lf 122610245066907) (lf 3375457) (lf 630578717978099720)) (node (node (lf 12685058221) (lf 137454523727976) (lf 12685058221) (lf 12685058221)) (lf 1908841) (lf 9297942718657935556624) (lf 76968364261388))) (node (node (node (lf 1171471) (lf 882786895388885012) (lf 1171471) (lf 1171471)) (lf 51132458688525) (lf 1135045110511911098) (lf 9297942726354516951070)) (node (node (lf 86322065875085) (lf 1107996566926999574) (lf 86322065875085) (lf 86322065875085)) (lf 64327672045637) (lf 3211559) (lf 9298122879135705120814)) (node (node (lf 3959857203) (lf 137447141163050) (lf 3959857203) (lf 3959857203)) (lf 14832853197) (lf 3375473) (lf 74770146312200)) (node (lf 17114325175) (lf 15906726091) (lf 6420178589958019465240) (lf 1062926485121548300))) (node (node (node (lf 114908697059469) (lf 3355738134) (lf 114908697059469) (lf 114908697059469)) (lf 44535523139655) (lf 9445881521099733975230) (lf 8855401012569777553438)) (node (node (lf 1319057) (lf 10335174682) (lf 1319057) (lf 1319057)) (lf 103367511432038939215052822) (lf 3375425) (lf 9298086864632337252424)) (node (node (lf 30239992635415) (lf 1044946171204288562) (lf 30239992635415) (lf 30239992635415)) (lf 17114587355) (lf 3473789) (lf 1044909887320277000)) (node (lf 9445588753034933305504) (lf 111225898279994892218925104) (lf 9298239960631389061144) (lf 81373390077966))) (node (node (node (lf 3557007381) (lf 107756703268886) (lf 3557007381) (lf 3557007381)) (lf 999913480378695822) (lf 3547567) (lf 9371765736944066543656)) (node (node (lf 127555698294953) (lf 107756703268902) (lf 127555698294953) (lf 127555698294953)) (lf 16711885015) (lf 3539273) (lf 9372081014206750490710)) (node (node (lf 16711622809) (lf 16375513138) (lf 16711622809) (lf 16711622809)) (lf 9445732885817342951584) (lf 7895891089861657165840) (lf 115457848393736)) (node (lf 1646665) (lf 68727329169461) (lf 7895990175650529263644) (lf 9529802766)))) (node (node (node (node (lf 11342651529) (lf 9932292116) (lf 11342651529) (lf 11342651529)) (lf 1486246157188956235) (lf 136905775554777) (lf 8855401011470265925660)) (node (node (lf 1269787) (lf 945863679390810134) (lf 1269787) (lf 1269787)) (lf 7718264915) (lf 3522845) (lf 7822239238048180518958)) (node (node (lf 3288719401) (lf 16509747238) (lf 3288719401) (lf 3288719401)) (lf 120410684874907) (lf 3490145) (lf 639585917232857096)) (node (node (lf 4228341807) (lf 9224480056511715786868) (lf 4228341807) (lf 4228341807)) (lf 136904835915945) (lf 7896107262643771342864) (lf 909804095509020684))) (node (node (node (lf 43433863667727) (lf 1062930883168059412) (lf 43433863667727) (lf 43433863667727)) (lf 114912724082829) (lf 114852675792889672658419804) (lf 9297978755151535980574)) (node (node (lf 86441664369572614550798358) (lf 14093533206) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 134704738771155) (lf 3522857) (lf 7822347328837284118582)) (node (node (lf 7718002739) (lf 14093533226) (lf 7718002739) (lf 7718002739)) (lf 14832738461) (lf 3506545) (lf 945830694041600008)) (node (lf 1056829) (lf 68726792478765) (lf 7600842268271616311320) (lf 1125976880844259340))) (node (node (node (lf 7674638256168252833928) (lf 115454224138262) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 12322848423588720623630) (lf 1056893) (lf 9372026940224896368670)) (node (node (lf 30239724216359) (lf 108856349081636) (lf 30239724216359) (lf 30239724216359)) (lf 135804653068499) (lf 3547567) (lf 8855401035659521736776)) (node (node (lf 12752191671) (lf 1107996566926999602) (lf 12752191671) (lf 12752191671)) (lf 14967038111) (lf 3383707) (lf 1044909887320309768)) (node (lf 178126521466949) (lf 7986913395) (lf 7895918118056491204636) (lf 78068144324622))) (node (node (node (lf 98966516727957) (lf 127550328487958) (lf 98966516727957) (lf 98966516727957)) (lf 7583965263) (lf 3178765) (lf 9298059825442386935848)) (node (node (lf 1342130966965354539) (lf 108856349179942) (lf 1342130966965354539) (lf 1342130966965354539)) (lf 14564368537) (lf 3293515) (lf 74769341095944)) (node (node (lf 94905178124558541550665754) (lf 1126034055449444402) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 1925351) (lf 7600761199080276983824) (lf 5460875833932270125068)) (node (lf 40136939708425) (lf 138555110105268) (lf 7896026204447548293148) (lf 9529868302)))) (node (node (node (node (lf 1207006484530069517) (lf 81367216193556) (lf 1207006484530069517) (lf 1207006484530069517)) (lf 128656686547147) (lf 9445854496202495295672) (lf 9372026939125384740892)) (node (node (lf 120409073885339) (lf 909835981346619414) (lf 120409073885339) (lf 120409073885339)) (lf 14363033811) (lf 3490079) (lf 8855337970971087274030)) (node (node (lf 7583703081) (lf 108856349179946) (lf 7583703081) (lf 7583703081)) (lf 9224371956933029609626) (lf 3195235) (lf 9224011622776840503304)) (node (lf 8523341879) (lf 1925227) (lf 8855391997673941401616) (lf 1098955282677153804))) (node (node (node (lf 10671497359) (lf 8560181044298291658772) (lf 10671497359) (lf 10671497359)) (lf 130305886871693) (lf 139105067245805) (lf 8855337962174994251806)) (node (node (lf 999903581619609742) (lf 1108013059601661974) (lf 999903581619609742) (lf 999903581619609742)) (lf 121510330785941) (lf 3309867) (lf 9298113876334496874550)) (node (node (lf 64324987412517) (lf 945863679390810162) (lf 64324987412517) (lf 64324987412517)) (lf 6376054863) (lf 3211639) (lf 1098953083653898248)) (node (lf 1056817) (lf 13429788191944845393964) (lf 8855337958876459368472) (lf 9002893890470824935436))) (node (node (node (lf 679957) (lf 2818883606) (lf 679957) (lf 679957)) (lf 114912858267791) (lf 2105585) (lf 7822203205952626606120)) (node (node (lf 1384489) (lf 409636) (lf 1384489) (lf 1384489)) (lf 1777753) (lf 3293509) (lf 9298239990318203011150)) (node (node (lf 3825541145) (lf 14093533234) (lf 3825541145) (lf 3825541145)) (lf 663585) (lf 3506559) (lf 1044909887320375304)) (node (lf 14228717765) (lf 8255365235) (lf 7379454319987958022172) (lf 945833992576483342))) (node (node (node (lf 30238650343447) (lf 135247849406486) (lf 30238650343447) (lf 30238650343447)) (lf 7583965201) (lf 3244303) (lf 9298086847040151207976)) (node (node (lf 33538124898341) (lf 891820483057057830) (lf 33538124898341) (lf 33538124898341)) (lf 1794139) (lf 3293523) (lf 108860308766742)) (node (node (lf 137451705696443) (lf 115462009143366) (lf 137451705696443) (lf 137451705696443)) (lf 7047274567) (lf 7379409277394614468624) (lf 8559928838321111941132)) (node (lf 114912455614661) (lf 69826975031351) (lf 7600959364060951412764) (lf 115458251046926))))) (node (node (node (node (node (lf 13288718472) (lf 81366410772500) (lf 13288718472) (lf 13288718472)) (lf 119310502109321) (lf 136905775440055) (lf 9371846795140289593372)) (node (node (lf 47832447049751) (lf 115454224252950) (lf 47832447049751) (lf 47832447049751)) (lf 14027432137) (lf 3522833) (lf 9371900844932887904296)) (node (node (lf 130304812884109) (lf 1044943972181000230) (lf 130304812884109) (lf 130304812884109)) (lf 138003542139035) (lf 3359067) (lf 5239505895649074839560)) (node (node (lf 8389107741) (lf 127556905664586) (lf 8389107741) (lf 8389107741)) (lf 16577798375) (lf 7895963147455695224848) (lf 666609712141336588))) (node (node (node (lf 112160656195725) (lf 81367216242708) (lf 112160656195725) (lf 112160656195725)) (lf 59928551710789) (lf 140204578660539) (lf 7895963155152276619294)) (node (node (lf 1286173) (lf 945866977925742614) (lf 1286173) (lf 1286173)) (lf 46734814781461) (lf 3309861) (lf 9371873826633658515502)) (node (node (lf 16174686381) (lf 409642) (lf 16174686381) (lf 16174686381)) (lf 6241820701) (lf 3178861) (lf 74769206788104)) (node (lf 12819325103) (lf 8255266859) (lf 7822122132363240767512) (lf 9395552268))) (node (node (node (lf 1187857) (lf 137448886583316) (lf 1187857) (lf 1187857)) (lf 130306960629901) (lf 140204578889951) (lf 7896161313535881281566)) (node (node (lf 1319071) (lf 945840589646479386) (lf 1319071) (lf 1319071)) (lf 9003002018649834291348) (lf 3359035) (lf 9372080996614564446262)) (node (node (lf 134153036562613) (lf 13288128562) (lf 134153036562613) (lf 134153036562613)) (lf 8523603999) (lf 3375485) (lf 74770146443272)) (node (lf 1548473) (lf 1974385) (lf 8855392002071987912728) (lf 666610813532012558))) (node (node (node (lf 679963) (lf 127550328455190) (lf 679963) (lf 679963)) (lf 8191291231262545068174) (lf 3350935) (lf 7822239234749645635624)) (node (node (lf 57727112224777) (lf 15570108452) (lf 57727112224777) (lf 57727112224777)) (lf 5973385241) (lf 3293511) (lf 9372026969911710318676)) (node (node (lf 16711622837) (lf 15570108466) (lf 16711622837) (lf 16711622837)) (lf 1810649) (lf 7379382255796850196496) (lf 1125974681821003784)) (node (lf 1468229559387750471) (lf 2007157) (lf 9371702679952213475356) (lf 9529753614)))) (node (node (node (node (lf 40134926082057) (lf 909808493555531796) (lf 40134926082057) (lf 40134926082057)) (lf 1663051) (lf 1144050110474928310) (lf 7896161312436369653788)) (node (node (lf 972878685320454292) (lf 135247849472022) (lf 972878685320454292) (lf 972878685320454292)) (lf 1728595) (lf 3391773) (lf 9298239969427482083368)) (node (node (lf 11812593806) (lf 14093533222) (lf 11812593806) (lf 11812593806)) (lf 138003676356811) (lf 3408225) (lf 76974940848136)) (node (node (lf 12684992669) (lf 9224480049914646020200) (lf 12684992669) (lf 12684992669)) (lf 62129453998121) (lf 9297978747454954586128) (lf 76968632696844))) (node (node (node (lf 25840603766799) (lf 909808493555761172) (lf 25840603766799) (lf 25840603766799)) (lf 59928551661581) (lf 2072701) (lf 7379517371482252951582)) (node (node (lf 121506572181645) (lf 1126010965704917014) (lf 121506572181645) (lf 121506572181645)) (lf 64327135043605) (lf 3227943) (lf 9298239972726016966702)) (node (node (lf 7717953587) (lf 945864778902454314) (lf 7717953587) (lf 7717953587)) (lf 14832804045) (lf 3408241) (lf 882780298318888968)) (node (lf 17114325167) (lf 16846250187) (lf 7600770210677578252312) (lf 9395650572))) (node (node (node (lf 114908697043081) (lf 107756703219734) (lf 114908697043081) (lf 114908697043081)) (lf 44535523106831) (lf 1153061709118423230) (lf 9298122870339612098590)) (node (node (lf 160531650773029) (lf 1107970178647736346) (lf 160531650773029) (lf 160531650773029)) (lf 119311441748167) (lf 3408193) (lf 7896161336625625464904)) (node (node (lf 65424633258023) (lf 1062960569982206002) (lf 65424633258023) (lf 65424633258023)) (lf 14967070879) (lf 3506557) (lf 9127116808)) (node (lf 1613893) (lf 132507057856721) (lf 6715326497336932417564) (lf 9002677718788222386190))) (node (node (node (lf 5704687637) (lf 108856349114390) (lf 5704687637) (lf 5704687637)) (lf 999912930287337614) (lf 3178761) (lf 7600959370658021179432)) (node (node (lf 127555161366664) (lf 108856349114406) (lf 127555161366664) (lf 127555161366664)) (lf 14564384921) (lf 3162443) (lf 9372081028500401651824)) (node (node (lf 1531963) (lf 16509747250) (lf 1531963) (lf 1531963)) (lf 942183) (lf 9297843639466133225488) (lf 127552476479496)) (node (lf 44535120453701) (lf 13724936101522781667380) (lf 9297942725255005323292) (lf 909805195020877838)))) (node (node (node (node (lf 13490135177) (lf 1107966880112623636) (lf 13490135177) (lf 13490135177)) (lf 1486246157188972619) (lf 136905641238745) (lf 9298122869240100470812)) (node (node (lf 3959660571) (lf 1044942872669356054) (lf 3959660571) (lf 3959660571)) (lf 12470512453668972429395) (lf 3359007) (lf 9297978763947629002798)) (node (node (lf 3288719377) (lf 16778215462) (lf 3288719377) (lf 3288719377)) (lf 138003407855771) (lf 3514795) (lf 7748272096877392019464)) (node (lf 4228341791) (lf 1117024664621465800) (lf 8855337954478412857360) (lf 945832893064855564))) (node (node (node (lf 1215997190170869775) (lf 9932521492) (lf 1215997190170869775) (lf 1215997190170869775)) (lf 121509793849541) (lf 114852675792889672658288700) (lf 7600959365160463040542)) (node (node (lf 86441664369572614550765582) (lf 1098993765584617494) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 119311307530389) (lf 3162411) (lf 9298086854736732602422)) (node (node (lf 1482805) (lf 16509747242) (lf 1482805) (lf 1482805)) (lf 1826911) (lf 3539313) (lf 1044909887320145928)) (node (lf 466993) (lf 59930564993069) (lf 7600959361861928157208) (lf 7305793435686459179020))) (node (node (node (lf 188437) (lf 294934) (lf 188437) (lf 188437)) (lf 12322848423588720590862) (lf 1056881) (lf 9372080983420424912926)) (node (node (lf 1324114368627277863) (lf 311332) (lf 1324114368627277863) (lf 1324114368627277863)) (lf 135804116164807) (lf 3178821) (lf 9298122893429356281928)) (node (node (lf 135252682408119) (lf 1126010965704917042) (lf 135252682408119) (lf 135252682408119)) (lf 17114587343) (lf 3408255) (lf 882780298319118344)) (node (lf 117111747322053) (lf 8255348851) (lf 9297870667660967264284) (lf 78068681195534))) (node (node (node (lf 116558702772373) (lf 129749620178966) (lf 116558702772373) (lf 116558702772373)) (lf 5436465169) (lf 3293453) (lf 7822347321140702724136)) (node (node (lf 1342130966965370923) (lf 111055640870950) (lf 1342130966965370923) (lf 1342130966965370923)) (lf 16711885001) (lf 3342667) (lf 76969169657868)) (node (node (lf 138001394393243) (lf 1126035154961088562) (lf 138001394393243) (lf 138001394393243)) (lf 1917158) (lf 7895909104260166680592) (lf 639588114377064460)) (node (lf 57730333745223) (lf 136355885252788) (lf 8855256896282189807644) (lf 1098956382189010958)))) (node (node (node (node (lf 1207006484530167821) (lf 9932406804) (lf 1207006484530167821) (lf 1207006484530167821)) (lf 128657491853515) (lf 2056315) (lf 9372080982320913285148)) (node (node (lf 120409073901723) (lf 945864778902454294) (lf 120409073901723) (lf 120409073901723)) (lf 14631469267) (lf 3522847) (lf 9298059828740921819182)) (node (node (lf 7583703057) (lf 111055640870954) (lf 7583703057) (lf 7583703057)) (lf 6241869909) (lf 3228003) (lf 666607513118081032)) (node (lf 4228243487) (lf 8255283307) (lf 9298122862643030704144) (lf 693631311784656908))) (node (node (node (lf 13892722831) (lf 108861583835156) (lf 13892722831) (lf 13892722831)) (lf 130306155323589) (lf 139105067180253) (lf 9298059819944828796958)) (node (node (lf 270367) (lf 16375513110) (lf 270367) (lf 270367)) (lf 134704470319301) (lf 3326251) (lf 9371900852629469298742)) (node (node (lf 64325524299813) (lf 1044942872669356082) (lf 64325524299813) (lf 64325524299813)) (lf 8523604055) (lf 3252619) (lf 1125974681820774408)) (node (lf 96718788214909369626001440) (lf 1135039063399416012) (lf 9298059816646293913624) (lf 9076680866765797359628))) (node (node (node (lf 221207) (lf 107756703236118) (lf 221207) (lf 221207)) (lf 122609439695047) (lf 3187075) (lf 7895990182247599030312)) (node (node (lf 26940786663461) (lf 13153894436) (lf 26940786663461) (lf 26940786663461)) (lf 5973401685) (lf 3342661) (lf 9372081009808703979598)) (node (node (lf 12416639157) (lf 1098993765584617522) (lf 12416639157) (lf 12416639157)) (lf 106390194915959185433296928) (lf 3539327) (lf 1062924286098292744)) (node (lf 14228750533) (lf 7986896947) (lf 7600815248872875294748) (lf 9529638926))) (node (node (node (lf 47830836387863) (lf 137447141097494) (lf 47830836387863) (lf 47830836387863)) (lf 14027448525) (lf 3293455) (lf 9371873823335123632168)) (node (node (lf 24741897609229) (lf 945863679390810150) (lf 24741897609229) (lf 24741897609229)) (lf 104576584825608357357961242) (lf 3490133) (lf 1318934)) (node (node (lf 4094124077) (lf 127556637229126) (lf 4094124077) (lf 4094124077)) (lf 7047274535) (lf 7822131135164449013776) (lf 8707502790911056789516)) (node (lf 119310502125765) (lf 113039213253971786519593046) (lf 7822320292945868685340) (lf 127552879132686))))))
set_option maxRecDepth 524288 in
private def p13837 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x1da428f84f1134a26fc079890f0aaa04343fe80010ed91c5e08080050006243c1c1851f09e226944df80f3021a155438b43c78706150a0ebc2c913ed06fe08085550e4a088c10a83bb037e0bf41e38375053e075c15982bf07320e5c20cc16b08311c964f781df05820afc39285af0ee1282648181010a860c2c28f84f3053e0bf422d822303bd1da61c0838312090c2e16082bf0ed10c0e181830b06d9281e1c0837b120d281608085550e761dbc501c15109a91da648985af104912864818769070612842aa49f9857e0a724fbc2fd054127d61c1837b122127c603489b380c62232104c20903b9269e23c84de932f119c079474b8fce150442b455581c2033a2a7c27f03b5152e48385230e95150e1c08908837f04040df4541821a054406d453f8706036a297c10d01b510de22884370a9214ba29cc13d01a5144e28f810d134a03ca0dfc1bf05fa0852200c10d01e50ffe20083ff08a606742898442837f03d41de816f037d14ce034805d106d14ae12989b3042505de0bb81790399148e08085228a53017440f452381ce033a268c11909a1145e26c850d0779144e28a855c8a2302b4052450b80d223ea27fc25303d113ae056807a893f02fc24f44d586fe09a2055c0c10155116622c854e899f030427f42818502133a247c0c1091d0b9e17389f882d3115c4f8409182d2024221cc455087102a606080a88883114c220444388a6110a024c0c500910f3622b83cc811b030c046443788aa10da21dc455087510d622a84348793115c1e4449589aa1252265c51709d5127628b849c88f3132c23c4473899611ca23bc50b08ed11c6285847089f714cc27d45058a821412261c541098513262a584c88a0f1554283450f8a5614e2286c53f0a510dce291837286bf144c1af44d38a220d7a266c50f06bd1176286835e816b02fc05a404b818a012a05bc0bf016d09e613c89f6819b0e1406d40c788b227d202ac0cd00a9014e066805280a3033402840bd818e02f205dc0c701750f4e22e83d288b70ea410a445188ae265a049c0cb0125023e065808e883b116c20e444f88b2114220dc45b0835106622d8418889b1164227418f88b21132058c18f016106fe217842c834306fc1af81a109a5131e0df8175098e1332137c1bf09aa134a134c0e301b10446137836504d1043e08781c50221146e25080ce89e3146c1b9446588ca085c17e82a10592269a270c4f1042d135e270854309ad280615281d293af275c06d447f8a1611fa4e5c385139527fe16581e893fb07a427184b88c57034c250c3730c56128231bc63703a9148629083728e0b270406c47018e02018438249cb9396036a292c52506e5147628e837293f707cc0e849f9818201c40ae808c93ef115c08e838f079927d61a684508123005404849f3850e0cb41b643cb88ae0f2a4f8c119079110e60c384388a9f0d640d88451089e14261c389dc89070d7c24180b6893f02d417f8509093d1516161829e89db08041cb4487890e135427644858a6a145c2424493870e0dda055c3290156124c21d44ff8652061c21d80a90927153c28b849288db11b424f44d789ae0752244c5410911134626881be890312242a0848088d711ac27f44c588da1312260c555098102ae0c380aa890711d4286446988d2120a284c46d0a11125e29684758aaa125a22fc4ef08be11d400f453d8a8a14f24f7c20903b5267e1b9899f04251a660e88699019d14c62348530896b11b425a49ed870a27ae0f381d3135a13822a4c54b0a91268e4d180f493d3075426f89e78952034a4d7c4bf01b11a6625384dd8a161372245c46d091519b61af851308d214c41e4465983a218de1b984d70c57150c28d45b5845226ba237c54308dd16be0a080d286af11641ab836c8b5b0d7c22085530a19146614e831a850300cc01885ac83ff0a041a5851903fe0db410c82f103bd1466195832d03bd133e2d7802f0b690cd626781be83ff0a040ff836c84cf099c01980310c55099e31b802f0d3107fe0ff8266834311b428c40c98cda068432c40b181920cd401180b08a2b11ac28a835e8aa715542a949e587560f124f1c12313c3063408449df831a051a4eec3ab06ed276e17a89d8936b26d407a42f981960be404849d981960242256c373095a035a247c187091d275e01d84af08fb14fc23e44c78aaa131a473c38911cd11162298444891f115419481bf0156133c2a5848e93ab0b0414f49d386be141c2aa850c8a07155428145278a5a13e62aa84f889cf150c29344bb8a16139a231c4630975274608680f6939f034425fc9bf0955119e23384be939b0ea410b89b501ed12ce23384b2939712cc0f4846709d111ee2a2847a9393094c1d089b993720dca279c53f09e512a623384a8938f04044e2c0d3138726fc25b44fd8a1613f24e0c373095b12b42a2851c937f150c25049bd8a8611d24ddc4650429267e4cf84f29373148c4dbc4f5042d26be10a89af03a126d625e84f58a1613d2232c4f506e6119429149b383d213c627184f0936308540ea89af89de26b62a184d688c312e423084ad01ad26ae0a880d89353089c0ea49a786e607a428e84e38a8a138a25dc4bb01e926861b989a101ed269629f84ba933b0e144ce451f8a3e0dca4d1c373134312ec4cfc53f0a3d267606d899b897226662a284ac932f09e408e838f0795) (ReplayFast.packedGroup 6 0x27ea1cfc2af02820f5c1cf422186320882506c13b01a1282e1c28910920310bc1de4269870a0df4480414d829a09a2475c3df07c623aa123c24706d9150e1a58542941302b403b4a07831a042a286c16505de2762252c0610fbd0b1e17482c6877b034c1de850d094927b60278028877306940e6423b846a08ea1a8c221136a0d421cfc39f07711f3e4f687cf02761fda502c29d05420cac16347e38fae017c3f14a0380c21f0a083c107020a07324f6c13d02821f1a3edc0610fb91f4e0fa81d2865f0cac197821e842f0ea410b43ef87de087a29dc1f30195148618b85108a1f07d44f644db86920b6a189c3130fa60fbe0298220876f01843ed43b581c604f4068430b87420c2a1d9c13d07720ecc0ea84df09b612a428783b501a50ece1db83b30a750ee629085250c6e143c25483ef0772034a4fbc0630fad08ee11d836c93b701d44ed807a8cdb031433641a3817e068a04cc3a1013102ae0c380aa93a7047c4fb47c587421f1234cc37f0d31133e22a84ce879309f41e442c5870e274a078c2c503b903be07881cb01dd1f4e1d787d284270ea410940cb870a079a048c0cb012110e61948438913f06c444f476d82da1db2047c16d011d063e0d5818e93ff07e40e94155838a072c0aa49f784fa012424283c8823304641e549f5839607240a249f3869a113221dc329087527be16b82a08793047c1e4466d823e09f433649e7875a08f410f49d388260e5a269c0e309a5272607f80ce92ff0e141bf897e80ab049402a45ad86e216b21dac3b507dd26de0c68144936b087c13f8220933f0eac21e842c85070a0c1e94997854601ea3f4c3150541014e13f805305421fa414f48f9871208041cc44bf897e033a1fac41307e9238622d83a91369123605480b508ea123246fc413073501ce4d689bf03a601cc06848bb823e09f41e544818902012a44fc3590179219e3fa895104a6251a0c7c34d084e063a175c34905d511ce23984de8117022c008486186260a82175c2eb0ed1207e0d480bc878b0dd41e283c105120f4a3f4c2e906a30d441b647d38626087a3e2c22704250bb6176841a8ee30e8c079409385f605b4049408f85f6023a3b6c2fb08391c0612281da80a70cb4197829e805700ac013812500a502be1b380af057a01ec03b816513b1135638084d485971c0416543038e020c0a0bbc70102ed1da638089f283ff1c040ff436d8e020db20e6c70103991d46111824b043916b60df80d28a770fbc4f3853a83470d1c0d185ac8b53175403e85a88b4b173c03f85a48e9b0c5c051449188d212423a5c17301ed1ca631386790062161a06bc38501ad1c960b889a08e3708a44cf4717815a00aa389c315043d1bd60b880f68d33038c06b45af828203422a5c0ff0b5d10461d48411042510ce2a484cc84df26dc25e4169823205a429685350a6e154c13785150866110a28dc5310ab5134e0f9869889130eb411e821c86bf03fc28d41b7818a0d7c26984690912012c0db808c8a870cac18e42f185e20ba40f543358a920cd229fc05900be205229ec06110d1148e151829c8a17018445d4507862e0a82273c05b10450c2e113830a89ab063409081cc8943095c29383ca893f018445a446b80ce01a446642ff93a60bfa231c253042511460a788cc886f142c4874411932e13da0a8c1510a7d0ffe15189a885970a7c14e82cf06050aee216842b035a031a112c2bb053d0766030889e837f118c252409983b206fc1c1851f09e60264113821505fa0e0c103c37309ba089204cc09903b2237c0df838306e612ec103809911c2215c165805703ce207c0f682c103b90fb602d881e87770bf4111845a83b302640ec437b8a3e0dcc27984dd06170854128c2fd044b0a7c15181d4840f02640df8005070614744cc874a83ef0cec24f41d993e223920ebc20103b506fe04c88d6830b0c5c14f409993e2107c08081bf030a0e0c1bd841f0202089c0eb84a7094a137427a89a50a1a07440ea8213042a03d407983bb04e60ce418f8119079614b4283809905fd075e080822701a6033c0eb84bd096e137427a84e703a2075410a83bd07760b94037831f07da1144158846b0a69075e08080f501a604b447d4185844e147c1b984f109e6143426e89bf042a0ef41dd81d103aa034c067831f030a0fb421b41bf82020fec38b81d703b20e0c28f84f1134a13cc28689bf01e604340df84a100021fea0ecc7170e2607644df854309e1076638b87131411075e0eb81010706147c4d280f3021a14744cc81d900021ffc08080f3021a13540a8814f0fad07661c184f1137e14744cc8a0483af1c4c503837309e212ec4df81d9120223f429181d70e9200043f441d98202281c28f84f1137e147429e84f306e6076410a82fd06160a7a0ecc4bb140e0fec11181f70002076410381d70fa6015c3e2420790c2015c41141d985820a740ec829f0692081c16d41f7844a08ac11184bb140e107c2a581f70a46219c03088f883ef1d3437a8729059627fc0f3825103da07dc0ec83ff057e10443a841d784a627240eb81e88e27040400280030e260e0c28f84f1134a26fc0798555021a1c6a389c713120608040ee82c10e3321a402b88248e27040439283830a3e147427889a5133226fc0798555021a1c4c50187188e4b1c944df89f509e11c9648885230e9d1c5e08089f10e2e)) (q (ReplayFast.packedGroup 6 0xdb2065c1f501951436286829c8847108c1bb4461870626aa200c10d08c2100212fc0ad0049096618a821b04be096414f82a10ea20ba4199836c87970f2c46bc06500c221221e5c88d00be23321cbc38904020e5c17983ca8f231eac03187908f131e2402b8790814f26f44d6801f03aa029c4cb483982020ee2401c27b09991dbe2f9860f07fa184a3aac44711ae106a3a7c0611005198e0cf81f883330cf419f867e82db0bec0b6841a819303240ce81990cc50d663a783590b251d3e006800b0b710dd607080e30ea9039e1ba80e70e9d0dd607080e30edd0b664d9895c854b20c441c82a510590b161b2836b05b108c6118836c81d7104c1ba82c501d60e6a512c3ab144901d60568074947b0a8414f8a3b85a60ae41b649eb86de27aa502c3150361207e1aa881e934f269c0ea475d80d21d72264c2d7140905d6264817493b307741244079831201e24e7c34b04fe0db20ffc20107120b5c0f583cb03fe0a82204c387081102661ea8098865f0f5419741e584a607924d7c29f053a0c04168836c8fd30d543f4499581fe0ee245dc12b0d3204bc4e748ad826604bc117412b81c6036628e84f1133226fc09580d88e4b0f8c392412b825603421dec0e3029e08be4d780d0820708bc08183bc9133018442b47518146207c05245ab815a1444002881f0145149e40682d7102d079e0f3837288cb094c232447187c60f6c4ca41e7897613740f381d38592148c0e941c9853a0bf423841478392072c0a344fd897613740f2875103a11286034849e892f01a403088a6890b018444c4481858206121c0c2230e2d0dc645682d711390d1e1618184865f0e041b942ef85de01da015c0ad005506c6150832f053d02ee0d880ba852f0cfc2d5415382b203540a9411784f6045a074c279001a0e3c07441f9868e00d40fc4119823200d40cf8496850b09d4250425784ea0464293825684d7066c1a280b6842b0d2c13541bd89fa13d414b8371042906e645d8485050906de0db81b9037a0236240808c88770b0c14e4433830e10ea20ec0c1065210cc21c43f187e21072334c41706d909de0e483d2822f00bc08b804a806302fc13b80310c430d1424145b382da0bec4ec42f9802e0be22d8c28b00a916ae1fe844080fb16ac03e85b3010e16c203ec07d00fe19a22d5c6270b560204310415f867a057a268c45709a112361a0808709190a1613e828494730b541504a378312069c0e6450d8a1a01da51ac2b306d925a606d899b0771235e0e583d2892f125c05b40e79222039c46b48438e4601743ad471f81c21c7a208c10108210506421813b028225a2421c843027a20ca3d2c0ff0f49153e07a8539896e26fc29c432b84820422142c11f00950976160828483ff0d2c19582b304ba0db40ff854e946703fc29c4a3181fe034a4e2c35305b5150e14e8543054126c615f828485eb06240e641b385ea06ca197c2f5065d0a1617a828487df0bd41f7476985ea28c203cc2f500f1090617a824084bb0bd412e431385ea0c4a11dc2f50475041e17a810680a70bd402944d585ea1352165c2f505950c0e17a830282ef0bd40bb470385ea1da20ffc2f503fd0d5e17a835686db0bd41b641cd85ea073237fc1fd0462076a02ac02100a916a616b85068ad716a42fa455f874a0f8c4dd41bf81fe06fc4e4451b8452116a262c9c5080111c615189b088df129c2aa444381c203421fcc6610cfa00d4314435d86ba27421e5c20103b90ee61d480f286bb266c297426f84de03ca1adc10d097d0d66007856a866308840bd40d7821a035a17ac6ff00c21c0a0fdc229136106ee17782f5053906ce174833106d906960f181fa82bf078c12b415786ba06ec0d9835b0796146c2214089834a055a03cc15f0771004623884dd0022074c04482a300f10d461c48376865f0cbc1a840bb86b202ea175c4c50abd01ce23780e100e60042142c2eb053900fe1fc83f305ee059c20d402b804e0a1401f802a87df0dd41f7435185d20d42518c32b05d20d241b642eb85d60772517c22904290a3614683be825306a40be40eb825203aa516c17d0352028a1bec37d03cd0bae0ef82eb053d288e08689268cdb115c33641a388a6068a2a0c38314450ebe1c18540848f285c1234313875e0c4a055c455015528761c28a1c91e30df44784a0b86fa282a3a5c3a70e95046613a811882d311540b44a2b815a0282514c165028d289e0c5817a944b10f421449e5887a2792511c14f0a5d288621e83c0941b0ebc5064221875e088250fc41307e528761c1898094370e944b84a19874e230a1e2c43d133e10ac1e28a15838a031a4ffc3a9124d24de1d48934920310f450a899e91c310f41fc4473845203fc470446d91860e94455444591e60e0c49b43f7826e24020fcc445016e11b42af40e588260fda045c1f901ca27fc239808a8813104c2044a1787be0f8c4c947f78ff20f5c3fb4a158852284e0d5844e85db059c1764501875e0dda123c96f07ba25c2120c241048d125608080f284cb1254280425d84ca09741b6414d86fe0532508c1c50215283e0868698941b0c6410f49fb92ce0dfc47d48f186fe24222a8c1a90175138612984e109fd12d61be84b4829b053407184ab137e283229bc0e3139112fe07184bf0d3112d64fd84f08917122c2a840e981d212d429b47a191e2040c3d049fb935a) (q (ReplayFast.packedGroup 6 0x2c2cb86d50db21b2c34e863d08aa00c60cf807f0061002e22b800b0b1616442be8275033e00d42ca80c3067a01fc241400b823a0574005826704fa023208bc5730c0617f430086050bfe03b613e80c1867a048205bc0ed0182160c33a86710ce619bc19480b68183045c060827b08aa10cc20e854d0a620f24344833d0cf5045e2c38585031e1622076c5df0bba15c42f085e30bca0cf413980c509990306342868b0cfa1a3c19380b7867a19b204ec56d0ac215a42b3818f0add01de21e8009007e23841f9816d02ce106c1d583bf013a10b410c802391c2050c0c6843d07e6059c1e08287004601dc0a2409d80f210f41f988e102ce002420d8363142501e6470843d07e6059c0a183ab077e002420d842b007e02741468078813f17c41fe860680f3238421e83f302ce050c1d583bf00120bb420d836706c6289401f809d00f2278204eca25087a0eac21588e1028606341f98167063205dc1e08105050d023e04e80b080f308f428c4009887a0eac1df88e1028606341f984150246027c19588e1087a0fcc0b3814307560efc20a8123013e03b40c681cd089210ac0bc80b1144a0cb44e781a9146e01e40c883fb07620f9c20f8337069205540b48187011e047c05b85b3001204240108017018211042ad84690a62045c31f82790ca5045e04386970d66045c2c740c18d8e021c32b40b785be07e4060832702a602dc32b86b10dde00d422b82750c4102de22984410ab21574282849d0a2a0b341278275016e194a0a9c6b70dbe1a9422082eb02a5047e16f84350a8e154c23a84c10a06110408f819d017e021c05b84cd059a054c12786a6833b11542ec8655033a191208fc4550d7217ec0ce86c4811f06341f3808f0b6601ac084801b0042005c024859f0d5a1b5c37586c101d3047c0744049886a02ac2a686090bda15dc2ea860108d200d408a827b0091061e0c68167039a06441f3820d036a191c37186e10d76183c05f8455086604740ac8187066908361068159047e110430986ab0dd21b9c0c3815309860304268423f8aae15642a484c302a617ac21c86a8841b1afc31986950cc61ad20dac18d02ce07340c883e7011e01ac084801b004206d42f980ab0d7906d604381590afe174c3258649023e123a0b4c1b50d02199c312808702d106d60d184410aae15742a4849d086a1a2c335862907f219f4043826a83471a34349867f0d22179c16f8455033b09d420e41698d0e189432e86630ced0556470843d07e6050c0c6816707560efc20a8123013e073422488e1087a0fcc0b383ab0856050c0c681cd02f202c403b89b6824708cc11c836d061e111c512409f8286071421e83f3082a0eac1df809f048608fc1b68447085628941888a26805f17442ba802f0bd1027e21e83f30756027c3aa842a82430b7c266409f87560ddc04f81550286048c0908105087a0fcc20a83fb07560efc470818d02ce0ec41f3841f08060e2c2038405144a08342d18307013a273c04a8249028a09c403581690dc61b5c376861705ca068a0b4c0bf099e178c30086090bea183c30a85ed0c3205641728345033605a204fc1550286041421e83f3082a0eac1df83b1083e2774201838b080a289410685a3060e027c04e89cf0492193432085d50ca218ec327864704e2115c1a1815f85ca10720aac43d07e60eac2d1875511c2050c0c6843d07e6059c0a2806b030a025409281230242044c20a83ab07f60efc1d883e7083e28941e28307062202741b689cf0e0609c40aa849b05be06d4142845d04ee067414b85570ab6152427d84350c7e18b432185810066057a142c2df017e0d0404384cd0d6619ac35b86970d86163c0f1802f071e0a120dac2df036a09dc05f8341099a1adc34b86630d8d09de13b85ce836b06d422e819d052e0cfc16f85570ab2152428282cd086a18fc0f18642886b0c9421a445d8cae133c2ec41b585be02fc1a0819b099a02d40fc8475064e12340da845c893716941a085d7010e066c05a849b093a130c2ae82970d0e054c35545d78be6133c35e45a58ba6133c32544cd88aa0c9426645a382860a360e28a26850f0d9c1b58248841b0834143828c8ad7059c4db44cd899a152421a42e1818a0b84401456586c20cb44804563810e04620d7c1af09a903a60ac80d501d10f461d5843d024e05dc0e6842d0856112c224830707a20dac1e7841a87a319a41e943c5875610f42158a25065a0d3c04f831a85ef0cb41a4836c841b0bdc10642f5944a267c22582f485030a042b48563006a1592040c56b0b4a021c04085a283f3183430f85d70bde17e40ce81f8878303c40a242fb942a0f4a13bc6310c5e18d40c7c33d04e6115420e414393ca0eac21e83c105120fcc47081670286063c196827706da0d342158189028909de4f283ab087a0f0414483f3082e09dc470843d07e6050c0b38144831f059c512899f035606244fa81cc828723840a183d111c2050c4f283ab087a0f0414483f3147a0cb41b6841705f610541bb818f08560f144de4617864e0c9430b43c5813a01da0c7c3ab031e0f1251ec3ab087a0fcc512899f0356113c3aac40306ed0f464f283ab087a0f0414483f311c2059c1b18a3d144a112c3aa83d1039928f64f283ab087a0f0414483f306220d342158377072226f61e981c502f526b61c582d703d526ae51e8997861a) (ReplayFast.packedGroup 6 0x24f2010c0611029006e29488e48033053c460400b86060a82004c43d07560fcc0a18009024e002c1bb83910505002e0a1800911c2063421e83f302ce049c0e683d107560ddc1c883d306d20d941b5841b08921014512818d053a0424244831a801310f447083ab07e6002450f83bf082e002c044842d0856031c0e28143031a0caa005c8e1087a0fcc0a1800b00d615aa007c3531425002e004843d143e0eac005800f144a0d4c480400f801610f41f983ab0012105c50f835109b5002e21e83f311c2059c0a183ab077e002450f807700a2008401a838d07620f9c20f8033001609c41b282331202109c047800f00321dbc21a854d0a6214640bb8113079a18742fb83fd0c29006621e83ab077e002450f807702860084005823306ca240401983b107ce0062007c43d07560efc1f98009082e287c03b802302860084038890106a20ec41f3800f0033133c04a8518801f260402289891002094c017400b887a0fcc470816702860eac1df8009082e287c03b802300a200840198377006a0e4c03c800b07620f9c20f836d066e00c402a834d061e023c00782090032092400d8107020a064403f8187023e012203fc0ab08aa0202007c143087a0eac1df8055011e002450f807707e6105c1b6830f069a00c419b88e102ce008c0288021006611541bb8035072601e400583b107ce107c03f80f10492006c08380ab0322003c3b980818ede10d419280490a9a152404f853104f20b842bc400f87ce02ac02285b301020d643ef8049023e0a04007809e80ff050c21e83ab077e01540478009143e01dc1f9841706da0c0c01188e102ce00840188033006a01e400583b107ce024c01f80811082019c2674055887a0eac1df83f30012105c50f807711c2059c0a1836d06ee0e4c51282f5089604144ec843d07560efc1f98009082e287c03b802311c2050c0c68330807f201c38f8804806311641a78a2480430a2c0928055004200c2019c8e1087a0fcc0b3814300a20eac0048a1f06ee00d41c983bf082e01dc011807900160ec404e803306da0cdc01f4033876210f41d583bf07e6002420b8a1f00ee008c470814300f2002c1bb839302ce00d4028809d06a20e341388365046624040388427008a00cc37586af0d86194c377808707fa198a019c11d00fe0f3429a84cb011a00cc0dc87eb01c21f9a04ec6cd0d6e1a942cd80e90db900fe004843d07e60eac1bb8393077e105c50f8077004601e4005838d007e1b642d086eb0dca1abc1728273001a046c01981a5090e012a01fc43d11c20eac1f981670012287c1bb803507260d441df841700ee008c03c800b071a0ec403f81dd007d01fe2cc859f0b1e16340f180d5121100fe08e807f0a6a132c29684f904ea00fc046c6a90d5a1a7c16f800d034900fe13a803304aa274c107803e811310b41a6842a80ff09d41e6407987560e541bb402384fe273c1ab8a24801710f41f98009082e287c1d5800b06a2271426d8a248017002421e83f30756002c1c983768017008c21e88e107560fcc0b38009143e00d41c683bf02860ec41f3841f00e2002c138828b00f206bc03f808d0cf2189c33886810d160d14044408d811a0cf41a08622811b0234090867d0d1e19d433083f903c6095a046c6670c4a197433b85630d0501fe05f80c50af501e6005827100f20024038843d11c20eac1f98167143e00d41c683bf02860ec41f3841f0856014404780c9011a06640b4807f08aa02741fe85db0cca057c333409d83461a1a046c6790d1a19c4340868b0d12055c1a1808985ca1332005c009073201c40058079087a0eac1df8a1f00ee23841f98167006a0e2420b838d02860ec41f3841f06da0cdc1a68311085602c402880c902d2092400d8021136e011403580890cf2189c32f868910ce018408c408980fe02ac2f383fd0bb501fe34983fd0cd5002e21e88e107560fcc0b38009143e00d41df8143041203c42d8800a80f30024038843d07560efc50f807711c20fcc0b38035028628944cf890103560d9417a8107024a092410480f10017024c03e800a80ef0eac2b24071801210f41d583bf08b20a741e2403581120aea005c43d07560efc0a183f311c2059c1d8841f006a10ac512808f00a2002c02287de80a3069c26a400b87ce002a01fc01b049100d6470843d07e6059c0a18009082e0eac1df818d006a0734225832a806b10f40048a1f0286008c1d583bf038a0414227836106ca2762011c009087a0fcc20b83ab077e23840a1818d046608e4110836d061e28944cf844b02f5002e140872905c602da004c43d07560efc470814307e6059c1d883e7083e002420d816d05da00fc1b582dd00f206bc03b8023047a218411080b1006a002c4f180b6801702c406e801900160144061800f011a01fc05d809d067a09cc26680710b410276305809d0db901c6061833d099a186c357832700e200cc0db40bb8c2a1bac04ec2e7091610e203fc59d0c221b9437086db04f6115403f408d801e0e3c3ae876a80a3037400c809d04f601442d385c70b9217142e0845700ff0cf420e405184f6031402885cd0b9603042e14051801a0e3c3b580670e85002e058800b013a16e42df85bb0b7a16dc06280ec806b049402a803180020142005c0c30162045c05d800b0da2164c36786c90da61a6c31c8457065200c2005c32700e2)))) (q (q (ReplayFast.packedGroup 6 0x224c16b889a810700c40308053115501fe018807f00c21e3a03fc05d0062014c034806100fe00c41e5808310da08a44398185068e0a8c0ea84df095221d41da887a810721b401883cb0452020c1c288730a0e061416482a309ae13fa041c3cb126221cc2838185068e0b5c08f82a310f61114040887680ff0184438405d80620174030878680bb00c4029817f00ba04340348061101e265425e84b708ee137427a89bf101601de07f82290a36034c00f81d503a20c7c09e813901520b9413282b080bb00c4030880880631fd4018807700a605fc1e5808301a20174493835b024a050c4ad807f062e141c4a282d3111616ac02b883481d7209c02b886a80bb0dfc0718927021a0ea41ad818f024a12b407c814309ea017414a88350702116a068c94f024a247a041c03100ee014c1e5894d01d625640c2892305462594086818f036e13744d4893f057e0b040a040778fea020c0188053079604744b3837f01c60eac08789ff14461a6425f84ad096212ac25780f909ea26fc4d280d102d2249c07b816f033a25b41f585af07d206bc21680770b5205e4288883080ef219c088865b0d421a8c0b58076835f0c5c4ae419d933e0eec4f2416994461a6425789a5095626fc1bf89ff01c612b40b4817501ee05bc0ce896d07aa16bc4b087b30a4220ea0cec3ab087a267c4f28a2108560a2417d4169924224ac18b850707aa071c494411d810603ac1bf80e313fe288c2568699097e0f6425880f905220a4c14a81bd044627944b640eb8062018c44440838062014c1e587ef129a067448f8083096205d44a584bb0f520c5c28382c901d6250c29d837d023a24ea075c2d3110a16ac05fc057105d020e4a680e3033a247c25884ab06b605d426e89bf01f21ea402e80d1105e04dc38b84eb0446091415181d5127501fe1298385083e256c4928507021a0ea416484ff09c214ac4e584e5064211f401d808302d100c60dc81b500a605fc05f81e110ce1fd41c2841f144601fc493896b02f6040420884b912d200c411584e308f613fc01d808502d101fe493807f12d502fe3fa81b50372014c1e589b3017e251c2d4895c817f288c0d780eb017e002c4ae40bf92d605ec08084b708ce26fc2aa80030eb602fc3ab40eb92422494495800b123603ac43541af928a24744a481af110506e60da81b9079507264fb87f083731fd40dc89b30a120e144ae896f062e141c16481c713fe13fc4b684bb065d071e4cf800f1449070e1c1896e83730eac1a88946836f271c41c41b580a625420d7c1af075d01fe086838502ba01fc14989fc835f266c0bd41678592148c3e9414d80b61f22091c77d029a1dda005c38903fe080409182bf0566059c005828903ad06b616b89ef09920a741b5821505e106ae446846112dd06960308732834701843ca419f870e237a0cec94d141e247a0c7c10d096212f40c7419b871627720ccc0610e69014e4f883cb03320884506831900a6127a0ccca0d06320884029895c832f0184439419583ea13f20c8c3cf04d9063e34c807f12c9061e49a825d10110576080815c82ff02541e5417b821a01fa092c37f01c60e8c092417992b21eac3f88175124105de030886e82eb03fc1ad416d8586002205bc3df029e02da0b4c19b03ed019e001820100cd033e3a283e30e8101ce0fa807281270b5c04989ee819304040644055844e015426e84f5135207443e2845b05560ab4139833905fd032611383a1019e0a8c06489e9085e04dc1fa416791f213b41cb84188247048c1654011826e00420b1c05710910546114837a81d703ac0a84055874201520b0c0e10e0903ae25980be80cf0e1c209849301d60e6c0e1816102c6019c20583f5084611320afc1c713b5031e0638493084a1022046c13d011905761d1851282b7018443c415784a627320aac05b1049054e030872a828b233c02f888e8287040407f87ac827f234402f8890825726bc184829e8157096c0554127862a049c10d400b857228ec00589ab0a8607aa090c2d3059e048409581fd03b504ae16982cf024228ec0ef412784c20962092c1010801048e0fe81dc824308dc118411f8712277208ec1ed0e01046e13280a8823301843c640bf89ee02fa08bc2d7039227ba05ac3a9021a25a4297835d13ae05fc258819709ea085c109833b064202d40fb849900d205d208ac31507dd0276184809c822708e4119836c8213018443241078ea61c540868746820b1d6c031872c801b03fc114800d1329033e07283f7143d003625e84b708ee13744df801d03a2003406740f18f4e0e0c3e040ed93820332074c309060228d414e40d581c60dfc08684ac81930e844d482270a2d031e15083870125031616482fd09c1030e0fa8a0081830e944c640bf89be0c2a05dc28b05ed02de1c189c10a5d026e02285510136009a058c9b5043e08e41b640ab84c60db204fc2b505a20a6a047c14f0706023a03dc50d00f50276180836c8127104c204840d035a27ca047c0e1045d02361c183bc80470f9c0114089874e1c92043c37f025502061ed83b280ff0e8c24a407987be11c203bc2f307e101c619689ce80cf10341a9840a80ab040425384bd019e034c07a877102b6045409e813f032a131a028c2c50ed1012602f888a806b01a449a403385d20bba018c3a904dd00be466806712b9008e15282a9055e) (q (ReplayFast.packedGroup 6 0xe2c1bc8083010a023406dc3a511d102360308139029e216a042c087074a264c046899081070e241c580c111ce01f603080828057023c015814105ae036c04287f30ff21f943fb87d706fe0e9407187050292103420780030eda03bc44f807c810b036c46e808f0056036c0a08a1b0006259c07782d701c6043c511865f111a021407340db8056023c06d8377073a2264043850a81b701840a54083829a021c05b80e100061cda015c0db0fea05040ff80db041e06b40478a2313de0d441ce82d7000607fc493894111ba1d84006811707961ebc111830d0056020c4d640db811e12940018061118622fc42b873b10f204f408684431386036a0a0c163111a083c0b1846d00f205020b1c07900c2286c047816183861494259896f08c2237407080030ec105361c1837f1179052e1f183db1189050604780198262006409cc85702c2000c39d413187062302073c9fb01ce04be4b683d712e1039e382800301cd03c649483d71259039e03080e711b901e603c80f0809301244654125906a015c44541238a7e206a065c0cb1059047e0b880ff134504760a8877882230f7c1f1898e81e303c41eb83d512ed03c64b983dd12e903ae1ef83db1231008e0e7802281270e1c04940c7818e0a82058c3ad0161036e1d386f481b301640b1405185320142041c203040a020a05fc8570137018446e409582e203fc2a7408f8a7a23ea041c36d060a0a6c199875080ef0c1411240558fae015c3e3404380c2016c409404180ae20ca01ac0591065008e1528023054e257a010c3cb0016014c01a8507030a0b241518021000212041a3808f017e036406d80410a1e1212020c48100020104030872e808301ac147809500ee018418b8185068e000428382e9051e025420f86f30de21cf43848055015a144439c874d0106010401e82410086026a06dc1530a1e018443640d9800a0d1c2408001012a05dc06c80db00c2224a06dc06101c20ea4147841f11461bf437d8055114202dc1bc89dc81b3018439840bf801600d41e58507030a0a8c01080010902001416489470ec2143c4a0408f800a0b2405f808f034a143c4bc408f92f604f404740bf927602fc3ac408f80c2023a010c0c900b60082068c05b01a1035607f822913d10346030880c819b015c39640c9819220da065c0571101032602b888c811f1ccc0478370817f143c4a140b5817e221204cc0eb00c2016c40440358016014c16c8035016a0e1424b83a90132038405bc8ad01b102660008098816b001406640a7945600f412f409980d2066203bc38501e201da041c3110172028a040c3850a3a26844cc813101b5019e299883100ae221a02ec7a90a96254a018c4bb09ba059c065400f8852003c216400b80160174018806900c2016c3ee825d0f85002e02e803100a605fc20f800b01060204034806100b6019a041c05d006201a4030805b030d002e02e803100a60f2c041800b014e01a404c806100b612842d4825d102d02661ef806100b6019c1d480d5116209744094067914e0974407400b821a014c03480a70016026405a80611172066c03388b3116e04f40db40b58016261204cc0610132229a053c06900b625f412e883e81330ea405b408380ba00c41e58099014e020c05a80c906de22b400183748193018402d880904ba24cc49b8086816b24bc02d831713aa20a2053c05d0062014c03480a70016065a053c92f04ba016c414409980ba00c4029806900c2016c415825d114d0176018805d016a029c04c8053006201741db817f07960324034805b07961ff403f87cc819301a406883df07b603c43bd87850f060d1c3ba8123070e03244ee877e81e303fc09a812f0b590346034838500b601dc3c040a780ba029c01880b580c21f62053c083079600c402e80a700b6280c03f87da814f020c04c8053079600c402e83b7016a01843bb8061075203fc11480d1026e04b407a80a7096d03464f482a3030a1f7203bc3a90a4a0dcc23c84a909ba13d403b40b58106026402983cb006201741db814d016a0f7c02d87cb0b521f4205ac3a900b61f2c3ba85a902a20e0c3e8409980ba1fb2041c0690061017602e808300a60f2c0188099016a01a4030805b101601fc44a40b587520434018817f0796107c05a806900c2016c05b808101a222c4283807f107a0b5c42240d180620ea405b805b00c20f2c068850700fe149a068c05b00c201a4086881101a205ec0db84bd026e13741ff84ea81a30ea405b806100d222e428488b2819b01a40ec409980d2018402d880f114e01fe056807e8107017401883cb00d2018402d8809015a21cc18b85070e9a0d543a8407f862e141c3a6881f0a210176018805b0062014c0bf807f00ba020c04c83a9021a01843cc80b581c60dfc45d4099821a05d44ca806900c212f425b847709ba13d44df8077112d020e0d1817500c222a202ec07f0062014c0bf841f0106068c02e8081870a094c03080b50752043409981311341017602983cb0062017403f8083034601a404087b90f6e141c1a382d7023e1ef43df80990f75020601883cb00c21e4c3cb8507030a0d1c16b811f05461e743cd80f10101020e03f810d006205fc1e5841f01fe01a4030808307520ee425c84bd096e11ec4cc847709ba13d44df854100ee03441298463019a085c01d822d029607da068c8950a0e) (ReplayFast.packedGroup 6 0x5e1c280170a26119408f4017823a1fba00ac16b070a011c003c0bf0042001c065400b84460232003c3cb0016007400380f9019210ec2a280ad0e2e097c01980ba800f008c0058007003a05ac05f80c9058610ec2a280ad09d628241a48033026e005400b82db098a034c0cf84a900ba1fca003c0070047002c00e816b017e00b401080310002036421d8545069204fc1ee814505a2022c0248101005e008a018c077062a000404f81f502cd00b601080c90876151401e8349000202bc18e400b817e0084065816b017e007400580c90a8a0c541e540238e5a017c067400b87ce008c005806b0a8a0bf43d7802d12a100be018846e805b03fc14785b5029a11cc0fd81f1064e060404b811b0561002e00580238042032a005c8370042002c06680e100e61e240df84ef016a0304210851a80171e2400584a709ba13d402b81411109002e07f8021139214dc06980dd026e002c114806d00de269a005c00b129a067c06383f501ca082c16a81b2803b05ac05f8021070a0074058837309e226fc0218023002200b401d81c9006e00ba01dc3850a3a266428f89a5004200d401d87e30a2605744e8852f01f204fc024817308a2058c1d68093119d00ee08387670e961d0201ac0ad062a039a016c0010e5a018c02f875b02061d02011c067017e0e140b580b1003a008c01d810101f2010c09283ad091208f44f3808f06961c4c089803480470e141b984dd005a015401187d302d2210a02ac043070a008402a80a900020162054c3850221015618a80010222279c3b387630e460e7c3af40438086015204dc79101fe144c0e44055870a1ebc026c0ff0097144c3fa4043870a13c44df837309ba010c000804b01fe1554082404b8f621eac061870c80870e1427889bf0002044438680ff02e900ee27889bf0a260482014c3850a3e2694007803711a500761e5816b017e00a4058801d006e1fd40b580bf00520e1405884f1137e0dcc00880010ec100761c284f1137e00743d480ff0a2615543f780010eb10076035803b003a1eba014c95100ce05ac05880bf00860e140258055021a144c07c8028809705ac1c280478002026c3b04043870a13c44df8043008e00ee1c2851d1332147c4d2837309ea11fc25d810d0a26094c09581e508c6274429780d7132a03f407d803b06420cec0f881ef0326056437c86f70341011e1c284f1137e0dcc23b87af00da007201ec0ad000201ea01bc0ad070a147c4d2837308fe043428989d101f205bc0128a2b008e00da00fc03d009a265c051401181c207d40088442803b0e1427889bf0a3e26941b984f508ee03fc1af871b0452007400f8a2f010a155406980df049a012c04b832303061244054406d81fe08a400f806d01a502c605f8021025d022e0458301016105d62aa876082d7250409880c882d300043fa41678eca0f743b3403987c6260a014c3a90a3e13cc28e847b04a6118c01c8223008e00a202cc72300b21d02088c11106e5058e11a89ec82c31ed43bc800f0f3d0276030809c822304440ca415f8006001a0a6c3a90452117c5174149815a28b42884147800625fa0a0c22904a2146a029c02100a6238a09cc3a911b103c607883e307b624e2098c25d0165043e08780d88257094c4dc412790aa000c4284123800621ba05ec34f0179017626f84e900b900d601a88c881b3036409141218f9e034a065c0cb12b903360668722823f03fc3d440c5887603142a24117875a2812049c0930361044e0c883c282230e7404d410f80b601943a74103815a0c5405280a301eb06a406d40ef941228a427540e980c2227203dc2c300f5039e05187e90ea1038e0858a0702bd02ae0e5814713b5025645183a70129027e15080e3053d01de18a8077013e28e4055823b0435022602d808900c22062071c2c9054627aa005c00b12aa002c1f1898a816727c405940db82fa06240af40cb87ca0f844b840c192e2016c42340b3916a01844ae4083810625c204eca1910f101760f981d306f9001602e8004813707d40f3407d87da01f2028c05105b60d540514093813a0adc095408f83e613f41b9408d8496086a045c3ad0156044c10e4037816600da042c0ff01e9003e086874a800b141c18b818507560b1c21f800e80070014001405d8a0e0c5c0e3400b87ba0f7c4ab40038016000c37f812101d20a82021c05d105d00ae09e84310205002e00580030086250447d888d12e2017c466831513de091c0e1802b01070e9c49340438006002c0214079874e047a021c04307c6121429e88d7062a04544f78061026201e4015404380c2230a015c315024e088c10340038056000c455402b800601844a8400b80a6000c01580430016018447b404380c2236a020c8530042218a015c8530016218a001c08f0006006600c802110ad0066010809a8007023c01580190086024c16b843b0006010203ec07d1099000e16b89f90876032c14e800305461d84446808b106d01f602b881c808301044444043803200ac047809305ae10ec44c807d0085006600c808f1436223412381608033023c00c837f00fa036c475808c80fb0dfc07188ad00c2083c23680868033023c00c838911ce0304088807c8033285c03c808f00c2006203cc39d06ed00ae015808314360e241c5807906f2259c46e808f0a4a12cc07181aa810700ac1c58079011e))) (q (ReplayFast.packedGroup 5 0x3c390401387ae01e2008c3e300f1002e0268006801328cc4894005800a01a400440058032002400283130211002600c88fa800b00140078154800b0464486805b00d201844258009121e00440f080130756124c00280eb0016012c481400980260054489800910420d1c47f40158022004c1ed813d002a08a401d8910800b004c1d5816d09260012004c009054608a40ea805309b20bf44d2899f02de0154479401584d200cc07f88ec8023005446a801311fa01a44828313030a243415188ef002203543d1800f09cd004609e801102da244a009c01f02620084009801a803f10dc009c25d00321c62008c823027623d2005ca1d0015003e05980ad001e0c4c18a80350a22028c00080f4801f02b400782bd056e0b0c0088001003e009401380130172090405580e2802702b400782bd056e004400f8027000228ac3a680a300e201140d380da8023003c15b82bd015a01fc0af80110046009c009804f00ea0db40c6830d0291008e008807f001e0adc018807f0046062c0944023815a1444011830d03820714120810a80630adc0568a2b01460c3412080308023003c15b82bd000602b4008836d061a28e402882a08063062c508817c8023097c1458716801f00f400880ad141210ec03d85450026009c11181bb012213ac0b282f90692000c16d819f00be061409b80f905fa0b2405f800f028e00dc43380d30946129c27184f503d200c44a140378a8a0bf412e8037007201643fd84d30ffd00e64c384d312f100de00180e9007200da007c54505fa000c48687eb001e016447a855f121500f62758a0902ca00f407789df0312029a02fc01304bd004607780ad09d607040c48022800f0044003402b802200aa02ec0110221016600880c480af0044232405580220212029c01103f501360088080809700440a84049802202da023c011010d010e00884e08077004425a4037802226ea019c0110c5500c60088210805f0044079402d802203da014c7a102021e92011c0a5017a028200ec011070a03b200bc6590023004400b8021027200440298017813a020a00ac003016500464798437075224341d38313122d003e4788a0b120d002e1e38914800f001c00182d8800f251c0b580bf0042001c0058011002a019c00780630fae00dc235400f870a147c4d289630fe2003c01b88c6802b0e1404d4011870a13c44df83730002019c008810480170e140b580bf000e005c00a801d0152002c01d810e80170dcc25d8315053e0a8415182c90c6e002c0f4401d870a147c4d28021003a01340b0401d870a045c0a1804a802f0e140b580bf000e008400a80170fea11944ab80290169) (q (ReplayFast.packedGroup 4 0x26002810d070a016c05f80190092038400487110e3a003c008870680130014086838500c2016c00a87c2800b00140058009001a054a004c005070a002400d400b801604d4099899d0059006e030805b100a02640108088801300141c280610032002400a80610296002a00ac0010006151421d82fd062a0b2401280430fbd00260008005070a0184004854508760bf418a82c90faa010c4384009800a000400c80bf0262003c1c2806101e2011c00e814f10fe1f54436878f10f621d443e802b092621dc02b83ad10e100160068061017e217402d8005002a1c8401384b7137e28cc48989b10a8a0d1c3a482fd062a00bc239890c800b018402d8807001e00241898005068e243401489130a720ee2004c00f00c2245c0b8802d096e26fc00d890d062a1e342a280088037245c0b8802d096e26fc00087eb00c2016c0ab82fd0a8a244c519801a801b0184011884b0046018442e802300c2016c0188313121a00cc42f800d003d00ce12e880680470e1401180be80630184425802f005a12dc4df806100b6201c030805b003628cc48989b10a8a217c18a800d121900be03081711185009e07f802e804b2434003805b00c2214c020889d101e22bc1c2800f00221e52011c0e10091007e3d3800f1049005600a870a8037201c007878c802b) (ReplayFast.packedGroup 3 0x166000c0008007124d000e47d800180ca01844248003000203440008061051e049c12e80090002003c03080030f26224c00284f709be050444e8115062a14042a28095114900260008061024500060ad8061000221a2002c4a908ce28c4096805480030014086838500c2016c00080bf00321f0c3f0800f00221dda000c009070a018400180010016003c098800d10b21c9c3c5884f07b607d402e801704520092006c06100420124070873d0e7e004c384400b80c2016c0064009801200041c2806100b6002c006c07d007e0122005c385017e0d1c00780610092038438780110e7d)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok13837 : (runProg 6 (evenMask 217) (s13837,get4 s13837 0) p13837).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1257 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1264 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1273 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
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
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1635 := (m.upC 31 0 [29, 63] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
  have Z1640 := (m.upC 31 0 [23, 63] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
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
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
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
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2469 := (m.upC 47 0 [39, 15] (by decide))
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
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2904 := (m.upC 56 0 [58, 60, 48] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2910 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2913 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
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
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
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
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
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
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5965 := (m.poolC false [3, 10] [15] 0 0 (by decide))
  have Z5967 := (m.poolC false [3, 10] [63] 0 0 (by decide))
  have Z5977 := (m.poolC false [3, 18] [15] 0 0 (by decide))
  have Z6057 := (m.poolC false [5, 24] [15] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 24] [63] 0 0 (by decide))
  have Z6257 := (m.poolC false [10, 34] [15] 0 0 (by decide))
  have Z6259 := (m.poolC false [10, 34] [63] 0 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 54] [15] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 60] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h9 h50 h55 h66 h67 h69 h75 h82 h83 h85 h89 h114 h119 h121
  have u9 := posOk (f:=f) (i:=9) ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mpr h9)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := posOk (f:=f) (i:=67) ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mpr h67)
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u121 := negOk (f:=f) (i:=121) (fun eq => h121 ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u9 (R u1 Z5 1) 9)
  have u3 := (R u9 (R u1 Z9 1) 9)
  have u5 := (R u9 (R u1 Z12 1) 9)
  have u17 := (R u9 (R u1 Z15 1) 9)
  have u33 := (R u9 (R u1 Z16 1) 9)
  have u73 := (R u67 (R u65 Z25 65) 67)
  have u81 := (R u67 (R u65 Z26 65) 67)
  have u97 := (R u67 (R u65 Z27 65) 67)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s13837 := ⟨⟨⟨⟨⟨⟨(R u67 (R u65 Z115 65) 67),(R (R Z7168 u55 55) u119 119),(R u67 (R u65 Z115 65) 67),(R u67 (R u65 Z115 65) 67)⟩,Z1847,Z3023,Z5151⟩,⟨⟨Z522,(R (R Z7343 u75 75) u89 89),Z522,Z522⟩,(R u112 Z2061 112),Z3394,Z5397⟩,⟨⟨Z1102,(R Z7591 u83 83),Z1102,Z1102⟩,Z2326,Z3715,(R (R (R Z6280 u55 55) u75 75) u119 119)⟩,⟨⟨(R u32 Z1522 32),(R (R Z7792 u55 55) u119 119),(R u32 Z1522 32),(R u32 Z1522 32)⟩,(R u49 Z2589 49),Z4782,(R (R Z6897 u55 55) u119 119)⟩⟩,⟨⟨⟨Z289,(R Z7217 u83 83),Z289,Z289⟩,(R (R Z1923 u69 69) u97 97),Z3124,Z5196⟩,⟨⟨(R (R Z665 u69 69) u73 73),(R Z7365 u75 75),(R (R Z665 u69 69) u73 73),(R (R Z665 u69 69) u73 73)⟩,(R (R (R Z2135 u73 73) u97 97) u121 121),Z3488,Z5559⟩,⟨⟨(R u96 Z1229 96),(R (R Z7636 u85 85) u89 89),(R u96 Z1229 96),(R u96 Z1229 96)⟩,(R u48 Z2350 48),Z3771,(R Z6751 u83 83)⟩,⟨(R u32 Z1581 32),(R u49 Z2687 49),Z4899,(R (R Z6959 u83 83) u85 85)⟩⟩,⟨⟨⟨(R u67 Z343 67),(R (R Z7274 u55 55) u119 119),(R u67 Z343 67),(R u67 Z343 67)⟩,Z1966,Z3234,Z5286⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R (R (R Z7393 u55 55) u75 75) u119 119),(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,Z2171,Z3572,Z5696⟩,⟨⟨Z1327,(R (R (R Z7693 u55 55) u89 89) u119 119),Z1327,Z1327⟩,(R u48 Z2408 48),Z3861,(R Z6782 u89 89)⟩,⟨(R u96 Z1643 96),(R Z2782 u114 114),Z5029,(R (R Z7032 u55 55) u119 119)⟩⟩,⟨⟨⟨(R u9 (R u1 Z420 1) 9),(R (R Z7323 u75 75) u83 83),(R u9 (R u1 Z420 1) 9),(R u9 (R u1 Z420 1) 9)⟩,Z2016,Z3320,Z5338⟩,⟨⟨Z992,(R (R (R Z7535 u55 55) u82 82) u119 119),Z992,Z992⟩,(R u48 Z2247 48),Z3642,Z5839⟩,⟨⟨(R u96 Z1444 96),(R Z7716 u89 89),(R u96 Z1444 96),(R u96 Z1444 96)⟩,(R u112 Z2472 112),Z4733,(R (R (R Z6835 u55 55) u89 89) u119 119)⟩,⟨Z1765,(R u49 Z2910 49),Z5081,(R Z7067 u75 75)⟩⟩⟩,⟨⟨⟨⟨Z141,(R (R Z7176 u75 75) u85 85),Z141,Z141⟩,Z1860,(R Z3046 u121 121),Z5166⟩,⟨⟨Z565,(R (R Z7347 u75 75) u89 89),Z565,Z565⟩,(R u112 Z2070 112),Z3434,Z5404⟩,⟨⟨(R (R Z1142 u82 82) u85 85),(R (R (R Z7601 u55 55) u83 83) u119 119),(R (R Z1142 u82 82) u85 85),(R (R Z1142 u82 82) u85 85)⟩,Z2332,Z3741,(R Z6715 u75 75)⟩,⟨⟨(R u96 Z1546 96),(R (R Z7813 u55 55) u119 119),(R u96 Z1546 96),(R u96 Z1546 96)⟩,(R u113 Z2604 113),Z4797,(R Z6906 u89 89)⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),(R Z7229 u85 85),(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,Z1931,(R Z3152 u121 121),Z5206⟩,⟨⟨Z694,(R Z7371 u75 75),Z694,Z694⟩,Z2146,Z3496,Z5570⟩,⟨⟨(R u96 Z1245 96),(R (R Z7640 u85 85) u89 89),(R u96 Z1245 96),(R u96 Z1245 96)⟩,(R u48 Z2364 48),Z3813,(R (R Z6766 u75 75) u83 83)⟩,⟨(R u96 Z1601 96),(R u49 Z2700 49),Z4915,(R Z6984 u89 89)⟩⟩,⟨⟨⟨Z377,(R (R (R Z7303 u55 55) u75 75) u119 119),Z377,Z377⟩,Z1972,Z3250,Z5294⟩,⟨⟨(R u112 (R u96 Z819 96) 112),(R Z7438 u89 89),(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,Z2189,Z3591,Z5761⟩,⟨⟨Z1360,(R Z7703 u89 89),Z1360,Z1360⟩,(R u112 Z2428 112),Z3874,(R Z6808 u83 83)⟩,⟨(R u96 Z1649 96),(R Z2864 u55 55),Z5040,Z7044⟩⟩,⟨⟨⟨(R u9 (R u1 Z426 1) 9),(R (R (R (R Z7328 u55 55) u75 75) u83 83) u119 119),(R u9 (R u1 Z426 1) 9),(R u9 (R u1 Z426 1) 9)⟩,(R Z2026 u119 119),Z3335,Z5357⟩,⟨⟨Z1014,(R (R (R Z7563 u55 55) u82 82) u119 119),Z1014,Z1014⟩,(R u112 Z2269 112),Z3651,Z5852⟩,⟨⟨(R u96 Z1456 96),(R Z7720 u89 89),(R u96 Z1456 96),(R u96 Z1456 96)⟩,(R u112 Z2478 112),Z4743,(R (R Z6844 u55 55) u119 119)⟩,⟨(R (R Z1791 u3 3) u33 33),Z2950,Z5107,(R Z7097 u83 83)⟩⟩⟩,⟨⟨⟨⟨(R (R Z165 u2 2) u3 3),(R Z7181 u75 75),(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,(R Z1892 u33 33),Z3054,Z5174⟩,⟨⟨(R Z616 u75 75),(R (R Z7352 u75 75) u89 89),(R Z616 u75 75),(R Z616 u75 75)⟩,(R u9 Z2093 9),Z3455,Z5414⟩,⟨⟨(R (R (R Z1200 u83 83) u85 85) u119 119),(R (R (R Z7619 u55 55) u83 83) u119 119),(R (R (R Z1200 u83 83) u85 85) u119 119),(R (R (R Z1200 u83 83) u85 85) u119 119)⟩,Z2337,Z3760,Z6731⟩,⟨⟨Z1572,(R (R Z7850 u55 55) u119 119),Z1572,Z1572⟩,Z2659,Z4860,(R (R Z6921 u75 75) u89 89)⟩⟩,⟨⟨⟨Z309,(R Z7241 u89 89),Z309,Z309⟩,Z1951,Z3163,Z5250⟩,⟨⟨Z721,(R Z7377 u75 75),Z721,Z721⟩,Z2159,Z3505,Z5586⟩,⟨⟨(R u9 Z1266 9),(R (R (R Z7656 u55 55) u85 85) u119 119),(R u9 Z1266 9),(R u9 Z1266 9)⟩,(R u112 Z2386 112),Z3829,(R Z6770 u75 75)⟩,⟨(R u96 Z1608 96),Z2734,Z4940,(R Z6989 u89 89)⟩⟩,⟨⟨⟨Z403,(R (R Z7311 u75 75) u82 82),Z403,Z403⟩,Z1988,(R Z3262 u119 119),Z5302⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),(R Z7443 u89 89),(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,Z2218,Z3616,Z5770⟩,⟨⟨Z1380,(R (R (R Z7708 u55 55) u89 89) u119 119),Z1380,Z1380⟩,(R u112 Z2432 112),Z3879,(R Z6815 u83 83)⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z2879,Z5065,Z7051⟩⟩,⟨⟨⟨Z472,(R (R Z7335 u75 75) u85 85),Z472,Z472⟩,Z2030,Z3357,Z5376⟩,⟨⟨(R (R Z1039 u82 82) u83 83),(R (R Z7573 u83 83) u85 85),(R (R Z1039 u82 82) u83 83),(R (R Z1039 u82 82) u83 83)⟩,(R u112 Z2279 112),Z3663,(R Z5965 u75 75)⟩,⟨⟨Z1484,(R (R (R Z7729 u55 55) u89 89) u119 119),Z1484,Z1484⟩,(R u49 Z2499 49),Z4752,(R (R Z6878 u55 55) u119 119)⟩,⟨Z1820,Z2984,Z5128,(R Z7121 u89 89)⟩⟩⟩,⟨⟨⟨⟨(R Z193 u66 66),(R Z7187 u75 75),(R Z193 u66 66),(R Z193 u66 66)⟩,Z1899,Z3101,Z5182⟩,⟨⟨(R u9 Z637 9),(R (R (R Z7358 u55 55) u75 75) u119 119),(R u9 Z637 9),(R u9 Z637 9)⟩,Z2110,Z3462,Z5543⟩,⟨⟨(R u32 Z1210 32),(R Z7630 u83 83),(R u32 Z1210 32),(R u32 Z1210 32)⟩,Z2341,Z3764,Z6742⟩,⟨(R u32 Z1577 32),(R Z2677 u114 114),Z4866,(R Z6926 u75 75)⟩⟩,⟨⟨⟨(R (R Z323 u3 3) u5 5),(R Z7245 u89 89),(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,Z1958,Z3182,Z5270⟩,⟨⟨Z765,(R Z7381 u75 75),Z765,Z765⟩,Z2167,Z3519,Z5686⟩,⟨⟨Z1312,(R Z7686 u85 85),Z1312,Z1312⟩,(R u48 Z2403 48),Z3847,(R Z6774 u75 75)⟩,⟨(R u32 Z1638 32),Z2754,Z5014,Z6994⟩⟩,⟨⟨⟨(R u9 (R u1 Z411 1) 9),(R (R Z7317 u75 75) u82 82),(R u9 (R u1 Z411 1) 9),(R u9 (R u1 Z411 1) 9)⟩,Z2004,(R u112 (R u96 Z3300 96) 112),Z5328⟩,⟨⟨(R (R Z960 u3 3) u17 17),(R (R (R (R Z7508 u55 55) u82 82) u85 85) u119 119),(R (R Z960 u3 3) u17 17),(R (R Z960 u3 3) u17 17)⟩,(R Z2237 u75 75),Z3635,Z5784⟩,⟨⟨(R u32 Z1418 32),(R Z7712 u89 89),(R u32 Z1418 32),(R u32 Z1418 32)⟩,(R u112 Z2437 112),Z3883,(R Z6831 u89 89)⟩,⟨(R (R Z1759 u97 97) u114 114),(R u49 Z2901 49),Z5072,(R Z7058 u75 75)⟩⟩,⟨⟨⟨(R (R Z509 u66 66) u73 73),(R (R (R (R Z7339 u55 55) u75 75) u85 85) u119 119),(R (R Z509 u66 66) u73 73),(R (R Z509 u66 66) u73 73)⟩,(R u48 Z2047 48),Z3380,Z5391⟩,⟨⟨Z1095,(R (R Z7582 u83 83) u89 89),Z1095,Z1095⟩,(R u112 Z2286 112),Z3680,(R Z6059 u89 89)⟩,⟨⟨Z1508,(R (R Z7744 u55 55) u119 119),Z1508,Z1508⟩,Z2575,Z4764,(R Z6890 u89 89)⟩,⟨Z1834,(R (R Z2997 u114 114) u121 121),Z5136,(R Z7127 u89 89)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u67 (R u65 Z118 65) 67),(R Z7173 u75 75),(R u67 (R u65 Z118 65) 67),(R u67 (R u65 Z118 65) 67)⟩,Z1850,Z3030,Z5153⟩,⟨⟨(R u9 Z524 9),(R (R Z7344 u75 75) u89 89),(R u9 Z524 9),(R u9 Z524 9)⟩,(R u112 Z2064 112),Z3395,Z5399⟩,⟨⟨Z1114,(R (R (R Z7593 u55 55) u83 83) u119 119),Z1114,Z1114⟩,Z2327,Z3716,(R (R (R Z6518 u55 55) u89 89) u119 119)⟩,⟨⟨(R u32 Z1531 32),(R (R Z7793 u55 55) u119 119),(R u32 Z1531 32),(R u32 Z1531 32)⟩,(R u49 Z2590 49),Z4789,Z6898⟩⟩,⟨⟨⟨Z293,(R Z7218 u83 83),Z293,Z293⟩,Z1924,Z3133,Z5200⟩,⟨⟨(R (R Z666 u69 69) u73 73),(R Z7367 u75 75),(R (R Z666 u69 69) u73 73),(R (R Z666 u69 69) u73 73)⟩,Z2136,Z3489,Z5563⟩,⟨⟨(R u96 Z1238 96),(R (R Z7637 u85 85) u89 89),(R u96 Z1238 96),(R u96 Z1238 96)⟩,(R u48 Z2352 48),Z3773,(R Z6753 u89 89)⟩,⟨(R u32 Z1582 32),(R u49 Z2688 49),Z4904,(R Z6962 u83 83)⟩⟩,⟨⟨⟨(R u67 Z344 67),Z7280,(R u67 Z344 67),(R u67 Z344 67)⟩,Z1967,(R Z3235 u55 55),Z5290⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R (R (R Z7394 u55 55) u75 75) u119 119),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,Z2172,Z3575,Z5703⟩,⟨⟨Z1352,(R Z7697 u89 89),Z1352,Z1352⟩,(R u48 Z2409 48),Z3866,Z6787⟩,⟨(R u96 Z1644 96),(R Z2783 u114 114),Z5032,(R Z7037 u75 75)⟩⟩,⟨⟨⟨(R u9 (R u1 Z421 1) 9),(R (R Z7324 u75 75) u83 83),(R u9 (R u1 Z421 1) 9),(R u9 (R u1 Z421 1) 9)⟩,Z2018,Z3322,Z5339⟩,⟨⟨Z993,(R (R (R Z7542 u55 55) u82 82) u119 119),Z993,Z993⟩,(R u48 Z2249 48),Z3644,Z5841⟩,⟨⟨(R u96 Z1450 96),(R Z7717 u89 89),(R u96 Z1450 96),(R u96 Z1450 96)⟩,(R u112 Z2473 112),Z4734,(R Z6836 u89 89)⟩,⟨Z1770,(R u49 Z2911 49),Z5082,(R Z7071 u89 89)⟩⟩⟩,⟨⟨⟨⟨Z158,(R Z7178 u75 75),Z158,Z158⟩,Z1863,(R Z3047 u121 121),Z5168⟩,⟨⟨Z567,(R (R Z7348 u75 75) u89 89),Z567,Z567⟩,(R u112 Z2071 112),Z3439,Z5406⟩,⟨⟨(R (R Z1143 u82 82) u85 85),(R Z7604 u83 83),(R (R Z1143 u82 82) u85 85),(R (R Z1143 u82 82) u85 85)⟩,Z2333,Z3756,(R Z6718 u83 83)⟩,⟨⟨(R u96 Z1547 96),Z7817,(R u96 Z1547 96),(R u96 Z1547 96)⟩,(R u113 Z2615 113),Z4816,(R (R Z6918 u75 75) u82 82)⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),(R Z7230 u85 85),(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,Z1932,(R Z3153 u121 121),Z5225⟩,⟨⟨Z697,(R (R (R Z7373 u55 55) u75 75) u119 119),Z697,Z697⟩,Z2150,Z3498,Z5571⟩,⟨⟨(R u9 Z1257 9),(R (R Z7641 u85 85) u89 89),(R u9 Z1257 9),(R u9 Z1257 9)⟩,(R u112 Z2375 112),Z3823,(R (R Z6767 u75 75) u85 85)⟩,⟨(R u96 Z1602 96),(R u113 Z2712 113),Z4921,(R Z6985 u89 89)⟩⟩,⟨⟨⟨Z378,(R (R (R Z7307 u75 75) u82 82) u83 83),Z378,Z378⟩,Z1977,Z3253,Z5296⟩,⟨⟨(R u112 (R u96 Z822 96) 112),(R Z7439 u89 89),(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,Z2209,Z3613,Z5764⟩,⟨⟨Z1371,(R Z7705 u89 89),Z1371,Z1371⟩,(R u112 Z2429 112),Z3875,(R Z6809 u83 83)⟩,⟨(R u96 Z1652 96),(R Z2865 u55 55),Z5043,Z7046⟩⟩,⟨⟨⟨Z459,(R (R (R Z7332 u75 75) u85 85) u89 89),Z459,Z459⟩,(R Z2027 u119 119),Z3337,Z5361⟩,⟨⟨(R (R Z1036 u82 82) u83 83),(R Z7566 u82 82),(R (R Z1036 u82 82) u83 83),(R (R Z1036 u82 82) u83 83)⟩,(R u112 Z2273 112),Z3658,Z5858⟩,⟨⟨(R u96 Z1457 96),(R (R (R Z7723 u55 55) u89 89) u119 119),(R u96 Z1457 96),(R u96 Z1457 96)⟩,(R u112 Z2481 112),Z4744,Z6863⟩,⟨(R Z1812 u97 97),Z2956,Z5108,(R (R (R Z7103 u55 55) u83 83) u119 119)⟩⟩⟩,⟨⟨⟨⟨(R u67 Z172 67),(R Z7182 u75 75),(R u67 Z172 67),(R u67 Z172 67)⟩,(R (R Z1894 u5 5) u33 33),Z3080,Z5177⟩,⟨⟨Z617,(R Z7353 u75 75),Z617,Z617⟩,(R u9 Z2099 9),Z3456,Z5417⟩,⟨⟨Z1201,(R (R (R Z7627 u55 55) u83 83) u119 119),Z1201,Z1201⟩,Z2338,Z3761,(R Z6732 u75 75)⟩,⟨⟨(R u32 Z1573 32),(R (R Z7851 u55 55) u119 119),(R u32 Z1573 32),(R u32 Z1573 32)⟩,Z2662,Z4861,(R Z6923 u75 75)⟩⟩,⟨⟨⟨Z310,(R Z7242 u89 89),Z310,Z310⟩,Z1953,Z3168,Z5251⟩,⟨⟨Z724,(R Z7378 u75 75),Z724,Z724⟩,Z2164,Z3506,Z5670⟩,⟨⟨(R u9 Z1270 9),(R Z7667 u85 85),(R u9 Z1270 9),(R u9 Z1270 9)⟩,(R u112 Z2387 112),Z3830,(R Z6771 u75 75)⟩,⟨(R u32 Z1630 32),Z2742,Z4946,(R Z6990 u89 89)⟩⟩,⟨⟨⟨Z404,(R (R Z7312 u75 75) u82 82),Z404,Z404⟩,Z1990,(R u48 (R u32 Z3274 32) 48),Z5308⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),(R (R Z7464 u55 55) u119 119),(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,Z2226,Z3619,Z5772⟩,⟨⟨Z1385,(R Z7709 u89 89),Z1385,Z1385⟩,(R u112 Z2433 112),Z3880,(R (R Z6818 u85 85) u89 89)⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),(R Z2891 u119 119),Z5066,(R (R Z7055 u75 75) u83 83)⟩⟩,⟨⟨⟨Z475,(R (R Z7336 u75 75) u85 85),Z475,Z475⟩,(R u48 Z2035 48),Z3359,Z5378⟩,⟨⟨(R (R Z1065 u5 5) u17 17),(R (R (R (R Z7574 u55 55) u83 83) u85 85) u119 119),(R (R Z1065 u5 5) u17 17),(R (R Z1065 u5 5) u17 17)⟩,(R u112 Z2280 112),Z3665,(R Z5967 u75 75)⟩,⟨⟨Z1486,(R Z7730 u89 89),Z1486,Z1486⟩,(R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50),Z4758,(R (R Z6879 u55 55) u119 119)⟩,⟨Z1821,(R (R Z2993 u114 114) u121 121),Z5131,(R Z7122 u89 89)⟩⟩⟩,⟨⟨⟨⟨Z247,(R Z7191 u89 89),Z247,Z247⟩,(R (R Z1919 u69 69) u97 97),Z3103,Z5188⟩,⟨⟨Z647,(R Z7360 u75 75),Z647,Z647⟩,(R (R Z2130 u97 97) u121 121),Z3463,Z5544⟩,⟨⟨(R u32 Z1218 32),(R (R Z7633 u85 85) u89 89),(R u32 Z1218 32),(R u32 Z1218 32)⟩,Z2343,Z3765,(R (R Z6744 u55 55) u119 119)⟩,⟨(R u32 Z1578 32),(R Z2678 u114 114),Z4881,(R Z6927 u75 75)⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u5 5),(R Z7246 u89 89),(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,Z1959,Z3184,Z5271⟩,⟨⟨(R Z773 u75 75),(R (R (R Z7384 u55 55) u75 75) u119 119),(R Z773 u75 75),(R Z773 u75 75)⟩,Z2168,Z3521,Z5687⟩,⟨⟨Z1315,(R Z7689 u89 89),Z1315,Z1315⟩,(R u48 Z2405 48),Z3849,(R (R (R Z6775 u55 55) u75 75) u119 119)⟩,⟨(R u32 Z1639 32),(R Z2757 u50 50),Z5015,Z6996⟩⟩,⟨⟨⟨(R u9 (R u1 Z414 1) 9),(R (R Z7318 u75 75) u82 82),(R u9 (R u1 Z414 1) 9),(R u9 (R u1 Z414 1) 9)⟩,Z2007,(R u112 (R u96 Z3309 96) 112),Z5332⟩,⟨⟨(R (R Z962 u3 3) u17 17),(R (R Z7514 u82 82) u89 89),(R (R Z962 u3 3) u17 17),(R (R Z962 u3 3) u17 17)⟩,(R Z2240 u75 75),Z3637,Z5819⟩,⟨⟨(R u32 Z1424 32),(R Z7713 u89 89),(R u32 Z1424 32),(R u32 Z1424 32)⟩,(R u48 Z2460 48),Z3884,(R Z6832 u89 89)⟩,⟨(R (R (R Z1761 u66 66) u97 97) u114 114),(R u49 Z2902 49),Z5076,(R Z7060 u75 75)⟩⟩,⟨⟨⟨(R (R Z510 u66 66) u73 73),(R (R Z7340 u75 75) u85 85),(R (R Z510 u66 66) u73 73),(R (R Z510 u66 66) u73 73)⟩,(R u48 Z2048 48),Z3384,Z5393⟩,⟨⟨Z1096,(R (R (R (R Z7584 u55 55) u83 83) u89 89) u119 119),Z1096,Z1096⟩,(R u112 Z2287 112),Z3684,(R Z6257 u75 75)⟩,⟨⟨(R (R Z1513 u85 85) u89 89),Z7773,(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,(R u49 Z2577 49),Z4768,Z6894⟩,⟨Z1843,Z2999,Z5137,(R (R Z7133 u55 55) u119 119)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u67 (R u65 Z127 65) 67),(R (R Z7174 u75 75) u82 82),(R u67 (R u65 Z127 65) 67),(R u67 (R u65 Z127 65) 67)⟩,Z1852,Z3033,Z5155⟩,⟨⟨(R u9 Z528 9),(R (R Z7345 u75 75) u89 89),(R u9 Z528 9),(R u9 Z528 9)⟩,(R u112 Z2065 112),Z3397,Z5401⟩,⟨⟨Z1137,(R Z7598 u83 83),Z1137,Z1137⟩,Z2328,Z3719,(R (R (R Z6520 u55 55) u89 89) u119 119)⟩,⟨⟨(R u32 Z1532 32),(R (R Z7799 u55 55) u119 119),(R u32 Z1532 32),(R u32 Z1532 32)⟩,(R u49 Z2591 49),Z4791,Z6899⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),(R (R (R Z7223 u55 55) u83 83) u119 119),(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,Z1927,Z3145,Z5201⟩,⟨⟨(R (R Z669 u69 69) u73 73),(R Z7369 u75 75),(R (R Z669 u69 69) u73 73),(R (R Z669 u69 69) u73 73)⟩,Z2144,Z3491,Z5564⟩,⟨⟨(R u96 Z1241 96),(R (R Z7638 u85 85) u89 89),(R u96 Z1241 96),(R u96 Z1241 96)⟩,(R u48 Z2360 48),Z3774,(R (R Z6760 u55 55) u119 119)⟩,⟨(R u96 Z1599 96),(R u49 Z2698 49),Z4909,(R Z6966 u83 83)⟩⟩,⟨⟨⟨(R Z350 u69 69),Z7281,(R Z350 u69 69),(R Z350 u69 69)⟩,Z1969,(R Z3236 u55 55),Z5291⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R Z7396 u75 75),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,Z2182,Z3579,Z5704⟩,⟨⟨(R (R Z1354 u82 82) u89 89),(R Z7700 u89 89),(R (R Z1354 u82 82) u89 89),(R (R Z1354 u82 82) u89 89)⟩,(R u48 Z2410 48),Z3868,Z6792⟩,⟨(R u96 Z1645 96),(R Z2785 u114 114),Z5036,(R Z7040 u83 83)⟩⟩,⟨⟨⟨(R u9 (R u1 Z423 1) 9),(R (R Z7325 u75 75) u83 83),(R u9 (R u1 Z423 1) 9),(R u9 (R u1 Z423 1) 9)⟩,Z2021,Z3326,Z5353⟩,⟨⟨Z999,(R (R (R Z7548 u55 55) u82 82) u119 119),Z999,Z999⟩,(R u48 Z2253 48),Z3645,Z5848⟩,⟨⟨(R u96 Z1451 96),(R Z7718 u89 89),(R u96 Z1451 96),(R u96 Z1451 96)⟩,(R u112 Z2474 112),Z4737,(R Z6837 u89 89)⟩,⟨(R (R Z1788 u3 3) u33 33),(R u49 Z2913 49),Z5086,(R (R Z7084 u82 82) u89 89)⟩⟩⟩,⟨⟨⟨⟨Z160,(R Z7179 u75 75),Z160,Z160⟩,Z1865,(R Z3049 u121 121),Z5170⟩,⟨⟨Z591,(R (R (R (R Z7349 u55 55) u75 75) u89 89) u119 119),Z591,Z591⟩,(R u112 Z2073 112),Z3451,Z5407⟩,⟨⟨Z1160,(R (R (R Z7608 u55 55) u83 83) u119 119),Z1160,Z1160⟩,Z2334,Z3758,(R Z6720 u89 89)⟩,⟨⟨(R u96 Z1556 96),(R (R Z7839 u55 55) u119 119),(R u96 Z1556 96),(R u96 Z1556 96)⟩,Z2628,Z4824,(R (R Z6919 u75 75) u83 83)⟩⟩,⟨⟨⟨Z300,(R Z7238 u89 89),Z300,Z300⟩,Z1933,(R Z3156 u121 121),Z5233⟩,⟨⟨Z702,(R Z7375 u75 75),Z702,Z702⟩,Z2153,Z3500,Z5575⟩,⟨⟨(R u9 Z1260 9),(R (R Z7642 u85 85) u89 89),(R u9 Z1260 9),(R u9 Z1260 9)⟩,(R u112 Z2376 112),Z3826,(R (R Z6768 u75 75) u89 89)⟩,⟨(R u96 Z1605 96),(R u113 Z2713 113),Z4923,(R Z6987 u89 89)⟩⟩,⟨⟨⟨Z383,(R (R (R Z7309 u75 75) u82 82) u89 89),Z383,Z383⟩,Z1978,Z3260,Z5299⟩,⟨⟨(R u112 (R u96 Z823 96) 112),(R (R (R Z7440 u55 55) u89 89) u119 119),(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,Z2214,Z3614,Z5766⟩,⟨⟨Z1374,(R Z7706 u89 89),Z1374,Z1374⟩,(R u112 Z2430 112),Z3877,(R Z6812 u83 83)⟩,⟨(R u96 Z1658 96),Z2866,Z5052,(R (R Z7049 u55 55) u119 119)⟩⟩,⟨⟨⟨(R u9 Z465 9),(R (R Z7333 u75 75) u85 85),(R u9 Z465 9),(R u9 Z465 9)⟩,(R Z2028 u119 119),Z3339,Z5362⟩,⟨⟨(R (R Z1037 u82 82) u83 83),(R (R Z7568 u83 83) u85 85),(R (R Z1037 u82 82) u83 83),(R (R Z1037 u82 82) u83 83)⟩,(R u112 Z2274 112),Z3660,Z5862⟩,⟨⟨(R u96 Z1458 96),(R (R (R Z7727 u55 55) u89 89) u119 119),(R u96 Z1458 96),(R u96 Z1458 96)⟩,(R u112 Z2487 112),Z4745,(R (R Z6865 u55 55) u119 119)⟩,⟨Z1818,Z2965,Z5109,(R (R (R Z7114 u55 55) u85 85) u119 119)⟩⟩⟩,⟨⟨⟨⟨(R u67 Z175 67),(R (R (R Z7184 u55 55) u75 75) u119 119),(R u67 Z175 67),(R u67 Z175 67)⟩,(R (R Z1896 u5 5) u33 33),Z3081,Z5179⟩,⟨⟨Z618,(R Z7355 u75 75),Z618,Z618⟩,(R u9 Z2102 9),Z3458,Z5525⟩,⟨⟨(R u32 Z1206 32),(R (R (R Z7628 u55 55) u83 83) u119 119),(R u32 Z1206 32),(R u32 Z1206 32)⟩,Z2339,Z3762,(R Z6737 u89 89)⟩,⟨⟨(R u32 Z1574 32),Z7852,(R u32 Z1574 32),(R u32 Z1574 32)⟩,Z2663,Z4862,(R Z6924 u75 75)⟩⟩,⟨⟨⟨Z320,(R Z7243 u89 89),Z320,Z320⟩,Z1954,Z3179,Z5256⟩,⟨⟨Z747,(R (R (R Z7379 u55 55) u75 75) u119 119),Z747,Z747⟩,Z2165,Z3515,Z5680⟩,⟨⟨(R u9 Z1273 9),(R (R (R Z7669 u55 55) u85 85) u119 119),(R u9 Z1273 9),(R u9 Z1273 9)⟩,(R u112 Z2389 112),Z3831,(R Z6772 u75 75)⟩,⟨(R u32 Z1635 32),Z2743,Z4971,(R Z6991 u89 89)⟩⟩,⟨⟨⟨Z405,(R (R Z7313 u75 75) u82 82),Z405,Z405⟩,(R Z2001 u55 55),(R u48 (R u32 Z3280 32) 48),Z5309⟩,⟨⟨Z941,(R (R Z7492 u82 82) u83 83),Z941,Z941⟩,Z2227,Z3620,Z5775⟩,⟨⟨(R (R (R Z1407 u75 75) u83 83) u89 89),(R Z7710 u89 89),(R (R (R Z1407 u75 75) u83 83) u89 89),(R (R (R Z1407 u75 75) u83 83) u89 89)⟩,(R u112 Z2434 112),Z3881,(R Z6823 u85 85)⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),(R u49 Z2895 49),Z5067,(R (R Z7056 u75 75) u85 85)⟩⟩,⟨⟨⟨(R (R Z506 u66 66) u73 73),(R (R Z7337 u75 75) u85 85),(R (R Z506 u66 66) u73 73),(R (R Z506 u66 66) u73 73)⟩,(R u48 Z2038 48),Z3372,Z5380⟩,⟨⟨(R (R Z1067 u5 5) u17 17),(R (R Z7579 u83 83) u89 89),(R (R Z1067 u5 5) u17 17),(R (R Z1067 u5 5) u17 17)⟩,(R u112 Z2281 112),Z3668,(R Z5977 u83 83)⟩,⟨⟨Z1489,(R Z7731 u89 89),Z1489,Z1489⟩,(R u113 Z2511 113),Z4760,Z6884⟩,⟨Z1822,(R (R Z2994 u114 114) u121 121),Z5132,(R (R (R Z7124 u55 55) u89 89) u119 119)⟩⟩⟩,⟨⟨⟨⟨(R (R Z270 u2 2) u5 5),(R (R Z7204 u82 82) u89 89),(R (R Z270 u2 2) u5 5),(R (R Z270 u2 2) u5 5)⟩,(R (R Z1920 u69 69) u97 97),Z3104,Z5189⟩,⟨⟨Z654,(R Z7362 u75 75),Z654,Z654⟩,(R (R (R Z2133 u73 73) u97 97) u121 121),Z3465,Z5547⟩,⟨⟨(R u32 Z1219 32),(R (R Z7634 u85 85) u89 89),(R u32 Z1219 32),(R u32 Z1219 32)⟩,Z2345,Z3767,Z6747⟩,⟨(R u32 Z1579 32),Z2681,Z4885,(R Z6929 u75 75)⟩⟩,⟨⟨⟨(R u67 Z331 67),Z7259,(R u67 Z331 67),(R u67 Z331 67)⟩,Z1960,Z3189,Z5273⟩,⟨⟨(R Z775 u75 75),(R Z7386 u75 75),(R Z775 u75 75),(R Z775 u75 75)⟩,Z2169,Z3524,Z5691⟩,⟨⟨Z1316,(R Z7690 u89 89),Z1316,Z1316⟩,(R u48 Z2406 48),Z3852,(R Z6776 u75 75)⟩,⟨(R u32 Z1640 32),(R Z2759 u50 50),Z5017,Z6998⟩⟩,⟨⟨⟨(R u9 (R u1 Z415 1) 9),(R (R (R Z7320 u75 75) u83 83) u85 85),(R u9 (R u1 Z415 1) 9),(R u9 (R u1 Z415 1) 9)⟩,Z2010,(R u112 (R u96 Z3310 96) 112),Z5333⟩,⟨⟨Z989,(R (R (R (R Z7518 u55 55) u82 82) u89 89) u119 119),Z989,Z989⟩,Z2242,Z3639,Z5833⟩,⟨⟨(R u32 Z1430 32),(R (R (R Z7714 u55 55) u89 89) u119 119),(R u32 Z1430 32),(R u32 Z1430 32)⟩,(R u48 Z2469 48),Z3885,(R Z6833 u89 89)⟩,⟨(R (R (R Z1762 u66 66) u97 97) u114 114),(R u49 Z2904 49),Z5078,(R Z7061 u75 75)⟩⟩,⟨⟨⟨Z518,(R (R Z7341 u75 75) u85 85),Z518,Z518⟩,(R u48 Z2050 48),Z3385,Z5395⟩,⟨⟨Z1100,(R Z7588 u83 83),Z1100,Z1100⟩,Z2295,Z3704,(R Z6259 u75 75)⟩,⟨⟨(R (R Z1514 u85 85) u89 89),(R (R Z7778 u55 55) u119 119),(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,(R u49 Z2578 49),Z4774,Z6895⟩,⟨Z1845,Z3018,Z5149,(R (R Z7154 u55 55) u119 119)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u67 Z139 67) u75 75) u83 83),(R (R Z7175 u75 75) u83 83),(R (R (R u67 Z139 67) u75 75) u83 83),(R (R (R u67 Z139 67) u75 75) u83 83)⟩,Z1859,Z3034,Z5156⟩,⟨⟨Z531,(R (R Z7346 u75 75) u89 89),Z531,Z531⟩,(R u112 Z2067 112),Z3399,Z5402⟩,⟨⟨Z1141,(R Z7599 u83 83),Z1141,Z1141⟩,Z2331,Z3733,Z6713⟩,⟨⟨(R u32 Z1535 32),(R (R Z7804 u55 55) u119 119),(R u32 Z1535 32),(R u32 Z1535 32)⟩,(R u113 Z2603 113),Z4793,(R Z6901 u75 75)⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),(R (R Z7227 u85 85) u89 89),(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,Z1930,Z3147,Z5202⟩,⟨⟨Z671,(R Z7370 u75 75),Z671,Z671⟩,Z2145,Z3495,Z5565⟩,⟨⟨(R u96 Z1242 96),(R (R (R (R Z7639 u55 55) u85 85) u89 89) u119 119),(R u96 Z1242 96),(R u96 Z1242 96)⟩,(R u48 Z2361 48),Z3810,(R (R Z6765 u75 75) u82 82)⟩,⟨(R u96 Z1600 96),(R u49 Z2699 49),Z4914,(R (R (R Z6967 u55 55) u83 83) u119 119)⟩⟩,⟨⟨⟨Z353,(R (R Z7289 u55 55) u119 119),Z353,Z353⟩,Z1970,Z3249,Z5292⟩,⟨⟨(R u112 (R u96 Z813 96) 112),(R Z7437 u89 89),(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,Z2188,Z3589,Z5707⟩,⟨⟨(R (R Z1355 u82 82) u89 89),(R (R (R Z7701 u55 55) u89 89) u119 119),(R (R Z1355 u82 82) u89 89),(R (R Z1355 u82 82) u89 89)⟩,(R u48 Z2411 48),Z3873,(R (R Z6807 u83 83) u89 89)⟩,⟨(R u96 Z1648 96),Z2840,Z5038,(R Z7042 u89 89)⟩⟩,⟨⟨⟨(R u9 (R u1 Z424 1) 9),(R (R Z7326 u75 75) u83 83),(R u9 (R u1 Z424 1) 9),(R u9 (R u1 Z424 1) 9)⟩,Z2025,Z3328,Z5356⟩,⟨⟨Z1005,(R (R (R Z7553 u55 55) u82 82) u119 119),Z1005,Z1005⟩,(R u48 Z2255 48),Z3649,Z5849⟩,⟨⟨(R u96 Z1452 96),(R (R (R Z7719 u55 55) u89 89) u119 119),(R u96 Z1452 96),(R u96 Z1452 96)⟩,(R u112 Z2477 112),Z4741,(R Z6838 u89 89)⟩,⟨(R (R Z1789 u3 3) u33 33),Z2946,Z5087,(R (R (R Z7091 u55 55) u82 82) u119 119)⟩⟩⟩,⟨⟨⟨⟨Z161,(R Z7180 u75 75),Z161,Z161⟩,Z1871,(R Z3051 u121 121),Z5172⟩,⟨⟨(R Z614 u75 75),(R (R Z7351 u75 75) u89 89),(R Z614 u75 75),(R Z614 u75 75)⟩,Z2083,Z3452,Z5413⟩,⟨⟨(R (R (R Z1197 u83 83) u85 85) u119 119),(R (R (R Z7614 u55 55) u83 83) u119 119),(R (R (R Z1197 u83 83) u85 85) u119 119),(R (R (R Z1197 u83 83) u85 85) u119 119)⟩,Z2335,Z3759,(R (R Z6727 u55 55) u119 119)⟩,⟨⟨(R u96 Z1559 96),Z7842,(R u96 Z1559 96),(R u96 Z1559 96)⟩,Z2647,Z4847,(R (R Z6920 u75 75) u85 85)⟩⟩,⟨⟨⟨Z308,(R Z7240 u89 89),Z308,Z308⟩,Z1943,Z3158,Z5248⟩,⟨⟨Z715,(R Z7376 u75 75),Z715,Z715⟩,Z2156,Z3501,Z5582⟩,⟨⟨(R u9 Z1264 9),(R Z7653 u85 85),(R u9 Z1264 9),(R u9 Z1264 9)⟩,(R u112 Z2385 112),Z3827,(R Z6769 u75 75)⟩,⟨(R u96 Z1607 96),(R u113 Z2724 113),Z4929,(R (R (R Z6988 u55 55) u89 89) u119 119)⟩⟩,⟨⟨⟨Z392,(R (R Z7310 u75 75) u82 82),Z392,Z392⟩,Z1984,(R Z3261 u119 119),Z5301⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),(R Z7442 u89 89),(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,Z2217,Z3615,Z5768⟩,⟨⟨Z1375,(R Z7707 u89 89),Z1375,Z1375⟩,(R u112 Z2431 112),Z3878,(R (R (R Z6814 u55 55) u83 83) u119 119)⟩,⟨Z1712,Z2878,Z5061,Z7050⟩⟩,⟨⟨⟨(R u9 Z469 9),(R (R Z7334 u75 75) u85 85),(R u9 Z469 9),(R u9 Z469 9)⟩,(R Z2029 u119 119),Z3351,Z5374⟩,⟨⟨(R (R Z1038 u82 82) u83 83),(R (R Z7569 u83 83) u85 85),(R (R Z1038 u82 82) u83 83),(R (R Z1038 u82 82) u83 83)⟩,(R u112 Z2275 112),Z3661,Z5871⟩,⟨⟨Z1466,(R (R (R Z7728 u55 55) u89 89) u119 119),Z1466,Z1466⟩,(R u49 Z2496 49),Z4749,(R (R Z6870 u55 55) u119 119)⟩,⟨Z1819,(R Z2971 u50 50),Z5113,(R Z7120 u89 89)⟩⟩⟩,⟨⟨⟨⟨(R u67 Z176 67),(R Z7186 u75 75),(R u67 Z176 67),(R u67 Z176 67)⟩,(R (R Z1897 u5 5) u33 33),Z3092,Z5181⟩,⟨⟨(R u9 Z624 9),(R Z7356 u75 75),(R u9 Z624 9),(R u9 Z624 9)⟩,(R Z2104 u33 33),Z3460,Z5530⟩,⟨⟨(R u32 Z1209 32),(R (R (R Z7629 u55 55) u83 83) u119 119),(R u32 Z1209 32),(R u32 Z1209 32)⟩,Z2340,Z3763,Z6741⟩,⟨(R u32 Z1575 32),(R Z2675 u114 114),Z4864,(R Z6925 u75 75)⟩⟩,⟨⟨⟨(R (R Z321 u3 3) u5 5),(R (R (R Z7244 u55 55) u89 89) u119 119),(R (R Z321 u3 3) u5 5),(R (R Z321 u3 3) u5 5)⟩,Z1955,Z3181,Z5269⟩,⟨⟨Z749,(R Z7380 u75 75),Z749,Z749⟩,Z2166,Z3517,Z5685⟩,⟨⟨Z1307,(R (R (R Z7683 u55 55) u85 85) u119 119),Z1307,Z1307⟩,Z2401,Z3832,(R Z6773 u75 75)⟩,⟨(R u32 Z1636 32),Z2744,Z5013,Z6992⟩⟩,⟨⟨⟨(R u9 (R u1 Z408 1) 9),(R (R (R (R Z7316 u55 55) u75 75) u82 82) u119 119),(R u9 (R u1 Z408 1) 9),(R u9 (R u1 Z408 1) 9)⟩,(R Z2002 u55 55),(R u48 (R u32 Z3284 32) 48),Z5312⟩,⟨⟨(R (R Z959 u3 3) u17 17),(R (R (R (R Z7497 u55 55) u82 82) u83 83) u119 119),(R (R Z959 u3 3) u17 17),(R (R Z959 u3 3) u17 17)⟩,Z2229,Z3632,Z5777⟩,⟨⟨(R (R Z1411 u75 75) u83 83),(R Z7711 u89 89),(R (R Z1411 u75 75) u83 83),(R (R Z1411 u75 75) u83 83)⟩,(R u112 Z2435 112),Z3882,(R Z6829 u89 89)⟩,⟨Z1749,(R u49 Z2898 49),Z5071,(R (R Z7057 u75 75) u89 89)⟩⟩,⟨⟨⟨(R (R Z507 u66 66) u73 73),(R (R Z7338 u75 75) u85 85),(R (R Z507 u66 66) u73 73),(R (R Z507 u66 66) u73 73)⟩,(R u48 Z2039 48),Z3378,Z5390⟩,⟨⟨(R (R Z1068 u5 5) u17 17),(R (R Z7580 u83 83) u89 89),(R (R Z1068 u5 5) u17 17),(R (R Z1068 u5 5) u17 17)⟩,(R u112 Z2285 112),Z3670,(R Z6057 u89 89)⟩,⟨⟨Z1502,(R Z7732 u89 89),Z1502,Z1502⟩,(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114) u121 121),Z4762,(R Z6885 u75 75)⟩,⟨Z1826,(R (R Z2996 u114 114) u121 121),Z5134,(R Z7125 u89 89)⟩⟩⟩,⟨⟨⟨⟨(R (R Z272 u2 2) u5 5),(R (R (R Z7211 u55 55) u82 82) u119 119),(R (R Z272 u2 2) u5 5),(R (R Z272 u2 2) u5 5)⟩,(R (R Z1922 u69 69) u97 97),Z3105,Z5192⟩,⟨⟨Z660,(R Z7363 u75 75),Z660,Z660⟩,(R (R (R Z2134 u73 73) u97 97) u121 121),Z3467,Z5549⟩,⟨⟨(R u32 Z1221 32),(R (R Z7635 u85 85) u89 89),(R u32 Z1221 32),(R u32 Z1221 32)⟩,(R u48 Z2349 48),Z3769,(R Z6748 u75 75)⟩,⟨(R u32 Z1580 32),(R u49 Z2686 49),Z4892,(R Z6935 u89 89)⟩⟩,⟨⟨⟨(R u67 Z333 67),(R (R Z7261 u55 55) u119 119),(R u67 Z333 67),(R u67 Z333 67)⟩,Z1962,Z3192,Z5275⟩,⟨⟨(R u48 (R u32 Z787 32) 48),(R (R (R Z7392 u55 55) u75 75) u119 119),(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,Z2170,Z3525,Z5692⟩,⟨⟨Z1325,(R Z7691 u89 89),Z1325,Z1325⟩,(R u48 Z2407 48),Z3854,(R Z6778 u75 75)⟩,⟨(R u32 Z1642 32),(R Z2781 u114 114),Z5019,Z6999⟩⟩,⟨⟨⟨(R u9 (R u1 Z417 1) 9),(R (R Z7322 u75 75) u83 83),(R u9 (R u1 Z417 1) 9),(R u9 (R u1 Z417 1) 9)⟩,Z2014,Z3318,Z5334⟩,⟨⟨Z990,(R (R (R Z7527 u55 55) u82 82) u119 119),Z990,Z990⟩,(R u48 Z2243 48),Z3641,Z5837⟩,⟨⟨(R u96 Z1440 96),(R Z7715 u89 89),(R u96 Z1440 96),(R u96 Z1440 96)⟩,(R u48 Z2471 48),Z3886,(R Z6834 u89 89)⟩,⟨(R (R (R Z1763 u66 66) u97 97) u114 114),(R u49 Z2908 49),Z5080,(R (R (R Z7064 u55 55) u75 75) u119 119)⟩⟩,⟨⟨⟨Z519,(R (R Z7342 u75 75) u85 85),Z519,Z519⟩,(R u112 Z2058 112),Z3388,Z5396⟩,⟨⟨Z1101,(R Z7590 u83 83),Z1101,Z1101⟩,Z2318,Z3713,(R (R (R Z6278 u55 55) u75 75) u119 119)⟩,⟨⟨(R u32 Z1521 32),(R (R Z7783 u55 55) u119 119),(R u32 Z1521 32),(R u32 Z1521 32)⟩,(R u49 Z2579 49),Z4777,Z6896⟩,⟨Z1846,Z3020,Z5150,(R (R Z7159 u55 55) u119 119)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p13837 ok13837)
