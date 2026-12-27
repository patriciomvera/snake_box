import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1_H2_R1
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
private def s35185 : Store4 := (node (node (node (node (node (node (lf 1351817) (lf 3440993) (lf 7231871359099246788634) (lf 1351817)) (node (lf 61027123585067) (lf 7822176177757792567324) (lf 61027123585067) (lf 61027123585067)) (node (lf 5167996997) (lf 7896026214343152943150) (lf 5167996997) (lf 5167996997)) (node (lf 139104127393965) (lf 17248878696) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 936845490254913672) (lf 7379382255796850196496) (lf 129753513033766) (lf 936845490254913672)) (node (lf 846777897163571364) (lf 8043744272225569259548) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 51132995625029) (lf 9371846809433940754486) (lf 51132995625029) (lf 51132995625029)) (node (lf 17114783927) (lf 8560036922513145774088) (lf 17114783927) (lf 17114783927))) (node (node (lf 6241361947) (lf 9297978747454954586128) (lf 13154238532) (lf 6241361947)) (node (lf 11584834534455803985946) (lf 8855364983772758523934) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 138003542139083) (lf 9372062998708729348180) (lf 138003542139083) (lf 138003542139083)) (node (lf 1056895) (lf 7453232281387094294542) (lf 1056895) (lf 1056895))) (node (node (lf 31338833174565) (lf 7895981166252251250712) (lf 31338833174565) (lf 31338833174565)) (node (lf 516145) (lf 7896161319033439420456) (lf 516145) (lf 516145)) (node (lf 729169) (lf 1157560354500165658) (lf 729169) (lf 729169)) (node (lf 3522857) (lf 945853783786012692) (lf 3522857) (lf 3522857)))) (node (node (node (lf 40134926016521) (lf 3211631) (lf 1126010967852400666) (lf 40134926016521)) (node (lf 3288719377) (lf 6715398554930970476572) (lf 3288719377) (lf 3288719377)) (node (lf 1695823) (lf 7822338317239982850094) (lf 1695823) (lf 1695823)) (node (lf 13503521126143666798638) (lf 1098993765584617505) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 5838725143) (lf 8043483056850111528976) (lf 7453286339975785627690) (lf 5838725143)) (node (lf 93696104730989123407855654) (lf 7600815249972386922526) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 990910679573217476) (lf 8043681238323460374586) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 9445854497302812360920) (lf 8560172030501967134728) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 86441664234464075638292494) (lf 9298086833846011674640) (lf 16778870858) (lf 86441664234464075638292494)) (node (lf 138001260044443) (lf 6641602578033813061672) (lf 138001260044443) (lf 138001260044443)) (node (lf 9224362949183415074970) (lf 1157532865501102088) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3514795) (lf 115458251046926) (lf 3514795) (lf 3514795))) (node (node (lf 128104984289445) (lf 8855256894083166552088) (lf 128104984289445) (lf 128104984289445)) (node (lf 2105533) (lf 7527055302971760164908) (lf 2105533) (lf 2105533)) (node (lf 1777825) (lf 882796795087323174) (lf 1777825) (lf 1777825)) (node (lf 3359031) (lf 945866977925742612) (lf 3359031) (lf 3359031)))) (node (node (node (lf 5167751197) (lf 3211639) (lf 9002893903664964468772) (lf 5167751197)) (node (lf 16174686377) (lf 7822239228152575868956) (lf 16174686377) (lf 16174686377)) (node (lf 7583965263) (lf 8855419035764380090414) (lf 7583965263) (lf 7583965263)) (node (lf 2007157) (lf 639585915219591176) (lf 2007157) (lf 2007157))) (node (node (lf 84628054252200188107194376) (lf 7527028265980833103888) (lf 7748542331546732412970) (lf 84628054252200188107194376)) (node (lf 7010591510958326464662) (lf 9297942726354516951070) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1108007568621101206) (lf 9371873840927309676616) (lf 1108007568621101206) (lf 1108007568621101206)) (node (lf 68727329366077) (lf 9002956938666584981512) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 270367) (lf 7822122132363240767512) (lf 16375513198) (lf 270367)) (node (lf 8389107741) (lf 7379508369780556333096) (lf 8389107741) (lf 8389107741)) (node (lf 16980353237) (lf 141298653020180) (lf 16980353237) (lf 16980353237)) (node (lf 3178773) (lf 882787994900283412) (lf 3178773) (lf 3178773))) (node (node (lf 1342130966965370923) (lf 8855392002071987912728) (lf 1342130966965370923) (lf 1342130966965370923)) (node (lf 14295867589) (lf 8043618180232095678508) (lf 14295867589) (lf 14295867589)) (node (lf 1621357445551554600) (lf 141298653577258) (lf 1621357445551554600) (lf 1621357445551554600)) (node (lf 3260741) (lf 84672461881366) (lf 3260741) (lf 3260741)))) (node (node (node (lf 95668115996815) (lf 3441021) (lf 765703203500408870) (lf 95668115996815)) (node (lf 33538661834773) (lf 7822320292945868685340) (lf 33538661834773) (lf 33538661834773)) (node (lf 16174948497) (lf 7822338320538517733428) (lf 16174948497) (lf 16174948497)) (node (lf 1135043461982617780) (lf 1107960283042840584) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 10404369013426501156891) (lf 7379481334988652527632) (lf 129754318340146) (lf 10404369013426501156891)) (node (lf 12416639157) (lf 7600896314765679738910) (lf 12416639157) (lf 12416639157)) (node (lf 14564384921) (lf 8855392031758801862734) (lf 14564384921) (lf 14564384921)) (node (lf 9445872513899808129212) (lf 5682272792713718054926) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 12148088997) (lf 6420223625954293252120) (lf 12148088997) (lf 12148088997)) (node (lf 4228309023) (lf 7822320299542938452008) (lf 4228309023) (lf 4228309023)) (node (lf 14967070935) (lf 909809596758573078) (lf 14967070935) (lf 14967070935)) (node (lf 3440925) (lf 909818389160312852) (lf 3440925) (lf 3440925))) (node (node (lf 130304007577771) (lf 7526983236581629083676) (lf 130304007577771) (lf 130304007577771)) (node (lf 1044953874766045320) (lf 8043735273822407524396) (lf 1044953874766045320) (lf 1044953874766045320)) (node (lf 7449960523) (lf 17248583748) (lf 7449960523) (lf 7449960523)) (node (lf 3227987) (lf 111060741341206) (lf 3227987) (lf 3227987))))) (node (node (node (node (lf 122889) (lf 3539297) (lf 765696606430642202) (lf 122889)) (node (lf 97318524510375) (lf 9371702679952213475356) (lf 97318524510375) (lf 97318524510375)) (node (lf 114912724082885) (lf 8043618181331607306286) (lf 114912724082885) (lf 114912724082885)) (node (lf 138554371571884) (lf 16375619700) (lf 138554371571884) (lf 138554371571884))) (node (node (lf 46732801187861) (lf 7895891089861657165840) (lf 16778575910) (lf 46732801187861)) (node (lf 1098981675319574692) (lf 8855419025868775440412) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 64327135158293) (lf 8855364996966898057270) (lf 64327135158293) (lf 64327135158293)) (node (lf 2039929) (lf 1125991175434846216) (lf 2039929) (lf 2039929))) (node (node (lf 103364831715482) (lf 7600959357463881646096) (lf 1126010970670972996) (lf 103364831715482)) (node (lf 103916399583387) (lf 8043735266125826129950) (lf 103916399583387) (lf 103916399583387)) (node (lf 138003676356819) (lf 9372026971011221946454) (lf 138003676356819) (lf 138003676356819)) (node (lf 2105599) (lf 1125991175837499406) (lf 2105599) (lf 2105599))) (node (node (lf 57727649128485) (lf 7527055291976643887128) (lf 57727649128485) (lf 57727649128485)) (node (lf 1056825) (lf 9371900844932887904296) (lf 1056825) (lf 1056825)) (node (lf 106390194915959185433296928) (lf 882795691481792545) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3260715) (lf 137450899259412) (lf 3260715) (lf 3260715)))) (node (node (node (lf 13490069641) (lf 3375473) (lf 7231871364596804927524) (lf 13490069641)) (node (lf 7583703085) (lf 7895990175650529263644) (lf 7583703085) (lf 7583703085)) (node (lf 100949364644900102929465358) (lf 8855364992568851546158) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 62129722695761) (lf 137454524047464) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 118208171548823) (lf 6198817656675055681552) (lf 7453367404769078444074) (lf 118208171548823)) (node (lf 101717107957911) (lf 8855193846986918133790) (lf 101717107957911) (lf 101717107957911)) (node (lf 1098999269854716100) (lf 8043735281518988918842) (lf 1098999269854716100) (lf 1098999269854716100)) (node (lf 9445854496202495295672) (lf 111059801817096) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 122606218076311) (lf 9371900831738748370960) (lf 134154512400466) (lf 122606218076311)) (node (lf 9224227824150619963546) (lf 7822194198753371848744) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 8389369947) (lf 1157552656710696968) (lf 8389369947) (lf 8389369947)) (node (lf 3424519) (lf 134149948997646) (lf 3424519) (lf 3424519))) (node (node (lf 6789194545579406164104) (lf 7527172385566955733016) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1450145) (lf 6715425585324827770924) (lf 1450145) (lf 1450145)) (node (lf 2900074) (lf 141298385141798) (lf 2900074) (lf 2900074)) (node (lf 3359035) (lf 137452510068756) (lf 3359035) (lf 3359035)))) (node (node (node (lf 147339658756124) (lf 3375481) (lf 127554355527716) (lf 147339658756124)) (node (lf 1378133375436881971) (lf 9297978754052024352796) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 7583965257) (lf 9298276001523035996206) (lf 7583965257) (lf 7583965257)) (node (lf 68727329169461) (lf 639585921259388936) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 119309428007049) (lf 8855193839290336739344) (lf 9002956957358282653738) (lf 119309428007049)) (node (lf 9076653869361651826838) (lf 8043591150937750011934) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 5973401673) (lf 8855401035659521736776) (lf 5973401673) (lf 5973401673)) (node (lf 14020102025498824769596) (lf 1126034056388968456) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 1319071) (lf 9297861658262689251352) (lf 16779214964) (lf 1319071)) (node (lf 16980091067) (lf 7379517376979811090472) (lf 16980091067) (lf 16980091067)) (node (lf 16980353181) (lf 141300800765972) (lf 16980353181) (lf 16980353181)) (node (lf 3375385) (lf 10334978068) (lf 3375385) (lf 3375385))) (node (node (lf 11678351531) (lf 9371909843336049639448) (lf 11678351531) (lf 11678351531)) (node (lf 57729259970569) (lf 7896107278036934131756) (lf 57729259970569) (lf 57729259970569)) (node (lf 16175145129) (lf 17248436274) (lf 16175145129) (lf 16175145129)) (node (lf 3424585) (lf 8560027923010472411158) (lf 3424585) (lf 3424585)))) (node (node (node (lf 113261375897743) (lf 3359103) (lf 97867675353126) (lf 113261375897743)) (node (lf 31339638464533) (lf 9298059818845317169180) (lf 31339638464533) (lf 31339638464533)) (node (lf 185823237144659) (lf 8855392017465150701620) (lf 185823237144659) (lf 185823237144659)) (node (lf 66528440148023) (lf 7231817306008113594376) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 120407194837147) (lf 8855220860888101011472) (lf 16778674226) (lf 120407194837147)) (node (lf 12416622761) (lf 8855274911780210950174) (lf 12416622761) (lf 12416622761)) (node (lf 16711885001) (lf 9371909873022863589454) (lf 16711885001) (lf 16711885001)) (node (lf 69826975227967) (lf 82472901722126) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 30239724216359) (lf 7379454317788934766616) (lf 30239724216359) (lf 30239724216359)) (node (lf 8523341855) (lf 9371846801737359360040) (lf 8523341855) (lf 8523341855)) (node (lf 14967038159) (lf 1062938032812687382) (lf 14967038159) (lf 14967038159)) (node (lf 3490079) (lf 1098969576328445972) (lf 3490079) (lf 3490079))) (node (node (lf 130304007577765) (lf 8043492070646436053020) (lf 130304007577765) (lf 130304007577765)) (node (lf 1486246156383649867) (lf 9372026947921477763116) (lf 1486246156383649867) (lf 1486246156383649867)) (node (lf 68727060930667) (lf 107759522054177) (lf 68727060930667) (lf 68727060930667)) (node (lf 3391829) (lf 10067230742) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 319503) (lf 3260771) (lf 111061009776666) (lf 319503)) (node (lf 96218744414351) (lf 7379472334386467536924) (lf 96218744414351) (lf 96218744414351)) (node (lf 130306960629963) (lf 7527172397661583638574) (lf 130306960629963) (lf 130306960629963)) (node (lf 62129856929839) (lf 2048161) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 1243039680132513813) (lf 5829873768000938803216) (lf 1126010968657707046) (lf 1243039680132513813)) (node (lf 65424767508531) (lf 9298239962830412316700) (lf 65424767508531) (lf 65424767508531)) (node (lf 119311307530437) (lf 8855392018564662329398) (lf 119311307530437) (lf 119311307530437)) (node (lf 113643749955257345633878072) (lf 8707628889501600137224) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 1302559) (lf 8855337954478412857360) (lf 137452107710532) (lf 1302559)) (node (lf 105015911276699) (lf 8855419026968287068190) (lf 105015911276699) (lf 105015911276699)) (node (lf 138003676356763) (lf 9372063014101892137072) (lf 138003676356763) (lf 138003676356763)) (node (lf 3187075) (lf 765690009360875534) (lf 3187075) (lf 3187075))) (node (node (lf 89464347826477860678565896) (lf 8855220865286147522584) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 1564861) (lf 9371909852132142661672) (lf 1564861) (lf 1564861)) (node (lf 2105567) (lf 11006910500) (lf 2105567) (lf 2105567)) (node (lf 3162419) (lf 13556596756) (lf 3162419) (lf 3162419)))) (node (node (node (lf 92919001391241) (lf 3482023) (lf 747687705479266340) (lf 92919001391241)) (node (lf 11879702701) (lf 6862999529118679597084) (lf 11879702701) (lf 11879702701)) (node (lf 122059751022794) (lf 7896161322331974303790) (lf 122059751022794) (lf 122059751022794)) (node (lf 132507057856721) (lf 1157560360003092588) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 117658348617879) (lf 7895918111459421437968) (lf 111062083518506) (lf 117658348617879)) (node (lf 105015642841255) (lf 8043555122140730982430) (lf 105015642841255) (lf 105015642841255)) (node (lf 135804250415315) (lf 9371927876426256826426) (lf 135804250415315) (lf 135804250415315)) (node (lf 140204578660539) (lf 9127706632) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 122606218043535) (lf 9298275985030361579536) (lf 15570157672) (lf 122606218043535)) (node (lf 4094124077) (lf 7379481348182792060968) (lf 4094124077) (lf 4094124077)) (node (lf 6241820701) (lf 137449759113224) (lf 6241820701) (lf 6241820701)) (node (lf 3293453) (lf 909805197436993550) (lf 3293453) (lf 3293453))) (node (node (lf 8560118009301034123400) (lf 8855337958876459368472) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 1613893) (lf 8855247897879028072492) (lf 1613893) (lf 1613893)) (node (lf 16510681254) (lf 11408850977) (lf 16510681254) (lf 16510681254)) (node (lf 3408193) (lf 1098993765584617492) (lf 3408193) (lf 3408193)))) (node (node (node (lf 43432789811215) (lf 3473785) (lf 135250937036836) (lf 43432789811215)) (node (lf 102816619602099) (lf 7822257242551085383708) (lf 102816619602099) (lf 102816619602099)) (node (lf 14027448521) (lf 7527091336166825705524) (lf 14027448521) (lf 14027448521)) (node (lf 139104933028053) (lf 765686706262409224) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 972878685320454280) (lf 6641602564839673528336) (lf 137450362880042) (lf 972878685320454280)) (node (lf 3825655833) (lf 7600878300367170224158) (lf 3825655833) (lf 3825655833)) (node (lf 8120901717) (lf 9372026963314640552008) (lf 8120901717) (lf 8120901717)) (node (lf 139105067245789) (lf 801718802353127438) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 1351717) (lf 6862900447727854010392) (lf 1098989367538335818) (lf 1351717)) (node (lf 12684992669) (lf 8855256902879259574312) (lf 12684992669) (lf 12684992669)) (node (lf 8523604059) (lf 134148203487252) (lf 8523604059) (lf 8523604059)) (node (lf 3490073) (lf 945846087204503572) (lf 3490073) (lf 3490073))) (node (node (lf 3020251173) (lf 9372080980121890029592) (lf 3020251173) (lf 3020251173)) (node (lf 128107132035269) (lf 8043699245025388494892) (lf 128107132035269) (lf 128107132035269)) (node (lf 136905372803273) (lf 1157554858552557618) (lf 136905372803273) (lf 136905372803273)) (node (lf 3162443) (lf 8560054944608236683286) (lf 3162443) (lf 3162443)))) (node (node (node (lf 44531361898505) (lf 3539327) (lf 7453367402570055188518) (lf 44531361898505)) (node (lf 93091568025198314593222676) (lf 7896134290838605381660) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 119861130461395) (lf 9372026952319524274228) (lf 119861130461395) (lf 119861130461395)) (node (lf 1684415537855774774) (lf 6567779555349635563528) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 119857371906203) (lf 7379508356586416799760) (lf 9003056040948131495986) (lf 119857371906203)) (node (lf 16711622825) (lf 7600959365160463040542) (lf 16711622825) (lf 16711622825)) (node (lf 51133398278219) (lf 9298276019115222040654) (lf 51133398278219) (lf 51133398278219)) (node (lf 115457138711701987074490430) (lf 6272586617472006963214) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 1324087980348211239) (lf 8855193843688383250456) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 17114325179) (lf 8043699242826365239336) (lf 17114325179) (lf 17114325179)) (node (lf 14966972575) (lf 1157560354231730198) (lf 14966972575) (lf 14966972575)) (node (lf 3227941) (lf 11408850964) (lf 3227941) (lf 3227941))) (node (node (lf 1062946280693907620) (lf 9371657643955939688476) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 119860593524939) (lf 7527082325669036064814) (lf 119860593524939) (lf 119860593524939)) (node (lf 68727060930605) (lf 13556596769) (lf 68727060930605) (lf 68727060930605)) (node (lf 3539285) (lf 1126010967583965206) (lf 3539285) (lf 3539285))))) (node (node (node (node (lf 1677860873) (lf 3178861) (lf 10335666202) (lf 1677860873)) (node (lf 855780697969082510) (lf 8043555121041219354652) (lf 855780697969082510) (lf 855780697969082510)) (node (lf 1062963875027697860) (lf 8855337970971087274030) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 69826438324303) (lf 141300801060938) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 47830836387863) (lf 6862891436130552741904) (lf 1098969576329035814) (lf 47830836387863)) (node (lf 65424633258023) (lf 6715371534432717832222) (lf 65424633258023) (lf 65424633258023)) (node (lf 134704470319301) (lf 9298239977124063477814) (lf 134704470319301) (lf 134704470319301)) (node (lf 136905641238745) (lf 9002812823478508863496) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 34636696870927) (lf 7822347307946563190800) (lf 129755928952906) (lf 34636696870927)) (node (lf 138001528610971) (lf 9298239963929923944478) (lf 138001528610971) (lf 138001528610971)) (node (lf 138003407790235) (lf 134151224172660) (lf 138003407790235) (lf 138003407790235)) (node (lf 3350935) (lf 107761669537806) (lf 3350935) (lf 3350935))) (node (node (lf 128104447402149) (lf 7527091320773662916632) (lf 128104447402149) (lf 128104447402149)) (node (lf 2105535) (lf 9372062974519473537064) (lf 2105535) (lf 2105535)) (node (lf 2105565) (lf 141298250924068) (lf 2105565) (lf 2105565)) (node (lf 3309875) (lf 901140) (lf 3309875) (lf 3309875)))) (node (node (node (lf 900812294652559497) (lf 3277173) (lf 97867541135396) (lf 900812294652559497)) (node (lf 11879686313) (lf 7822230220953321111580) (lf 11879686313) (lf 11879686313)) (node (lf 122059683872910) (lf 8855401021365870575662) (lf 122059683872910) (lf 122059683872910)) (node (lf 1153054011597586608) (lf 16778535022) (lf 1153054011597586608) (lf 1153054011597586608))) (node (node (lf 1253401) (lf 6420223621556246741008) (lf 11409408042) (lf 1253401)) (node (lf 135801968418983) (lf 7822203200455068467230) (lf 135801968418983) (lf 135801968418983)) (node (lf 1108007568621101266) (lf 7822347338732888768584) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 138555311210682) (lf 7748542312855034740744) (lf 138555311210682) (lf 138555311210682))) (node (node (lf 8191210140627843104918) (lf 6346382606463792283672) (lf 15838593132) (lf 8191210140627843104918)) (node (lf 4094074909) (lf 8855220874082240544808) (lf 4094074909) (lf 4094074909)) (node (lf 14832853197) (lf 17248141326) (lf 14832853197) (lf 14832853197)) (node (lf 3440913) (lf 137448483831822) (lf 3440913) (lf 3440913))) (node (node (lf 58827831877675) (lf 7822347312344609701912) (lf 58827831877675) (lf 58827831877675)) (node (lf 178126521466949) (lf 7527091331768779194412) (lf 178126521466949) (lf 178126521466949)) (node (lf 62129453998121) (lf 1157536166317735978) (lf 62129453998121) (lf 62129453998121)) (node (lf 3522881) (lf 134148204118036) (lf 3522881) (lf 3522881)))) (node (node (node (lf 96217938927759) (lf 3219847) (lf 7231889380094826070054) (lf 96217938927759)) (node (lf 12483723443) (lf 9150422815860589019164) (lf 12483723443) (lf 12483723443)) (node (lf 16174948557) (lf 9371765743541136310324) (lf 16174948557) (lf 16174948557)) (node (lf 138555110105300) (lf 945830694041583624) (lf 138555110105300) (lf 138555110105300))) (node (node (lf 50031738724379) (lf 7822194185559232315408) (lf 1126007670928080946) (lf 50031738724379)) (node (lf 8120639541) (lf 8855256897381701435422) (lf 8120639541) (lf 8120639541)) (node (lf 8120901657) (lf 9298276018015710412876) (lf 8120901657) (lf 8120901657)) (node (lf 139104664527069) (lf 1044913185855012878) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 160532187643941) (lf 8043492068447412797464) (lf 1062964968163213394) (lf 160532187643941)) (node (lf 4228341807) (lf 7379535391378320605224) (lf 4228341807) (lf 4228341807)) (node (lf 6376054815) (lf 1157516373765963798) (lf 6376054815) (lf 6376054815)) (node (lf 3277083) (lf 1098968476816801812) (lf 3277083) (lf 3277083))) (node (node (lf 4094009381) (lf 6641539521041959993372) (lf 4094009381) (lf 4094009381)) (node (lf 1044953874766045380) (lf 7896134299634698403884) (lf 1044953874766045380) (lf 1044953874766045380)) (node (lf 1117024664621220008) (lf 141304022843442) (lf 1117024664621220008) (lf 1117024664621220008)) (node (lf 3342667) (lf 107762206408726) (lf 3342667) (lf 3342667)))) (node (node (node (lf 114908697059465) (lf 6346364587667236257808) (lf 1126007670122774566) (lf 114908697059465)) (node (lf 134702859460787) (lf 7896161312436369653788) (lf 134702859460787) (lf 134702859460787)) (node (lf 14631485651) (lf 7822320307239519846454) (lf 14631485651) (lf 14631485651)) (node (lf 16712130775) (lf 6567788562548890320904) (lf 16712130775) (lf 16712130775))) (node (node (lf 1286173) (lf 9371756716550672252944) (lf 111063828348996) (lf 1286173)) (node (lf 33539064487979) (lf 7600977379558972555294) (lf 33539064487979) (lf 33539064487979)) (node (lf 12765570287955624935450) (lf 9371909876321398472788) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 9445881521099733975230) (lf 6272631653468280750094) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 12282355879) (lf 6715389545532692463640) (lf 12282355879) (lf 12282355879)) (node (lf 12819226783) (lf 8855364989270316662824) (lf 12819226783) (lf 12819226783)) (node (lf 778321) (lf 10335821850) (lf 778321) (lf 778321)) (node (lf 3211559) (lf 1098971775351734292) (lf 3211559) (lf 3211559))) (node (node (lf 1433647) (lf 6862945485923151052828) (lf 1433647) (lf 1433647)) (node (lf 1679437) (lf 7379517380278345973806) (lf 1679437) (lf 1679437)) (node (lf 13429788191944845393964) (lf 14093533217) (lf 13429788191944845393964) (lf 13429788191944845393964)) (node (lf 3473755) (lf 1126015365630541846) (lf 3473755) (lf 3473755)))))) (node (node (node (node (node (lf 1613961) (lf 3473761) (lf 91269800181786) (lf 1613961)) (node (lf 61026049810447) (lf 7895963154052764991516) (lf 61026049810447) (lf 61026049810447)) (node (lf 7315497035) (lf 8855256906177794457646) (lf 7315497035) (lf 7315497035)) (node (lf 138554573168844) (lf 17248911468) (lf 138554573168844) (lf 138554573168844))) (node (node (lf 29139004497941) (lf 7526956208386795044880) (lf 11140972582) (lf 29139004497941)) (node (lf 9002857885867424759972) (lf 8855401011470265925660) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 51132995624981) (lf 7822338321638029361206) (lf 51132995624981) (lf 51132995624981)) (node (lf 140204310192311) (lf 8707610875103090622472) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 4093878293) (lf 9371765723749927010320) (lf 134153572876356) (lf 4093878293)) (node (lf 103916399648939) (lf 9150512888952648220702) (lf 103916399648939) (lf 103916399648939)) (node (lf 121510733373595) (lf 9372081013107238862932) (lf 121510733373595) (lf 121510733373595)) (node (lf 1056893) (lf 7748380186566983991310) (lf 1056893) (lf 1056893))) (node (node (lf 22542605918217) (lf 9371720692151699734552) (lf 22542605918217) (lf 22542605918217)) (node (lf 516129) (lf 8043735271623384268840) (lf 516129) (lf 516129)) (node (lf 1056857) (lf 141304022646810) (lf 1056857) (lf 1056857)) (node (lf 3162411) (lf 1044932977064558612) (lf 3162411) (lf 3162411)))) (node (node (node (lf 40134926082057) (lf 3244399) (lf 1126029659550351386) (lf 40134926082057)) (node (lf 7583703087) (lf 6862972507520915324956) (lf 7583703087) (lf 7583703087)) (node (lf 61028331806795) (lf 9371864819434403758126) (lf 61028331806795) (lf 61028331806795)) (node (lf 13503584176538449985582) (lf 1157554862176436328) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 47832447049751) (lf 8855139796094808195088) (lf 801734199542693930) (lf 47832447049751)) (node (lf 93696104730989123407855638) (lf 7822176178857304195102) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1098999269854716114) (lf 8043699252721969889338) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 9445854497302812360888) (lf 8707745983091911983112) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 86441664369572614550765582) (lf 7896161305839299887120) (lf 127557442535506) (lf 86441664369572614550765582)) (node (lf 7010609527555859234970) (lf 6715389554328785485864) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 9224371956382669815962) (lf 10805641224) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3547567) (lf 127552879132686) (lf 3547567) (lf 3547567))) (node (node (lf 128105521160357) (lf 9297978751853001097240) (lf 128105521160357) (lf 128105521160357)) (node (lf 1515697) (lf 7600842279266732589100) (lf 1515697) (lf 1515697)) (node (lf 2105553) (lf 11141390374) (lf 2105553) (lf 2105553)) (node (lf 3424567) (lf 1044946171204288532) (lf 3424567) (lf 3424567)))) (node (node (node (lf 147337511141392) (lf 3252619) (lf 1126007669988556836) (lf 147337511141392)) (node (lf 16174686353) (lf 7896026204447548293148) (lf 16174686353) (lf 16174686353)) (node (lf 5436465169) (lf 9150666020136072118318) (lf 5436465169) (lf 5436465169)) (node (lf 68727597867093) (lf 6051171642093026263048) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 101715094462601) (lf 7600815242275805528080) (lf 8707773023381373927466) (lf 101715094462601)) (node (lf 9076653869361651925158) (lf 9371729702649489375262) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1108007568553951382) (lf 7896161336625625464904) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 68727329235005) (lf 1126029658342391816) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 270365) (lf 7895909108658213191704) (lf 16509747310) (lf 270365)) (node (lf 12685107381) (lf 7527082322370501181480) (lf 12685107381) (lf 12685107381)) (node (lf 14832803997) (lf 107756703195156) (lf 14832803997) (lf 14832803997)) (node (lf 3277077) (lf 10066509844) (lf 3277077) (lf 3277077))) (node (node (lf 102816082665643) (lf 9298113859841822457880) (lf 102816082665643) (lf 102816082665643)) (node (lf 116561924391109) (lf 7527172396562072010796) (lf 116561924391109) (lf 116561924391109)) (node (lf 1621361843598065704) (lf 1157559256062263338) (lf 1621361843598065704) (lf 1621361843598065704)) (node (lf 3293509) (lf 7748326147769501958166) (lf 3293509) (lf 3293509)))) (node (node (node (lf 113260302041231) (lf 3473789) (lf 9002776811174164250662) (lf 113260302041231)) (node (lf 29140480991253) (lf 7896107269240841109532) (lf 29140480991253) (lf 29140480991253)) (node (lf 8855378520966094717072) (lf 8043699249423435006004) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 2023543) (lf 5682272789415183171592) (lf 2023543) (lf 2023543))) (node (node (lf 1270064576834273307) (lf 7527055287578597376016) (lf 11946278962) (lf 1270064576834273307)) (node (lf 12416639145) (lf 7822257243650597011486) (lf 12416639145) (lf 12416639145)) (node (lf 14564368585) (lf 8855401038958056620110) (lf 14564368585) (lf 14564368585)) (node (lf 9445872510601273245884) (lf 6272568603073497448462) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 12148121765) (lf 6641584554839210524696) (lf 12148121765) (lf 12148121765)) (node (lf 8523341879) (lf 7896107275837910876200) (lf 8523341879) (lf 8523341879)) (node (lf 14967070927) (lf 1157536164975558678) (lf 14967070927) (lf 14967070927)) (node (lf 3490077) (lf 945847186716147732) (lf 3490077) (lf 3490077))) (node (node (lf 103915460059301) (lf 7600770212876601507868) (lf 103915460059301) (lf 103915460059301)) (node (lf 8560262142083443753096) (lf 9371900847131911159852) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 7449960491) (lf 1157536168062566468) (lf 7449960491) (lf 7449960491)) (node (lf 3277139) (lf 115458787917846) (lf 3277139) (lf 3277139))))) (node (node (node (node (lf 188425) (lf 3162467) (lf 97866870046746) (lf 188425)) (node (lf 97318524510351) (lf 6420241642551826022428) (lf 97318524510351) (lf 97318524510351)) (node (lf 130306155323595) (lf 8855274920576303972398) (lf 130306155323595) (lf 130306155323595)) (node (lf 1135039063399170220) (lf 17248977012) (lf 1135039063399170220) (lf 1135039063399170220))) (node (node (lf 1243022086335823893) (lf 8855121781696298680336) (lf 909818391576526886) (lf 1243022086335823893)) (node (lf 1098981675520925860) (lf 9150566931048665137180) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 64327135043605) (lf 9150512902146787754038) (lf 64327135043605) (lf 64327135043605)) (node (lf 66528440393833) (lf 7231889363602151653384) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 120957017759898) (lf 7822320286348798918672) (lf 1126015368717549636) (lf 120957017759898)) (node (lf 138001394393259) (lf 8855392005370522796062) (lf 138001394393259) (lf 138001394393259)) (node (lf 122610245066907) (lf 9372062999808240975958) (lf 122610245066907) (lf 122610245066907)) (node (lf 2105597) (lf 7231889366900686536718) (lf 2105597) (lf 2105597))) (node (node (lf 57727112224777) (lf 7600842268271616311320) (lf 57727112224777) (lf 57727112224777)) (node (lf 401441) (lf 8855401018067335692328) (lf 401441) (lf 401441)) (node (lf 1827037) (lf 1157532867380150308) (lf 1827037) (lf 1827037)) (node (lf 3309867) (lf 13153894420) (lf 3309867) (lf 3309867)))) (node (node (node (lf 11342651529) (lf 3408241) (lf 91270471270436) (lf 11342651529)) (node (lf 3288670225) (lf 8043564128240474112028) (lf 3288670225) (lf 3288670225)) (node (lf 12322920488879407095822) (lf 9150512897748741242926) (lf 12322920488879407095822) (lf 12322920488879407095822)) (node (lf 111225898279995991998988336) (lf 141304023285864) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 118209782161559) (lf 6862900443329807499280) (lf 7748515309948968140842) (lf 118209782161559)) (node (lf 135802102669491) (lf 9297915704756752678942) (lf 135802102669491) (lf 135802102669491)) (node (lf 1761367) (lf 8855419042361449857082) (lf 1761367) (lf 1761367)) (node (lf 140204713140443) (lf 115457848393736) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 105014032031887) (lf 9298122862643030704144) (lf 135254024044626) (lf 105014032031887)) (node (lf 9224218816401005428890) (lf 7895981175048344272936) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 6241869853) (lf 1157554855733985288) (lf 6241869853) (lf 6241869853)) (node (lf 3178765) (lf 135249460641806) (lf 3178765) (lf 3178765))) (node (node (lf 8560118009301034123428) (lf 7600959361861928157208) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 2105521) (lf 7379508371979579588652) (lf 2105521) (lf 2105521)) (node (lf 2023657) (lf 1157559255793827878) (lf 2023657) (lf 2023657)) (node (lf 3522875) (lf 1044950569250865172) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1171471) (lf 3408249) (lf 129753378816036) (lf 1171471)) (node (lf 168228903354419) (lf 9371765730346996776988) (lf 168228903354419) (lf 168228903354419)) (node (lf 5436416017) (lf 9372062977818008420398) (lf 5436416017) (lf 5436416017)) (node (lf 1675407239156768820) (lf 675614712372822024) (lf 1675407239156768820) (lf 1675407239156768820))) (node (node (lf 828750302635278472) (lf 9297915697060171284496) (lf 1062942977930657834) (lf 828750302635278472)) (node (lf 9076653868811560468630) (lf 9371756724247253647390) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8120901719) (lf 9150548940839411433544) (lf 8120901719) (lf 8120901719)) (node (lf 14020102025498287898684) (lf 738668406630416398) (lf 14020102025498287898684) (lf 14020102025498287898684))) (node (node (lf 1319069) (lf 6198817661073102192664) (lf 16779231350) (lf 1319069)) (node (lf 12685058221) (lf 7527091329569755938856) (lf 12685058221) (lf 12685058221)) (node (lf 1826911) (lf 115454224113684) (lf 1826911) (lf 1826911)) (node (lf 3408153) (lf 747687700647411732) (lf 3408153) (lf 3408153))) (node (node (lf 12483657899) (lf 9298140881439586730008) (lf 12483657899) (lf 12483657899)) (node (lf 12101460473106039078920) (lf 9371846803936382615596) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 16712016073) (lf 1157536166854606898) (lf 16712016073) (lf 16712016073)) (node (lf 3457353) (lf 91269531746326) (lf 3457353) (lf 3457353)))) (node (node (node (lf 1187857) (lf 3383707) (lf 7453286337776762372134) (lf 1187857)) (node (lf 33538661720085) (lf 8043699236229295472668) (lf 33538661720085) (lf 33538661720085)) (node (lf 185823505580115) (lf 9150539922645040398388) (lf 185823505580115) (lf 185823505580115)) (node (lf 69826975031351) (lf 84671522357256) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 120409073885339) (lf 9297942718657935556624) (lf 8707773027779420438578) (lf 120409073885339)) (node (lf 12416622745) (lf 9150422816960100646942) (lf 12416622745) (lf 12416622745)) (node (lf 16711884953) (lf 9150666037728258162766) (lf 16711884953) (lf 16711884953)) (node (lf 14093889002893308969022) (lf 7748308128972945932302) (lf 14093889002893308969022) (lf 14093889002893308969022))) (node (node (lf 3154452519) (lf 7527028270378879615000) (lf 3154452519) (lf 3154452519)) (node (lf 12819325111) (lf 7600977385056530694184) (lf 12819325111) (lf 12819325111)) (node (lf 17114587351) (lf 88520753266710) (lf 17114587351) (lf 17114587351)) (node (lf 3522847) (lf 137450093854740) (lf 3522847) (lf 3522847))) (node (node (lf 130304812884133) (lf 8855148809891132719132) (lf 130304812884133) (lf 130304812884133)) (node (lf 1486246157188956235) (lf 9298276000423524368428) (lf 1486246157188956235) (lf 1486246157188956235)) (node (lf 62129722712141) (lf 141300398407748) (lf 62129722712141) (lf 62129722712141)) (node (lf 3424597) (lf 134150485868566) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 319511) (lf 3309923) (lf 115459056353306) (lf 319511)) (node (lf 105015105904783) (lf 7527046286976412385308) (lf 105015105904783) (lf 105015105904783)) (node (lf 130306155323589) (lf 7600959373956556062766) (lf 130306155323589) (lf 130306155323589)) (node (lf 69826572574799) (lf 2105594) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 1237015) (lf 6198808649475800924176) (lf 945847188595556390) (lf 1237015)) (node (lf 34638307680295) (lf 9372026939125384740892) (lf 34638307680295) (lf 34638307680295)) (node (lf 134704738771155) (lf 9298113876334496874550) (lf 134704738771155) (lf 134704738771155)) (node (lf 136905775554793) (lf 7231925392399170682888) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 17044242358287) (lf 9298059812248247402512) (lf 1126034060415500356) (lf 17044242358287)) (node (lf 138001528610995) (lf 9150566932148176764958) (lf 138001528610995) (lf 138001528610995)) (node (lf 138003407855819) (lf 9372081028500401651824) (lf 138003407855819) (lf 138003407855819)) (node (lf 3252619) (lf 9002776797980024717326) (lf 3252619) (lf 3252619))) (node (node (lf 97318121824421) (lf 6715425574329711493144) (lf 97318121824421) (lf 97318121824421)) (node (lf 1564857) (lf 9150666016837537234984) (lf 1564857) (lf 1564857)) (node (lf 1826977) (lf 17248321572) (lf 1826977) (lf 1826977)) (node (lf 3195187) (lf 14093533204) (lf 3195187) (lf 3195187)))) (node (node (node (lf 110511187435657) (lf 3506545) (lf 9002758795676143108132) (lf 110511187435657)) (node (lf 11879702697) (lf 7379508363183486566428) (lf 11879702697) (lf 11879702697)) (node (lf 999913480378728590) (lf 8855392014166615818286) (lf 999913480378728590) (lf 999913480378728590)) (node (lf 132507057856689) (lf 137454792482924) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 117659959230615) (lf 8043492064049366286352) (lf 115460130095146) (lf 117659959230615)) (node (lf 105015642841239) (lf 6862972508620426952734) (lf 105015642841239) (lf 105015642841239)) (node (lf 119311441748119) (lf 7600977402648716738632) (lf 119311441748119) (lf 119311441748119)) (node (lf 139654890217690) (lf 134149546344456) (lf 139654890217690) (lf 139654890217690))) (node (node (lf 122608365592719) (lf 9372062961325334003728) (lf 134155988795496) (lf 122608365592719)) (node (lf 4094124061) (lf 7527055300772736909352) (lf 4094124061) (lf 4094124061)) (node (lf 8389369933) (lf 9529729038) (lf 8389369933) (lf 8389369933)) (node (lf 3326221) (lf 1126010967047094286) (lf 3326221) (lf 3326221))) (node (node (lf 8560118009301034107016) (lf 9298059816646293913624) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 46734412161093) (lf 9297969755648862617644) (lf 46734412161093) (lf 46734412161093)) (node (lf 1908841) (lf 11409825834) (lf 1908841) (lf 1908841)) (node (lf 3440961) (lf 127550731649044) (lf 3440961) (lf 3440961)))) (node (node (node (lf 43433863553039) (lf 3506553) (lf 16778559524) (lf 43433863553039)) (node (lf 102266796671155) (lf 7896044218846057807900) (lf 102266796671155) (lf 102266796671155)) (node (lf 16174948559) (lf 7822239241346715402292) (lf 16174948559) (lf 16174948559)) (node (lf 139104933028021) (lf 801715503818244104) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 1269787) (lf 6715389541134645952528) (lf 1126034058670669866) (lf 1269787)) (node (lf 8120639543) (lf 7822239229252087496734) (lf 8120639543) (lf 8120639543)) (node (lf 5973385241) (lf 9372062992111659581512) (lf 5973385241) (lf 5973385241)) (node (lf 139105067245757) (lf 9529622542) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 29140078370853) (lf 7379409281792660979736) (lf 137452510363722) (lf 29140078370853)) (node (lf 16980091053) (lf 9150404808059149271080) (lf 16980091053) (lf 16980091053)) (node (lf 6376087583) (lf 141303619682324) (lf 6376087583) (lf 6376087583)) (node (lf 3522841) (lf 1044925280483049492) (lf 3522841) (lf 3522841))) (node (node (lf 59926403964965) (lf 6198817663272125448220) (lf 59926403964965) (lf 59926403964965)) (node (lf 128107668906181) (lf 8855355984270085161004) (lf 128107668906181) (lf 128107668906181)) (node (lf 136905372803241) (lf 141299190448178) (lf 136905372803241) (lf 136905372803241)) (node (lf 3244363) (lf 765694407407386646) (lf 3244363) (lf 3244363)))) (node (node (node (lf 3288473609) (lf 5756068777307456864272) (lf 7748515307749944885286) (lf 3288473609)) (node (lf 101716973740197) (lf 8043708243428550230044) (lf 101716973740197) (lf 101716973740197)) (node (lf 119861130461395) (lf 9372062981116543303732) (lf 119861130461395) (lf 119861130461395)) (node (lf 17114800375) (lf 90169080578056) (lf 17114800375) (lf 17114800375))) (node (node (lf 981886983952629915) (lf 7527082309176361648144) (lf 9003074055346641010738) (lf 981886983952629915)) (node (lf 16711622809) (lf 7822320294045380313118) (lf 16711622809) (lf 16711622809)) (node (lf 52232909905995) (lf 9372062995410194464846) (lf 52232909905995) (lf 52232909905995)) (node (lf 140204578889951) (lf 84671925010446) (lf 140204578889951) (lf 140204578889951))) (node (node (lf 100617059377319) (lf 9297915701458217795608) (lf 100617059377319) (lf 100617059377319)) (node (lf 12819292335) (lf 9371864816135868874792) (lf 12819292335) (lf 12819292335)) (node (lf 17114587295) (lf 137449759227926) (lf 17114587295) (lf 17114587295)) (node (lf 3260709) (lf 909820588183601172) (lf 3260709) (lf 3260709))) (node (node (lf 1062952877965025450) (lf 6346436651858344083484) (lf 1062952877965025450) (lf 1062952877965025450)) (node (lf 13826097355) (lf 7822230230848925761582) (lf 13826097355) (lf 13826097355)) (node (lf 62129722466349) (lf 13557309514) (lf 62129722466349) (lf 62129722466349)) (node (lf 3359063) (lf 8560235088593331830806) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 4899151881) (lf 3244397) (lf 134150754304026) (lf 4899151881)) (node (lf 855780697969049742) (lf 9297933718055750565916) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 1062970472298815690) (lf 9150485876150976970798) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 69826438324271) (lf 1157559258209747018) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 5838675991) (lf 7379400270195359711248) (lf 1107976775717994534) (lf 5838675991)) (node (lf 65424633258007) (lf 6862945487022662680606) (lf 65424633258007) (lf 65424633258007)) (node (lf 134704738771141) (lf 9372026953419035902006) (lf 134704738771141) (lf 134704738771141)) (node (lf 136905641238713) (lf 107761266884616) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 52228882915343) (lf 7896134284241535614992) (lf 13556891722) (lf 52228882915343)) (node (lf 102816351084699) (lf 9372026940224896368670) (lf 102816351084699) (lf 102816351084699)) (node (lf 8191345281055680184474) (lf 16778535041) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3416479) (lf 7453367389375915655182) (lf 3416479) (lf 3416479))) (node (node (lf 97318121824393) (lf 7600878297068635340824) (lf 97318121824393) (lf 97318121824393)) (node (lf 1548473) (lf 9372080988917983051816) (lf 1548473) (lf 1548473)) (node (lf 1810593) (lf 1157559255659610148) (lf 1810593) (lf 1810593)) (node (lf 3326259) (lf 16375513108) (lf 3326259) (lf 3326259)))) (node (node (node (lf 3020136465) (lf 3309941) (lf 107763145932836) (lf 3020136465)) (node (lf 11879686289) (lf 8043591149838238384156) (lf 11879686289) (lf 11879686289)) (node (lf 1712209) (lf 9150548926545760272430) (lf 1712209) (lf 1712209)) (node (lf 1153054011597390000) (lf 1157560360539963508) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 13745439023113) (lf 6641584550441164013584) (lf 134151828045866) (lf 13745439023113)) (node (lf 135801968418967) (lf 7895990176750040891422) (lf 135801968418967) (lf 135801968418967)) (node (lf 999917878962176150) (lf 8855365006862502707272) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 139654822838458) (lf 8707773004689676255240) (lf 139654822838458) (lf 139654822838458))) (node (node (lf 8191210140627843104910) (lf 6715317487938654404632) (lf 134156257230956) (lf 8191210140627843104910)) (node (lf 8389107765) (lf 9150368779262130241576) (lf 8389107765) (lf 8389107765)) (node (lf 16980353243) (lf 909805195020738574) (lf 16980353243) (lf 16980353243)) (node (lf 3457297) (lf 738672804676943892) (lf 3457297) (lf 3457297))) (node (node (lf 1342104577880981547) (lf 7896134288639582126104) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 117111747322053) (lf 7822239236948668891180) (lf 117111747322053) (lf 117111747322053)) (node (lf 66527500509225) (lf 1157540564364312618) (lf 66527500509225) (lf 66527500509225)) (node (lf 3547567) (lf 16778117140) (lf 3547567) (lf 3547567)))) (node (node (node (lf 113810124972175) (lf 3375485) (lf 93469628776486) (lf 113810124972175)) (node (lf 12483739827) (lf 9297996768450533867548) (lf 12483739827) (lf 12483739827)) (node (lf 14027432081) (lf 8043618184630142189620) (lf 14027432081) (lf 14027432081)) (node (lf 138555110105268) (lf 1044909887320129544) (lf 138555110105268) (lf 138555110105268))) (node (node (lf 50031738740763) (lf 7895981161854204739600) (lf 111062620389426) (lf 50031738740763)) (node (lf 3825541145) (lf 9297978755151535980574) (lf 3825541145) (lf 3825541145)) (node (lf 14564384981) (lf 9372062994310682837068) (lf 14564384981) (lf 14564384981)) (node (lf 139104664527037) (lf 78072707710990) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 160532187676709) (lf 9297870665461944008728) (lf 1099005860212752488) (lf 160532187676709)) (node (lf 4228341791) (lf 8043618178033072422952) (lf 4228341791) (lf 4228341791)) (node (lf 8523604047) (lf 1157522970835828758) (lf 8523604047) (lf 8523604047)) (node (lf 3293467) (lf 765703198936973332) (lf 3293467) (lf 3293467))) (node (node (lf 7315234853) (lf 6715326497336932417564) (lf 7315234853) (lf 7315234853)) (node (lf 972891882211803272) (lf 8855364991469339918380) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 7449976939) (lf 13153894433) (lf 7449976939) (lf 7449976939)) (node (lf 3359055) (lf 7748515298953851863062) (lf 3359055) (lf 3359055)))) (node (node (node (lf 792721505079378056) (lf 6420151563962208682000) (lf 111061815083046) (lf 792721505079378056)) (node (lf 134702322573477) (lf 8043735265026314502172) (lf 134702322573477) (lf 134702322573477)) (node (lf 1744981) (lf 8855337975369133785142) (lf 1744981) (lf 1744981)) (node (lf 16712130743) (lf 7231871349203642138632) (lf 16712130743) (lf 16712130743))) (node (node (lf 1946378261) (lf 7379517363785671557136) (lf 115461874925636) (lf 1946378261)) (node (lf 33539064487963) (lf 8043699237328807100446) (lf 33539064487963) (lf 33539064487963)) (node (lf 121510733439179) (lf 9150666041026793046100) (lf 121510733439179) (lf 121510733439179)) (node (lf 1153061709118423230) (lf 90169483231246) (lf 1153061709118423230) (lf 1153061709118423230))) (node (node (lf 100067236446375) (lf 7379472332187444281368) (lf 100067236446375) (lf 100067236446375)) (node (lf 17114325167) (lf 9150512894450206359592) (lf 17114325167) (lf 17114325167)) (node (lf 778273) (lf 1157552657918656538) (lf 778273) (lf 778273)) (node (lf 3408169) (lf 882803388063301652) (lf 3408169) (lf 3408169))) (node (node (lf 61026184060971) (lf 7379454319987958022172) (lf 61026184060971) (lf 61026184060971)) (node (lf 44535388921925) (lf 7527091332868290822190) (lf 44535388921925) (lf 44535388921925)) (node (lf 139104396091597) (lf 14094180434) (lf 139104396091597) (lf 139104396091597)) (node (lf 3318163) (lf 137449020702742) (lf 3318163) (lf 3318163)))))) (node (node (node (node (node (lf 1613989) (lf 3490145) (lf 747682207921127450) (lf 1613989)) (node (lf 61026049777679) (lf 8043537106642709839900) (lf 61026049777679) (lf 61026049777679)) (node (lf 5436448837) (lf 9150404811357684154414) (lf 5436448837) (lf 5436448837)) (node (lf 138554573168812) (lf 1319022) (lf 138554573168812) (lf 138554573168812))) (node (node (lf 46731190542357) (lf 7600743184681767469072) (lf 134151559610406) (lf 46731190542357)) (node (lf 1098981675520925874) (lf 9298122869240100470812) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 64327135158341) (lf 9371864823832450269238) (lf 64327135158341) (lf 64327135158341)) (node (lf 16577650871) (lf 747672312316477448) (lf 16577650871) (lf 16577650871))) (node (node (lf 85837127663781805736280084) (lf 7822257235954015617040) (lf 135253084520516) (lf 85837127663781805736280084)) (node (lf 103916399648923) (lf 9371873817837565493278) (lf 103916399648923) (lf 103916399648923)) (node (lf 138003542139035) (lf 9150666042126304673878) (lf 138003542139035) (lf 138003542139035)) (node (lf 1056889) (lf 747675610851360782) (lf 1056889) (lf 1056889))) (node (node (lf 57727112241189) (lf 6715398552731947221016) (lf 57727112241189) (lf 57727112241189)) (node (lf 499761) (lf 8855392010868080934952) (lf 499761) (lf 499761)) (node (lf 1056849) (lf 747687700647411745) (lf 1056849) (lf 1056849)) (node (lf 3195179) (lf 1062947375842476052) (lf 3195179) (lf 3195179)))) (node (node (node (lf 10268844169) (lf 3285391) (lf 137449289138202) (lf 10268844169)) (node (lf 3288703017) (lf 7600842270470639566876) (lf 3288703017) (lf 3288703017)) (node (lf 61029271330891) (lf 7822347324439237607470) (lf 61029271330891) (lf 61029271330891)) (node (lf 1974385) (lf 141302814326888) (lf 1974385) (lf 1974385))) (node (node (lf 5838921751) (lf 9297861653864642740240) (lf 1125997774786412586) (lf 5838921751)) (node (lf 93696104730989123407757334) (lf 7895963155152276619294) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1098997070630109380) (lf 8855364999165921312826) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 9445854497302812229816) (lf 882780301137838088) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 87421577519247) (lf 8855391997673941401616) (lf 129756465823826) (lf 87421577519247)) (node (lf 9224227824150620029098) (lf 7379472340983537303592) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 6241869909) (lf 17248092168) (lf 6241869909) (lf 6241869909)) (node (lf 3358983) (lf 129751902421006) (lf 3358983) (lf 3358983))) (node (node (lf 128104447385737) (lf 9371765728147973521432) (lf 128104447385737) (lf 128104447385737)) (node (lf 1515681) (lf 7822203208151649861676) (lf 1515681) (lf 1515681)) (node (lf 1712289) (lf 17248337958) (lf 1712289) (lf 1712289)) (node (lf 3506487) (lf 1062960569982205972) (lf 3506487) (lf 3506487)))) (node (node (node (lf 147339658625040) (lf 3309943) (lf 111061680865316) (lf 147339658625040)) (node (lf 8855234388183685070992) (lf 8043600157037493141532) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 5436448841) (lf 9298239972726016966702) (lf 5436448841) (lf 5436448841)) (node (lf 68727597867061) (lf 6567680476157833232392) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 119307280507017) (lf 7822176171160722800656) (lf 909820590599782442) (lf 119307280507017)) (node (lf 9076653869361651925142) (lf 6862999530218191224862) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1777753) (lf 8855392028460266979400) (lf 1777753) (lf 1777753)) (node (lf 14020102025498824900700) (lf 1098953083654619144) (lf 14020102025498824900700) (lf 14020102025498824900700))) (node (node (lf 270361) (lf 8043483061248158040088) (lf 2048110) (lf 270361)) (node (lf 12685107373) (lf 7822230227550390878248) (lf 12685107373) (lf 12685107373)) (node (lf 16980353229) (lf 270356) (lf 16980353229) (lf 16980353229)) (node (lf 3293461) (lf 945838390622994452) (lf 3293461) (lf 3293461))) (node (node (lf 102266259734699) (lf 8855401009271242670104) (lf 102266259734699) (lf 102266259734699)) (node (lf 1646665) (lf 7600959372857044434988) (lf 1646665) (lf 1646665)) (node (lf 16712081641) (lf 141304022777898) (lf 16712081641) (lf 16712081641)) (node (lf 3342661) (lf 1125984579304505366) (lf 3342661) (lf 3342661)))) (node (node (node (lf 113261375783055) (lf 3506557) (lf 9076563787469136674854) (lf 113261375783055)) (node (lf 64324987412517) (lf 8043681221830785957916) (lf 64324987412517) (lf 64324987412517)) (node (lf 1728595) (lf 9371864822732938641460) (lf 1728595) (lf 1728595)) (node (lf 69827109511255) (lf 6567716504954852261896) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 1270064576834289691) (lf 7822203192758487072784) (lf 134152364916786) (lf 1270064576834289691)) (node (lf 12416639129) (lf 7896044219945569435678) (lf 12416639129) (lf 12416639129)) (node (lf 16711885013) (lf 9150548944137946316878) (lf 16711885013) (lf 16711885013)) (node (lf 2089087) (lf 6567716508253387145230) (lf 2089087) (lf 2089087))) (node (node (lf 98967590600869) (lf 6715371531134182948888) (lf 98967590600869) (lf 98967590600869)) (node (lf 4228243487) (lf 8855337967672552390696) (lf 4228243487) (lf 4228243487)) (node (lf 17114587355) (lf 1044923634303172630) (lf 17114587355) (lf 17114587355)) (node (lf 3359007) (lf 1044926379994693652) (lf 3359007) (lf 3359007))) (node (node (lf 130303739125925) (lf 7822131141761518780444) (lf 130303739125925) (lf 130303739125925)) (node (lf 1663051) (lf 9298122878036193493036) (lf 1663051) (lf 1663051)) (node (lf 7181262891) (lf 945863679390810145) (lf 7181262891) (lf 7181262891)) (node (lf 3293523) (lf 127553416003606) (lf 3293523) (lf 3293523))))) (node (node (node (node (lf 319497) (lf 3195235) (lf 107762474844186) (lf 319497)) (node (lf 97318524477583) (lf 6641602571436743295004) (lf 97318524477583) (lf 97318524477583)) (node (lf 121509793849541) (lf 9150422825756193669166) (lf 121509793849541) (lf 121509793849541)) (node (lf 69826572574827) (lf 16510099574) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 1243039678521868309) (lf 9297843639466133225488) (lf 9002920926362240368678) (lf 1243039678521868309)) (node (lf 1499191) (lf 9298140883638609985564) (lf 1499191) (lf 1499191)) (node (lf 102762974726248130400632852) (lf 9298086854736732602422) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 113643749955258445950812216) (lf 93467615510536) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 990895282853224602) (lf 7896107262643771342864) (lf 1126027463345635396) (lf 990895282853224602)) (node (lf 138001394393243) (lf 9371900839435329765406) (lf 138001394393243) (lf 138001394393243)) (node (lf 138003676356811) (lf 9372026973210245202010) (lf 138003676356811) (lf 138003676356811)) (node (lf 2105593) (lf 93468018163726) (lf 2105593) (lf 2105593))) (node (node (lf 89462576903014139050622984) (lf 7822203197156533583896) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 1056817) (lf 9150548923247225389096) (lf 1056817) (lf 1056817)) (node (lf 1827033) (lf 11006148641) (lf 1827033) (lf 1827033)) (node (lf 3326251) (lf 909834881834975252) (lf 3326251) (lf 3326251)))) (node (node (node (lf 13490135177) (lf 3441009) (lf 7453232293481722200100) (lf 13490135177)) (node (lf 7583703081) (lf 8855220867485170778140) (lf 7583703081) (lf 7583703081)) (node (lf 114912858300559) (lf 9298086850338686091310) (lf 114912858300559) (lf 114912858300559)) (node (lf 111225898279995991730552880) (lf 141303082762348) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 118209782210711) (lf 7379409277394614468624) (lf 9002893906963499352106) (lf 118209782210711)) (node (lf 101717107859607) (lf 6862963501421172195358) (lf 101717107859607) (lf 101717107859607)) (node (lf 65426781003799) (lf 9150566947541339553850) (lf 65426781003799) (lf 65426781003799)) (node (lf 140204713140411) (lf 127552476479496) (lf 140204713140411) (lf 140204713140411))) (node (node (lf 122606218076303) (lf 9298239956233342550032) (lf 16778936402) (lf 122606218076303)) (node (lf 9224227823600260169882) (lf 9371720700947792756776) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 6241820749) (lf 1098966828892192776) (lf 6241820749) (lf 6241820749)) (node (lf 3244301) (lf 16778379278) (lf 3244301) (lf 3244301))) (node (node (lf 8560081976655523119240) (lf 7822320290746845429784) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 2105505) (lf 7527082324569524437036) (lf 2105505) (lf 2105505)) (node (lf 1908903) (lf 1157560355305472038) (lf 1908903) (lf 1908903)) (node (lf 3350935) (lf 1062964968028782612) (lf 3350935) (lf 3350935)))) (node (node (node (lf 2080514063) (lf 3424633) (lf 11006754852) (lf 2080514063)) (node (lf 168229171789875) (lf 7379535384781250838556) (lf 168229171789875) (lf 168229171789875)) (node (lf 7583965201) (lf 9372080992216517935150) (lf 7583965201) (lf 7583965201)) (node (lf 1675405039931916340) (lf 738665108095533064) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 972878685320454294) (lf 9371702673355143708688) (lf 1126029660624093226) (lf 972878685320454294)) (node (lf 3825655861) (lf 6863008537417445982238) (lf 3825655861) (lf 3825655861)) (node (lf 5973401625) (lf 9150666034429723279432) (lf 5973401625) (lf 5973401625)) (node (lf 114852675792886373586534460) (lf 747675606019375118) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 1319065) (lf 6420178589958019465240) (lf 1062960570116702282) (lf 1319065)) (node (lf 12685058205) (lf 7822239234749645635624) (lf 12685058205) (lf 12685058205)) (node (lf 6376087639) (lf 141302814277652) (lf 6376087639) (lf 6376087639)) (node (lf 3424537) (lf 882795691481792532) (lf 3424537) (lf 3424537))) (node (node (lf 12483674283) (lf 9298239960631389061144) (lf 12483674283) (lf 12483674283)) (node (lf 12101532535098593320968) (lf 7600977387255553949740) (lf 12101532535098593320968) (lf 12101532535098593320968)) (node (lf 16712016041) (lf 1044932980890206258) (lf 16712016041) (lf 16712016041)) (node (lf 3490121) (lf 93468555034646) (lf 3490121) (lf 3490121)))) (node (node (node (lf 3288473615) (lf 3408255) (lf 801732000519438374) (lf 3288473615)) (node (lf 64324987297813) (lf 9371864809538799108124) (lf 64324987297813) (lf 64324987297813)) (node (lf 185823505596499) (lf 9150666023434607001652) (lf 185823505596499) (lf 185823505596499)) (node (lf 1684415537923153974) (lf 8559982879317617229832) (lf 1684415537923153974) (lf 1684415537923153974))) (node (node (lf 120409073901723) (lf 9371729694952907980816) (lf 909824988646293554) (lf 120409073901723)) (node (lf 16711622837) (lf 9297996769550045495326) (lf 16711622837) (lf 16711622837)) (node (lf 9150562459341049888920) (lf 9298239990318203011150) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 14093889002893308837950) (lf 8707538820807587446798) (lf 14093889002893308837950) (lf 14093889002893308837950))) (node (node (lf 3691323431) (lf 7822176175558769311768) (lf 3691323431) (lf 3691323431)) (node (lf 12819325103) (lf 7822338313941447966760) (lf 12819325103) (lf 12819325103)) (node (lf 14967038111) (lf 141297311399958) (lf 14967038111) (lf 14967038111)) (node (lf 3178789) (lf 801734195516096532) (lf 3178789) (lf 3178789))) (node (node (lf 846773498580123812) (lf 9150296715071022415900) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 1486246157188972619) (lf 9372062976718496792620) (lf 1486246157188972619) (lf 1486246157188972619)) (node (lf 68726792478765) (lf 1098986069003108385) (lf 68726792478765) (lf 68726792478765)) (node (lf 3473749) (lf 135249997512726) (lf 3473749) (lf 3473749))))) (node (node (node (node (lf 1179963994568507400) (lf 3342691) (lf 127553684439066) (lf 1179963994568507400)) (node (lf 105015105872015) (lf 7822194192156302082076) (lf 105015105872015) (lf 105015105872015)) (node (lf 130306960629957) (lf 7822320302841473335342) (lf 130306960629957) (lf 130306960629957)) (node (lf 69826572574767) (lf 1157552661139882058) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 2080579607) (lf 6420169578360718196752) (lf 9002956955159259398182) (lf 2080579607)) (node (lf 65425170161715) (lf 9372080982320913285148) (lf 65425170161715) (lf 65425170161715)) (node (lf 121510330785989) (lf 9371900852629469298742) (lf 121510330785989) (lf 121510330785989)) (node (lf 136905775554777) (lf 97865662087176) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 34636696870935) (lf 9371846788543219826704) (lf 115462277578826) (lf 34636696870935)) (node (lf 105015911211163) (lf 9298140884738121613342) (lf 105015911211163) (lf 105015911211163)) (node (lf 120410684874907) (lf 9372081032898448162936) (lf 120410684874907) (lf 120410684874907)) (node (lf 3285391) (lf 97866064740366) (lf 3285391) (lf 3285391))) (node (node (lf 101716168335525) (lf 7379508360984463310872) (lf 101716168335525) (lf 101716168335525)) (node (lf 1564849) (lf 9298239969427482083368) (lf 1564849) (lf 1564849)) (node (lf 1810649) (lf 1157536165915082788) (lf 1810649) (lf 1810649)) (node (lf 3227955) (lf 15570108436) (lf 3227955) (lf 3227955)))) (node (node (node (lf 110512261177481) (lf 3539313) (lf 1125991177313894436) (lf 110512261177481)) (node (lf 11879702673) (lf 7527082315773431414812) (lf 11879702673) (lf 11879702673)) (node (lf 114363102478478) (lf 9298113871936450363438) (lf 114363102478478) (lf 114363102478478)) (node (lf 132507057660081) (lf 141303619682414) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 963870386419859607) (lf 9371657637358869921808) (lf 127554758180906) (lf 963870386419859607)) (node (lf 135802505322675) (lf 7379481342685233922078) (lf 135802505322675) (lf 135802505322675)) (node (lf 122609976631447) (lf 7822338331533634011208) (lf 122609976631447) (lf 122609976631447)) (node (lf 139654890217658) (lf 135249057988616) (lf 139654890217658) (lf 139654890217658))) (node (node (lf 7010483411371519295630) (lf 9372080975723843518480) (lf 135255500439656) (lf 7010483411371519295630)) (node (lf 8389107771) (lf 7822203205952626606120) (lf 8389107771) (lf 8389107771)) (node (lf 8389369885) (lf 10805690382) (lf 8389369885) (lf 8389369885)) (node (lf 3375377) (lf 9002956941965119864846) (lf 3375377) (lf 3375377))) (node (node (lf 1400875) (lf 9371846792941266337816) (lf 1400875) (lf 1400875)) (node (lf 178125984563269) (lf 9371756731943835041836) (lf 178125984563269) (lf 178125984563269)) (node (lf 66528037642313) (lf 17248370730) (lf 66528037642313) (lf 66528037642313)) (node (lf 3473729) (lf 1099005860212703252) (lf 3473729) (lf 3473729)))) (node (node (node (lf 5301854223) (lf 3539321) (lf 9002956954059747770404) (lf 5301854223)) (node (lf 102266796671155) (lf 8043618171436002656284) (lf 102266796671155) (lf 102266796671155)) (node (lf 14027448465) (lf 8855256909476329340980) (lf 14027448465) (lf 14027448465)) (node (lf 136905641074869) (lf 9126969352) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 32437673631771) (lf 7379472327789397770256) (lf 107764085456946) (lf 32437673631771)) (node (lf 3825639465) (lf 7896026205547059920926) (lf 3825639465) (lf 3825639465)) (node (lf 8120901705) (lf 9371900864724097204300) (lf 8120901705) (lf 8120901705)) (node (lf 139105067180253) (lf 909805195020632078) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 1315079681447624741) (lf 7600770210677578252312) (lf 1126035160329797706) (lf 1315079681447624741)) (node (lf 16980091037) (lf 9297978760649094119464) (lf 16980091037) (lf 16980091037)) (node (lf 6376054863) (lf 141303753916436) (lf 6376054863) (lf 6376054863)) (node (lf 3162395) (lf 1062939679260966932) (lf 3162395) (lf 3162395))) (node (node (lf 4094009387) (lf 6346391615862070296604) (lf 4094009387) (lf 4094009387)) (node (lf 128106595131529) (lf 9371864818334892130348) (lf 128106595131529) (lf 128106595131529)) (node (lf 132506789159081) (lf 1157559256599134258) (lf 132506789159081) (lf 132506789159081)) (node (lf 3260747) (lf 1125993375397658646) (lf 3260747) (lf 3260747)))) (node (node (node (lf 5435957257) (lf 5829855753602429288464) (lf 882796793812254758) (lf 5435957257)) (node (lf 134702591025331) (lf 8855364982673246896156) (lf 134702591025331) (lf 134702591025331)) (node (lf 14363033811) (lf 9372080995515052818484) (lf 14363033811) (lf 14363033811)) (node (lf 140204444672215) (lf 9002749773083725561864) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 119859250954395) (lf 7822230214356251344912) (lf 1126029661160964146) (lf 119859250954395)) (node (lf 9150418326558640242840) (lf 8043681222930297585694) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 50033349713947) (lf 8855401042256591503444) (lf 50033349713947) (lf 50033349713947)) (node (lf 140204578889919) (lf 8559982882616152113166) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 11745435815) (lf 9371702677753190219800) (lf 11745435815) (lf 11745435815)) (node (lf 12819292319) (lf 7822347321140702724136) (lf 12819292319) (lf 12819292319)) (node (lf 778333) (lf 10335035418) (lf 778333) (lf 778333)) (node (lf 3309861) (lf 945849385739436052) (lf 3309861) (lf 3309861))) (node (node (lf 1062952877763674276) (lf 6641584557038233780252) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 14631403723) (lf 9371756733043346669614) (lf 14631403723) (lf 14631403723)) (node (lf 13429788193594314408012) (lf 13557047370) (lf 13429788193594314408012) (lf 13429788193594314408012)) (node (lf 3359067) (lf 945838392502534166) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 22541666230281) (lf 3309933) (lf 135250265948186) (lf 22541666230281)) (node (lf 1450033) (lf 9371720694350722990108) (lf 1450033) (lf 1450033)) (node (lf 1062970472097464516) (lf 9298059828740921819182) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 69826438094895) (lf 1157560357721391178) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 47832447000599) (lf 7600761199080276983824) (lf 137450094444582) (lf 47832447000599)) (node (lf 65424633159703) (lf 7379454321087469649950) (lf 65424633159703) (lf 65424633159703)) (node (lf 134705007206597) (lf 9372062982216054931510) (lf 134705007206597) (lf 134705007206597)) (node (lf 136905641107641) (lf 7453367386077380771848) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 52231030431771) (lf 8855364976076177129488) (lf 134153975529546) (lf 52231030431771)) (node (lf 138001260109995) (lf 9372062969021915398174) (lf 138001260109995) (lf 138001260109995)) (node (lf 9224371956933029675162) (lf 141296371138568) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3449251) (lf 1126007668512161806) (lf 3449251) (lf 3449251))) (node (node (lf 128104984289447) (lf 7822239225953552613400) (lf 128104984289447) (lf 128104984289447)) (node (lf 1548465) (lf 6641611587432091074604) (lf 1548465) (lf 1548465)) (node (lf 1777873) (lf 1157522971909570598) (lf 1777873) (lf 1777873)) (node (lf 3391797) (lf 16509747220) (lf 3391797) (lf 3391797)))) (node (node (node (lf 5167620113) (lf 3342709) (lf 7748515306650433257508) (lf 5167620113)) (node (lf 16174686381) (lf 6863008536317934354460) (lf 16174686381) (lf 16174686381)) (node (lf 5436465229) (lf 9298122879135705120814) (lf 5436465229) (lf 5436465229)) (node (lf 1153054011328954544) (lf 137455463571574) (lf 1153054011328954544) (lf 1153054011328954544))) (node (node (lf 84628054252200188107210772) (lf 6862945479326081286160) (lf 135251339690026) (lf 84628054252200188107210772)) (node (lf 105015642742935) (lf 8043564129339985739806) (lf 105015642742935) (lf 105015642742935)) (node (lf 9076798002144061571222) (lf 9150512912042392404040) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2072701) (lf 1126010966644441096) (lf 2072701) (lf 2072701))) (node (node (lf 8191210140627843072142) (lf 6862891440528599253016) (lf 135255768875116) (lf 8191210140627843072142)) (node (lf 4094009373) (lf 9297942731852075089960) (lf 4094009373) (lf 4094009373)) (node (lf 14832853149) (lf 909805198712061966) (lf 14832853149) (lf 14832853149)) (node (lf 3490065) (lf 747680004065902612) (lf 3490065) (lf 3490065))) (node (node (lf 1342130966160048171) (lf 8855364980474223640600) (lf 1342130966160048171) (lf 1342130966160048171)) (node (lf 13758963909) (lf 7896026213243641315372) (lf 13758963909) (lf 13758963909)) (node (lf 1621361844068098120) (lf 1157552658992398378) (lf 1621361844068098120) (lf 1621361844068098120)) (node (lf 3178821) (lf 137455328985108) (lf 3178821) (lf 3178821)))) (node (node (node (lf 113811198713999) (lf 3391869) (lf 7453250308979743342630) (lf 113811198713999)) (node (lf 1482805) (lf 9371783744745506291740) (lf 1482805) (lf 1482805)) (node (lf 16174948553) (lf 7527172400960118521908) (lf 16174948553) (lf 16174948553)) (node (lf 136355885252788) (lf 74774172827656) (lf 136355885252788) (lf 136355885252788))) (node (node (lf 1270046982769180699) (lf 9371720687753653223440) (lf 115460666966066) (lf 1270046982769180699)) (node (lf 8120639529) (lf 7379535385880762466334) (lf 8120639529) (lf 8120639529)) (node (lf 14564384969) (lf 9372081008709192351820) (lf 14564384969) (lf 14564384969)) (node (lf 9445872513900345131196) (lf 1098956382188765198) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 99517413531813) (lf 9371657641756916432920) (lf 137454792065132) (lf 99517413531813)) (node (lf 8523341883) (lf 7527172394363048755240) (lf 8523341883) (lf 8523341883)) (node (lf 6375989279) (lf 10805755926) (lf 6375989279) (lf 6375989279)) (node (lf 3326235) (lf 882796790993436692) (lf 3326235) (lf 3326235))) (node (node (lf 90673421238059478307651620) (lf 6862900449926877265948) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1044949476249731208) (lf 9371873825534146887724) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 7315742795) (lf 13154656324) (lf 7315742795) (lf 7315742795)) (node (lf 3162451) (lf 9002893895968383074326) (lf 3162451) (lf 3162451)))) (node (node (node (lf 936845490254913678) (lf 6641512492847125954576) (lf 115459861659686) (lf 936845490254913678)) (node (lf 134702591025317) (lf 8855392004271011168284) (lf 134702591025317) (lf 134702591025317)) (node (lf 48933972369477) (lf 9150485880549023481910) (lf 48933972369477) (lf 48933972369477)) (node (lf 136905775308983) (lf 91268592222216) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 51129237069845) (lf 7527091316375616405520) (lf 127556503011396) (lf 51129237069845)) (node (lf 32439015923739) (lf 7822347315643144585246) (lf 32439015923739) (lf 32439015923739)) (node (lf 138003542139091) (lf 9298239993616737894484) (lf 138003542139091) (lf 138003542139091)) (node (lf 1153061708849987774) (lf 6272640660667535507470) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 1384489) (lf 7527046284777389129752) (lf 1384489) (lf 1384489)) (node (lf 17114325151) (lf 9298086847040151207976) (lf 17114325151) (lf 17114325151)) (node (lf 761945) (lf 141297579835418) (lf 761945) (lf 761945)) (node (lf 3424553) (lf 11945787412) (lf 3424553) (lf 3424553))) (node (node (lf 25841409253391) (lf 7527028272577902870556) (lf 25841409253391) (lf 25841409253391)) (node (lf 51132458688581) (lf 7600878309163263246382) (lf 51132458688581) (lf 51132458688581)) (node (lf 139104396091565) (lf 14093918290) (lf 139104396091565) (lf 139104396091565)) (node (lf 3375457) (lf 90170288537626) (lf 3375457) (lf 3375457)))))) (node (node (node (node (node (lf 13154680968) (lf 3514795) (lf 93468823470106) (lf 13154680968)) (node (lf 61027123585039) (lf 9297915703657241051164) (lf 61027123585039) (lf 61027123585039)) (node (lf 7315497029) (lf 7600896323561772761134) (lf 7315497029) (lf 7315497029)) (node (lf 131957301805228) (lf 2105454) (lf 131957301805228) (lf 131957301805228))) (node (node (lf 46732801155093) (lf 7822104113566684741648) (lf 135251071254566) (lf 46732801155093)) (node (lf 1098979476296319140) (lf 9371909845535072895004) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 46734814781461) (lf 7896134305132256542774) (lf 46734814781461) (lf 46734814781461)) (node (lf 1144050661371592886) (lf 9002758780282980319240) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 121508719730843) (lf 8043618164838932889616) (lf 16778821700) (lf 121508719730843)) (node (lf 138001394393267) (lf 7896161313535881281566) (lf 138001394393267) (lf 138001394393267)) (node (lf 122610245066955) (lf 9298239994716249522262) (lf 122610245066955) (lf 122610245066955)) (node (lf 1056881) (lf 9076545759876487626766) (lf 1056881) (lf 1056881))) (node (node (lf 57727112241161) (lf 7379481339386699038744) (lf 57727112241161) (lf 57727112241161)) (node (lf 466993) (lf 9298113868637915480104) (lf 466993) (lf 466993)) (node (lf 663585) (lf 1157518573728776228) (lf 663585) (lf 663585)) (node (lf 3244331) (lf 1098976173398310932) (lf 3244331) (lf 3244331)))) (node (node (node (lf 11342585993) (lf 3309935) (lf 1126034057596928026) (lf 11342585993)) (node (lf 3288702993) (lf 7822203199355556839452) (lf 3288702993) (lf 3288702993)) (node (lf 61028197556239) (lf 7896134300734210031662) (lf 61028197556239) (lf 61028197556239)) (node (lf 62129856946281) (lf 1157559260223012968) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 100615985504407) (lf 9371648630159615164432) (lf 107763548586026) (lf 100615985504407)) (node (lf 101717107957927) (lf 8043537107742221467678) (lf 101717107957927) (lf 101717107957927)) (node (lf 1098999269653364932) (lf 9371873833230728282170) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 9445854497302006923448) (lf 1126007668109508616) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 105014032031895) (lf 9298113855443775946768) (lf 14093762642) (lf 105014032031895)) (node (lf 9224227824150620029082) (lf 7527046293573482151976) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 6241869901) (lf 1157540562082611208) (lf 6241869901) (lf 6241869901)) (node (lf 3383707) (lf 9530359822) (lf 3383707) (lf 3383707))) (node (node (lf 128105521160329) (lf 8043618169236979400728) (lf 128105521160329) (lf 128105521160329)) (node (lf 2105529) (lf 9371729710346070769708) (lf 2105529) (lf 2105529)) (node (lf 9445732885817342951584) (lf 1157554857747251238) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3522871) (lf 111058056986644) (lf 3522871) (lf 3522871)))) (node (node (node (lf 147339658756112) (lf 3342711) (lf 115459727441956) (lf 147339658756112)) (node (lf 1466419) (lf 8855256896282189807644) (lf 1466419) (lf 1466419)) (node (lf 5436448785) (lf 9372026949020989390894) (lf 5436448785) (lf 5436448785)) (node (lf 66528305913909) (lf 78074452492296) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 119309428007063) (lf 7895963147455695224848) (lf 8560235099588448108586) (lf 119309428007063)) (node (lf 9076626847213796245654) (lf 7527082316872943042590) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 5973401685) (lf 9298113886230101524552) (lf 5973401685) (lf 5973401685)) (node (lf 14020102025498824900668) (lf 9076897037348888281096) (lf 14020102025498824900668) (lf 14020102025498824900668))) (node (node (lf 270353) (lf 8855139800492854706200) (lf 135256305746036) (lf 270353)) (node (lf 12685107357) (lf 7896017203845363302440) (lf 12685107357) (lf 12685107357)) (node (lf 14832738461) (lf 1318932) (lf 14832738461) (lf 14832738461)) (node (lf 3326229) (lf 1098960780235292692) (lf 3326229) (lf 3326229))) (node (node (lf 102266259734699) (lf 9298122867041077215256) (lf 102266259734699) (lf 102266259734699)) (node (lf 44535120437257) (lf 7822320301741961707564) (lf 44535120437257) (lf 44535120437257)) (node (lf 16175145161) (lf 11946696754) (lf 16175145161) (lf 16175145161)) (node (lf 3375433) (lf 90170020102166) (lf 3375433) (lf 3375433)))) (node (node (node (lf 927837191354318991) (lf 3539325) (lf 1125993376471400486) (lf 927837191354318991)) (node (lf 64324987412501) (lf 8855337961075482624028) (lf 64324987412501) (lf 64324987412501)) (node (lf 50033618231379) (lf 8855364995867386429492) (lf 50033618231379) (lf 50033618231379)) (node (lf 69827109511223) (lf 82472499068936) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 102815008792731) (lf 7895990169053459496976) (lf 135251876560946) (lf 102815008792731)) (node (lf 16711622839) (lf 8043618172535514284062) (lf 16711622839) (lf 16711622839)) (node (lf 14564368537) (lf 9298122896727891165262) (lf 14564368537) (lf 14564368537)) (node (lf 69826975227999) (lf 7231799294908138962958) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 1368103) (lf 6862945483724127797272) (lf 1368103) (lf 1368103)) (node (lf 8523341871) (lf 9298059825442386935848) (lf 8523341871) (lf 8523341871)) (node (lf 14967070879) (lf 1157552657650221078) (lf 14967070879) (lf 14967070879)) (node (lf 3408159) (lf 91266847391764) (lf 3408159) (lf 3408159))) (node (node (lf 130304812884139) (lf 7895918118056491204636) (lf 130304812884139) (lf 130304812884139)) (node (lf 58829979623499) (lf 9371909854331165917228) (lf 58829979623499) (lf 58829979623499)) (node (lf 1941613) (lf 1157554859760517188) (lf 1941613) (lf 1941613)) (node (lf 3342675) (lf 129752439291926) (lf 3342675) (lf 3342675))))) (node (node (node (node (lf 188431) (lf 3228003) (lf 1126007669317468186) (lf 188431)) (node (lf 105015105904807) (lf 6862963500321660567580) (lf 105015105904807) (lf 105015105904807)) (node (lf 130305886871749) (lf 9371783754641110941742) (lf 130305886871749) (lf 130305886871749)) (node (lf 62129856929871) (lf 17248993398) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 1243039680132481045) (lf 9371630615761105649680) (lf 9076707902657212792870) (lf 1243039680132481045)) (node (lf 31339772796967) (lf 9371927859933582409756) (lf 31339772796967) (lf 31339772796967)) (node (lf 102762974726248130400518164) (lf 7896161326730020814902) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 113643749955258445145505848) (lf 7453250292487068925960) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 120958896832669) (lf 8043681215233716191248) (lf 1126029662368923716) (lf 120958896832669)) (node (lf 105015911276715) (lf 8043744273325080887326) (lf 105015911276715) (lf 105015911276715)) (node (lf 122610245001371) (lf 9298276037806919712880) (lf 122610245001371) (lf 122610245001371)) (node (lf 2105585) (lf 7453250295785603809294) (lf 2105585) (lf 2105585))) (node (node (lf 89464347826477860678582280) (lf 7895990173451506008088) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 96718788214909369626001440) (lf 9298122875837170237480) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 1827025) (lf 11007172644) (lf 1827025) (lf 1827025)) (node (lf 3391789) (lf 107759522054164) (lf 3391789) (lf 3391789)))) (node (node (node (lf 13490266249) (lf 3457393) (lf 8707610890496253411364) (lf 13490266249)) (node (lf 7583703057) (lf 9297942725255005323292) (lf 7583703057) (lf 7583703057)) (node (lf 122609439694991) (lf 9371873826633658515502) (lf 122609439694991) (lf 122609439694991)) (node (lf 111225898279994892218925104) (lf 1157559260491448428) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 100066162573463) (lf 7822131135164449013776) (lf 1126007670391210026) (lf 100066162573463)) (node (lf 135802102669463) (lf 7379472335485979164702) (lf 135802102669463) (lf 135802102669463)) (node (lf 12618104422856315822102) (lf 9298140900131284402234) (lf 12618104422856315822102) (lf 12618104422856315822102)) (node (lf 139105067032763) (lf 129751499767816) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 105014031999119) (lf 9372026932528314974224) (lf 129757942218856) (lf 105014031999119)) (node (lf 4094124085) (lf 6715398561528040243240) (lf 4094124085) (lf 4094124085)) (node (lf 8389369941) (lf 1157559253780561928) (lf 8389369941) (lf 8389369941)) (node (lf 3260685) (lf 7748542316153569624078) (lf 3260685) (lf 3260685))) (node (node (lf 8560118005452542083208) (lf 7896107267041817853976) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 9445588753034933305504) (lf 7822230229749414133804) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 2023591) (lf 1157532867782803498) (lf 2023591) (lf 2023591)) (node (lf 3375425) (lf 115456103563284) (lf 3375425) (lf 3375425)))) (node (node (node (lf 25840603766799) (lf 3449251) (lf 134151425392676) (lf 25840603766799)) (node (lf 168229171806259) (lf 7527109337371195686940) (lf 168229171806259) (lf 168229171806259)) (node (lf 14027448525) (lf 7379517383576880857140) (lf 14027448525) (lf 14027448525)) (node (lf 1675407238955171892) (lf 747672307484491784) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 7969822190145161576584) (lf 6420241635954756255760) (lf 1098971775352291370) (lf 7969822190145161576584)) (node (lf 3825655849) (lf 7379517371482252951582) (lf 3825655849) (lf 3825655849)) (node (lf 5973385289) (lf 9298239987019668127816) (lf 5973385289) (lf 5973385289)) (node (lf 139105067245805) (lf 765690004797292558) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 1319057) (lf 6715326495137909162008) (lf 1126029662771576906) (lf 1319057)) (node (lf 16980091061) (lf 7896026211044618059816) (lf 16980091061) (lf 16980091061)) (node (lf 6376087631) (lf 17247879188) (lf 6376087631) (lf 6376087631)) (node (lf 3473689) (lf 11006148628) (lf 3473689) (lf 3473689))) (node (node (lf 1417261) (lf 9372026936926361485336) (lf 1417261) (lf 1417261)) (node (lf 99135754527527676485861384) (lf 7822338316140471222316) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 15638012073) (lf 1157552659529269298) (lf 15638012073) (lf 15638012073)) (node (lf 3539273) (lf 7748398205363540017174) (lf 3539273) (lf 3539273)))) (node (node (node (lf 5435957263) (lf 3506559) (lf 107763280150566) (lf 5435957263)) (node (lf 93091568025198314593337380) (lf 7822347314543632957468) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 120410953392339) (lf 9298239976024551850036) (lf 120410953392339) (lf 120410953392339)) (node (lf 1684412239320891446) (lf 6272631650169745866760) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 102265185861787) (lf 6715425569931664982032) (lf 1126010969463013426) (lf 102265185861787)) (node (lf 12416524441) (lf 9371783745845017919518) (lf 12416524441) (lf 12416524441)) (node (lf 1794139) (lf 9372026966613175435342) (lf 1794139) (lf 1794139)) (node (lf 14093889002892771967038) (lf 675618016813301774) (lf 14093889002892771967038) (lf 14093889002892771967038))) (node (node (lf 3691372583) (lf 7895963151853741735960) (lf 3691372583) (lf 3691372583)) (node (lf 12819325087) (lf 7896125290236420390952) (lf 12819325087) (lf 12819325087)) (node (lf 17114587343) (lf 1098966829831716886) (lf 17114587343) (lf 17114587343)) (node (lf 3195173) (lf 882798990016725012) (lf 3195173) (lf 3195173))) (node (node (lf 8707709976289488486564) (lf 9297870667660967264284) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 120410416455883) (lf 7379508373079091216430) (lf 120410416455883) (lf 120410416455883)) (node (lf 68727060930637) (lf 137452108128324) (lf 68727060930637) (lf 68727060930637)) (node (lf 3490133) (lf 16778444822) (lf 3490133) (lf 3490133))))) (node (node (node (node (lf 1122313) (lf 3211625) (lf 129752707727386) (lf 1122313)) (node (lf 855780697969082534) (lf 7895981168451274506268) (lf 855780697969082534) (lf 855780697969082534)) (node (lf 990906280989769924) (lf 7896107279136445759534) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 62129856700463) (lf 1157554860163170378) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 30238650343447) (lf 6641530507245635469328) (lf 1126029660355657766) (lf 30238650343447)) (node (lf 30239992635415) (lf 6420223629252828135454) (lf 30239992635415) (lf 30239992635415)) (node (lf 134705007206611) (lf 9150666024534118629430) (lf 134705007206611) (lf 134705007206611)) (node (lf 136905775325369) (lf 8560090965708674318344) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 52228882915351) (lf 9371864802941729341456) (lf 127556905664586) (lf 52228882915351)) (node (lf 138001528610987) (lf 9371927861033094037534) (lf 138001528610987) (lf 138001528610987)) (node (lf 138003407855771) (lf 10805583892) (lf 138003407855771) (lf 138003407855771)) (node (lf 3318163) (lf 9002812826777043746830) (lf 3318163) (lf 3318163))) (node (node (lf 92919941079177) (lf 7379517368183718068248) (lf 92919941079177) (lf 92919941079177)) (node (lf 1564833) (lf 9372026945722454507560) (lf 1564833) (lf 1564833)) (node (lf 1810641) (lf 1157554857613033508) (lf 1810641) (lf 1810641)) (node (lf 3277107) (lf 15838576660) (lf 3277107) (lf 3277107)))) (node (node (node (lf 110512261243017) (lf 3178869) (lf 93469494558756) (lf 110512261243017)) (node (lf 16174686383) (lf 7600869292068403839004) (lf 16174686383) (lf 16174686383)) (node (lf 122059751022734) (lf 9371900848231422787630) (lf 122059751022734) (lf 122059751022734)) (node (lf 1153054011597586640) (lf 141303753916526) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 117659959279767) (lf 6346436645261274316816) (lf 129753781469226) (lf 117659959279767)) (node (lf 100617327796375) (lf 7600842271570151194654) (lf 100617327796375) (lf 100617327796375)) (node (lf 135804116164759) (lf 9371864833728054919240) (lf 135804116164759) (lf 135804116164759)) (node (lf 1144052860663316666) (lf 16778330120) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 8191075032088930599054) (lf 5829873772398985314328) (lf 16779116648) (lf 8191075032088930599054)) (node (lf 4094074925) (lf 7895990182247599030312) (lf 4094074925) (lf 4094074925)) (node (lf 14832853205) (lf 9530515470) (lf 14832853205) (lf 14832853205)) (node (lf 3408145) (lf 1044913186258354190) (lf 3408145) (lf 3408145))) (node (node (lf 32438747504683) (lf 9371864807339775852568) (lf 32438747504683) (lf 32438747504683)) (node (lf 178126521434181) (lf 7379517379178834346028) (lf 178126521434181) (lf 178126521434181)) (node (lf 66528037642281) (lf 909820591874850858) (lf 66528037642281) (lf 66528037642281)) (node (lf 3506497) (lf 1099008059235991572) (lf 3506497) (lf 3506497)))) (node (node (node (lf 43433863667727) (lf 3187075) (lf 1098968476817408036) (lf 43433863667727)) (node (lf 12215287987) (lf 8855274910680699322396) (lf 12215287987) (lf 12215287987)) (node (lf 14027432137) (lf 9297978767246163886132) (lf 14027432137) (lf 14027432137)) (node (lf 139104664330421) (lf 909801896485748744) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 50029859676187) (lf 7527046280379342618640) (lf 7748515314347014651954) (lf 50029859676187)) (node (lf 3825639449) (lf 8043600158137004769310) (lf 3825639449) (lf 3825639449)) (node (lf 5973286937) (lf 9372026965513663807564) (lf 5973286937) (lf 5973286937)) (node (lf 139105067180221) (lf 945833992576466958) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 160531650773029) (lf 7822131139562495524888) (lf 1044950569653698642) (lf 160531650773029)) (node (lf 4228341815) (lf 9371765736944066543656) (lf 4228341815) (lf 4228341815)) (node (lf 8523604055) (lf 16778534932) (lf 8523604055) (lf 8523604055)) (node (lf 3244315) (lf 90167335747604) (lf 3244315) (lf 3244315))) (node (node (lf 7315234859) (lf 6420178592157042720796) (lf 7315234859) (lf 7315234859)) (node (lf 128107668906121) (lf 7822347323339725979692) (lf 128107668906121) (lf 128107668906121)) (node (lf 136904835670185) (lf 1157560356110778418) (lf 136904835670185) (lf 136904835670185)) (node (lf 3293515) (lf 97866601611286) (lf 3293515) (lf 3293515)))) (node (node (node (lf 82209907429036952849072136) (lf 6198790635077291409424) (lf 9002893904764476096550) (lf 82209907429036952849072136)) (node (lf 103915996995749) (lf 9298086840443081441308) (lf 103915996995749) (lf 103915996995749)) (node (lf 14631469267) (lf 8043618185729653817398) (lf 14631469267) (lf 14631469267)) (node (lf 140204444672183) (lf 1125990075923202056) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 119859250970779) (lf 7896017190651223769104) (lf 137450899750962) (lf 119859250970779)) (node (lf 1531963) (lf 8855337962174994251806) (lf 1531963) (lf 1531963)) (node (lf 12765570287955625000986) (lf 9298122900026426048596) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 140204578693311) (lf 6125057700878335901710) (lf 140204578693311) (lf 140204578693311))) (node (node (lf 12282306727) (lf 6641602569237720039448) (lf 12282306727) (lf 12282306727)) (node (lf 17114325175) (lf 7896134297435675148328) (lf 17114325175) (lf 17114325175)) (node (lf 778329) (lf 10805788698) (lf 778329) (lf 778329)) (node (lf 3326245) (lf 1062942977795899412) (lf 3326245) (lf 3326245))) (node (node (lf 1062952877965025444) (lf 6715371533333206204444) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 14631420107) (lf 6863008546213539004462) (lf 14631420107) (lf 14631420107)) (node (lf 13429734148749316948012) (lf 17248632906) (lf 13429734148749316948012) (lf 13429734148749316948012)) (node (lf 3391835) (lf 9002956946363166375958) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 40133852274697) (lf 3342701) (lf 16778477594) (lf 40133852274697)) (node (lf 3288719401) (lf 6641611578635998052380) (lf 3288719401) (lf 3288719401)) (node (lf 1062970472298815684) (lf 9371846805035894243374) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 13503584177088541573166) (lf 141301337931858) (lf 13503584177088541573166) (lf 13503584177088541573166))) (node (node (lf 3691241495) (lf 7822122127965194256400) (lf 97867943788586) (lf 3691241495)) (node (lf 93694038668630720082395158) (lf 7527028273677414498334) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 9003002018649834406084) (lf 9372080996614564446262) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 136904835801273) (lf 7748515291257270468616) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 86440483642843358226989070) (lf 9150512881256066826256) (lf 135253487173706) (lf 86440483642843358226989070)) (node (lf 138001260109979) (lf 9372080983420424912926) (lf 138001260109979) (lf 138001260109979)) (node (lf 9224371956933029609626) (lf 1157509775756574728) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3482023) (lf 111060204470286) (lf 3482023) (lf 3482023))) (node (node (lf 101716168335497) (lf 7896026202248525037592) (lf 101716168335497) (lf 101716168335497)) (node (lf 1548449) (lf 7379481350381815316524) (lf 1548449) (lf 1548449)) (node (lf 2105561) (lf 882796790993436705) (lf 2105561) (lf 2105561)) (node (lf 3424565) (lf 2048020) (lf 3424565) (lf 3424565)))) (node (node (node (lf 5167751185) (lf 3162487) (lf 882795694300626980) (lf 5167751185)) (node (lf 11879653521) (lf 7527091322972686172188) (lf 11879653521) (lf 11879653521)) (node (lf 5436465225) (lf 9371909855430677545006) (lf 5436465225) (lf 5436465225)) (node (lf 9445818463007429755056) (lf 141304023400566) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 84628054252200188107210760) (lf 7379454313390888255504) (lf 16778608682) (lf 84628054252200188107210760)) (node (lf 135802505322647) (lf 8855220868584682405918) (lf 135802505322647) (lf 135802505322647)) (node (lf 1108004270019068054) (lf 9298086864632337252424) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 68727329366109) (lf 8560235080896750436360) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1318945) (lf 7379400274593406222360) (lf 16779149420) (lf 1318945)) (node (lf 8389107757) (lf 9371729708147047514152) (lf 8389107757) (lf 8389107757)) (node (lf 14832804045) (lf 141297579147284) (lf 14832804045) (lf 14832804045)) (node (lf 3522833) (lf 765694402843820052) (lf 3522833) (lf 3522833))) (node (node (lf 1342130966965354539) (lf 7896161310237346398232) (lf 1342130966965354539) (lf 1342130966965354539)) (node (lf 14295834821) (lf 9371765739143089799212) (lf 14295834821) (lf 14295834821)) (node (lf 1621361844068098088) (lf 1157554858015686698) (lf 1621361844068098088) (lf 1621361844068098088)) (node (lf 3227973) (lf 6272586621870053474326) (lf 3227973) (lf 3227973)))) (node (node (node (lf 113811198828687) (lf 3416479) (lf 7748398214159633039398) (lf 113811198828687)) (node (lf 33538661834789) (lf 7600959364060951412764) (lf 33538661834789) (lf 33538661834789)) (node (lf 14027399313) (lf 7822320306140008218676) (lf 14027399313) (lf 14027399313)) (node (lf 138554908508340) (lf 1098953083653881864) (lf 138554908508340) (lf 138554908508340))) (node (node (lf 1270064574955225115) (lf 6641611572038928285712) (lf 127555295051826) (lf 1270064574955225115)) (node (lf 8120639513) (lf 7527109338470707314718) (lf 8120639513) (lf 8120639513)) (node (lf 16711885015) (lf 7896161339924160348238) (lf 16711885015) (lf 16711885015)) (node (lf 9445872513900345000124) (lf 137448483094542) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 11611218085) (lf 6346436649659320827928) (lf 137455328985198) (lf 11611218085)) (node (lf 4228309039) (lf 7600959370658021179432) (lf 4228309039) (lf 4228309039)) (node (lf 8523603999) (lf 17248206870) (lf 8523603999) (lf 8523603999)) (node (lf 3391773) (lf 11140382740) (lf 3391773) (lf 3391773))) (node (node (lf 97318390292645) (lf 7379409283991684235292) (lf 97318390292645) (lf 97318390292645)) (node (lf 1044953874296242312) (lf 7896161321232462676012) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 7315742763) (lf 13154394180) (lf 7315742763) (lf 7315742763)) (node (lf 3195219) (lf 1126007669049032726) (lf 3195219) (lf 3195219)))) (node (node (node (lf 7674638256168252850312) (lf 6715299469142098378768) (lf 127554489745446) (lf 7674638256168252850312)) (node (lf 134702859460773) (lf 9371900838335818137628) (lf 134702859460773) (lf 134702859460773)) (node (lf 48933972369429) (lf 9298059833138968330294) (lf 48933972369429) (lf 48933972369429)) (node (lf 17114783959) (lf 7748380183268449107976) (lf 17114783959) (lf 17114783959))) (node (node (lf 4093878299) (lf 7822239221555506102288) (lf 129755526299716) (lf 4093878299)) (node (lf 11584834534455804051498) (lf 7896134291938117009438) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 121510733439131) (lf 9372026969911710318676) (lf 121510733439131) (lf 121510733439131)) (node (lf 2105473) (lf 91268994875406) (lf 2105473) (lf 2105473))) (node (node (lf 26940786663461) (lf 7822194189957278826520) (lf 26940786663461) (lf 26940786663461)) (node (lf 516153) (lf 9371873823335123632168) (lf 516153) (lf 516153)) (node (lf 761937) (lf 1157559254988521498) (lf 761937) (lf 761937)) (node (lf 3457321) (lf 909824986230177812) (lf 3457321) (lf 3457321))) (node (node (lf 61026049810471) (lf 7600815248872875294748) (lf 61026049810471) (lf 61026049810471)) (node (lf 59928551710789) (lf 7822239238048180518958) (lf 59928551710789) (lf 59928551710789)) (node (lf 132507057627309) (lf 17248698450) (lf 132507057627309) (lf 132507057627309)) (node (lf 3408225) (lf 6272640667264605274138) (lf 3408225) (lf 3408225)))))))
set_option maxRecDepth 524288 in
private def p35185 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1c2430686b29a8309940ad4d158f0e055c38987709a1f12148da4cf18e321dda3f1c5e322f91f5e1fc83b88c1b1f5c38587090d6a0bdc306831d0fc6387c6dd85e322e931d6387870b1ac51f8e38587090d6a183418e82f70b3216443eb851b09de1c3c386859f07560e843f186590cb6467423d825d09420ec463a81ed0c0a0c748b18cf11b0e11ac6df87dd03b633ee388876d02b533c617b91670f0e1c4c66cc7e108d531d66e08d991ba2177c8c181d302b62fb68dc87828fc713bc5f68e351b8231d423587dd0fc61c4438a87bd102216a42ef8dcb1c5931d62448d4e97db0bdc5f691731b852fb617b84ef17da458c2d4880f10221c4c38a87870fc611ac24491671a812fb6387870b07560e84301860507f2103c0f6815117da178c6d78c6f890a31b62358c49877246243ee4bed8b52203c40887130e2a1e1c3f18d8b090a11aa5f5c70f0e164652306c60d1b911d0607d80e301221d54324c8570e8118363eb84ef0e161c2435a82f70c1a19246ff493181f6038a3f2c61d0c2a3222324c70d0e161924235847b0cb2382a324c70d0e161f9438b8799049a097432d8e0a8c330974308460d8c1a381a308c24d18ae11aa307c7fb0fc918362cc85910a36091c1d08399064637fc27781670e1e1c3438483ab12621e5c3cc87150e2e20443f2846b090a16a430686191a22183c3088cf318960fbc0e1821b00ba336c5f6803f1265186630686410e161c241d383a10c8e190c1428c748c1b176c320870f0e160e9c1d0860d0c3219243238643050a31ba324c6410e1e1c3438583a70742343c675864907de31b430191b7050524c612383a107320c8c17b85990b22146c27781670e1e1c343858709075609348c78cfb2392472c6878d150c2a184c6248cf10386086c02e83ef17d624c401f8cd8a397191c8da4d979b2e16a28e4c649236b16a42358d979022340e41287e299f71904387870d0e161c242ed8cfb234e18446818c4b1a2a070c32486051b2e3402681c6410e161c242cf85990c8e19142518d02a34f1c3c386870b0e1234443228d1299f7176c320870f0e16167c2cc860d0c3633ec3238645094633f267dc6410e1e1c343858c431a1e070c324860519f6365e8e28d96a32b07943024d8b8e1e1c2c3018605081e073c6c581e51b5e45ae0ff81bc9ba31c3c3858e2d1ac637aa6e5c70f0e16180c1fc840f1bd612141dc4d7f8bc635f617e8a3e9ac7103c3014d1f88da093c62bc7e50ff61e6262ac18502b12ec614c8a3f8b52465412747d78e161c2435a85130fae0c74277870f1afa28fc6e585e1176237448b58602976313bc6e585e1234d28fe289870b0e121ad43eb831d1a3e13bc6be91b505ee176c8e58c550a261c2c38486b50fae0c7468f816709de35f48da83a707322ec416185e70b32168c20d83a1075a043462b8d7f1c36354c20180fb147d315e13391a91a912ec6289870b0e121ad43eb831d1a3e13bc6be91b51762315c0098d6298af1a148e2847498ab144c38587090d6a1f5c18e8d1f09de35f48da85e70b32168c0b382f708360e842ed83a70732472414291cb18aa0b0c342847498ab1c3c3858c5118aa17bc62b51cb851a0a6414b8d631aaa469471d4d638a2613bc38687090d0e12dc8d48d62a393347c27787d71afa46d45d891c58b3e166400284a89a3f1f5c2778d7d236a0bdc5d8870d0e16167c1d683a70cb2196c23d846f04ba000406891c504921e4400687111a3a347c3a091c781f602428e2c70d0e120a3414c82970d0e02cc6b851c3852e35c25d8c3a7074246ac1418bb0a3830a641274bb3902216a25d8cbb10bce0e841d581f70b32168c20d870f0e12164470d8d9b03b6100c5ea8bd30c2610c45e64bb1a352179c1d083ab03ee16642d1841b0e1e1c2c6ca81db04ca2eb45d885ef176546d617b870f0e1646d470b8605039e07946ca91ab1c3646fe132918f237b056c8ddc7912373215c3b651b585ee1c3c38585e123260fe430191b5080246de0028de6a36b365c8d58e2f2367463c8d8d1950b5146ae386870b074e0e84140865aa31f09941264d7d85ee13bc387870b1afa38646e991ab07f2353c8c78e2d0c0a073c07d80e300921d548d7c8570e5546b62ee9192a2db45b43e951ab89de1c3c38586031c5a46a62ee91a78b52203c38987d32341463e2ee870d0e16469471a865908f612648c78deaa34b099c2d491a3849a46564088db9904a1e5a3ebc2f709de1c3c3858db91b8238648ca86030fae38b28b8d171037d1f5e2f281d7037e1e2c38b87d72343100c1f551959c3217948b5c3f9232536e617b870f0e164654301916b0bc2178c6dc516b87f213bc8b551798cd6312a8b5c2f722f245aa8cfc66919e545ae3c387d322d60fac6dc519d8e1a1c2c13d865aa33746441f65195a32a36d28ccc78b232f1fec3eb5195a2d61e1c389880f22c616a28c9d19107d545ce2f1917297271c3c386870917322e4c30a8b3aa32345e43e9518f87fe46361f5918b87721f448c4c8570f79461e0ed8403230b03ec0245183a2ce06fc8c0c1d31b3145fe3c381bea2fb16a48b781c0a2f7210c3c351798e2645de40785a8a2eb387c6dd9173a2ce45c62d4916f8f0e45b6421880e8ef321643bc516b83fe45a62f181c0a2cf07fc0e051658e1e1c342dd85b918d9458e2ed85e31b7d45862d1859f07b1) (ReplayFast.packedGroup 6 0x1c2c38486ff0b3e166464f8c9b193a00bc640844909aa16d47178a4b02aa2efc11485f10c5e20b438e87c916ae0f3c1d884a88f031c8c3c04b578e122d5c4d2802f1902005c00f9221120505565258e2f02aa167c2cc8dcb09512d5e5258e2f0b3e16641d683a70952000c0684a4b8e121c3c64d870d193a00bc64085b509aa11240aa870b193e1bfc2cf83ad074e19045258bbf045217c419f862f105620b438d871d10ba213436686910a660b7c62c8c849497292c386870b0e1e00bc32d85d902aa0eac1d0815d03ed292e32087090e1e326c3868c9d005e32042da8d4d0e16327c0aa8e230bde32142f88bbf0b3e16641d683ab074e0e840fb810f14962d5c62cc9a51ba203425abc1510e121c3c64d870d193a00bc64085b509aa1bfc16f80830d223164428815d0e3e2d5c3bf822d00460642717c7090e1a32743858c9f192a190c90f8e0a805f0554384870d193a1c3c64d870b193e458464285ef005e32543218e2e805f0efc017801707b7167c2d183da9c5f38bc90fc70d0e1619628b0c1550b46166420f87090e16327c914802f002e1c3464e86ff0b3e16641d683a707420ec41dd8c950c86134429791610b661a44425871b0fd2123c06889a5010a487a8b0c02f002e168c2cf83e0805f0554384870d193a1c3c64d870b193e168c2cf83ab074e45842d985b716ae00bc69583e3036617c42f78bbf190a05741dd8c590cc21914697402f8e121c3c64d870d193a45842db802f16ad45860aa87090e1e326c3858c9f0b46166491a85ef190a48a49189161083d48a6384870d193a167c1d683a705be48cc91452318e121c3464e8c950e16327c32192310cb234ba918c7090e1a327464a84d10e16327c32186ff0d22214438f877f0e1e326c91a85ef190a17c45df81550b4616641d583a12462107c0fb83d502a2389c0c8866102ba2d5a91ac1551c0548ce16e82df16ae00dc4d25231845a08bc5ab8035120545860aa87090e1e326c3858c9f077632142f78d2b07aa388a0aac7090e1a3274387870b0b3e1664301815522c2134426a8c9519020eec250522f845e1134317522d86761b328b0c1550e1216641d683a1245a487c8b085e70e121c3464e870f19361c2c64f86ff0b3e0eb41d3853506821b34915885d070e0b7416f871b16ae269441580d10c5e00dc2248c80a45b1c243868c9d0e16327c2cf85990c82190c2518c94a4570d0429a86910d9a212c6dec85f10b90556387870b22c2179c384870d193a326c64f86ff0b320eb41d0815516ae0b741168dbd24561a44425884d0e361c7442e882d0c5e15fc3668341243d48ae384870d193a167c1d683a709aa136464089a5005a03426dec1550e1e1c2c30281cf0c064584384870d193a327c2cf8599074e0e8432086430c8a325462c84a9050a0a2c20783bb04b62fac2ec82f71b7a38542f29170a45303444d252218b460eb41d580808f871f0c1dc4cfb8b5233ec40547c38f8a1c5e678815a82ab1c3c385860307f218140e7870d02fa488432c865b08f6126412e815d1b2605543ba87170f860ee46f052278eea48963fd87c2a4431c24387870b0c0a0e9c1d0922118b236ee0ae828a8eef1ddc6dd83b8a4431c243868c9d0e16488464f522387760f62910c6451c15487601781b2a2c31c243878c9b0e1a32742da8c810e164874301916107761c2c3848c9f0e1a327464a86431c154586384870f19361c3464e85b5190216cc8b047538e461d4a90fc10f14954876384870f19361c3464e85b5190216cc2d1859f07b21c3c38586030e12326c3868c9d0b6a32041dd8658a4370ed490cc5a90f7a485e42b880aa42b07b430252138e1e1c2c3024dbf863e096a6d3cdbf1c5a07fc6d35211863e03ba907c12501e1483638587090d66145c306520b84da056a904c70f0e16180a903c7090ade169a902c5d30d51286e90283350662286a902ca0f067e296a901c3990b2204ea8f3c58923ce123a8ffc58923fe1bb2900c58922ea47fe43487fca3fb11d428d51fb80a601444a651f9877614fc20b463f8e1e18fa8fbc3ef0865262e4aa804f131547d63d8838ea2df16a48b781bca3e7028c4cd51f187de106a55ad1f100a6014455a51f195e2013c60951ef835216b40d951e1a3c20e3a8f6c15d036547ae3918808965f2d5c1b38b2e8f1f217c3c751e98296151c08651e78ffe479642f87e8900b1c844028588a3c70b34335838f22ea47863d7886990d621a28efc3ef0a35477642f879ca3b709c41c7879d10be1ec28ecc4e90d4d475e07287e10eaf210c3ab51d58626474e158825aa3a3175c35451cf84720d2c0ae81eca39b0534067859f075d1e7e427879e850705741a58282a3970d2c11c83ae8197053406551c986d60c8a3c4c8250f1146de2f285dd1eed033e0a680ce826b05241b78134a32b1f4c3f046f18e02155c37847a990d61ea28c1c31d039945d638086f08f6b0e3c41788310f69459e2c487f510d61ff23f9c86b0fe5458e41487db90d61f6a40cc8571031203640685a89c6b1c3c3858709189a311c2f78c229ba3168c2cc8003083d372e1d583a1000a07da6e1c5a3075a0eac03e4d8783fa07023c6c70f0e1a361a38cc7190f1936ee38c87c49b5f17941f68d8ba332070264bc70f0e1a16e42dd8c969b0f16e42dd8d049a9f1c2c38486b28fa7210c3e9460d8e16)) (q (ReplayFast.packedGroup 6 0x1c242cf83a7070208ac0368b97024600dc58d80a9019d2fd6384870f0e1a34443a58831139e0b643858d130c8a212c37f859f075a0e9c348802d01a12d5e0188033105904863ff87670e161c243878d130a6a050c3868d110dfe168c1d683ab0cd200bc0538b1b0ab21624090804b00de01f4497402d805a00ac416483185b2050c26c808301791dfe418877e8f670e3c05f87b30e9b213c3a64b1f9b36354c1318dd4963b1ecc1c74b0d8e9a213c39c47ef8b46167c1d583a703620f8440847218e421fba3d3c7230f4d1e8643587a09597214c3a8c8070ea129b6111862e94971c3c38583f90c0522d6322922c905f22d46f0482d8e1e1c2441685b5105d20b63878709105a33424dbc7650ff924d62c4873b8e9a213c400471f8e3e1cea499c8290ecb21ac3b2472b8fa21c4439580488f271e4c420c8591081245e2348c57049522d669283c91c012146040892e905f16ec5cb482d8b6e2da2408c70f0e1a17643848d11139e2e5c66885bb004634a23bdcdd7238636b2389c3b9040f489c0ac41a98e26081c90487090e1633743878cd70e1a16641d683ab074206a40fb8bd50be234ac0878a6d0076245c01380290bb11c56391873e83531c241d380170e260eac103871516e616b40d44715802e1c242d1859f075a0eac1d380810ef6245a389c20724120eac1d081f7040e4824384870d19b61c2c66e870f19ae0eac1d38bd50be2388c2da85b7196e48745b945e9851a092a19dc71322fd081e0a8870d0e12336c3858cdd0e1e335c2d1859f0b320eb41d082070b6616d42db8cb716e609bc48b85e9028e1c540ae8c650676043c53683e105b2005c01b89b709b2020c060879d84e247743a547158e121c3466d870f19ae081c2da8cb70b6e2dcc13789170b320eb41d08bd50076043c53645e98e121c3466d870f19ae081c2db8b730e163374322871484df168c1d683ab006a0202103c26f0f3a1c243868cdb0e16337410386431021081e2f4870f0e1a1c2466d8b7305ba17642d68151040d1e762f485ad0e1205443868cdb0e1e19041378b730bb20b74103c7090e1633741d08599075a043c53683410a6a050c2cf83a70f3a245c10380170ef7007406889b6840f1c3c3848cd7089a08b43858cdd0dfe0eac1cc81910ef61df438d871d10ba1ce43d9882d0d9a01dc1c7862d0096081c10d8e348f3b1c3c3848cd7045a1c3466d86ff0b460eb41d58081002e00cc0c889b70efe136438f88510d2109be384826f0e2b0584632426f8e1a1c2c12e865b0e121c2c66e870d19b60b6419d864502a21bfc38a826f0f3a1c6c425869109a220468e28cd48e2b17a4386870919b61c2c66e8645048e0e9c1cc85ad0b5636ac71d82c3053200ba2f4c3a124120eac384870f19ae1c2c66e8e230be22f540f985e90e1a336c38a8e270c8a38ac38587090d6a0bdc18e85a92346373a38ad2090e121c3c66b870b19ba388c2f4870d233a373c32d825d0e291fd690c83b88f8f202c2d447158e161c242d488110e2a1e5c12682f70d6a38aa361c5a922da0fa21e7c75f10be1d2a114c71f105d0556017809705a21c3c386870b0e121bfc2cc83ad074205543208229163e2c6c58e85b52456043c4f8422982aa1904049802f012e1b0c04e82d10172167c2c883ad073204e490f82290f8e467412d831b01da1fd41e784c108f11fd62c88399075a04f41e2870f0e1a1c2c38485a30b3e16641d583a707421a1c2d585af0976085c0d584991a4a00e402d81ed07ee181420b8e171bce369c2008c228f8f0e9c1d087c705010f3e387870d0e121bfc2cf85990b22128425e83b11a12342c2da8691079e21443e5c8310f9508a6386870b0cb50556049802f012e1b0c04e8591075a0e640aa87f5045204f23fac3c50e1e1c343858709074e0e8458f8b1b163a2c342da8643010e34bc7138acb0bb206941454229874e0e84114828b0f8f058c00092131a5508a60178093012e027436181550f8e0b443868709045234040438c728453024c01787090dfe167c2c885b50fea08a4317882d0e3a1f2442683cf0d1e122c33184c119f11fd671385ab04ae38ec14d8dd48f8f1c3c3848599075a0e8467f80850e4f043c54946c38e1e1c242c883ad07321124225843f163624bc677805b027905562cf85990952128c168870f0e12168c2c883ad07560e640aa86c3027a2c6c117807d11691b0e2cf859909521c3c38485a3075a0eac3618b1b045e22d400180808d87167c2cc84a907621c3c386870914960f3c3e5871f10a21b0c6888223045e312c02c89328d871c3c38486ff074e0e843488229234e31c48e2828a84531c2c3848223045208b411786c30c8a24d402c8c4c8d871c241d383a10d86016447c88dd1b762332361c709074e0e845fa8ba71b762cfa0aac3b10b220eb41cc86c302aa04f2361c70f0e1a1c2437f8b1b163a16d41e7862f0f92213c4164155809611941d882d1028a1c3c386870b0e121bfc2c883ad073204e40698a4b079e1f1c3e487cb0e4e1c7438f87f50e7220b442880770c5e24bc6898d111a12055402d869108de1b0c6778d0d0a9e13da525c70f0e120eac1d385b316ae16d42dd8a4b172d2d5e2d9870f0e1a1c241d583a71a2216e45cc8a4b800a000c0d9415580960b440a2870f0e121bfc39c87b300ee0e3c497835f00b2311a017c70f0e1a) (ReplayFast.packedGroup 6 0x36406a8b1680631c241d583a103e600c4453804111b900c601e803f143900b61d08599075a1c2438787270e121c3c2d183ad075600b4040892f006600c201bd20903ed00ce2d180330b3200dc20b402d806600b4049870b0e121c3c68983410a6a1c3468886ff0b4616641d38399002e01b467f806f019e273c26c82df00ea047c32080ab035247e420d8cd10bce0554366922b10ba20b438d884b0d1a198c0bb82c881571c2438783ab074201045f48a4b0155047e384870f002e01b467f859f0b32000c25440ab800207da03ac143023d01be01680930e1e1c242cf8591075a0e9c1cc80d302722c6c06b80ab1a1901b6019802d01261c2c384870f1a260d0429a870d1a221bfc2cf85990b220eb41d383990c86134403680d302722c6c06b8d0d0a36119436488610e3a1fac246808500dd01b6384870d0e1e34443858d13005a024c1a085350b3e0eb41d3826e806700b4049870b0e121c3c68983410a6a1c34688859f075a0e9c01980d300ea005c0368cff04df01bc268814305be021408fc0c1079e0412036c07500661c3c384806d1a1a14542cf85990006128203ac70f0e1200cc069811f00ea33fa08fc7090e1a1c3c68883ab07320e841d3802d012647344e782df09b2168c1d68081125e1c2c68983410a6a050c37f859f0c86021408f81050e361d843a5884b0e3a030434887eb003e16cc2478cd107620f8a03ac47b0e121c3c1d5839907420e9c0168093239a273c2d183ad010224bc019806d1a1a145403a8cd1003e349c01e846b03521f7401b87111a421ef41dc40758b3e16641df84a080db00b404987090e1e167c2c883ad07560e9c1d0839909de01b42bb85790a9e154c2a68cef1636342409e804b00b6017c4978c4709761304110866308ee16bc03a91cd0b561fba03ac02d0126050c384870d0e1e344437f859f0b320eb41d38017000601dc06684a90e72273c320871d05be2134346406d89de00cc07c80f509de00cc069802d01261c3c384870b0b3e16641d683ab074e0e8403a826f0636033403689cf010a33fc1fa83db081e12a48ce921487b7168c2cc83f5006e107a137c03301a60e841cc832507ea09bc036c02d01261c3c384859f075a0e9c066806d139d09be01680930e1e1c242d1859f0b3216441d683a7074203344e78083010a31c467f8281050a2fac20f8499024200bc04e84bb1a1104861d38399058216bc162407589de353a019c02d01261c3c38587090b220eb41cc8139163600cc68680d70d66360a036c7090e1a1c3c68882df09b21c2c68983410a6a050c37f85a3075a0eac082875f0e361d2c3ff80c10b12005c03a8850806700b404987090e1e167c1d683a700de1c24387803300da33fc0428d3e80671c2438783990b2200b404983ad02722c6c08b812119fe033c4e780850065033e0168093019d0486384870f005a024c1d6859f074e02ae036806f819a273a036c7090e1e0e642c8802d01260eb409c8b1b0b3e026404b8d09005e11bc34284bc80671c2c384870f1a260d0429a81430e1a344437f85a3075a0eac32184d10d922174430871b0e3a1d2c3ff87eb0b12123c20281a907de33bc221843f125e3344040826f0066005c5cb89cf05ba030201bc70f0e12000c1de83c119a233fc0558120805b1c2c384870f1a260d0429a870d1a221bfc1d383a1005a1c6c42e803700da179c45a86cd18e21904145406d8e121c3c1d083ab006e07dc5f485a300da0eb401d892f1ba20202036c0370e1e1c241d583a1035248240fb804117d100de000802d0e361c2438783db0c8200dc036812119a101b6384870f005a1c6c08f806f19fd00de3878709023e33fc2d183ab075a0204497859f0b3200dc03684a887b71c3c384802d0e3621743858d13068214d437f86c8806f1c2438783ad074e167c06889cf010631c42d183ab010224bc01b881082431c2438785a307560eb4040892f0b3e0e9c0688d1d003e273a08fc7090e1e168c1d583ad010224bc42e87e90e16344c1a085350e1a344437f85990c86134436685e70156123c01e83b1083e06a2055c70f0e12167c1d683a7010a03444e7406f8e121c3c2d183ab075a020449783db00db0eec018c03d035100b6384870f02861c3468885a3075a0eac3a5884b00da31c401689cf09b20b7c05f8017010224bc00e8b97006200de0ae803b17d100c637f83ab074e0e8414581b30c8216cc348402d8b3e0eb41d380cd10961c24386870f1a221bfc2d183ad075600dc68484cb005a24bc0408b57006200cc5cb85d905ba353434780fb024100b6384870d0e1e344401b8d0909961ffc3b3870b1a2614d40a186ff005a0dfc169802f014e2c6c2ac858900de048a016c7090e1e01b463880371a121c2438786ff10961c3468884cb0b3e0eb41d383a101a20004016828b0c821a4201bc7090e1e1ec43858d130682050c3868d110dfe02a40558b1b005e0b4c1b0838f0e121c3c3b381430e1a34442d1859f075a0eac1d380d1006e1354497803100fa2d5c2ec804b1a9a03ec08f44d58e1e1c24115802b172d00de3878709006600dc497822b172d01b63d887670e961c2c384870f1a260d040a1870d1a221bfc2d183ad07560b6441889cf17ea15dc26584d51a12334406780a901562c6c0178361071e048c025807d00da24ba067c59f075a0e9c066406d8e1e))) (q (q (ReplayFast.packedGroup 6 0x12c21b83f30b5a00d40ba8e01077a038201ac0cf009600d46e188b115fe013c48d43bd8b46167c1de83d880ff1c343848ce919ca321c03f86671c6122c60298057116104860908e1290971c3442548e78e1e1c3455b407f8e1e1c2c6718ce70be22f6201ac04b0e1e1c3438483ad0b460eac6138c39187e30ec55d861300a238944738b370b6a01fc01a8c168ef71dec703484b95de2f3459d85b5166120b618d825a8f1b033c0088da481c31c340708bf68ef7109c6fb41218e161c2418e86b481c31c34547878d1439033e69c87090e16384c359877b02420eb42d183ab04220724067851310962ce403280010101033e3bd85ad139e048410881c90e121c2c70986b5063a0bdc2d7870d171a05dc0678beb02c60004002865b105e301c70340cf8ef616bc70780cf0ef61c243858e130d6a048435985910642166428d82110392300400340cf8242384c384870b0d6a0c843bd85ad063a08444e785af0b3e164425c8b8d02ee0bdc35984ef051a381c6e483a707320b1458280a702221c341d080390502016c32d824f0f321fec3ad882d1af6033c070482d874e0e84140859f0b2212e44168be90cca2e4c60591651c161c446c94c0b8e1a1fbc4138c1a971b16440908e130e121c2c35a83210b321acc28d877b0b5e167c25c8211039216b41d683ab074e0e640bd815f036600ac5c680b30271301e6038dd71aaa38c471d85db2349301e700859f0b2212e4387870d105a2fa470186650c4e3332602d1bb049930061d583a118ea07da5c6c1210ef608440e487090e16384c35986b507560e845c681f6960b02c4582806097ef2a3c66585b716c52fd62d492170ed92f766cc87131bd51dee090877b1c252f6e2ed8bb28ef71c2438586b506421dea5c6c70f0e16180c30283ef038601a259cc70f0e160eb42d185990b220eac1d0843100ca02040fb8003082e180a3f7c70f0e121fba411c84310452c161d685a307562c12577c70f0e1a2ce2306c0ed00d10a765fa8e0e824336d4709829d024216bc3064abf83a206fa306c7090e162f7435a412187560e6414e85af042e1c243858e130d6a1acc38685a30b3e16441d083230a32145c2188d391496048425d8686853b384c14e860d1a72167c2c88abf097216b438689cf1c0e383c5ab8bdb02f205d44168aef0cd62e325edcbdb056e05dc5f48bf59bfe12b46af4be9905a2cdc30a8a8f8e1e2a3a5edc70d0e16167c2cc83ab074e0e8412b817b02c22f6a58bc2b7016d2afe384870b0d6a0c7c35982f70b46164428984311c0e178c55f81f922f92afe1d6859107560e9c1cc806900ca04e415b825702f6058401391ee8c1b0a742d687090e16384c35986b50e1e1c342d1859f0b220e841cc83230a3203b428b8431097234e44e78b1700d204840ba8e071c1e3804577882d0cd6199c682861319c90a767098d390e121c2c35a86b309de18345ee83ab0732085c38785a30b220e9c1d082c3064614642188a4b053a00bc3f28abf1c1d183617b83a7073236a471b860d241a0c7c70f82c31ba60a6468f84ab095a2e8c6b64bdd863e1dee3068da4853b0a746ac877b05363672547cb8b0f1a3322416c70d0e1200b44168a8f0b72334a5c6c667171a1e346654bdba3de000c250865905152cde387870d166d2f362db85b918352ce66218b390b7630625d1c125016d2e6609280f6966f30ec59b85b718712dee413870f0e12329430a8ca696af16b47004b538e1e1c343848c07181e30346058bf70cce184c71b4b1b9b2e11b258bc3ad0b460eac0588063160b00940404aef8e1e1c345778c9718f616dc63e429d8ef60a6414e8d5a95df1c3c3868b5116a616d45a446698cd2297255fc5a30b3e16441d383990862292c26082c907bd19a6334861516f233ac2dd8cba956f2de45bd85b516bd2a3e3868709105a2e621efc70d0e120f7a52ec70f0e1a30ac61485b5182519a63868709105a33ca1efc3df0cd2199c3328c008cd31c2438683df005e19a461f4a4b824a01a2410c859104128762da8b8c93e30bdc8be4815902a16a24e7c5a30b3e26de1ec892f80060f82474c5e50d8521762ef917090a3184c4748051157d21363848bdd0b460f942cc841b0e1e2f345ed8ba30c2a20c2425c5a30b2210c2418c4031c59209e30e8617005920463878709160a2c0430a8ab68fdf304c660861519751fa62cc859f09520e9c1d0828b0e1a352470a8e1d1bc6365470d826d09161a2c63547cf8286021416d80c08f7b0d4408747b58e0e08b42dc862e8f6308ec03e476b8bc218841f49197104d1d9e2b286fc8ec715ac25c43df980a45e461d43dd87ba16741ef4761889e47da3afc4570a72169a316c7070c591cfe32b85410dbd1cf638582ed0ca61a92087c14b021d1cee1d7827303d91c9e1a086ca8e4715cc1be85ab0df91c7626e856908a2169a21ec141087a015c38dc589136e048a1e5c4cf07660f2a388c26504da3df237fc2df09b215e62c4873b0179135610881cc85bb0b740c843e38e7e1eec3e743db900e1cf21e7c5af09810efe12e865a84df084403441a98b461664909841e82ab14d41a086cd020a047e43288070ec500ce0198a8f14ba036c4f8403380662bbc06b8cb0819f35ec07d8d4c81570eec20f40759b06371417e8dd880df1c8c3b540318e1e1c2c0d4860b006101b63da862e8067) (ReplayFast.packedGroup 6 0x21125a9c0111df52cee0068e7296730ffc3614b3789be1a8a58fc26504952c160e9815a96071a2c3264b01900216a2421c29b10852bfe092806095e30c1c12c4aef87fe2aee27a9192951f0c345474ab784ce092a547c319075d29b62a48355021d297617b81be943b1db43c849cf8f36092a4c5c1d310d5247e12e824c923b097432e491b80064402473c4ad1f8d22d61ff8487077122c66c483aa90d7062c0ab485f837e21660ad885785ee1faa428c60f0ee9213e02387310f1521361a986dc9097098c41348438912099c48b48399a2a06f241bc6d10d7120c624387fe905f0994413d1bd0495209617b881b856e096a40bc2b71b7d204e3df877d0bf1204640688410cdd10f61b2843c901f09ec401480b8d7a0bdc27786b8900f45dc8bd880703ae06fa403c2f722ee1df42d49197234213bc35c86bd100d20261ff83b8900f075c20185f890070c7c12c48018c1e11a23ffcc4908d11ff620183e88ff70ffc1da47f789ea0fb23f7c25d02b51fae12e82588fd313d423647cf8c561f3611487668f930d8c8f1473b86961cea37fc1450dfd1c8e381922a8e131c243914155828605523ddd1fb13151ee626987ce879711141e547278e061c9a3dbc70511691ed63838a6c8e1b1c3490247b185d2472a3d7c70d23a11a4638286908d1f1c14347410582860412376c7010dd91bbe38086ee8dd71c04375468d8e0a1a32363c7030d8d18be383862e8183051406040bd828a02f205fc145017d1b2638186c88d9b1c0c36646c58e061b12365c7030d9518ae383862a8f571eec3d547ad900e1f323b4c8070ed11e6e3d6879a8ebb1eb43ae47478f5a1d1a399c7ad0e651d6e3fd875a8e8b1fec3a247318ff61cc2394c84f0e511e8e42787ea8f2f213c3e4478d909e1e8a3c4c85f0fed005643580148f0f209441c4759904a1d623a1c8250e851df6421881a8e5b210c396477b90b2205a3b6c857106d16a640985a88b1320242c44767900616223b0c8010b111cfe3ff85888e4b1ff42c4438f8f6e0e3a00ac72500291ca6394801480ef051c03b41238282048a387c4490f691c2e2b187608dfb1c243b346fb8e161cfa37cc70d23b11b8e0a787b08dc31c1c917428385d20a0a040c14f010101ee0a7807a80fb053c03e410b8296042a084c14b021104360a5810c827b052409e4139829204e231ec70f0c7918ee387863a8c731c3c31c46378e1e18da36fc5e507d503460a680d0819b053406646dd8e161b8a354c70d0d511a9e38486fc8d4b1c3435346a38e1a1a92350c70d0d45185638686a0826f052409b413b829204ea306c7090df5168e38486f88b3f1c2c37045998e161b7a2c8c70b0db910e61a891e8886b213c3be43df849e0a740df43ad8d7a1ae21d5c38f0b1247ac3dc43a78f5e0e3a1d0c38f0f761ee21ccc24f03820a763c487968353049403141218ce21b9435d40e183a616a4407880b1086215c3c3876d019f06f40b5815680ff178c2ed90cc80eb10e42c78434806f0ffc8d6403597ea055a018c5e107d900be30683f6804f06cc0138060805b0844525402b87be00b4067804b0e1e1c2c2d185990b221e342d68175086e00d41de88270ef600ac0cb815f000a181441784170fde32cc4188e18805716442d180cf00961e3421b83df02ee05d40168035077a1dec2d7802f0056212c71f80e11b8616b4387870b0b320eac1d383a1235606cc00184170fd20a740f6810f0c0600c430a8e2d109a46046e0403587420e64015802f10960c942c885a3019e012c3c6843707be05dc0ba85af00ea2d4c5bd8e06805f16442d180cf00961e3421b83df02ea16b4016859907560e9c1d081c9039a00bc1de815f0366000c20b8036805f16442d180cf00961e3421b83df02ea00ac387870d075a0e841cc920316ae0c9c01a877b104e370c52e88b110a100ae1ef817d019e012c387870d0e16168c2c883ab074e0e843c685ad0b5e05d40bb843704ae09740b081b30056000c145865908f604840f6860503520fcc3bd802f11ce01fc6da820301c238fa03fce1910622f72017c5910b46012c21b83ad0b3e480c05784c100fe20440178e3690230eb40259203102200bc6c081131ae1239e3858709063e1ad2458c8b1009e24242da891c91632c042da8af090a32c0c027891e805f1c343848851233e00ba428c6650cd6322a425c02d0e161c241d083990d6a1acc28b832287bf1e342d68e010b22168c067804b086e212c1ef877b006a384a425c78d104f16b44e746698d1619ba1efc70f11ce0f7c2dd85b719750f7e387870d19d616e465e43bd8a2a0fda070cbfd0e1a1c246178667185500d6016870b0e12144c359402d819e012c2cf859107560e643c685ad0b5e12e401682191c0236d470382031c1e0f7c0bb89cf109500b62cf85910f1a16bc25c80cf009616b4387870b0e120eb42cc81211c261ad4359832105ee146c90180351c02381c07081c30c0a380c31385db005a383c6e4866b147d0a761d383a105021c3c386870b19d633b46338645163d0386384870b1c261ad419083ad019e012c9018e070e1e370c070882710a223b40288ac281c31644067804b0f1a1c243858e130d6a0c842cc86b30a3616bc2cf84b9075a480c01a829d1c0e16b470080e102ee02da070c5910b46033c02584370b5a1c3c38689cf0cd100d62c885a3019e)) (q (ReplayFast.packedGroup 6 0xbdc308527583b6055a939c8c5003e25b2938c2f7049949be2ed8d3ea4db12b4418526b895a347a934c5a1029e16940a6803900060f62933c26304994996349865aa4c71d3458e526186821b221e7c5a10b260f3a92fc1cf02b54976128828080bb115402e525b842208541915259824a2e6492bc0ef03eb14f408741f183e20e740fa5255845e1134316525385be136405f84c3961a01da25fc4c30b1a12fa928c4dd09711d86027836502450ff6223852d0ec10fee1fd83fd0ec1493e171823302e606c2926c2df0d19321e0088c86a37746ec12d8135826a0dbc09d84b5249946ee1ba91bb027649362b38478a497195c301524983d607a4195524786ee15ac34186a6a48b0d3c37d524389be1852920c7470f8948fe2b18436a47b114c31b523b8b221b742c5853b24731a9c35d523786fa15cc09d52358a76167a919c455010148c60ca82eb02c948be2cf865ea45b072c0e681e303be083c195522b8b56386202ec23500ba01f2914c2370c09489e2c5841ea443159435885a2a43f0dec1b881cca34f0dcc8d351dd86f6477239dc5610e75487631385f6a42f10041da521583ca1822909c56d1a9148366bd86c8a4130c8435c5205839607241b682330655480e2a3810ea3ff150c0874e019c022c0a40fc733103d47ee1e483b4a3f3136c26051f78ada04ea8f7c75d0fb147ae1f98605081618f28f4c45d0c79478e1b183aa883b078c0e54419883a165c20c51e189be1aa28eec56f0d4d47660cf817aa3a3175c0d951cd8a2611e28e5c1cd068a072239dc4dd0e750fb621383eca38b079c18581caa38714e420b51bd839a46c40e451bb86ea02b42b6813ca36308e41a2832aa35b11ac3a387e6a35705ec8d3c36b0399372e0a4814d1b95468e0a4814b063603ba8d0c21100c1467e19280eea33b1814303834f230315142cc517fa2f2114c31e843100ea090c2b88060a2f3114c11b863ca2df18248b6c60522cf116431e516589b615a4196516187fe0fa2777c36f0ace03b409c4e3f810238ee11a81c89c6f19ec19d4e3589be1a92718c4b708e91ebe17887ae9c5f029c06642d985b219143464e2d847607da715c5df0379389e20783f29c4b00640224e2389d60bcc0684e1f8486020270ec4eb09c21a1a70dc4eb0199171e2e3863e99b713ac3544c138a260fd2547c5390a7e11da015c02b19b51ec60158c128ebf00ac547473b80561d7a38ec02b0e39169e015873a875f00ac3d8432d8056169a195c02b075d0a26195839106590a1e144839b050d386631e8637046e385e0f081c89c2b11ec8da4e139b9e2c52707c1db19f5382e06b8a5a9c0f489441d4e038c9e11ac700c60f107537fe428846a9bef1e6c1264207840e0eda6f5c1cf0391379e5fa886a9bc712248da4de18abe0da48ff4dd984ce35b26ebc9e7012e250a49dc9db013224ea558ca6b15f603546514aad8a2e03c2403c5dd100d27564ea8ab101b22ab26eac3210395374e2568b009ba32a945bb8051118d373e65780d51519372e15b80ae9b9346e40ac4dc589ea11aa6e1cdb9049537061ff83b5244a17742d44db5890e1fd26d6c5b902ad36ae0e787ee9b5312b458d4da7840645f26d2c51507e936763bd880c90230a6c4084d9b8e3207026ccc6630dd9303e60785f89b2b1db43e34d8b9b160fa26c9c26d02b136260e8920a979b17945e683e89b07178c0de4d81890a2c0268acd15037d35f601480809af736f439f4d71a4320eda6b6d1b10495359e19081cc9abf0c6c0e64d5b8bc21b0a6acc82910d21bba6aac1ff22dd00d60e880349aa70b9c3524d4f828e1d9c3b0871f0e9a01dc1c380c09a9b07341f9805f1a930de409d4d3f8c4e303c2fb45f3884e080c2f94d398a2e11da2dfc68b0b7d17ce8bb917b0fa6208c2f94d2f80d2018c695c235010134a600680131ccd0e6617e83989a4f359c6b283ae9a4b04ac10a80689a431ccc3ec4d1d815e344627080d09a1736f48fa45f38be606f2615c3ff1855342623d84ef08ed34160058eee9a03014c03b4cff83ae45c2679c00d1d6133be28b847899d70c8c35d4ce986860c8a673c29b049d339609c806899c70bac170813b015d33760068eb299b70d2c11883ae999b1af46664c398d761ad429d8c3899af195c35c4cd5801a3a52669c4850c9d334614c824a999b1a2c3254ccb890a3da2660c27715e132f611e863a996f00347554cb3815e138425c4cb1a2ce13da653c6c10a520eaa652d225076932760068e6a992f478437747fb87921fea645c27b04ad321e0048e7c98fb03e40244c7b8fa246244044c7589162022421c4ad108531ce0eb804698e30b0c0574bcd979a1f622f9c3e90be61882633c49908ed31662778478989b48941dc4c4b83f20702621c6b90d6a0ddc37e4c3f8d761acc1a486dc98770a6c4254c39869e1b7219dc2e70d450b2e19d8770853b06fc14e824c858f0b2c1c982c6985f13bc2d48c27a44a309a615c3eb185313bc613c47708f60ee260dc29b147d305e14d8d7c982713f428485a6981f20643e34c0d893211d2605c0091df5301e1e283c2980346542354bfd872a0e8c16246718dca19c25fbc48908d12fae14d8b1e97d313d48da4bdd8e661f125ecc00316752f3638c81bc9727000c7584b8d8306055a5bdc20303792d5e1f486170bed0e6614c8398908b13bc5cc48019002) (q (ReplayFast.packedGroup 6 0x32843bf8b5b003a1ee465485830dba1aa46e785b30ba214d43938191195605442f881f717811dfe0f78a650dce09c40a7890725861dfc2268caa94cb0524573814b06d20d84019867718ed1b9e0a581ef14aa0524573839f0b360ce41a08c5b0dce373a3bfc14d134e052c52a814f120e052457385a1027e0e3c8fa87511b7a1b2465087af0b0632a429884d3010a0eac08b80bc8d931d4426b8a648b0719043288dcf0a6a1b22138c14f120e08ac1178b5b258632aa0f7c14f029204fc0a5895904e2035419988b303de15dc2c1857d09a6133426b84d916122c3c57a8b1305f619d401982ff0e9e0e84115822f154e2a2c588474f8b42052416d82d7154e2b2432a87ae85ff16841d2814910e2219c37686630d46190432882fe8ceb164c1cb86750d4d0bee0a4814b06ae0d7456b82dd8cee00ca0f7c14904e203540a788b30666256409f814b03de2a9c64b803309a22c4438382fb06ae2b5c33b8b130b6e0b6c115801d0292052c1cf83a9007603ec4ea80c103ee1d3c0a8877f05b90bee16d82fa992f256416d814f029203544598333027e1c041ae82fb81f61afa0f7c14904e203540a788b312b204fc0a5839f0b360bec0f7837f05a20b7c16b8ad716262b249618b11089a19dc019833b0cc619f458785570dda21bc40292c50dcf194c36e433b8292052c06a86770066053c459844d066616841d2813f0e7a1a9419d92c5162a1adc2d986411c7a1b2443188650452201437392548cef164c1cb86770d4d07be13880d50292052c0f7835706ba2b5c546803285b3164c1cb82d8951b164c1cb86458d021a9a16cc6b90c1907be13880d5029e052445985a5075207bc117863b162107be13880d505f6053c0a488b3066625642d0813f07422c74433874d14ca2bd416c8ac903de2c4c3d786410ca64b1417fc6c9162907be13880d502920b645648959029e22cc09f82fb06662c743a68a6515ea2a2c58883a70f520e84433839f0b3607bc36e865705062c2216cc13f04e2035417d8333163a1d344ac808305b20302141c085003203020f7c271066603540a4814b073e0ea49628b150e4e1b2432285f10c822b244ea828302ba091c0f781b505fd2a2e2d283a90baa18fa532c01f0f3f03ec06042fb82921c1c3828b1125862c4a16cc271029203544ac814f003222ca138c959074a053c0a4813f02960e7c2cd83a913d222841ad82d9151a1b7432082fb0ca6194451d8a7b065e0b5c04384d31a2e1afc50292c3151208bc58e874d0f3e03041388017003e05448e88a648d7f0074115926301810bee2cd839f02960b6454686dd029227a41ad89590b4a0ea454586bf0c7e2a2464b8cbd06620cbc17d8a19147635cc50285b71b9a09ec0fb4d73874a0e7c1d4815d03de06ac0ba81cc997b052c0a788a1045e136416f87050c82164c09f83970742215492686630d4d325e0a582d9151a166c1cf86eb8d76167a35fc59b073e167c35d83d58b260e5c1d6c5ab0d4d0b660a4814b13d20d6c4ac833507aa2a2c16f84d9075a1c0c0a5814f114205244f48593027e16941d483971c660b642d180330abe1afc2d9863f151208bc3138c968d7f05240a589e90abe1c0c0a788a1027e1344544822f089a0e841d588550d7e1a42268c5a5075218ea16cc7030296053c450813f0b4a198c16c85b30d1e21541d08227045e286465e8a8885b3198c71987030296053c45085a1029204fc2d2859b075218fc7148a890c4e08bc2da85b70bde17c41d08a65140a2ac450c887110aa1bac34684d105b200cc3208a7b14760a0c1dd849f04b61a0c23c43d5866a1c0c35e8149029627a41ad814f114225642d083a5027e16941d48d730d6e00cc71983d50c7e1a943548e291512198c3208627045e1bac43688711b7a0e8436482d70a5e28ec967c65514f50f56719814b029e22840a492cf151217bc2f88ab114320694698801f003a29942eb8a04834b16942cd81a507aa107a0d2c14f073e0ea40a68039034a07da967c14b029e22840a692c30ba22814966c039003a34c26b9c6bd0b260e5c6b986b90b4535ce35e8149029627a44ac814d0cee19d452280b5012e1ae46b952cb829e0524455822f15d129660a4814b15d6035c52c4e0b8292052c705493d8292052c0a6893d01ae2542964c0fb01794b1e54580d516254b1606a8535162925660a4814b029a256406a8944a58716941d485d30c7d382e7058aec873307fc1cc52c186f6086c820c5af0d4d3d6611881f69e9b3d347ac848720813d3624284891e994afe1828258a57b07440ab52bb8286051c02152b985d64ade27380d08c87080c2f1862089a31344321868c81d303a429e810ca56b02b42b68138a5670bb432a86a8893b08ec040449b8936127419652b1881e0fd22f6d20b04da16a42f6864ea55f0d2c14052ad86a608c40f652ab87ea113c1fb52a98d9e1ae2953c599069209dc12c52a588a618f2951c0d904993896712808ca5430c6c0e5529f890a2c0a94ec5e30b514a6e13d865ea533084c105832aa52f1964176865ea52b0964170825aa527098c948c15b049a4a3e0e7928d85ee072a8b2c44f151e11e48b28476a517121c23552898bb61f1a943c313056a096a942c1d1238e056c941c7430ee54a06713856307e949fe367927d8d721ad41bd86fca4f70c5c90f86baa4f342042ed9082a4ef) (ReplayFast.packedGroup 6 0xe400e8d2c947b18fc5328a530dce03fc0a78907029a269c0a48ae70156179c09f814b2552160c0198701147a32ac117811d074215f4269886719521b343288cae947b02ac9548a3c94a71b9c07f814f120e05344d3814915ce18fc05585e7027e052c1c482d105be0b5c3d587cf18b619dc019855f14a6194c32a8853195214d426986cd10ca00ec01e880517822ac422685ff1955294e0a689a705be1f3c16887ab0b4238da373c14f120e1b9c01d8bc08dcf19040a7890701561b9c1178a528dcf2c44429814f120e02ac3738a53995617fc57646e78a6a1c0c07f814f120e05344d3814915ce18fc05585e70b420e9409f814b0dce11343e786a914ca16cc370883504520e8452982d116b61eac3d78677194200cc26b855f0ecd2c460a7890701561804576c03d194503fe07f863e95cb1b342238d7a80db08bc226806c959b052c0a788a114aa18fc0558227045e28642fe8a5a951714a436247cd889a1f343704a89829218fc05592a9151627d406b893d0ca22b8c0428d5693eb18fc545893d01564aa432085e70292052c4fa8033159a19443298a51151228c2566c149029627741b48553029e226449e85a1074a053470585290d8a216c431886904521bb433186a50b661b8452b85d30ba24b344fc4a8b81564aa4320863f0bce16841d2814f0292052c0a680d901b6224449b89f5006615441ae8a8b13de0cd4363885b10c621a411486ed0cc61a942d986e113d6174c2e892cd13a52a2e0a4814d029624dc328865313ca2764544c0871aad296e0a4814b15120354588490f8c7e16841d286a512b2053c0a685d30ba200e452d8d31003a008c4874a5b8292052c50280d5154d28f65118a3c94a70b6c07f83a0947b16841d286a5029e241c0a689a70ba617449668b5a944716941d486930c7927d62c983970ce6168a3e7c63f0f9e32b2429c63f0292052c709484983ca071a3e7c14902964b1a3d5c63f0292052c63b8acd01ae28f23bfc7c70eda193a37fc1d119f51bee2f18d548dd722ec01e89f48d831eac433462b845e18aa35fc22f089a1f3a1e7c25b08f20adc1e7468d84b21bec23b463f8292052c0798d768be30fe41fa45c785b61afa2c1c593072e1832268c25d0cbd0f5614c8d6c815705240a580f3015635da0f7c42704062f320d2cdbd0d9502ae0a4814b03de02ac06d80d909a227ac0a689370b260e5c0d286a70cfe16ac34080b513ce276c04e8d6b1ad2189c6b241a58d763842055c14f029216941d481a5115602ac226844b15d2171c56e40ab83de24f40558a5909b204fc0a4814b034a277429583d50b0600cc2a885f08b0705240d283d503de24f40558a5909b2052c4ee852b027e160c2f8c58905be053c45580190bdf1d4c3cf458383de05240d283818a9a2b94138c593072e19fc35340ab87aa05240d281ef02960e0405582710a9a1544572867500650f560a481a5029616941d487070e022ba401983d50c7d02ae0a481a503de24f426984d715c62b740a4814f1156052c4ee85a50b3600f40558ade870305240a788ab0b4a0ea4226844b15d22b742e8863e84e307bc0a4814b034a2774295813f100a1624432875303de05240a581a513ba14ac49e85a1074a09c432082838d5216ac35142718292053c455814b13ba0e7c2cd926115da1b74328865315c62b1416b8282834b0e7c2cd83810dd6053c0a581ef01ae22642688a57089a08bc0a4838100661c041388553127a04fc70586b70a5238cc71c85f10bde189c5078a4f1c52069452c82df09b20eac40286c110a61a420d2c14f029622640d28d31003e007452685d713f10e060a581ef01ae16941d483810c76295a1c0c1ef01ae052c3468a2304e2053c44c8553127a164c1cf859b072e1a9c30683810cc6296426c85830a52296c36e8641249a19fc340884914a628f43b280a30ec11a3613881ef0aa6035c49e859302960e7c2cd83a9072e1a9c30686630702296426c85830a52296c36e8641249a19fc96086811092294c0258a3d0eca028c091458383de24f426c82df029e052c06b8899089a1c1c2a9813f073e166c40288530d1a190436e86b88703164c1cb86a7029e052c06b8899089a08bc3838553127a0e940a4813f073e166c1d4814d0cee19d451e80b514a6025c1688d69099a35ac3138d270d261b746b78ca71c1509c60a7814b03de035c44c893d02920e041b48119022a0d840198a3d09a219dc52b8a59089a006492941ef83de16941d48583029a07bc4d38271195a136416f877f029629540a7890702922b9c09f822f089a1bfc07f811c8dff05344d3814f120e0524573814b06d2046408a836506c200cc9298c0918ee0f5400b801d249e2d6a08ec11d089a08bc080c10107550476117811c8dcf08bc26c82df06821b9c08ec11d022e0e3c3a892c88dcf0d0429a844d045e136416f83ab022a03ec37f42718efe07bc0a689a7029629540a7890702922b9c2d083a5027e0e7c2cd86e704e20b6c16882d716b631dc62d92c30cee32ac019844d0abe2a2c36e86a30f5e373c3318ca10a6a135c6f04a8b829a269c0a58a5502922b9c09f86410caa194c6548dcf0a62134c906477f83de16941d487070b0718ec655427183de29943738271029a269c0a58a55029e241c0a48ae70b420e9409f839f0b360ea41c791f5163a1d443648dbd086a))))) (q (q (q (ReplayFast.packedGroup 6 0x52c4ee852b029e22ac06a863f127a0b7c26c87050156179c09f811b0066154416e8add05b20474223844d08862b7c5748ae10bfe17ec8bc89d51c162acc19e86cb06ce342a08ec63f00e605240a580330aa2277429580d5127a136438280ab0bce04fc1cf859b100a2194393811d1c150b660a4814f115604fc2d985d505b10b7600f844b034b17bc2c4411b80e605240a589dd0a56053c45580d50c7e24f416f84d90e0a02ac2f3813f023606942d985c905b31f3457441a58292052c4ee814f115616941d481a50c7a2ba20d2c593074a04fc1d48397089a16242f786a7002e16bc0d8411b82920e0403940ff8b4a0ea431e40d580e618fc05585e70b420e940a78149027e052c0a680d501ae14ac06c88ab12a22bac08d81a50f5e1aa43868add0b6603fc57484d70e0e1b8441986c9100a0b442a882dd0f55069608d80730c7e035406b814901b22bac2d283a9034a4b2c141c5d30c79069632080d50c7e01cc06c80d702922bac5448e0b068214ac05585e70d9a218c114885b10d2052c95485830066154408d814f115616841d281a506fe1bb433186a50b66174c07f862f15d1069632080d50c7e01cc06c80d702922bac5448e0b068214ac05585e70d9a219c432814b2552160c0198701023604fc1d081a506c61eaa0d2c149029a25440a788ab0b420e943648add0bae19ec352411b80e618fc06a80d702920364575814d12a2053c455852b0156179c54d801d023619049548a891c160d0436688610e9a1ee45718655158a020c6ab411b8c7e01cc06a80d90292035c57585a1074a0a0a07fc44d08962ba42e88adc81ab01cc31f80ff13ea03541d285a10b561aa208bc8330f5a0f3207fc1490296296406d89ec81ab01cc2d083a513ea1a8a039c63f0b420e940a7814b01aa295445080ff045608bc5028a5b00e61f3c38685d314461a92039c0d501fe052c0a788a100e608ac502822114560e1c0a489e9029a25141d2839709b2045c05f8093012e02645228a8102e61a14164411781aa03fc56688530296053c4508227143202ac31f8a55045e296c2ff8a6b0a660e142f381a50e95044e089811b126a02fa039c14b029e01cc450410189b20b7c3d940ff8296053c06a88a1029227a4026814b01aa05344a2814f1142006408080ff0296035452a814913d20d6c0a788a1015616841d2813f00ee0f6c08b82fb0f9e1a8c16c873d255228ec68d832f071d0bee0a5814f01aa228407f814913d205344a285a10b260e941cb92530126025c04c8a4515020b1416483cf0979045e0a5814f01aa228407f80770e6a21a41ed8a55029227a41ad814d128a18fc33182fb0f9e494c04b8099022e291454086ed0d0600ca17dc1010296035452a814913d20d6c09f82d905f60e3c1978a3b0ce6173a17dc14b0c7e0524380867300650b660a6814b01aa251416882d7148a28ec33b85ce820303fc0a580d514aa18fc0a489e906b6053c45081010aea0b6401982fb066601dc39a82ff10d23662199c14d029625140a7801911410bfe0a580d514aa214c19a8703029227a41ad814d128a02ac2f385a1074a04fc39b83db1b7a0e3c36382df0c821a8c3e742fb8292052c06a89e9029e22842c985a50096014421b8a728203214c0a580d514aa0cd438180ff029227a41ad814d128a18fc05585e70b420e9409f86cb10b62194433886907420b4416f82d7148a1f3c51d86770066157c37688050cc6134c96786a281ff052c06a8a55029227a41ad814d128a053c450863f0156179c09f83a90b0a15fc223844d08862ac452d8a730bfe17ec4298a1b0d96219c1d082db05be28143e785d32549035631f80ab0bce052407f895901aa0ccc19d810106fe0bec3e784d905fe214c962872710c21d343cf863f01fe03540a4814f11662564199833b02020dfc05585e705fe4b14429872710ca1b2457a886304520d6455e835715ae005c00e8aa7249e16cc2ea86e114b50bfe31f80ff01aa05240a5814f116602ac01d89d50c020bfa19dc14f029218fc07f80d5116602ac383870314b62c542fd82fe8667053c0a4863f01fe0354459822f14b602ac0a5822713aa17fc17fc03d15f504060a4863f01fe03541998959027e052c08085770afa133426984d909ae2c3c58487cf15ea19d43a7803307420bfa080c1490c7e03fc06a89590156179c0a5810105a20b7c16b8ad70f9e2b2433b80330b9e214c96286b70e4e219442d88690d22155c587867d121e0cec52d4691829e052431f80ff01aa22cc09f8805089a1bb452d8663121d173e1cf859b0ca6047635d8598820304fc07f8333023a0e84433814f029218fc06a88b30156179c0a581010aea00ec01e89d5156218043658852823b053c0a4863f01fe035445980ab0296111c2268ab114b604662ff803b13a903fe0a689a7147a1f3c26c870514a603fc0a7890702922b9c31f813f0d2232ac117844d023a046408a836506c2494c60487ab002e007400f8b5b1942173c927469182922b9c31f8593029616941d483970d220da401983ad0c791a460a689a7147a1f3c26c8a530dce03fc0a78907015604fc2d283a90d2216cc31e48558a6a1b32348c7050bce1c8c3488caf10aa17f41d08227178128f652986e701fe053c483814d134e18fc05585e70b420e9409f8a65147a346435485b300da32ac38685d116b6) (ReplayFast.packedGroup 6 0xfd231fc4b308e918ae18e82588bfb144c60985f3a2ca0fda2f7d1b90f22463a2ebc5dd15dd129e18d8258894b129c2ca84a48bab30041f545cf86421aea2e3c1590c8e170a2dbc5dd07fe1fd22dac2f703f207322c4c4ef244a1f5c1fa458380263ba22bfced709163cd22bec3f307ee0fe42778c6c8aa712142438edc8aa346d4299c7f50a5713bc2f845238bba2d5a290c7010f9104562698114897b1c1c3e6406d828e01b2247c1470d7d0ff60a385c6879f05046f043bb8bba2ce2113c53f044d0eb60a383fc844717742f940d9844603621c3c40f25010e1610791aa8703127471f437f8bba45820aac70302a9044e329811280e71364039435d889a18aa0d7c53524c106b60d783a303590d6e1728e2e86b3075c7154357863603da19ec5e507d10cee29a872681570dc4055433386ea4ad2197c35124050bfe27292b285f70bcc66d42df88c2387a16ec2f31c350b661b8922084ff150c3de427187920eda113c4a10b3a107a0d5c353034b15042cf413f84fe059208ec3032531046e291858b0a41046615d825682270d3c17681018b32165435440ff8a76166206dc2410b924a9206cc6170c5903561d1839d24b902ae35885650c1901ce16f868e806705240a5863f020200cc03980ff01b60364055854d04e2279a055c63f00e603fc06c80db0292052c055810100660d5c54689da815705240a5863f01aa01cc07f80d9029a036c49b82df09b2053c44887050156179c2d0813f0b4a046c08e89d50662044c29485270a4a27bc4f089e50bf604644f5411390ce179c0a4813f02961624365811313dd04760a5814f0292224409f811d0b12111c22689e10bfe27aa08ec1490296069208dc0d50c7e01cc07f80d9029205340a580db126e0b7c0a788910e0a02ac09f811d13aa046c0d2c5290a4e27bc30089e0823718fc0a5814900e603fc06d813f01aa1c1406c814f1122053449b82df023a2754080803309b202ac2f38593074a0ea41cb811b13de044c3b382290bfa27ac11787cd05b20eac2d989d3065e1a9c4ec815d0b5e06aa08ec331044e0e8208dc0d50c7e01cc07f80d9029205340a580db126e0b7c26c814f11221c1405585e7027e0cd436583a110ca08bc113880513d6275422385ff13c1040606a863f00e603fc06c8149029a052c06d893705be13640a788910e0a02ac2f3813f0aa20d7408089ef0a520cd4365886510ce20141d08447089a089c4f089eb0bfe2752080c0ff06ba01cc06a863f01b205240a6814b01b624dc16f814f11221c1405585e70b4204fc2d281010a4e14944f089e50bf618044f589d50662046603685b30b6a488c4ef4101815618fc03980ff01b2036c089835d0aa21b9406a8149029a052c49b82df09b2053c4488705074a04fc1cf83970e4a162443487530dda198c333866513b6279c08c8019017e024c0804119829205340a58937029e22442d08593097a024c00c80be8227052c0a781491122111c22689e10bf627aa080c2c50d761a3207fc0d50e0a01cc31f80ab029e052409f814b127a136416f80ff2552040406b852b1156160c019855105ba01cc0a4863f0202035c0a788ab007a01cc31f810101ae052456e814b015603fc954858300661544295864101aa24f416f84d90e0a179c2d085a515be044c08c83b1023617ec70587230b660f6208dc149029e22ac09f8ae9089a069208cc1490c7e02ac07f92a900e6040406b852b0c82035449e82df09b2045457183bb1bdd045604280c1091e47943a541138292053c00c88aa820318fc039893d029e052c44c80190292052c31f80ab01fe4aa42c1803300e627742a9814f1132190406a893d05be136438285e7027e04040898a57022a0e141138a0f0bfe17f45278ae51c1504560a5813f127a053c44c814913ba154c0898a5706d2046c08e4113845e113408e41018292052c4ee863f015603fc954858300660da4039814f113224f406a8705027e14a4293852505fe382c5278a5114ae180432b822f141e28c419b8095020103fe039863f0232035c49e82fb015618fc03981130232035c0a58527149e1494528814f113203fc52b80d50bce013408a42fb8296053c00c8898822b053c0a58899089a08bc2d0859b00ee0f6c41986e10b6a12a41dd8a4c8227053c0a580730c7e046406b889901fe295c226822f0aa6035449e82df09b21c1409f85890e2a0064089807681ff052c039863f0232035c2a980d5127a136438280ab027e0bfc08a89f901fe2014432833b141e0ccc17d8a4e86770bfc0a585e7074a0e7c2fe8e0b0f6e36ec5184333829e052c01f889885f70bfc2f3814b0bfe17ec50d86cb1c1503fe039863f0232035c0a5811513f2053c44c844b149a175407f4115815618fc03980d5127a0b7c26c870501ae052c0a78899027e24f42a982ff05f6111c52785fb1c1617fc50d801d0456179c08d86cb022a21843a680be85ff052c29485271c1617ec52742fb803a08ac08ec1130b121c5403b411b829e052c44c85e7027e15fc2238a4f0bfe17ec50d8e0b0742219c36541198c7e02ac0a78149029622ac4ee811b023a111c2268adf02322ba208dc14902362a6c06a80730c7e02ac49e8149029e22ac00e814b13ba0b7c26c85e70b260e5c2f7883505b22ba41d680fe85b316dc370411b8b4a0ea408d92cb0b9218f208dc0730292)) (q (ReplayFast.packedGroup 6 0x2ecc89e8db90d9e247a959c2091c2d4a4684285ad22654a0e842914719ce003c17b84d51e514a0636786030c1208f4952527f839e1ea6367860886031ea4180526b8f3a0302931c00b1d5949860088f2c9e730b141ba80689e673ce42f08f32a4bb176c84e525580163a32929c0131fd549362d78fec8d271a4c32c524180263f5a911c013210d48860be817aa3cb16bc83451d7801e3f5a8e8c29b24d546ae77d800f1f8d45a60048e54a2c30bdc4984de18fc21d5c6f0515da242454e2f290bea29f45142f190bea223175c7cb50f38026422286cc0131e85173e2e78d66a04b1b3c30147f38fe640927ddc5e11f750f9e94583e70771432e2f090f6a18b079c18481ca9dbb178476e50a38d9e4aa435a916f20af0e5437e4d979b2e4a2a810c5e50bc2428a7fdc1c9041645ba7f8c40100913de62458ade9eeb1b3c7174f3588f6471a6abcd57156d3cc61be86a68adf1b3c6cd856f0d651f5e3eb86088f9f12b424287cf17d53c5e93f81cc9c5f197c32d86671c5d198636d8660922f0a6c2568916923b374c14d84ad12393c460e786069b371b3c6cd92a89893121c1f983f707f213bc6244ee38d9e197a1ccc5e30731347e68f90c2989331249454ee184ce281276ec4f51b513b5e1318e0b10293b462f1915c9d13453c2f0915c813f093c04f80e48fe7178481044af8fe612ba71fc16d049538f60048e889c73104471bc50307e938ce7f885e11ff538be27284a09c571a9c35948a19142055a51dca3b02b138a62438dd29c3f004c7e74e1b8bb6454a709c4870a55382e678879b25211b1e3638a889bdf074c37d4de18142039248ecd6d102211ec48e45f984ba17e23a9c75310e1373e6b6891d8d122472334c4850cd137368bd81cf14ad247e48f865e99cf12b43e78ce68d1f1a3c9444dc5a32e329a6e1c75722ed36ee8ba812300df01bc4384dad8d2619720d5c65d0356196a6cdc6b31b330dc435345458a8a107a6c9c65f0cb235ce1768e3489a31af42684d6f80223bca6b5c0111dd135a60088f149acb099c8274d578f221db45814d5580223c7a69fc1cf1ba920e60ff88389a6306145444d2d85fa28fc40a816f1b35349e8dc886a93b3101c0ed89d89a430d1c0844d1f8bc6453263dc26d091628162008a0486ff31ec1bf4d1b8916471a68cc5e11029345e2458f74962b177458a4cdb83162a2265ec20322d12c260ed91871612056a5eec5df17b932be24282650b761e443ee8469014a092a559cab3049d32b62f08cab884e466a654c5e10bca432a653c5e10b51328e28c83f48b9f477428c85ce9943076c64bc40701f62bec1dc4801880e075c9374669895a0a6c4008668962b177c58a4c77a3ae11aa62dc00f1da5315e00990848a570ee4295846a8383080c0e04c4d8026416a604c40724dd30062ed840703b634fa5eec1d314ad2f36244846a97832c248c34b5b8806461c69083ea96af2a6c40a474b8bca1d2a59cc42100d12c562ed90c49627121c6b84acb82860514045407380e62b2c05f4a658bbe2992360c6c106012c462428dc4961f101c502ca05238d2c263988774960b122c2dd4afb97ba012238bc1db0e2d2bd62b8813895df101c0ed804895db061495e4aeb83ae4612574c26d21e52b9e0e885df080e2762572c1db24152b8e20387f495c3313494e4adf81f628e256ec109068e2b5e1a881ca957b121c55e4acd8ea6219a564c18f0f0220d2562c489238d2af62428f78956703943ad87989563099c39e4aa78bbe06fa54dccf115112a3628c83f69513098c0ac45f98d7a17e2341ccf10d052a062ef81d305fa45c2539d0af201e0bf486c4a6b8bb64442532cbf514b7098c5824a599f6e176c7dc4a5785fa06fa047c0b9011d29560c28d928b8f062c2e34a53a0ae122c7ab4a5180263bfa4ecc5a922ee1f1c912877d237227641da4a4f8016391a526c09f1a3d228645085f6948b121c1318712947b098c6b64a3ba506023a518c267011d21464288d9294573f1c0058e72944727e47f14a1d8bba205250dccf11b25286618e81ca941f162c2cb8430940b49041dc49f980163aaa4fac48b0fe927b611a832a93d3002c75a49e19fde277e0058eb693bb276c89c85e3216d276e2ed85df217127666d685f693ab12144e9c4871f35269e1fc8c4c92b30de409c495189122c024a2c4db094124f61fc87f4840f0f241034935a43209c2103c18b040d243e26d84a8913322640ad490787e6158c28e45d589ea175245ac17d02b122ce2cb843691570d2c1a181ca8bf3056c2fc88a18efa1dc244cc1cf0395214e15d8dbe8f9f315c23447cd86e600aa3e4c5e310291ef617e879b014a093a3dbc6fd0d691ebe2ce84c08f570074478479f81d61e7a2bfc36b0655154e2a9857e8f3f0d1c086474f8d5e0d242cc474b85fa46ca39bc7371e62178c787473d85fa093239bc5e10bca3c4239ac58b0b1a12a2393c5970b3a12a2391cee51dc60bf4770470d85ca0332372c4750dca11e2373c5db0b511ade35b8edd04c63c5a372c53709511b360e787168d930564363cdc30ee510ce21985630d7f15a423c46b784ca09b476845bba37246243b68159076e16ec3264691943a193a347d18904e11a3627a83ea8d071e6c949467d8572095a33bc5dd243222d233ac2b704ad199e29b853f07e9199627286148cab0034723464789de) (q (ReplayFast.packedGroup 6 0x37c026805511394c5e69a800f1ab9166e2d2859b082d4c560118886a627164c0a781490b4a10c40314e0784e2381c581531182220372987c27304ad05de0bb8256a61b09ec32e530b8802463276ec36f1db94c2623c847709b615a426045918b221b7427e854108ed478626086e48cfb4c1c33e82ff04f6478423a53078d4a38d4982c4e508e91bf635386fd0ad611e2981c2eb04ad4c0627084e708e9356611f80808f13136c2a0832c86e70dcc1b683930722096c140413786ea02cc09b46ad869e1662316c0b30271168e35685a28af7448427cd12d09ea407a1c5c73f0f1213e21c1c58707160e0c2bd86131ab218b208bc1170e1d4bfe22c8416a5fb0d440f64e2182a636324f6c37313d937b622d84169bcb08ec0f64d5186d60b226a5c549021d0b0616084d50b5e0c6c16242c185820c6c6af82590056072a6a1cd431bca352c2458e209a8735446a184891bd9354624284871aa147fe1a691fea5f7125c23b457f85c215fa8d6c489235a471a3e6c2e114321f348c152f98d9e4aa435a85650a6e146a951d2a308d5442e807910b09ea4422977c2b1056e04e2969c8e720a14b16187820f03994b0e4878476a5830ac40bd52b58a720fbc28f52838556095a931c27b02c9474625b82bb016d42568e8811aa0ef0a9c93182569ec716b48b74ad795ae03ba665cccb20e641dc2448f5c999742546658f62a12b122c2439094a4c70aa4911c2eb015d474628e853907e53b761ba825a95eb018457a806490e3118431e47a78f4e21c2768c2b702f5071618d81c49c5f077c10481c89c17197c32c84e905da1a926bfc0d1015d17ce2f983f4831306240ac4d4d8a6e136c2b0832c9a3f10041f5445d88ba180a68bd2ab240e0fda673c2e105ce196a657c1fd0406424a654c4851a2d30ae0ed815a983715c421b45cf8b9e2a32526d2ab0a8e107a48fd2350cbd10f62ae843c8a43155c29041158a62045225ec1470979123e383848e80db1c1c03643cf8e020f3a3dec7bd1a3d24761f287f28fbf177c76847bd8bba32a206cc44101b119c62ee8c2a8bdb20ec2f6466f86f2086a334c34506450256337809524c6247c48e87bd05ee0bf45268669001e306a334d0bd217e12b414d86690fd24b1485d87df0d9e19c260dc4d51085293685a800f09aa3c8a48ec91f24c619bc04a91172242447c256829b0cd2003c88e8f1f123a42c417e8c1b19ce177c23d92c3223124762568df3042213540e4911b05ee0c5c48e8ce70bb611ec88c86cf25a5274e36786b2908713d479385e10f9f10048c947bd89ea1ef407287570f2a1f8412780a50fd11ef60508a4c8da30034754466f801e1ef4337926310861b4417e922319cd1b4600590868cdf1ef43e79263123e382c1d8821109aa472c0e482f713a6210c256829b19ce474423d84ef0cde0fd495586cf0da2107a421d051000227a23dec7cf195e12b414d884315024bec3de847b090e19bc3678f96908732bc14d84ad0f9e210c23283b1258242fc367866f08f61f5c12e8e2e995f498c3e788430c8242f497d87bd08f64ad2421cd4d123e1f3c1d8821109aa072417b8843095a0a6c67391d108f613bc33783f5255618042a24843a4c6210c9778f9c908733c43cd92931f391f3e931891f012a32bc3e78843250635fc97c8edca507135417b928313aa339a941c84313d1274e069824720a60c9c0af83848f9f247c93181670f9e0b1c4e99282a5f70bf49318f9f090e339c8a552f98cd227a2657cf2b1e4619a479447cfa4c602543e78caf1aff451c14d8d7e8f9f44d43e79132a5b3178c3e4871914ad498e2d7891ea447121c00590f39e9e37860008e548f7b0bf43de83f907ea13bc2358c771bc22932843ce8d000240da76ec095209200049314e0b9df6002c0008e469a9b003c56a8ed2923f247c0098c57a056002c0008e7c923f43cc04a801320fe315c82d82fd195e4214540908321021b3c94e85e30c1e205451f80a50f36247c2344c5780263d7c56ac48704c61ffe96c91c6893f07940e542c7890a382a04ac5ad0b56025497c8013053612b43209089210624742ed9279210e1b3c23d866e812b315c24285ab012a488c67382fd189902562d580952446004c83d8edd2105025687985ab18ae119404984bf090a091c16380d307624be4256829b19ce1ffc64782f707f2199c1fa849f0a1a139c6a6899f012a2b5297cc5ab2445210e00088431e9d4bde2ed91188faf092c4138799039e48943eb47bd87721ffc3de87c49c170994705852b8fce1f1429552f580123a52979c5e30dfd4bc6156817aa5df1f9c3e28e12a5db17942f1911aa5d71b3c8b752e983ca4b9e3678604a5cb3dd485d52e39eea4502970c4ef25154b7e2d690b4a5bb16b488b52db8b56447a96cc7430e8a1dcc96bc79925254b4e32f866f075e4b4a910c7c7147e46e4146922102ad4b3e35e92cea5ab0ab48ec52d3851a05ea48fc47b123d4b463f387c5090a14aa967c1cf0c114b362f2907aa59741342f09044a593420c2f0907aa10f421c8429081095a0a6c67386cf08d20bdc3ef86718d6a21043384843a0a2210c82752c783ca375245ac25d11694b1685885d7216d4b0e367866e906320c47af52c1a16e276c48e47938bc644e2337c65f0cb20974344824b0f2619ba6bfd0bb1afe450295ad143217a451c2f182fd1502) (ReplayFast.packedGroup 6 0x1932903d11f096e3f828e8d189232e19c26bbcd77237647423e6cdbf0f9a129a8b1c2e306550a0e12082829b770b3c0b482a48443112c1104579828a14c4042857897a7112c22488d704862f4a564c70f004216e456449338abe015c30e8dba81b3036402b8365126510ae220861701b2458c215520586261aec1bb825a82470d842ae8122a3e3007c16884d7017d0a26193828906da07228ded1bd12ee010401d88f2a37b0e7c44b803f146946c624a84769a9f180c9568606925f003475b44c3925e0f0a1c6c34906550e266a78389071a030626180c08e731ce438f874d0ece0e2405f51a39eb2359c0f84855868221528b2c55b087e20126bdc1430a6a35ec19d50f1899e0ecc8f345d18ba21be2856c3f5086118ee2fd863aa157159c09d4977a0be25dc0428baea0bf0224041897e8443013c1108076a0ab050422180512083157438d503d8b3a165424e841f05be18123cbc3ad0f2e0f2a5a7c45b09392a6627582f30d45252e4a58a9912de028c4b24a99812e02645a7494b954a252c04e8a988b470dc42d14fbd9f7a07440ed90b69f7b412c0eb90369f6f42d485b86272171377616b8ddc9f6b113c8f84f03813202fa657cf03195e417a7c4c34306da0caa7c2c5e103b6100c31388a09edf14649044f559c5e0cac18a8b149ab311546ac47b38e0213340a2836901321eca7a9c4e908a20cb2499c93302453d3609280ae9e233d2c0c38f529d33061473e4e75830a393a738c3c921a9394e7ec8fe50792399a71dc1831c9538467c58f931e863df404a8f489c1b2e042968b6e826f04dc09d4e0583ae3d5208fcf4d207a41542458f50820b047c0824dfb8a020fd2654cca9215612247b74abd957a42b26f9cdf304c609b48784df39f6a09947c14ddd810e03026e5c00d1a992ba66e5826315d1372e7c282651f6d371e7c482651f7936ce301823d03d90a161ce83a30509368e17580ca814b02c405b84e70149363e09280b09aef474425b85a101da11e26aec1d102b52b5e2b3856d08f115262b9837d20810d561848ad6833f066c0cf832a821b15241aa810c9a9b351c7388e7504ce39326a3cd471d3209b47294d4784ca098c72f4d3580223c32160c343065500c601882c093db00c44f6478980621e2268bc0311a2d17ce01885f28f9b00c43e64d23806235322bfc0310afd17f601885fc893700c424d411d8062047258ac03124592be60189248957700c494c473b80621cea4a7c03122c91ef601891bc8f6300c4902475f806246c2015c03100551cbe01887b08e3b00c43af46e380621c722d3c0310b4d16960189206875f00c41d7432d80620cb2195c031065504866df831f051a04822d0c2bb04b5166e380836316390e5e3128f10829f04b4697414d80fa1b8c71d414b8bc22aea0a4c0b1014b0b9406840a19bae290a018c03100060e5a04dcb150f7900c604d80a10292052c01880f107de053c0318d5c806300c43978001263d00c66bb8d8f0b421cbc018817d263e16b4934403181360fe42d080311b664af40e887750e622be402440318062053c0a491a1262d02862cd809b9bba1cbc0078e111b46328c6bb8e111b46304c6fd872f012a16942568e0d1b8e1cbc0a4814d0b42029404d80a10572253a2d2cda307ea13bc39785a5029e05246d98d351c0a178c23687e1001645ec0308d23000207e46a38d8e8b4b16946ae4da3a62635726c5c5e51b153576991872e9a2b074468a4397872e348a36fc4010dbd351e0e881bc859736240e882ca8ffb020c4d6472f806235722d2c14f029246842d0cda300624c722c9c5dd0ff910ce18e825a872f00c499340338bba3a22018c0330062372c0068da28067348c001803300620e5c18e8e10806700cc70884ef1bba00c42d08593264205340a480b109720e5c8d18d770b4a144c98984331be634d42008a191a8e073c39753198e020eaa8cfc4270bc21fda638c48719412be607d8d4692c32cc445c801f12c12ab659e8b7d00ae2aaa1d4c04f00a62be21cbcaad0062372c0a7814907520e5c10b8060955b00c469a8dcb233d24e61fc918c806300c46e3439f941a24e40438a14806305240a6824726524cb4057828d0002363c0188db31c220e7c6f985e5155a145c6bb82fd07492ab699480311b66091c708839f1be6179499680011b1e00cc17b83df83a245c21cfc39f072e144c0198aad06450e960e883de80630e940a68149015e00c40bc81cc80634ca40a68149016212dc63880af051a091c1cf839705ee4cbc0698327049e1e643a29197266613bc2898df31c0a4c640185333a6524cb40008d8f08ee11ec6a3933184c6471a996d329029205341d280af051a4cc4996532f9aee4cbc28b8e10a6630024691532d848e053c0a4839f072e34d48d08db3155a35dc19182fd0066093c27787990eb624c46a343a5a652091c1d28149072e053499680b098e3091c1d2814f02920e5c0a691a118e11b1e13186c6a65f05240a580f0a65b02bc25b82c2a65707dc0e453298b42164c0a4814d015e02c434284b8a64305240a69320a64f002c6ae53258bca06f2991c00f1a694c8615d80aea63337cc98c8e04a63f002c691531d8026357298dc023004221ea8cfc0111b452ab60a4814b073e0e5c556919e96f7178c5bd5319884e34d23bbd20b09161dda397c14f029603ec024872f0eb2)))) (q (q (ReplayFast.packedGroup 6 0x7761b38701028e0e9c8fa88690f1e45d40ee81ff20550a161428bbb190600fc47f428582ca0a145d78c61007e23d2142c285059e0eb45ef8be3179e2e9446c84c9088a051c2af8339021e28522afc3630e02152c1d585210a4e18745f0856317ad0eb619b8153205605a461b88e5059e051c010859b086a06340b4803f18410a165e38cb5007e242a037c03900de0a141f883ad1776314c0a98e72875b39cc74c8e8102d22e940a98bf2850b0a141d6855f003a1aa47398e991d023a840b483b31742054c5f846a9803a134c3548bef173e307c04383370e020d8c1fe46a982d239f22afc2db028a157c46a88e111e22454486833706be02742cd878d1b75157e0118e731d323a0475081690766238a1d6c3ad11a623bc47d8153004639ca1d6c4d3003a0eb46278bb717f23204043833706ce1c041fe43ad9ce63a6475083b318a2054c5dc4285850a26144c9899910fe25e44cf8997134a0d9c16a852d088a051c19b84c726310a16142887910fa21ec440888302a605a41d99028850b0b3c0a38285132a261c4d789b512f626a41af84c70e020cdc29682fb888e0eaa142c0211ce63a647408ea102d20ecc4c4406f807201bc142895f12ea25944b1896f12d625a443b83370e020d8c16684c70a5a11140a383aa850b0a8c1428b23007e2d2a151c4d3028a22ec46088cd117e021c296844507661c048f3428585a2134c0a282a308960a1404e8b91165638345a3870106c60cdc1d542a385a2134c0a28b2516822d745b483370a5a111c38091e2850b007c8f88e730e921d343d08285165a00fc5b9428585a2134c0a2870106c6166c1d682a304be2d0a037cb2917022d345c4896d16c223145a2809d028a0b448f883370e9a166a020c6370bf618f41208243046e0e8c33d85af0cf219cc33186cf05f61aa426284e509d2010403780b30b1a0e5409c813d194610c4032406f807202d414286b71546252c5c488c50abe4d6403787608d6f0fc473e8169133a323c63c88ff15a60b6c7818b0d04410fc61f8931512150fc6010801d13590a1601c8c15166a26345ff8ab911ca008404b8e6683fb0a1405e80530c3a07f479b8e49030e2a8a142cb8902d232520fec3650c3a24cc79b8e49030e252a05ec929115e221c47f8367012e24ca020c6370bf618f41d186cf0d52139427483c30b1a0bec36a8241048608dc11e83950cf616bc33c80410e9e11c4142831f0c5a02f48568066817b18f41ca831f0c5a02d418e82f70c4a10dc1f881fd199602f44c180b50bc607fc00985531b0e1e144108621084e3f8205ec983017a07fc2f18d870f0a2084310842721f107f618e8243048208dc05a80391996260c45b8967030e25844a581fd0d6d0a161d186cf0d52139427482fb023e0a1235bc5531dcd0a161e182558072001a08fc28502c9010631b85fb0c7a0e8c36786a909ca13a4262858d05f609041218237047a19ec33c8673008102f60098ee680831aec0e383c300721b3c1d1839d072a16bc3318abd0516095408f8d391c62144c08681390862019c02088b7017a294c81f40bd8d6e1d4c0c188bd017a252c0db8fd28d6f4184836908b21321d2c8024041807227cc50f86b7008235346f9818b12c1287e7a59033091640a235bc6b70406287c82e46b79d9a1adc8de4a1f9ffe3d6c82c8c7b20c527ce3a981ff040a3bc47898f0b1df23b3c63d8f0e8ea700e40208d4d12c2061c0c180131f9101065ce8a1f00822fc208fc1c7078600e4665898313e61d4c0ff811f03a22e7255ec16504b60a123a9cd43007222dc4b381870ea625824b3d15b1f6612248ab47538ea622f40db8b2a916f3a9472e848b1d891d4e45e81b70ea62c9400f88b6917b2d644b3801f117927ce12e816504aa372a4c1cca9157a43224bfc8c70076280a4becf811f0e12147bd475392f2260c4be897f12f61c042ab83630a5a111490040bd96422cb45918b2b13e6257c594905f098e1bc43a980bc97073d447d882651f011bc61b186f082030e741d1810096e32dc4293852d17052dc65b8852516d94d6e1758280a46b1abc91a535986d21bb29a3c34d2405286e4bb93468977163c2ce84ba907b09b45818185143620f29abd1c70c9e1d1c41e535588120cb29a9c4e505fe354c12b40ab84b602ac34353518ac6159c03447ef8d7a1fba9a7c6db0cb14d3628385f2a6970e1c24d842d1c4d4c366458d53261936566ca8b029c0712241368e0281ab03542bf5349857236fa9a3c65d1c460e7a9a2d2af0cbd1fbe3f7865ea687024407c927101e94d0621683f2a67f12cc06280b2868f483c5cc8347021d349e94481db1a4d4cf62b0851ea677116c30353398592064c1955337872a0ac40d8530f854e4c3a1f6c5e107d94cd62b38d48844b089419b838e817b0b4404e80bc8aff0d0c2bf53338ac6113c196532f84660e8c1ca87bca65b08340bd45ed891211ac3ee860f237217b2994c31d264f096498b825aa64711dc23a84fb09620cb2990c0f701e20d1c901531f8a2a17ca37cc2e70cf6172c37c531d83a24c926c1c1ff1b050fa621385e108020fa298bc2e1039a072c8d3802aa627094462152bd80c23564034460b88c2116c30552ad89de463294ccd390a2e3754190827f01e948260e581c9062a0c249045269a08e09948945249876a48b61e48eaaa4130824195464d9b2a) (ReplayFast.packedGroup 6 0x1ad43cf863d043a090411b824301060e3c01d83a917c900ee38186c510c2219c3d1848d0076250c50b8a031452051419f82db07420d9c543403b810a260401d8888810733dc0418cf917be2e0461889bf14f21c0c19f82db06ce342c19d43ab85da274c954837106860cac31986730d4a16346cd43a9950a00ec495438f8a6214bc54243398c7a0e5470c832285b30b6485143378d22093217fc5db24390aee3ec87190fa246e42ef81d310bd02ae15d84b704ae11e423a80ab0b560bfa17dc5610982165428f42f384ea09e419542d78a2e34e4401831f19ad0b562b3862c859b100c93742a59c064b3c151cdff24150a1613a928284bf0c5c195422186364c9a0eec06312b201920ecc18303163d920dbc9a5014625720a9c1531e8e3f742438ff682a7054c7a2848b1fb506360c58df282a712242428f40820319ac1b182d1013a04043d382a4820319ac37840e7813202745694089948229e43358a7e8107051c0a1889e80df016490940418de61a941d1863c807f0d94499401f803e18f201ec21f003a340200fc01f04be088402081d9031a044c1ca821d073a0e8c11e8237048638d435286a102ca00e42c684c500de1a9c01e8d4b0c8200fc1f880830f562652041c08312f6220401d893e81070b5400e8087122a238446a870106ce0cdc0a991da807f190401f888111e2020c46a403f807e022401d8a328113054c726808914c2021c49f408981121ff201fc97b17562f2c5cf8a1b14221c041b3833907f900f602083a30d4a16343508641098a097c1108113048600e40c6823d02ca38d400f81d901ce008401e803f0c6e1b3c0808a1b1ca904060a98e7681d3396c73a8e4c807f01041d186a50b2a03a201ec01f0082044c0c681d904be0e8c71a8221047a059412180390d4a16542c684c50d421904073839d007a0404087803e820307741e1403f847a00fc2fd841e807f2eb401d8a34807b08f4074803f007a2832074c39d021d039e1ca86a7047a090c0378237073a087407480230202020c47c88f511ee155c07380851a96225a073c70101ce0774479410191b2234446d88dd010e1c042ab80e703ba235a073c4450a5a43c2041c2db066e054c08088e524d6020c44f810d039239bc0db89050b46039c49488af0f66248a080c0870f3a3772074c243046e08f410e8395111221f4443887910f60b5419b86370d4e17ec44788830e02155c1b384450a5a0eaa037c147028a21f47108878803f097c110804103b2063408981010c7a0e8c1218e350d4a1a842c6801f028e051443b401f8c82090c11e8395059a007c1fc806f0d4e0a14074803f164103a601f80e8850b21dc1518557119903a62968445165a257c3808557010e43c2037cb2b007e231a00fc39d047a090c00f8b2b16de480c4bf401f848608dc11e839d043a0e5414286370bf62d0c599896b164e230435382d7066e112c00f8b73007601bc3d989fd16e203a454f42cd859a07745b642cd918a00fc59442a18aaa155c5bf4285899e135c4b6425f89d226da110c2410c7904060808b5d03bb17ec31b4101808207645b0818d0a5a040431e41d98ca219920c6c2ed0ca61a82089c4eb05e61a92080c395043a0e8c11e82370486090471a86a50ba22cc45928b630b1a13142758b41117e25a416b8337028e111c03786a716d101be38083670aae0eaa020c6630ce619e42d7867b0c7a18dc10e83a3047a08dc12182410bce17ec02081130202059432086950ca21b644db84c3065a152c037818d03b208940ee8b2516822d845b48b4916c622fc16683370a5a1c04263814705f5077611281d90a9611140ee8b2917022d345c48b35118a2d142648701028e0b3419b83ab0a422dc430e856316e907761d982211bbe0772112cb2f06c60d7c59f42218282051c6f488a91172233430e857111850776267852d088a152c3b387cb01a2005c1e541d98a962d745b688c116862ccc5b98b4b16de2c9c267814708960b3419b835f0e020eac2908b710c3a158c5b5418d8a9619040b2839d043a0a140ee82cf031a0764380836304422f0c5d688d717a62e84267814702d240ac112852517a2159c2b1806707523bfa112c80507561e9412f82a084430d8c380854b0a5a088446a8bc9173e051c22384c72402201430e87a5178a36ec2b880a3155d088629682cf099e11141d9822121e220141d581030f4a0b7408780931b76282a110c1471b3e05a446741d9859e2f9c5d38bcb17aa23745da84c706be05a422283b30a5a051c8158da123ce09ac1d5418d831a0764611822118c907660ec8153007e23e20ecd02b02d200fc476418d859e152c3808363031a089429681d911c223c44868169066e054c26390291b0a10141d541d98a5a0b3c267844507660e3c46f81692056367c0ec83aa871f0cdc0a988b0844b23cc471822182a605a4815418d86c61c041678147007e0634010822517e205a481581d90896133c0a3854b071e0eac1ed85250442318c2b38ac6844b0084225814706c61c041678153044a40ac1ed801100ed06361b182cf18ba304419b815302d2166c21a878d031a002c6dd41dd83ba23bc5d4803f18a107760ee8bbd17722edc5df88d3098e0084380879683bb0b5419b8153075a07745fd8bf90766410a1d6c903007e32120eec70106ce077447d88fd099e14b422283b31161)) (q (ReplayFast.packedGroup 6 0x26438d40c1845a0b6c00e8ab5089a030222ec89b14ce297c5318a69088e29821e5cee30d9e19641768187017a1a942c68d990795111e22684158aaa0f3a1e5c6cf00763b8c94d8659017a0bb40c3825506961ae40e6838fa0ae07b21aec9b3010a331a117c3e106ba22fc5b38b6316ca2d7c29a822e86bb0e3c1e5844b0e0621546bd886304520d745c5855516f10e3e46388c3071e232a1f0c9ff13f6224c5008a03140e155421f814705b10f2e5c38b8f16fa2e54298822e875b02144918919124e242c2aa83ac8757228c042892486cf0cec0428cfc845f155424741fd911221cc4428881071e22320ecc6cf017a3b8c32c8d7305da1a94301803b03b21ae41f781b708ea0d9c6218dbe836f3b8c01d834b0d9e196417681b683b3061c36786591dc60bb405e86a50b1a36620c3cee30d9e1964176803b0c0602f46b986a50b2a16344e98e0b03b2044c0c381e9047208ec01c84750a36358c00341d993a61b3c35a8ee300760d2c32c82ed0a320c7c0dbc1c1075103ae0758438822b08bc0db40e7822a2e045a68aa30146039a08ac0e90dda21b44378dbd0ed20ecc5c78b5515562ab45be80a3024503a65c88b9b16fe2e5c50484c70e0611046bd40e797122a8c59a803f16e902f677186cf0cb200ec1a582ed0c061a5407480bd06561bd40c3409785b604540738b07012e323a0c3c03b1dc60d2c367865905da0cac35a831702c607b2074c40b08220cb428686f313a502f601d8231047608e40f081e9072a1b3c32c86950b5e198c3018ee30c820eac1d8841508260cb437986b513a6144499980830ace10e4334806704a202dc1e580e907c2005c0278f431296027405e8ecd1d96061476c40bd814202f416d8114809f019c0c38ee9014202f4027808503b211720c3c067013a07f407d8ef281d3019c01c80e9030e013c7748405813a10144dd91f312a91016202808519bd013e05080bd010a278c44e804f1449061e0338187088e3ba405080bd010a11764eb80511129111e033809d14a207f605080850179061e03381d91dd2061c4a541d9814202f402b8053010a22420c3c067013a061c75680bb014203ec77a418780ce061c73e81fd030a02140508e42830f019c05d818b030e028477b40e99e86252c07481d91e210eae3678659075619cc35a43cf898e0b621d5c03b03d21b3c32c86031dc60d2c1768679079e0eaa1ecc4cf1af50f3e18f8280876714bc36242d98e0614bc16c43ab8d9e196423a83390ce6274a1d4c5950b3a105a1b3c6b90d6a159428d85970a72180c19fc23d0c7901c6038845708b90ce629c851b0b1e105a16cc73f1b7a1b1216ac58b0a72366a160c0a301b10a0e167816906be0a7a12ac37b005506de1678169159103f636786b513a614e42b380ed0a35020e29c8561065901c627483d88083274c95486f7058100ee36786050cb217143d4804113a614e477186cf0d6a00ec30284590cb20bb42f3864101fa1a94999832d0cc618f4141867b0cf2152c2b3821d046e090c033879f079602dc16a80831dd2028405e814508fe120c04282550e061b1442d886110ca21a43a6880500e222449ac88a680e301c422180bf05b627fa05ec0bd036e2bf40278c24836f01440298ab8817b246405e88e481431eec442887500ae21ea041c08308fe120c04e8085036e27244e389bb11121c0405041b7836e1c0416c80a3079e21fc221899a85b321d44ad89550143110c6bd409d814224ec051809d126d0b560338c5b1e85020e04180e712ae028c4ce425594ee2a544f78a2f14920d8c49940fd8d9e196427484eb0b1a1ea402089d30a721ad401d84650c0a3b8c07e929b063e0c4c28d82f3081e0904121825481fb1b3c32c804113a63b8c35a834305da03f40e0c005050103f63d485390d9e0ce430240418f521b3c30284590cb23b8c02085390aca0cb434c869505b101063d486cf0c0a116417692a906860dc41958633008219cc6cd40418b1a010201dc6cf0c0a19642e2803b0d721ad433982d880773b8c1a182f70d9e196430285c5007612ac3d484590c4a1a2417685e7075613bc29c86b10f3e0d9c23a8251063e0c74189832b048208dc12183cb05aa02d41fe806707660cfc7a28ff51fe63f3c7e18eeb0bc6070410187850f161dec410875b0b7a190c30f80e501c6132421f866b01fa0f3a19fc4ab12960ea4051809d0d4a25342d7833e876712ac16a84750d9e19642f383b312760ea4196854b1f2610140db899d10fe266c4d187010886131c6bd4405810a039a1d4c4c509d20ea21fec5390ac6477a1e5c4eb05ba02dc2b3832c876711d416a8067016a3bac7a28ff51f9e080c4c28bff010a28821b3c7a91dc61b3c32c860507560d0c2e282ed050200141b343a98752028c04e895512a624dc1c7895a875324ec1d48559013206dc4cb899b13461c041d6c43f1af50ea65688acf15b60e3e2aa843f0e0635ea1b3c5390673116420b8519067100ee3d486cf0c0a116432c8ee305da179c1d5853900764ccc397832d0a2215942b385610d6a0d0c3cf85c50d4a198c2d7863d050619ec10e823704860ce4033831d016e03340418f93071e02145438a2914e2290c4f383671bae24ca1c7c98f133e25bc19fc169195d00ee77186cf0cb218141d586cf0cb21a5426f84eb0d3213143d485390c0a11642f3864105b2) (q (ReplayFast.packedGroup 6 0x556320806701fa036411788a51522089451740d98d8a0ecc2ba8a7d14de289c06c89e481fb216c4318765045203f4091c22d0c5d03f653a8a4713d6228c020c051024500fe36786591dc60bb401d834b0c06015c34c869305aa02f40c380a30b5a03042d985e70c8200fc020843b0b1e102c6cd86b101d603f40aa80890766218c11491fd0e3a08743178a93148e19ac54141558d9e180c32c80570d321a4c16a80bd1dc60bb401d834b030e028c020840b0b1e366c01f85e70c82055207ec6cf0c06196402b86990d260b5405e8ee305da00ec1a580a301fa019c6cd85ad07f2073c2f386410382060c0aac15501a647f20e0d09b211e3c1c0f7847520ca359c28d418380ce3cac88f9143040a109c51240418d9e196430180570d321a4c16a832d008214340c18003082d060e01d86cf0c06010402b869305aa196434c832d0a1a144439780bd1dc60bb41a58187014604cc03385ad0182173404c83f9039e388c19c80b5000a070412a831d00160b02020c6cf0c06196402b86990d260b5405e8ee305da00ec1a5818701460cb409980670b5a173404c83f9039e01040f481e10542105c0018f5f0582060c7a742c19cae397472881ef1c810a864e986cf0c06196402b86990d260b5468b42559e7a38ec79d41b795160ecc42a8a7a8283050c3818d7b079e132466241338e12159c4e940a388b608ec03e832d065604cc034403f9dc61b3c32c82ed0076061c02b86930b5a03042e586030d320b5405e85cd0132179c117803f065a152c0a0403f8bce1b3c301865900ae1a6434982d5017a3b8c01d85cd0132172c17685ad0182061c11785b30876163c2058d9b01fa1ac403381b71a0e311464c8b191a26028c335803e836f08b40ec862f10661eb40db422f997e32346168921022a33b20a0c0570d9e19642e586030d321a4c16a80bd0b9a02642d98141199e24b467e8c45099e10fc010822b00a60f341f1807682831b3c771865905da015c34985ad0182172c301869905aa02f42e680990b66179c116844101ce20cc3d681d90282358c07e8063036f06dc112c61700a63b6a0ecc90111d605a430b9082828308b407388330f5a20a43ed8441028206de61a8c3d183a131c01083cc8283110430b805308520f9420b40e98d72159435a40e7888218ba05ec44f266616944e940998d9e196402b86990d2616cc3018ee300760d2c17685e70c8202642d685cb01820b5407386b513a6061c07580830ac210ec22d84c1012602f4054836f065608740748141170e2e6c5b38b55140e25cc38084cf05a22df42ad857882830ecc42a8a0081d32184431874d045218bc5b28971119247c45a840e78b66179c38482550ad61d8c19684c11a7210ec22d8093087202f605e857501ce20ac6de86c516fa157455540e781ce157446186e116f1039e55487b5152d02f605e89ff16be230c5bc8b7516fa14d426784bc817b039c05e8b95167a036455540e795462cd406c8b84817b03a41d982d910b6133c3b28a9d16621d8445f409980ae1b3c32c85cb017a1b3c771865905da015c34985ad018216cc301803b0bce190407e80990876116c073825501d205045bb8aa516c62e045c7855d045d05060a085550ab22a820a0c141079e2df45ca8b3d155a10aa0a0cb4d15462cd45ba82c1170903a60a081471151039e04c843b036e015c07e86cf1dc6196417686930b5a03042d986030076179c32086b5030e03ac112836b0542039c0ec870301d219ac4fb8b4907b22d32074c0e917110dae5bb8b9116c62e045c78b8b0706156c117c4cf05b1026602b80fd01321b3c301869305aa105a0eccb9b0cd62d5204cc6cf1dc6196417680570d2616b406086030076000c5a78098836f015c07e86cf0c061a4c16a8ee30cb20bb42d680c10076366c2c780410476105c00180999c46252c04c40fd80ae1b3c301870908ea03f2060d31318860dac161409980ae16b436786030076196477182ed0bce02d406086b513a603ac0c3809900ce3ba204cc0991f95061e1b6802a8133190404c40c18d9e015c2d68ee30cb20bb401d825500ce02d47e586030bce19049a380991dd102f602b86cf0cb21a64301840b08220cb428683f6813302846e884cd1e860f841178085040a2cd202bc6cf0c063b8c01d834b0cb20bb42f38641017a1a940898d731c1616742c684c5030e09540ec83cb038206dc8e68a8d0872026402b80c100720f841178d9b1e621a9c3588067243e0ddc05a894b022e22f44b0872304063cfc07d8fbe822f398c07d8e4a81830ebc90f91ce817f08e48f64057887205f401c80570182051401180bf022e10541be8555087e0b64223892c86fb29d41be8cec888f05142aa82d915223114298808500a60e2220aca831a0e0df63dc8acd0675045e4928a7d19fa33d4670844b0e06045a05fc02305b616e43878ebf1cda3a5c7508833012a1d4405f40c183fa112c06089411382270c4df89b90e0e045e2aa8d7a8183112c0a380c1139a271420a89bc8183008422585b9022d015e21c805703fa26b44d989af136226ac0a38446813308ec03e832b06fa01a202bc145087211747988057198a242c6618cb9198e305457987070a6a026202bc531010a015c4888cc9199e32ec60c8af70e0602661b2809920a9015e38380c111c22424456844106ca015c48681450aaa) (ReplayFast.packedGroup 6 0xe8612e8ccd26250e361b6838c873f0d4c3008f5887130bac015438385d603421bec2e306f70ba412b436b8e8e03ec712436989163e4a1b3c0091d550d962f78204817f02fc12b4363884e080c6d743618dae18121afc40315d50d765788257054e0caa1a0c2a904ad0cee95583f508220cb219cc42f06590cbe0098fc68603004c7f242dd80163b9216dc2990d8d0b6627a8cac85ab002c7ec42d180263f62117c22f1cd10b3e4288bcc858309b497942a383ae0b32150c4f517990a7e107832a85074a8c048425580163a6a117cdd51d4d08b61fc85d48457487c306422987ee09bc77784d4803b258498d88e1003a261a112c2890395087e27d832c843b11ec0108982840b09940e041fd8cb6197c2728d5283b31b0436541c1831605620dbd2f90041028632080a0835f0b8c99c41ad92ee0e7a0c8ce711d29053e2c7814e831f024c96940578682015a0c3c4890545060e1c9933682d34c3c33e414788b218ea05fc2e9017d051629c8fb480670f9401941438ac64ad20a0c303083904ee1a49234826714ec3a741238ae63cc208bc7c90e322dea08ad2051c55041625d8d228207137c19641018bca424207ec1db1719039e00183a881b3116c20d4099850e026206bd2b90cb502f60e886fa817729b430440a988c24cea051c4dd08be0cb2050c97d0912122c86b4099835a0bd2039c297053201ca04bc1d70df5022610b8064810b01048728711207101f6121887080b7016c03e4083873a085a03bc1d11c0900f62aa803c80af06bc29a810480a3201c892404f86020e9a020c04104c609947cd40419aca3d3a01fc72f08f100f6264843f007712bc39240219dc600ec010823d0d9e1964176834b0656045436786b50dea171431e859d0d49008e1bd836d0d6900863678ee30cb20bb402b86930b5a0304010825b00760d2c17680fc80431b3c771865905da015c34985ad0182172c301869905aa02f401d85cd013216cc1a585e70c82061c051803f065e020c020870906e21ac4353832b0a96087405b82dd0072013c01180a1007a08a40108123111500f643187f9036e272c12a894912b6271c292846701ae13da010c71f045201dc09180211361008e02781450046021401e822f036e218c114812306fa338201ece7d007a048c0548169020100f6419882b07b636f403b803d036e014456040858756048c4158dbd036e0764117404f8b0e16142c0804f03fa0eb40118085113d013e225844d088632ea020c0831dc61b3c32c82ed007600fc301832f0696015c34c869305aa02f40c380a30b5a03042e585cd013216cc2f3864113a604ec01c80410876160419681330a22143403380b5082e0ec40278089014207f477484430809022605a8587004602140448097022d02162c3808508ba112421f837c80470fc4011808508b9010619782ed030e0d2c2f380e7045a048c06c88351056012c3c08dbd0206028416d8041050205440c883f1004600741d98912808336fc2f382ed030e0cbc073822d01b2012c08180a10282163c286841700820ec404e80bb012d0506196840b23f9039e073822b043e0eac43d413b85ba019405b81038ace0dbc076813a81cf02a40738101828e28b2073c2cf02d2039c5418a751526251c30e810081cf039c4308435031e0fc404289c5139a26f42aa8140815326846488085148d020e77186cf0cb20bb401d803f0c060cbc1a580570d321a4c16a80bd030e028c2d680c10b96173404c85b30bce190407589d30106158421d84b9098234e404981c115f20cac957821d048e010405481350096036408180e710b61e840a38143134202146484143859e050c0b4829e828f30cc042899082870d7c1b18c46820729d45488a9314ce228c53e8a2d128e14bc2ad84cf028e008439c803c81cf0d9c42a89cc81b31c1c0c18123028620cc4158dbd10aa08bc12a835d05060214298916513a1010606c8143008214c4150822f040a1c1c0738833106a0b0411282cf0286040c1d042c198fe327c26791648543050c38183410676216c431886710d208a409182a107420b3c64d8c891806156c3f286ee8543089464d836915b108961af836106c62b0a0e0c34b022b0c4c07ec1630501010612a833b10b6218c3b282290246010206cc0fd01b229a44528a91145e045452440eb8ad6366201fc0570d9e1a4c01f80eb02ab274c2b58d9a81d700fc36786591dc60bb401d834b0c06015c34c869305aa02f40c380a30b5a03042e585cd013216cc2f386410106158435880eb087612e426084651a72024c0aa81c1045e0954298822501520a0c24687f10fda1c541148123125a311401e89cc8507134c26789b2844b019c1124255998e33f46498927022a30d2112c1430c8214c4102822d01ce20cc390848d099e30741128912840b2c64667892d188a344c1b28051099e1c0482041c18126179c29a833b10b6218443187650f421e8c11481c1024601042468577099e244460c876115ed01066708b0b1922010449241c18126179c054836f065608740f0862f0cd2091c0e08c33050632420e0c48d09a6133c4d84155812619040aa80a906de04d4195804b043a060c53a8a911526299c4518a7d128e156c26780210a5e0e220c1c62f105220cc415886907b636f40e083b3030608ba0e0c89f07e201da0c1ca9514920d8c2ad86130ddd)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xe7c93e471583a2360c3c586478e6246147c944418bfa11048949269001a3aac38a8647224606140ac87751f261d148e3848b000643ea323c6470e351c561fc8715224606140ac87750ee63e4c3988db9156246148c7928f21651c562d5912b05322c7c417879903b61d14892840f1f26346c87d44418bfa1c8422084ef0e461c6c89183f30e2a101c94091248e47110427783f90e36448c38a8721a1f61c7e00680031d551c560c287151f251c6e2d5912b224e0e6414c90b31f261c46131884b0496073c3cc81cb0eb64582220c44107e91c3e0088f2088830fe438787012246004c7f18711224a274c01083f702ce16c40088f21085e0cec33f868108811c460ed87108e1f0fdc1fc92b1224a076c387871122451c561318a890e261dd423d8731004246140ed91248e2306140ab87710efa0bfc893470fa24a16ac895912707320a642ed8011216628fc790927b05ee10bc91c470d80223c62383c67f0d651c0695583f70b5615bc2c8841f0d721acc2c58d988c2f178c0e8861702b51bde6bb90bc8de7177c57146cb80223c9a362c0131f9918be80f8415a03210548088ffd0c5e34643cd8cf120164a4c7a4462f8c5e3ff2348c26525e518be80884152016346438c9007100e405c80885e103124bcc0e88265037e406c17b81b6882b406420a8433063a096412e8ffd0d8a404468c8cf1200605e492f81c6882b404420a85e10bca402220ad0190d8a1b2c80e901103123ff420a85b1200e404c40390170de63f04348800b0c5e4032379c67504ba4bca378c18920251b1620a90111ffa4ca436246ef83a2217a370c1f91da113e60fc83318cea22d47684189a03e1bbc365901109f206d47fe86e1265235e46ba901d1e92406480582630bc2346467d8d6d19e21e6c14a829103120934027c331009d1bbe370901109f23ff499481852016406468c8cf115123d22376c0b90b0d1b8620a90148d9716bc80144478bca0744200844689f33ff420a9011200e405480c86cb201a3d2427c82c1203513e624a9017000613e473546cba00e1b1e2f2860c8d8b405480386b78bca18de0c2803489f3062c7c244158b5a400c80886b7082a3ff431b891d09f21f3c31d900c8c6f16ac9949011203a406480585e1053235b41318f48882b16b480186370c76404448e860d2019047608e841504b118de2d690030c6e16ac80e4637a0221adc7fe90190bc23d24994863720151b062f0860c8d6f3ff42d69003200e1ac605e90188d5316e42d580210d9e11ec24984830b1e18c408a860309de24e234cc6310c051a4e2448d948ca306dc17b86508d2312b46e98d8108f6008480d4271890e09c233ec2b9086508165fa82048cf333c468c466b84ca1214308466584c6092a329c18510711946010847b22ee1fd48bd83f924fe06fa224ccf118a90f8e1ff85dd089211ec1f187c30d7a136612e926480e71364039463b801a18ba31bc299147918be0018e6a8c3f12646068c67099a4cf230bcbed22d5184e20087f48c1b10042fdcc2f23250aee0e983ff0576111c68483ea8bf34a248e885a88bdf12241338d568bdb11ec01045d1815e484c05945cba61e2be49314405a3aa10122e2c2f304b1105610981cc823b0474187841481fb2fd407e45bd863a06da0d7c25d0ce9060e13d8c8b03fa060c15b81af069209622dcc4fd25f5169621383ba8b4717745d9459b84061f8a2c8c3f5255615122c3c2631475106e20f841b0932124468b8c3e833b0cac0ce82c88ac311bc4a241038ac2040a2c2cea308023aea09bc1370161160623a8137014915e687a90cd05fa408a2bbc4850c9915d60018ea88ae70cfc304445388a60fca2b5d3230a0e11da0d2c349034915962298e268abf126460686e3078515766b192b10aba181a19cc42d067115761a980fe8ab74a9471386388ab3138c26e84748aaf03ec809455589f646c20a4c149016d152e1ce916e85db14d4352839b05da48ba29ac65d0a6a196229ecedd0271148680f852121d114d61a7859e8a5f03ec80f452185fa42fa28fc39503ed13de89f91450c4e44da181c303264d13ae196866726450c0e1be8303061e1d7c3d844d7a58a0caa269d1b924e913366c9853b18cd03ae35c80eb0d6513160f88f59039912f63c584bb8e624612206c1dd010234ac1ca8ce485b710349aa427f830a0b6a066c70d2606033205dc27f017508d61e1845107e5018e5258063046a35f2257c4ad04da12247008bf688770a3421d8614892b1264010448f892a13f423b448d89161dfa241c32d0e5e12d423c447f9c6212dc23d92ad08f10eae3ec83aa88cf140c1fb446184b60d0c12b445d8bbe075c52b421f8a0e087a22dc41108160cb2226cafb076906360c68d468897064c0ca832a889336b42fc8692888f0ee43e187bf04ba45ec52e825888871e2c2778c268883139c059443b9532137c0594439861e0caa019c0331c363a2221ac43506d327541b49128886b43ec7c591030bda43fa109c20b042600ac7c481ca805300a41c0442b815e47dc059420984120c0c19544298ad2018a02dc45500b510561818e1706551016179835c87c7177440483ff10250f862c8834f15e10f6e18f8803194614649a380f487b3066c99643cf88ee09648ff80f4879b29b407a43cb817202ba1d9c48709ea31b21d6c10b0a7a4bea1d5c7c50ce1) (ReplayFast.packedGroup 6 0x1e965c991008f47385401047a180da35523cfc00d1d151b1661c82588c771e74362422d81a6008431d847b04591c3606981b705ee0c744988f708d8b1b1438647679b8a0fa23b2c26d235918ee31d81b68507098c14147638b1e0cfa31dc6cf0c761ea2380c5e50ddd1b1603680111e3e210c79046b188020eca31dc307063a36ca1dad1c703b611ec243848b224a008489440e1a63a4452036c5fd00da0384823406d876a01b428c8a8d1946253c07080bd224d0ed60368519151a328c4a7839f01c242ca036c5fd00da03848094279876a0ee41e2847b09d903f62558d8e81c309e407080fd194614640098fc71732483c186920284f303845a940fd84f23ff4070c63b19461ac4207839f1f7a03f4651840f0df6038207ec6b10c76328c207839f217242dc2ed80fd0ca518ee35882790c751ac63b186b10a32328c36280131fb2049499046c58d62328c1fc8763073e1464990812507b61b140e887650e02004c7f2826b1fd11d9604289d50f851ac613c86b104f240343b287668ec71d8c3cec00308811e5e0048e8c8f1f000c66a478d80261da23c0cf150f9a3c323b4cfd70f9a3f323b3d00b2652401a3b1c70d0ec61d9c651876907f20744008877f9da61df624382630f851da63b3839f1a691d9e13c8d6e8ecb401c3238f48873f0e7c651476384f235bc1ed8d68873f359c6ea839f1edd1d868e2832b1576385a13cc46500da2f6413c4725881e389c95886af254a180a13cc279048e01b481d8f4f090e14ac3a3904d01f6024439287498e9e412a13cc06d20721d240368279207601b45ec427980da411c036904d00da4ca481b85e303fe004c7e3827920a227c42d0427980da4ca481b81ff0bc6034c59d8663265240dc00b90f3090e2b8c8258c49085e09e490286a713e21aea13cd329076213bc1fe8d0f209e1ea40108f7504f207b411e924a8e9b12146ca474980da2d4a366c631086d1b2e189825a8c8f121c341852a89a7144c63344d182b62fb40dd44498e8a2b12058c5ab228501b6058844900da44e40068eb1000644046388f98830f000c87e40e1a17244e42ef80e0816301b4224818701621b2c26884d30e991346994846507621c943a482c70d9a4502058c449030e16ac3658013001a3ac400180b12201061e0368449030e134488084d3800633ca268d0b922622bb4678852b090e3e620c3d0b903a21b2c2688e27081e4ac46fd8f9909de0ce40c383d322824d2c1e144d1a17211948808f99090e4a1412e826d25c5112622484d10c8e134a390c84b1ca91c463ba92d689a74ca438885ab09a6000c0068eaf1caa3ab43908e9489a743fc87e818509a64a22388c7110006335400687399d5e3ad472a81db0e711c4687f90d5220a076c14c884b1f15191e38884d10892191c036874d1c4e4ac4001842d09de38646b186bd0d9e00347598e031ca91d36994806d08ca435487e81851f161c9454487750e8a471c23d84890042440a388c4d12652191c0368711070e389c20792b1000610b46fd84ef065a0f4c1e1847b269611ac04287dd001a19248e38e548e2316ac2689329089201b423290d5220a0a647c587250e223344277879907ea1d143808ac52205134622484d08e730a64425471ba6960082268c4d100061ba6006871a89a302f4853444980da1ba4994873909a216ac224874c8e43061439044498ea6121c65082630a56112489747539f2a1d466008f9689a31d34268852b19e21e6c9498f970e9f176c57144d188f6121c4ea8f971f3a076c20385db0532303c26888268e9b43846388f7c8e731ce42d5806d0dd24ca41d8864708ca034c56e87250e920b1c3a686cd80421b3c23d8ffb0d9a14aa3a6c3b108ca27547cd84a5050e2b7a3a4d0df1efa3154243873f99e214aa39cc6e90c8e059c2d8801301620ec400340b180da4ca41d884650162073c392815b19e214ac23d802113a91c9612e8f75010902c699491c50396072417b8abb034e02c416387250e8a1ce424393308e733e747cd91c100421e6c23d852a8e4b1dd43cc929323823e72058c4651fae3df40618c49085e017c02e80b10e47494401c46e980da1c8c2d587250dd202f41d884651ee2087485a909f0a56061454d472380da1c8c392cfbd0df63dc463890b68e471ba405e83b108ca427c85e8f71043a0a6413189cf0a551c6e05e8e8c8dd302f41d884651ee208743748747238e097413692e48c8f01b4323871a8e43176c5ab471b801a004478c80031c8d1c56367828a8ca7000c74646478c8e4ca432946e9a6520ec4232821d0a55191e3238653817a34d2323c3b108ca034c32385ab1ad20b1c04a8d6b0ca6004479480210cce12844a284e70cab163409b465380223c946008f228c8f191c0088f151e560b1c14c8ed31e52121c13186cf0fad191e0088f151e563c9414c81db10963b4a311c00d1d1916ce0068e9a8883004432a426b8bc6194a134c1db0c4e176c450406d8bfa110486e864700da448c99490b303a22bb43b8917b1b06449a036c3f3084216ac8959127265242cc0e88d8303fe178c3c288210c42188c3748cb703a2360c3c191b90f161cc42d980030e2a43ec2038f9302b603ec134826b00da010a323c5fd088243741fc871b22464ca485981d115da191c3ba471b8bfa110486e85ab224e0fe438d871521651c6e18e8a192306)) (q (ReplayFast.packedGroup 6 0x3d21eac3d5069a0b421eac34d10060974123840121b2121c3e1801303a21da2116c0b100da08b21a6c31f1006049492c834d242108b6401825d2162185c88d40b180da02c4116932900061b440068e550a9a3a54758826307a908b6058822d00da105421280030c4633cc0ff800d1caa110c98e84030f063abc8dc84951b123aca221c1d1097a4c72116c22d0e3e02c21f1c78b0eea1c021d2c47b140902c6058806d082a0e9411690fb07c6429c99490d508863e2a30cc1cf237d110e13187cf22010f8e88081d10026360c7ec878b0f063e2c39891b924160d7c8c2910321fe0fe42dc80210d9e124c3018631090502c6058806d082a0e94116861907c6110c306863b8bc2177489c4443a65216ac22180850f9e3e6463d91408887008423d84430bc2100407044439f32098c50243e3888644942ee83e30c75110e893806d0bc2110c31d43e387fe076c1f1912b1762464c4058c0e888706dc17b84428c7749a42934619a65243747be840118f643942d590e30bc2038487083ab0e66461a070c0210d9e11ec8c684ef01d611e2058c3a501c201b420a822d0c3214b417e85e5176216ac058861704c63e7230cd0b30bca0bf4221cbb10b5644aa067ccf10e32033a070c06d074a004c07086190bca111c87181ff0802074437484430379186620a909f21723f347b885e1080203ec63d90bb075a1aa47de81f10832284a070c06d082a08b4859912703fe3e4c070840103a212f2223c4471a121eca296c6c121710e9629683a5045a01b420a8f91222a092c14c92da8497098c425824b039e1e640e587450eb60bdc8e38d09126114b61d2806d082a14b42bac06d21610e9603683a508474ca486d43a580da42c4036911b25b601b437d81d322e60bdc33190db04b2096c17091190c76310c36b828a845b08b40368415084615d41d2800d048e16ac0018d4d0c321f743f386490f3633447638ac51cc1186627a8eb3179a39521d2c06d082a15d4211822d0c321794001800d0a9a0bf414c83a48c33108c03684150aea13d411683b7001a194c30c85ab00061ce22bac4d9084514b688d839925b513660368425801a15d2211c6b1045a01b420a842305fa13d421284d922e6440226cc66b22e64502212c5e515020bf48b98bb12272450c29386cf09b1108e358822d00da10541db8423084a14b427a910304ca1f2c3e7c5e10a4d1f2e3b28f8e8a5b1f2c3d2852c8f9713d41328b110cd61f7417b91b9113114b67dc8263090e2812212d0a709ea10942f08d0f2175109636e90ce884713d432087cb0c321f3c6ed8ddf220243fc2f08bdb233646d48c9848d1a061094211852d23ce131c3f447cf8bae44e43d2c401029518662328021036e1e9423d82f70c311f2e32090a709ea42e42f085d7236a11ec3d647a58d9e06dc32d83170d361d82358c06d082a08b435882fd0f491efe8df911c8f4b45cc88d46b180da1ac487c479d89122b7a358c22d00da10548588ad51f2108b6116806d0d6205ac86d46e98bca074468f91991b0508b6358879d0f7e08b43d286e9100e44e2116c7a50bca01b420a84f508ca1ba47cc8765045a4502374c1b50dd11e963d2800321fe37bc88047a5802e1e9403684150f96000c27a84650f9e1e2c3ad860f0542440c8b081b68f9f07fc98e47cb80063e2a3dfc79d00da1b4400190f88f3b1ac43ce806d082a1ed427a87b28f6b01b43d3479d80da105435887b50f391eee0068e548f6b13d42f28d9709ea1ed43dcc8071f2d1ed62f284651a1e19447cd47b38bca347c3e887d923721c64377479d80da10541d884651f22121c9428ca104ba09b488c825715e2447401086cf05660aa432d832b09ca18cc250853f0c051b762008c6e8d6301b420a86dd0f3a1ecc358878f21a91ece03684150d624ca485387b1801a194a3cec06d21b601b499490b08eff003474746dd9efa4ca47b8454d8b563ad21dbc79d076e01b4008816b1e3d149e40a854d1ad912361318b5702da35b20b5c1d10bca205401a871902d64c921dbc3b700223c64036848d082a149c78692991e41149e36e806d091a149c20a454d99e205b40ac45279e1a10046ea81cf0efd0ede00886dd00da123420a8d3b1a7a3c3c78d92991e5e3b540c0c263090e0e2c3ba87991512056c0c0817f0a4d0e2e912860f07720edc234838b08d5149e125824d0526013a222d0a7253243ea1c5c54d0a4e1324222838a8f5b42ec01090b68ed7495c07b46258f524b9c1fc86250ed51e868708807213d1b7636e8d68867b462c19e40238d9e0c846b380e90d6a008c35346438c4a190a011c6cf00451b76036848d082a200c008825d0f024bcc793463b8d9e16ac62143e18a2e0b5c4018dbf063e1ae4170828b0dae0f82246c00d0919160e79280211e5112360088e470006004478c848d0b06004431d87a11e2a3b4c791826318aa33c41d58f2518f628142f68f288b0712343d080111e2a3b4c13185ab1e4e3cac1eac5e107a912360088f19048e1e84008863b091a160c36e8f0c8b07160c7698f231e52122c41e80131e5602ac77445838bca0aec792802108f6111a246c7a1002218ec2468f0d048e1b72246c5e50576160c2f28ed31e5209b42d58f2703fe45f424682f70d7a310c12d45838bca3c9435485828f57029423a47a780263f8236ed3291e2914ee35a853b0db9) (q (ReplayFast.packedGroup 6 0x1dd43b987790e8a36e404580f9030e1ed49038cef04d6105414683cb049216d40b8426b88ea02cc23d86ec830f022c16740f981c2061454487731b7209fc13180b900da44549038cef030d022e070827f00260614036808b01f200341358415253233bc7e684b7217909ae54487750e8a1cc4131826b15121dd43a2873104c60f5400183b5220a461c8e38c7b227a11ec0109146876b2a243ba874504c60ed21eaca890eea1d1413183b51d690f2e85e83b59e6a38c2135ce67230e471c0018fe708f63f640108c7b1fd503e630b80e0811703840c28a890eea1d143b7877904c6004c05c83b700da09ac20a86171fc6049485983211ace03bc0fc80f902e2022c14683ca84d7061454487750e8a1cc4131800d1d56000c87d80fb076a3fc20c3c73d0829038600980e08303145c2968d3881c309ac070818121c64ca402781871fca1adc7e6418787aa1adc1ea804f030d0f56994804f07c201b405584151ee242d40c2800d1d1a0f545e0927487ab42dc00190a718f642ec3d686cf08f64d4c1df8a04830309ac21180b9009e1adc89140e1809e01b4070841508d20f8494c909f0302437a070c3d5030209ac1ea8469097a3df47eb81851f0a1784870800d1d2a000c86a840118f611fc07090e489b3100465244bd88d2013c99481671f9a02ac2d8446987aa0604211c0b921ba0f9e99490b287ab09ac02783d5216a0f9c86f8187801a3ab4223818687cf013c05c912287ab4ca486f426b84d601b488d42cf817201b488a426b897a01b421190b103030744135416f88f649da05cc16f0172000c167800d030212342f08eb0830302e400680031ca905be26c80b9830205bc05c82cf1f161a0c68c910087170c8492c4181859e02e40b783b7030201b420080131e860f547cc41bb9a7e10520c0c487091a1c44912860f07cd05be03690f9059e02e40368df51be23e440da8263090e1ffc0c040fd84c6121c10340b9817205ac85382cf017203f40b58185080229147b840fd82d6013c85a40b9802612f4167806d2162074457687750ee21dcc398917b1b724aec0b782fd21f20edc03684150c1e06141678f91090e161c1c58469017203f46b0416f849e05bc0dd428385060e2a25ec04f00da445a167c013059e4ca43c783b7059e4ca403690d51fae436c20090e307ab17840a59193082a13bc1908b98859f013c03682cf07aa436c2f284bc87ab427c167c3d502d60b3a222d1770f8e45ec8dc86ee859f3dc402783b700da3f3485a86a9069a06141678415217611148d490b6888b1194010870d08f61d5c66c43d589b20f5403690a702d643e21eac3d500da111431b909f21b6121c2a646378c6e05ac243806d1fc2214c08c841504ba4a1231bc06d0c6e42c2222c3d500da111484f866b21b515362f2840103a21532335c5e5090e013c86f87a121ce20f43fa881521ca0fe493f80ce888b11140b5866a8d5313bc27a8415063e2e62335c04f088a121c1db806d223e445c7f0883d223a1bcc1a69119082a0084367928526a60efa31bc487009e0edc0368401077231b43e284f519e21054401834d04ba31547e84445890e013c03690b1217a42d441e867721761eb485b93530d9e196c12e844487ab0f541cb90a70bca013c31b90fc8a8713d463744bd8c6e437a222c401216a11140c28712888b12f485a84258bba27621eac397009e0f547c186b71ed90f561db806d084a10541a683d51e7d1096200846509ea1ecc636821d236e464a1cbc06d1f210dc631083f9072d08b61b88ce88163048c35a404f81620edc11683211baa073c212804f00da1b4422290c524b21eec76b884b0bc20a5c7f444458c763b5c3dd404f884a02c41168dd5039e4a643e681b500da000c2a1866b009e1aa4222912908021dda354cfaf170619e40ad404f80061f346ea81cf036a034c35486b11bb6377c02791008d6310043be46a9810a1f3c7cc466ba532000c3354543800637540e792990a8619ac31d848d1f163e5c1ff85b7143a303c23d8cf10fdd19ae0da80d321f244547c88df51be20602212c0b1045a109400187cd19a9150e2d58022884b02c411687cd19aa02c41168dd5039e0edc19092990f9a01b486e90db21aa3df487185e10a86109433589450a0a20da335cd67036a1e342bac1251b1e0d540618aba8a87021467d4425804219dc870422d816208b469c8517076e1094001852d1a5110962ba842500da0edc058822d0a8634e423d85170a5a0b4486c864984c618c60e884010f8515d61db80b1045a0f8469c85170a5a49022a1cd390a2e1e9c296d20f0a860d1a212c7b10aea08b429690a6845b08b4318806d02d61092318c7b10459013e2f0804e80c7049403144bd88f612143d6428f8a2204b4078417f85ee2112027c2630f8e2ecc6b691b91b720a4c1478a8902b609340bf804e87c714fc250422d87c608b425e461784c6179429344bd82d642ca116c3e3045a05ac25e454d8772033c3e244bda14e10047b8848707721f143cd909f04c638fc52243e3845a0edc058806d01a60f8c87c91150f4e049425e81d11f22056c24387750e8a183c04880f925c203c225ecf9104c6436a1f1cdb1215242848608db703023dca1eac1d1063e10041f1422d845a02c41db834d07aa12f40098fda897b0d3418f84011c3e07441f1c7b307c613bc398844398fa) (ReplayFast.packedGroup 6 0x4c82031ce7300c6302a16fc51925623ef2031ce7320a6018c21280b9a07208446b38ffd000e411c7a780b9208a178427a8de3209e037627a82110392073c26a82f70b5a412443282cd0222412c2f68c768173135417b8f4f01f6219408880dd0eae1d6c3ca86e7049a412c38d804080c739cc21290370bc6411c7398f4f20a6018c16f903b090e02e216fcffd2072411c829903705fa178c7a782df208a13d4403893110d2412a16fc2fd1e9e0b7c95884ef126221a63ab87950fc22ac423585ed209d0b7e67f904a80c73d3c82380632076121c2f18e73017324d443440639ce621b416f85af024a1fe42f190471e9e018c27785110d5e1fc42d680d503fa02e216fc1250ff203bc07b925914da14441a89045100e412c302860905be116421881a890e7004481548719a3e47bc498486fa0764a2c3f087d31a3d1ce639c80f6884b0034815402f84221354017842d070246840928eef25621092436c00b1f8d21a62d690488f4f1e9c5254867967640aa42fc5af20a121661c988568f9f17cc28384fb0ef21f3c08e482d9da241dc1044135856e096c4168135162e41dc05784b300060342016c125005a2192226c0fb08021132016c02d024a14b42b191a100f210c2212c211006210923c6c78d0abe216442f486584de468422a83808063135418a821103920e8c11c803102f5218e2af883490c317cc27d85070c7e1de23dac55f25620e1c20787b509f61de424883d307851afe28a83bd25561afc21b485f8932319c60685550a0e130442dc4df0a69216624c8c67181a155411a850709660cb228fc4d5042207248e5931f0a3e0c9a42bc3a305520bca42ac48515c515c62c685690ae20522428c3f507ee4aac9138436908b04c405384311087114401c48298422472c0e484d51052469c15683270656049411d91a0905316b410891cb039213542d7882902f60c9c11c839306de10a40d940f9863603e241ed2c504220adc0e48ed1075e095a41cc4d504220c5c96a8760906f163406848359c4e0e1c419c3a10aca10da417c391073a086c8e5451d8ac622cc28e482b88f6103c6034829805a10bc3f84823885a0e0230cc5610c3118fe249863e90271454296481187ca13bc28b836305fa062219ec4010679202e23c847702aa03ac2a0890e901311dc8fc84788a5b14b423b4805951a017c3fc42f385e6095a3ffc12508511ff66e180dc885302bc05b80c5004a10a425c47f99946146499047f1824a32cc5d1453da6a214f403446e189de15b625b8478820b1b848be40f1820a13042b680f08fdf0adc0928ba320ee3472031c52d024a4c841a383c30b2e283c03147ed881e304a3f2c33907ed1f6e95883a10a0615942ad833f073a166416945298a521f223ecc55b047a0e7407f82d28abf103c2aa855e807f124401f47cf892609d434e865c8f97103c95883870a3a16542cb866709851ed61d085651c311ece5d98d03090e14cc94547b197b240aa3d6c1330c11157e2af8e268f4f34ac0d4478d893208d42b547798672116c1f9429d83a20a723b8c4850c251da6210806b035113661e484d9194d1ce6184810f01e102c633c8cda80af122439c404980ae0122011c3211ace37540118f5906aa1b4c0584371884e17848bb811711d2208c1b8473d83a2045a39cc2671b291c7e0098e328e27109c6ad416f804205bc0db470d8bc217748ac40559766466c3ac805501c91c061338e068de7365442b87e28ddf178483046eda2ee1d5c49846e9a2fa466c0fc8b388d9313fc1828107820e03d235bd177102a45ec6788859154d1ac6399918484ff09fc848466ba4ba425a266c2fd1f8912f625e8263099918de2f290ee8c3333bc28b8d39121e1b54075461789163b822dac6070c0607ac07f458789161bca2b0ccef0a2e05522aed2450c0515360098fde8a531e6c55844cd84ce40ca25ecf4b04ca3da2234c24122cd117e0f281c8884b472c9954423854e0ac41ae832b069e4c4a204ce2f02820caa1abc31b06ae050492b43d58a2e33bc18f8dbf248e1aea1e5c5e520cd0ede2c9840306b2014c63943b58bca42920ccc29b1b9e20420c1c1990305076629481d88497091c12542bb8bca0aea0cec2e303390e9624c84cc8743103c2ae439784da2c1211ac4090469082610782088053117c014435da3aa0d72180c5370ac10b4e2078608820b11bc082404f82a2013a152c4890549030617080c080e70b4c03942dd85ee18640e442cf84da122c048427f8bc24272135ce3d1e11092e1318dc6849307448df4187830e39140078e64830f002416e417184b20e8412d40e18c021ad205ccde3209d022e0278b5280e3411c027c04f00da01c488b808b00e202e402783b7002603840b89299216905c68638ff3064203e6092835524b1038602780b901c201c4045800d00da105489190b51f2a098c18080f90532092a07ccead000644d471883a521f9023e25b8e31016611ec047408b809e01b4038911700e2038402786171f2901c6038808b072d01c60c3800d02e203e4045818501c2013c1db8f9d1caa0a6400186c91f16097402084250b723e5c36780210cb6124c983807102260bc424180790071061e006817101f2022c25b847909de38c423d8e5500063e647c585e1261505c604590d881f3022c05c8f928117004c0c280e100da098c544827f0ede)))) (q (q (ReplayFast.packedGroup 6 0x3f9473382d5831600d213cc1d30d6d054e2d7812b856e049421487ee80ef01dc0ed8f76803f007c8a240c58fbe434203cc2d51d35016e72a8f951ee2262c7cb401f8b5e44b402d80c50b5a0b6c001914f00f204ac27791b508f6054c001812b0a060ce41f7842d04f2007c14082e1072611348ec401f8cbe197400f811309d2181c0cdcde503da066c01c4279873a1b6c113c63d0c0501e68a787c7231212fc1fb83f30c0213bc1fc91b508f601e40a9c9d502a636a488240799a4a01e411380c90d3a09e48834227844e0b161ec832a844f05e479c4079873a0e6c36d934523d5016e2d6804105b6000c062914f1f7a44b440a8cf102ae056c0be825d010a01e4217842d058a0cb420f83f509de46d423d85350cbe044c2748a6d0b3e04ec01c839d00b603ba03cc46707e617e4113807908ae00e4089853485b7001c16d858d0b2a03142d68399081e389c3ed934b07863d4c32e934f05020e4c17082e909920cf21ccd14f00823ef41ff881519e2055c1cc818b1d1a395452d8e94873342d47ca8a5b21bd0316092839909de140c27b850f067203146c784ab229e2c6c896450f824a13dc2d7842902f2292a27bc1250732143c2d6914f000e16bc16d87f10b3a0af43d3833d08420fbc1ce855b010201840fc8d4f101a208427b86208a8f20548da8cf108f6056c32f808487ff3abc0058fe6825710b41cc83f502560ffc07a832506920d142a542c58a06199c1cc83f50b2204ac02f854701ea0c941a1865f07360b140bd817d02b249d4574460188ce0fdc28787788bf3119c20f83f28993017c0bd444d80be0cf216dc44d085e0ce416d8e36889b053c16d83f2884b092c6b643ffa40629b42a38351073a45bc20f43fb95f2181a1dfc0611ab202045fe817a87334c841fa433d864a1daa14ac2ad018e02ba0bfc58f085e34ba022c58b0b2a12e40a440418082414c994804520a605fc815806d208a3d3c02083e11ffa40dc59d85e300263f1c055800320760a5440584ef10e20bdc12d825918860b841b8417fa0a6010402290370bc617f4822817f067a13bc001903b23221b7a19ecf4f0bfa41142d783e11ffa000c81d880b052905fe739886d008a414c02091d50b5e1bf482883e11ffa178c7a7881b0cea16b417b904902fe13bc37641b385d206cc1d7828b04824b9a0bfc25d08ee1acc23d86571b2a413a022d047008a0104829833d20562d4c82285e11e9e004c7e3800d0d5205fa19ed05300820cf481b831d103613548d5437f900e412a19ec045208a178482990471e9e010419e903b090e16bc403904b06fe2fa47fe437f9b7e0c7c40182a718860dc61a78714867b011402090531e9e41142f090470b5e201c82585ad067a3ff427a8de3209e06dc01086cf05ee11ec9a983bf0e810cf640b80031455011602090532652414c020806d2056411c7a79037067a3bec022903b090e16bc82882030bc601b48158b0122fa20944734045808a0cf681b85e3208e3d3c19e87b320750cf68298041208e3d3c036902b0b5a412481b85e323aa000c739833d09de378c005904f1f8e101442b82b7103608340bd82f70d5e1d7c67f82d320950cf61fa92b107f2412c7de926e82ff39cc001886e808b000c6058e7280830dc477d88730082414c7a7837102fe40ec19e90370bfa411477d92991ffa10041f480fb0fa21f548d78759008a01342d780df09de16941bf433d808205fc81d83711df640e482982030bfa41142138811067a3ff417e8d8b07fe16bc1bfc80b20950cf681d8d3908f60cf21b8c04120a60dc4815806d208a17840bf903b06fe100423f832e86ff01048298371205601b48228f4f207205fc81d837f206e4a647fe85e120a20a646ec904f0716412c40584ef10e20bdc78b438b8bc217e21bfc06d208a17840098fc703023ff41cc82fd20a21b84438417f800605fa1b8c17f008240e4829837109aa08442d782f706160c5c0e4819f02f60a3451f85e10bb64114825851318260fdc300842f1c550dc602090531e9e40e40bf80032076059c02580171b22363481b83711ffa098442f4295a0960ffc1d58fbd0d61098617e85e3182e2ecc51f87e31b720a4414a81fb0e5209341308b1c86e340dc2fe90451a7211ec2008ae082ff39cc605804102fe40ec7398f4f20a60dc481b842525323ff473982110b5a072482481cf079217f4226904486e339cc21285e31ce63d3c2d690490bfa41144038935209611ec245818f8042413a0bfc867008239cc7a7905302fe302c2fe90450bc24a647fe84d505ee219408880fb0ff905fe020903720a616b482485fd208a178c81c8f4f0546412c24a904f010a16bc82888151b2a1e6c23d8ab11a723ff2020d053208e1d5c81d80410bc205fc0c787671df5063e7a7818f20563d3c33b904b238a121c20085d500263ff41c58fc6831f135417b83211ffa13d4438417fa0a6018c3ab80410bc23d3c823903b090e40e481b818f2056004c7e380111a5a45cc8da8efb02fe3ff20c7d037090e063c77d8203084e0dfc1b8418f82ce17842438d911b1a005c025929d1ae246d45809225099213cc1dc83fb0e5216bc0c740419e9e411c81d8487207241144349037073e3ff42958747238e09740208f750e9121a682285e31e9e1626243929d0b1246d2111c20304460dc61b8904a8eaf000c03146e780be) (ReplayFast.packedGroup 6 0x33c43c392d10c962c0c85386bd08f608d407e4059803e056402c92ed088901662d685af00b20b041bf827922850dfe22285e3226245042578f9885833fa413cc5e3088901662d685af23aa206c33a8279060e09743b78773237233c402c877b0f0e1f1c2f1914322624504758868b25a22c0c0c585c31056440208ac05100ee007c16090b9022a115c85842d385a64b7a08ad0b90b5e42f485b9289103246e42ed85ad216a3edc1698fcd1b5213bc1fa83f707f210bc2fa86bd02290b4e8ea881b0cea0c1c12e805903823a32160c05100ee0b7c2224059856e16bc1ec819f065605ec1759077016604c402c872284f319d412e881b0662056c1068f89039e41dc8b7805f0d5e0fda0acc5ad0b5e475420280210d9e0e749a9865b26260f640d9932c820b2054678881b0cea0bdc12e815902fa04120d4c5df04f10396096843081970084872409fa042178c876406380421b3c074849a80a316bc04f90dd00a2027c8238063003e449c85980cb24d24bca065d127222a178401ad17722f61b3c55f8035263a0bdc0be81f9188605ea05dc1d31a81014604f8063003e42cc0289114813f027c81c909f21c602ec06590e481c71dc486a40cb85823df205dc0cb013e427c81080bb00c6007c07190d50b5e008423d90e71ba61fd43288fd707f216b4812917f00fa06a2071c09f213e032c81090390b5a000c21490de8197027c03190da8177027c00f80630f42436a04fc01f00c602ec20a80cb09ea0dfc03b809f2172178407190bb1bc63dc2071d0b90bc213d43d1409f89ea179417e85a905361d6c8cb860f01c61a343fb87e908d614c426382fd01ca17943a58bb322fa38246dc809f08790a6e27a802108f6175423583f90fc237343d440cb803e018c05d8415208a42c488d82fd0bc6032c7c840bb8b5e007c1bf8063089a01dc26490b9217a178405d90bb04ca46cc6b682f7051a0a6c1698fcc8993007c1bf8063089a01dc2f280bb0991143e2f289d50c250b4e1698b988993021437f40bb8b5a02ec26484f7804211ec36791b50fea13bc1fc8d9b0f521d8c30144c9804211ec8828dd3236a2c047ec84ef095604942b792a9174606a4034830d055a27b2226d0b12236113482244678f723dc2226c0871f210dfe031844d06fe42e422bc5ad216a42dc7de82cc86ff007c031844d06fe201c89c80871f2d0dfe1bf9036889b41141e0d0b1223229947c840bb8d9e00841e080bb0f524094147823d03da366c1c8830d0f6d0b4e28887f080c7018c86e806321660b4c00f844d224e4bcc823444d84ba49a438d8f7485a7018c82390b3224a29947c9421d8b5a448a0dcc50d0fc906360ab818d02b503f6169833f1ac5018e00f806300ee16bc2d680fd213e438c86a90df253a178c30787c70372438410e8f7c88530b5474a421d98924a2c1cb842f09de366c87241b9a1be2b9c86a40fd8b5a16bc03b8063003e10a422681b9216a42f47b8821d04c603f429589171d1a1d1c3cd8fcd0122199407d828d0ffe401a1b2ceb10d223aca0dcc3650bc606e47cc436586ca27542a8444d9f7a0f143a98f988853429c88090fd0bc610a487f91051f160d941318693220510a65328f8a8373098c24383c50a5606e46fb43c584c6121c39f815a86cb008423d8667094246d42c684ef1b350b7e4ed879280ef0104826406385be000c031801f0b5a01dc84f90e31d2a437c2f182d480ef000c03b92b1081e1c6c2778085078a0d9485d82a51ee10d962f182fd22623ac41b29140878b205440691b519e21e6c3bd847b049a0f0c17e83c521763a342e390b480ef3ef403b89db216e4b6489c4077902a01dc6788e8d1ee2336c85a4077902a1c6417e8c4b00ed0b7e2d7800300c60b7c8059019200e0efe0438f4885bf000c031801f0a32328c3fc880525620fe409281230d761acc17b86bd077e427c87182df21c2178c60743bf8a324ac403b89db05be3f9c7cb8c3b227901de40a92210f36499c03b406380c641321dac21109aa072417b81cf24410cf6857833d221d0e662ed9220867b074c42e42db9d1a47ec85a429d876a18dc85041f18b5a437a0a7c5e3214904ae108826f234211541df40bf8ac6053a017c2f105ce05ea00fc01f005e00c61088221107a16b426a81c923960c3c57a823b06560a9c8ec80bf02f500be01780311f3100be0178f9e80634514017c01f004e007c0f882110392073c8e584d50b5e1784020812b062a00c4195802f21de38cc61d9154805f0844017800723b20a3442590e8804f08440e691cb0b5a0c9c1c98395070a0dbc01341f1803e010476b90e8805f000c017412b803e20a489040cb84c60a7200fc5af225a42fc065801f22ba44847cf914b025615ec6d48fef056e096c23082f7065204bc374412ba29604ac7f78dd30016121c75b81538006441a065d053228a3e7c04390e8803f007c2d69053225a42fc8a780cb0f8e2ecc8c48d031f3e384c88340cba29e1f2c0e8913f22ee45ec0df86b70a41021e13192f280b7121c64b401f803e16bc0a9914f00b63fbc0438f99224e450c7149100810f44b48a785af010e42f47ce85892209021e8a78dd31f3e121c883405b8b5a414c8a7801f0b5e054c25f800305b627e44f4805b256213bc6d4405b895a07c47de87c71ba646e402d815b04ba021c4c08257054e032a16dd14f1f9a)) (q (ReplayFast.packedGroup 6 0x12c01680d50312005405c90b90bc2000c0624015802e059c81b90511b22363482685e505fa305c8be8a3f25b2005410081fb052207541d3402d803a009c02883e500ee00b40c480e321723a342f080c50bc2007407685ad092a42d410290ba81db3ef485b8a1d08061ccc8c2846681c70144013807707ca007401681890173179407140598c1a43fa016c0d50039009e02c801d0206014486580270172007402883e5005a1354095812d01da2022081c05107ca016414e801d0b5a427c86f807f01e33a5405cc0030c1a435203fc2d52071016602c807700a2135417b807f076a098c7dd405980a2454c03b801d0b5a02e485c90b500b2031630690a680b3000c02c8f708173451403b80871f3d01660588e8c80a3014402c90db00a2016405c80c501e208440e6802f03920bdc0e787be80ff301403f40f1803a014402c80b9018a040c0c480f12162178c17e810704924542083c0211f4e11ec13192848207007406a80b881e342c4071c2fd07bd03566778d390a2e03ac26d818114da03c2062c05100b2411205cc0512242016600e85fd00b243a204dc0fb059d016600e80590172026c062931f2296453c40a879b17d63f5426691b2818b026c05c8059003a17cc27d85070ef24c0425980b3051a453c3208424817343a402c809b0172007202cc059003902e68a5931f0172031486985e322bd031685d88150f36409c17e824b049902e698f85f309f6141c3bc859d092611d425581030966197412e914f102a06643cd824d099a3f5204dc01d0bfa414a02cd31f004d01460288059208a026c87590ed251246e405c90a100fe09b47bf40b9a1d6074c9058f7e813702e440a809b09aa084416e40b984ca33c403f80b9229a4bcc86140b984ca30aa03fc2111bd6056a02cc01d0bfa43a400e851f20a601fc02c807f263e15e48d9405984ca383a028c051223a00742fe914880a302e4062805100b2436a062c05100b203740288059076a0f0205cc051208a01662fe801c80a3016489085ad003a147c03f85f309f6014423d8493067224f41f9407f80fe031202cd053003a01642d69109093211d424c83a510b60bb202cc01d0a3e16b402c931f14e60cf202cc4990aaa014629a82ed0d3a4c1a014d21923f5007e282871d020d0076028801d208e007c1089183005200bc86e82110392073c26a82f7237e44a2014c0510422007c0e491cb230600742d69047039e135417b85af03ee0e8c997932d255e0a3486e802900b21abc0fe4029805228fc42583f90e1a0fd47d0402990963ebc7d5926f1f590076028801d003e02e401482111ace10548c181c9039e135417b802f01aa042487190db21ca17840714109a37e04c491040d5a09a40ec3d29044805f035408a402981720144108801f09aa0c5c00e8761005e359c2d7810902b220e48ec84a5045212fc57a82e5085e00a4276833b0a020ce20acc0b9000d04c688e85e1228102e600f80510b5a135400e92b30e4a08448c181c9039e0bdc0018115017202140c68773237236e43e3824d21c6178486d40d58422135418b91cb0b5e16b436780d4822b084426a83170ec200bc8e585ad0d9e339c32d81b302f504262d684d525661c941088317239616bc367817081bb18ec97b911a803b0144108801f2396135418b9183039238b48d08d6715ea04c4032801d086216742288109039e0bdc2d680dd022a05640fb932f265a0a34127819121c243546e090da849f4884127863b1b72446c5ed911882b316b41088d672306135417b81c9039e04548e583171c5a468457a813100ca10c42ce84510212113c20a83c303ee11ec997932d051a0b4c0ac886b09ea46e488d928922310376028801d003e08446b384d5062e07248e58e2d15ea46840988065086216742288a0f0a92146c359884d0212105482280dd209904260cf803906b605ea00ec0510422007c8c181c9039e135417b85af003a439c89e90510732450a02cd221237e212c52c401d80a2084400f81c92396460c7168065085a16b491e91a10a92135418b81cf05ee0074084805909de1abc1f78269022a0dfc0cf817b010a129414384350a8e0a34630882718d217ac870437f803e0144108918309de09a426a82f70b5a0f741bf415988d61f740ac87e686ff02142528287086a18440c88c5e84d3412c827904d2076176c6874109803a0144108801f0392472c8c18e2d039e135417b8d670b5a000c08481f7010a0a1c05c932f265a045414682d3104e062c87190e10dd609a200ec0510422007c0e491cb1c5a019421691a10a92135418b85af0b5a007402c86af02e303540034115a1be44bc1cc9130803b0144108801f0392472c8c18e2d00ca10b46b384d5062e2bd48d08131039e0bdc2d68003093607dc1d1932f265a4abc14680a70cba1a2437c80b9022a05c433682d3003a21ac3b991b91b721f1c127861b21c50b4e3908e9482e320fc4238159a3721e6c435824f1d29045686f884b1f2902e60288211003e460c05c904c81ab067c0bd80d503f901661fa85450d65014602c90b300b2411c0288279224d016602885af00ee007c08a81590b5a016485c90bd217642d41bf90b10bc2329c68c8bb30c1e33c43c382d302e23f3418f84ad0fd2401a1bfc5ad216a16bc85e837f1f9a12bc7b8437f8b5a42d42d790bd0d1619d4169825d0ee6) (q (ReplayFast.packedGroup 6 0x413410187e305ee0bf47fe8519151a031407b40b1804602c4083810d0b5a16bc0848513239a0554085410d89a6042639e9126820f02c401185fd24d24bcc89340b1804602c407680030b5a008c0da81070b5e042c01086cf0212097408682f721464aa435a834b071d0436010847b049a18443ca84ef22f615bc65e8a8d2031042e0da82df03a2205438c8b7b226244045739138820f06d406982fd0b5e041c01086cf08f6042412e861109de274c11692a88213196c0fe84e50d4a0bc40bd839307460862083c2fd150206d416f8da7227103b6004873d1d6102c605880228173103c65140b18162000c05c82030fc60bf41df8519151a1fe4062d2ab183502e68808f9903a20f12058c00906c9027628c8ca3149a03d2011c0231e2a40e484f809d21aa02c486e85fd0172436c06290e307d201443e8847b1efa46bc010918721c1031605890dd2072435405c85fd21b6439463d8f7c8163435478a80b1018a03b4088900a81db436c27a840118da121c7be40c5a1b64394242805121c502c6232903921aa3c541cf900b01623df42438ca121c204548eb40b1a1ca4b443a380851a363df204ec0231e2a000c97a40919d62176c75740598012003c7334023804601da016c0411ead008e2d6802300b23c34858802d012216bc85390b9195a0e2c277880b216d02462d790b31ee200b48538263001e19dc7e690b7013a42e42f084f680b3008c78680590b5a17f42d78f71214e42cc0488263001e3f3404e8c49078a15bc0e7851907fa1ea204ed0bd1ee2429c8598487216a0a1c85d84a50d1617bc21d8c6a812342dc7de84070ef901660118f0d005b0024329402380b2008c001802d1da6391c1cf8ef30bfa3c8404e826303821c448dc87451e4e471c944847b0912160a016c00301da000c2fe839f22d200b40048eb11cd61c4434180fb102a1d142ed80910bda3aba016c0c500123aac73584490e21008e01680590006008c7698e471e3e02c404e4023804603b61319168804745a408385af0046105407680091d560b647584107818a03b408384151baa073c004815b0cf23ac2083c10706cd00b602c85ad000600b47698e471e3e3c8c058c0b11e4d00b600180ed0212000c0169168821316b46338c0d093212542d78d930da61abc26281ca805b02e414380fb0012098c94c80751d6200b421384ef146e11e42d7810d01d5041e27a8764813b16b4791405982120164083839f15ba042c2d6809d22023e2c80682630e223b5c3a285db238e17b487f409d873e04ac32391272246155c1cf8add0262449401086cf1eea471408a866709422514140935b1fc616341c98ce70c5a0272098c40703b62bbc40f82fe82570e7c7088f951f321d4408ac39f00423dd48e28667094225149ad8654821702141438f9b220644a4252901b13aa2b7a083c0590212041c0858f8b022a098c87c90fb01a613d40b78b0921fd042e0858115882a04462d780228217034c08591151f22121c13191c719421d1488c879924e206da085c10b04c6281423d848700422c24892410b88023e4c27a8c6d08f600848884107810a3e6c881911d2252121c2008a0503761df202cc5fd0216016478c90f90b5e041c88040598bfa02e494c81310256097402c85af1f22003c7f0911b0b5a445c600911900421b3c405847b0fae13bc237828d0e8202dc17b92370d6901662fe8111022a281423d802101ba016208ac401022904c67698f1f04c62814088847b00423c92095c5fd01724a6409585af001e3f8488d85ad222e300488c80210d9e202c32d850908de044c09b412b880204ac13181148257100494c83ad0bfa045450280fb08f628d40108418822b1c4c7cc41118e2e0eaa085c0b90bfa4a640848085050e3e6c881911d1e52281407d840108f611dc27e810b146a1c2c51b8427228104260888109073e2b743208287022a40341639012822b1904252826502560994163811482573e2c3ce90fa822b3de47c9410982123b4c78c8f1f18f6100420a8d3f0eed0426088864104ca042488a90f91be237d47c889d50b5e16b488f9117253e16ec41d87910fba1d14141410984ca16bc2d68109082a37540e7815b0ee646e43c387c70bc244048939131253e450a084c1091b8a04248cf83e921f504462fe80b902223b4c78c8c7b1e3d04462fe8265017204442d790f91f22447c2458d1b0e8a16b441d8b03222d044608485af020d04267cc8c7b2201041e2f08cad0e2618342778403101643fa081c2d91fd103c675480091e3d03b60048ea881c7002474d40d58ece3fa2062c0091d6502e694c85fd082901fe2fe90b080a310048c583e8805f003c527402d9d6232b472340278b5e0056013805107ca00542d682110392073c03f802d2072438c86f8e950bc2379a016c05107ca009c00a807f07ca08440e481cf039a0bdc2d6802d01720ed4084802f01b902e6739904d2092136481d402d803a4a640c482110392073c0e682f7005a1254084807680ff08440e683170392472c00e9299033e05ec03f8e2d23422bd4422806480ff000c10881cd062e16b494c883910162bd427e86af00fa37b4301402d8422073418b82f70392472c00e92991c5a07dc8d08af5265e4cb4088828d015a3164559401580a2007400a909f0bca03c40288015213e179403f81f0802b0074013805107ca) (ReplayFast.packedGroup 6 0x3475488071d5d06e62c5858d0371066607e91e9073a16620cbc2571aa209620c1c0131fdd04d60ef83150655007e1cd801e8257065c0c14121866a0762086d30f0811009e013802e802b0054017400f82a2003a00ec01d005d041629f841a82071c0c906405580aa3bea076cfbd0df503563e685bc81a30c74362405590e600be007807680470adc219400f80aa00bc011800f1e323c7c3608f26805f003c79685fd00a9008e06a800f005e008c02a83e12376034477440d5801e3cb2058c5fd1e59021e2c7841e801f021c06a80230162454c007812b1fd2041485c40b1804608840078087004601548dd8fef056e41dc12d8209061e1ef44164087810e015406a802307c246ec05880ed001e111c09040ed8cfa03b2058c66301da003c0588447217102c633180ed076202c440d8b1720ee0bdc086836309de11dc08180ea821b475415b84610656198c076867504ba178421385a519f6346436190b7039e33c41fc8331046e181a058c5e11f9a0aec1018fe70b5a02c47f28feb195a342437940eda3aa1bf4219831d01da1aec211877519e205e427791970756071c1f681e12271021e0439145001e021c011810d02573fbc15b825b05ee166c85f410d810e441c02a80870046003c09a8fee81ab008c02a810d001e035489041218dee3f3206ad31f01aa453c0908fef056e096c23082f706520db4960817d1a29048606a90be821b008c02a800f0bfa446c7f082b7103610cc17b81bf2161040e2a086750cae243a076c4330c560c740bc80ec81ab06647f740d180060adc58b9077015e12cc068405580aa035479040ed9b56071a06ac055225a0154011800f1fc60adc40d843305ee42cc2cd912680ab015479680d500aa008c77482b7103610cc17b8f0d037e3c9a06ac0551e5a16bc02a812b1e3e3cac06a81b50256015439b80231e4e4a74307812081ab16bc02a8f2b0256015406a8f3300aa03b47148ede81ab01547958f2701aa01540958023048e17846d484f50f0218ba06ac05502563c7a02ac023020601540078fef03a6451202ac103025603b4011800f00aa205c06a810c80ab003c31792ed021a13d40dd881b05ee01520ddccab1fd1040e0958023020642c485c82d9001e18bc0dd90be820704ac011800f020607020eac6771d2106fe2f181ef0f9104ae0df812b1e4106661108198837f008c095800f037e449c7f181d3856e074a0dfc02302560f9c8964199856e06fa095c5af004604ac7938f2d265209e4786412b80460664007812b1fda450c15b81d503a7074c12d41d5a17a08840ea901c82570664011800f025606d48a7873d020a3fa20f7c1f722f904ae0cc8023001e07bc7f782b70cea096c13a812b217d07de67884f88257088415b92c502561ef40bd41ef8332003c07680231fde0adc0ea85ad04ae097480f8221229e42ec3a690b483ab0adc06990bf037f4b149938257025607241d7817a8333008c00781bf0331074e17b859a837f475416082b7103619d423082f704ba166c0048eb1033e3b440e881f909a1066600780ed00464ca48ea83db21723f3415b867508c216b485a80091d1a067c7688c010ba2086411b90b705d60e24973828a82570adc10482eb0ba103b60958f2701da3cb2017c003005d04864068841095a36a43f484ef02423bca076c1991e1a178c076413d8ace04f2095c5ad010e04ac04381bf004607068a29121195a08842bd41bf810e441c0df812b825642fa0dfc003037e3adc89b91451a4e44fa0dfc023258a20d43e592b306361712086cfe1104a0432081c221063a105440d81028377205c7e6410382063f82076c4450045021e04380ed0046074408b8cfb001e097433a8fe881db021c2f1891b01d903f66b1856501f9021e01181bb2652021a0ddc02326521e5a0ccd3290045027e810809f2141053e0a790f6831b146454685af0add06262d785ce82e31b34303416f8bca0a6a011c02300ed013686a90e5072e437a011c04d004643a2026c04d00463cb20acc02f1dd1021e00190a6809b008c02690bf1f3e021c8a2404d80463e7c0268023224245142f08ed682ab16b47ca41318b5a44da026c5ad00460134095c73d2289037e0048eb6809b04c401190bf225a3e7c35f852f226e098c35f901f0256441c8a28c01227e4acc2f984ef02aa073c0ad87750e621d6c021804d01bd05560e5916f06920a22098c023217e04ac88386471f3d04ae004811580063ada088c5db228900d62f08ebc8047008c01a9038804700d40118f150e7a438a058c427040618940e78b7b03de1e141fc88210c86409201ac0351df6008c05890450446413201ac0b1004600d408881151e423c7c09584150a2e34e4633847b1da6192478c412b9a6634dc0b3812b1e4a16b401084950b5e3c8c23d8f271da63c647958263040e0982095cbdd0f0646e452d8ed2822b3c7c2d685e5100e3c94010847b1e4e1f248da871909de4aa417b87e3037e28fc0fc81cf051a05ec3d4846925cd044601180351e4e1a44794410d8b36446a085c719075504262d78618820f16bc2b040c5880243fa01ac0b1004603140e892ed0b5e16a440a8731232e1c645bd911b006a0edc89c40c5804602c40e892ed0e7a33ec13291408163008c0588efb1e4e07442f187c90e661c6455f82f705fa3bcc28c8ca307f2110a058c0230162))))) (q (q (q (ReplayFast.packedGroup 6 0x3a0c2ed8e8484c3054425e8ccb04c21c4434187450a56471c80042619ed20b1c7ae42498ad6124c2754213837620540e880ce837700ec03b41b1811e016a09fc46104b602dc5d1812f0651042e81d808f811e000c027892e820b4ac41d085ab0fb102d63bc84fb0675016e02d804f220d023e001800d007639ca02dd03b00770004220808f0216059c02d803b020a06c40dd85ab03ca07240e581a306da0b0c000800504162aec109838d027e0c2490a86050ba6104433084a1128a4adc2c6862d016a34a20ddc0010882023c082810b03ca00ec000816700b606c411981c903960db40dd820b218a0cac13e816505de0b8c7a68d288467079400281cb03924ba47ba823704fa3e220d8c1e50002072c2fe931f05120e741cd88ab0db604fc32d85cd036106fe01086cf0a2606fc24b8d1713a5041600087bb011e00141678105001a0bc418b848700023abc3a78eb0837f1a54249865883770724112820b037d023e0dd808e834709f40d18164840f1c7419841bb85ca001401d805b046606ec0ce8206837706ec13082490629098618a860d037717740dd4233800a0bc4200823303aa092616e8316846717ec0eac5e1228906fe1cd81b1027d06760f2802104c2079497485b925fe1ea2047c0010f7500ee000803b0f7500f60e481cb06da086c119811e807706fc085805b03aa0674244803b011e099c002803d049243fc80b852b0e8e346a124c48904922c3c8e391010e862f6a124d00d0e9e406201ec10b007606740478005044600f489f42238642027201ed107080e00f2047c19d0912016c04790e10e9e438a047c05b011d07ce1778164838b071435f419d833a06fa0eac1e503960bdc00080050b6606d466a41c58a2a369437383bc836b122c039c26700e50676085805b038a06740ea848b21ba099c3a781b522490756090819d8076042c18a848b033a099c0da83b103aa0416289810483ab122c98f901f161e44fa082cc132556164408284710d6619fc07541b583ca4a340394121800a43ea047c00521a900ee01d82e480e70cdc12686bd0f32269c90a403d84ce122c1dc8c6f0f8a13bc3a3879b268500ee0df8005011e042c0da803b0bce0794039831705e2122413384010dba28141dc87c50f821e6c3c3803d156d02860008eaa80e7023c085805b0142435420083b90f82340c8748dd5049100ee002808f00e6004c090803b037700340008eae824344942ee87c7231231d487d407380b6003486e90e10cee0004749403d85260484126403b8912099c2ee8de312a2168c2018dd9101a193427884f30e861b0c14c800d0ef605b438284cb159628c401d803d00e618a42e041218242193a047c2e5037e06740dd8005011e17840e2c00d03830004758408f84ce35b45d9828d052e0a643a182691a363f640479104837f00340008eb28377042c94c82ce833b016c0e040c588060312085c20700b7042c167805b0342067418e849e834309ec0d080051ee9068613d86cf0cb6008440781b70626001410087a915f21a6c116419d8002188c0ce833d05aa00344ea8eb11d66178c2998d0e833b0004311800505aa16cc28786d082330c7c66092590389016e167932900b503468d3916280b70b3c06881bb04f60f6c0b38005023216c400082d9191609646608313033a216419581a124c6073c00687bb0b6639ac02d8eae823306ec13d811903e506ee1698001000a088a068c2cf03760c74068827b04b1034616781bb02820c740df81d501a21a9c91d80e881a30b3c06881ba83ab0ddc21940d181a21a0421941c5998236fc401831f0ed609cc1ba82c8837700040dd877f03760714002879f001a075472841c5838a06ee167800103750d5e13d8259191607f40d2859f0b2a4c320ffc27303fe46721a0c27306810cfe68880b68447003411185b2867b00142d94335a5162f348814331824e1daa18bc001196d0c5600282f1800216ca172c00d05bf000475442dd890e184a16cc00105ab042c65b41df891635c40e3d22d22450716859810b821609dc1ea81c706360d5c94a8edd065600040ef81c5157611020e3c10b263e071a0b0c16124c5071e002915d038e0b4e000862283e7000469441c7800216cc2d49225232e071c890419d833a0b240b283a303e509de13b92be82c305840d092bf0655042e002810b26520b3e000892e83ff08dc7c4410b8002188c64e892f0b660b3c0068eb31caa322c13d85fd04b23aa417b85e510e213bc23c8eb1248e07fc4e9810b1d5d0b3e497800d0b6639542458eb10bc617f43098ea885830acc36542bb88ee1cd4404429da58611e214dc31104b50a462438ae2840f00041034283a2ee16a43e99225038d09a67a48fc1011e4072130c2010f51081e0068207049f001474d424b896e1eaa124d0dd21b60a8480540f38d76048c079422d8d9e008410087a9204a058c32d84e50942165c19f42239caa3acc2c38eae840f003474a892f001a395474682070bfa3aac24385510413178c75842079caa3aa42f284011b6a3aa42f28eab0026110473381811a5a39aa102c5130ad908061d483e283f70c9492c4111822244fa03ac63900ea118a0fbca6b221d07be8ce81d98c7a459c2cb86ad242904d655d81cd026a07220e9d225232e071a085c10b06b1071e2008c290dbd070600680011d2906fe29d86ba8377) (ReplayFast.packedGroup 6 0x86440281fa83b3416c2f1909d00661fe40928272828349cc5b041018796040482e40bf806600ec08880bf0746005c0a0816d0313002477e85e51e010606170922282db292c9198afe828304441d18393042d02fe1d183930066005c15685af02f6457410c8181024a2e8c14a8045097202fc1a341118746030c0f28dd502ca09f417082eb233a3d3408885ad03b1044601d80dd8066002478440c381ba277408880c3031205044ee80c30062044406e8269032a17f40b682ad0b5e00140bd88510a1a140499a81ff0b3a082620f828083ff12e405b41d5880e44920c1c00b00123ba20b6c1410066002468285db00163bb20a0c9dd018600c408880dd04d206541c98033002e08446b3817b055a08a44118af4821b0bc401940c3806a49e2039ce2f02824c3c26b4035801a00ce039816d000200cc01a409187260aa4061842a806b3cb40088183006a08241858030806b043404880351cf9043600081d4812304341048073003a02440e2ce2f03ca07240e585ad030e0e340ca816504fa07ba0c3c1e522da4852086c035030e024401a8187021a082403981e50392072c0e2836d064e22ac1a48165242a181420585c91c31043601a807304124c9c181830f030e0434335845f03ca059493181fe829b17cc0a6826d043d0a1e0e491790c0909b61818559260200e20fbc40f09220f0a01ac03b0069075601a8187841200c40c1c073211101061238098806b00cc039926080670824018803300e609fc0ea912080670104019807321d201cc0b681f704da414c01a820900e6004c131800303060a1c092835524b20bdc12687990f22183c8dc815b039e07242ba84ab030e38e439c84ef08da44b2143c07304123fe43238fde830701cc409818284db00cc104803100e609b20fbc033041200c403981f704db08d481a41f7806607dc03990e883ef01cc104816d20a600cc0c380030306441c80f8add1f3e191c07d8263225a21848a482870916346c51c87450cce12a43cc85e9267d061e2ed913e806700cc020c073228900ce03985e1224200cc104803100e605b489685db00e644fc104934d00e6047405a8041211201cc0c1416d80e63ada020c2a9267d00ce019803580e63e7a019c209044200cc0188073008205b401a811d2112121c2958073203e1d1c8e3826d030621648a440358bb600d20b6c5db00e605b4761800303ed05b6039811504124c9c1108d21023a01cc83c900f02da095c154854c82db03ec232827505c20ba40c384a5091205b20c3cec90006444a01ac073227d00ce104803100e609fc03985e1041200d400191091f52121c0198465044204743f98add07260e8c07d818705e6095c25282e902db29040b68a00830f0aa438f4073841201cc1c4807304120dfc1348195261e38bc048845f03ca00142fe80010422072c6ea923102ca08cc17b85ad04ba0b848b785d10d7a3aac1cc824d030d0e663cc8791244a183c3b68e9b19a6384c72f409180020242134ce2f073101ce1bf83a700e60ea4000826887530dfc1d3820926520ea41b1c36320610ea6104837f26520e9c03985db046a40ba1d3c03b00d901ce104807326520a22039c20906fe079400285fd0002072c50c8e7b1cfe08cc72782f71cf2121c0398e86874b00ec83d439984be2c521bfc37f0617000475885e11d51097e185825e86ff08241bf838b07120e5e994838f846a40b21c5c5e1071240c49948362871316bc994801486ff013c965437586ea1c9c23b437588ee11e439a878886c7013c11a42098412453c01d806d009e4114104914f0076013c2f2903684130d8c1988209003a17f48a7419b803a00bc2f984fb0a0e1de4980855907de16b40cd807d01b600e20cdc6030c0e0d4c0cd420980020824746436783262be422586d722dd0d96160881b0cea0d0c2254363867a0cea1adc2bd15f10cf62f085e521710cee97690b0807f00fc23a40b9a0de02e48014337800641ba198d05b063b178c8414031804e00c40174317809e06ea0eac1d50bc200ec027904c862b17745ad42f180123bfa172c04f22590b76822804f22410b6601d9037009e42fa16ad32921110b4e01d906e859f013c8a442c9809e3e7a163c06d063a0a2611a902a826f142409b428187ea48fc1f94261920e0fd211ac2610b5e41a404cc2c920f60a2484482610b56026483785fd20fa0b1c14090848133098484482890b5647140a880fd070e389c95882970d9e1b5409986ab000612f411a81cd03960cb421b8abb039e1a5c413828d1c3a0262140c151073e471436780211eea11ec33384a104ba0a042ce83a324564bac30181cf07f2056c3e18775200212ec7ae4289a4f20a22164c2c921050b0e23d848505850b262f0828884c3054400a906904c2054400a907b02a2005416485e121050b260a8801505110b0e8428021211109860a8801504c241a2152c5fd21110a5e71383870fda157c3da883284c3054400a826105133b5c7af426182a2005483482610512054400a85fd20f909860a8801524f2054400a846504c20e1c71392b1081e13bc1448501046a10dc38d82939ebe0a948424235881e16742b28235204a128a144c151002a4222130c151002a1194144839f238a098401086cf1eea11ec33384a104ba0a042c683931b361a9c27792770d690a2683c86471ed509ce0048f0484d3)) (q (ReplayFast.packedGroup 6 0x3ae59b93050d45038601785ad0186322c13d81690562096432d865d06521b6c0d240db80663cb2061cc8b04f64afc2d682b905620d5c09585ca813f0adc645408b803e33ea019c035006600bc77f4033806a3bfc2fe8033000a3c3400f8f1905063c7a037c01f1c8e3c6449a8f228067001494c800102b2027c717807b0b5a16bc1ee808b0066079403785ad253238bc06184b501c211dc075880b01b61e22070d299018612d42d68e2f0e5e0c0406d8021006618541c98195055a338c17a40db883201d2061c13708f1027e2c684b326021602045c01f0b52465c9128f251e3219c478f402ba3aa3304225930f0cea0adc768802b0002017a01ac03b011500ce717825f013d007e01a80330016007c7e685e31fd1027e7178849083a0a7a01ac0c3006a00c40f28127003e060c0194035813e00d400f8fca813f002c019403d88f60084665402385b2416a00fc01f01b6007c01a803d004609fc1cb80350046038401e827f003e3d8404f80c303ca06748468111143241aa088c0c3036a0bdc24f402380620444011412784220722011c03d2242007e2f091450bc2179485c80350716178401a809f007a007c0618023067a067408880e1200a3d9c30b90988223030c0f2801f1c5e07240e5821104be0ab403785d0804717842f290b90186178401a81e500462864836402380461784871410da4860bd2070c09f007a41c42f0907481b700f419d40b9890612cc01f409f806a00f404f85e50bc24b2485c80050061027e01e809f0172001496540b9807a0544018833a813f00f401a92c8807b027c01e914e815f0f4c0cc409f807a027a053c1cd1c2e10e204fc09f006a422204fc0c3038a00c202fc0af016e01bc688403d813e0e9c99480a7018608d401e81e5205500f604f9329014e17f406181c903960db41638233007a1d84037805f05c60b840b2406f85d607ca02fc09f0392030c05383a7003e4ca42fe81cb058e08cc01e820b000a332c2528033016602bc02f806f07e60fdc39d86af07e2061c30285c90281029e04f801f018600c413481e5055a48c40e482110ba1027e06180b9013e029c3f680ad800a007204fc0b9013e007c06185ad0b5e1ea497390a322ce0e541ce8241046e3b4419140a7814e038423280ad189215f44c184850bc63ee2056d0a70bc64402053c0db0186102c1f780b901c2119400e85af013e00cc00b84a5022215c422d8033002e15c421b8127025e16b41ee810d055a02b405386a109d904362d680c3021a06541b34127818600cc00b8295026a13842d680af024e0af40944135852a030c0198017016e0af42d681270253047c95283610655049e92792bc821b16b4061801f0066005c08f817b22de04348ee86d7042a33aa088c01f0066005c15b881b261e0d9433a8ed11f12083421b85d10b1a0e0a070c5fd2166178c89340db8172027c06185fd003a16b43039179254a036c768811e81730e9c198409f818617f404f81e9003a062406181e90bc600741d39082813f17f4061809f020207ac00f8033002e02e40c485af01ba057c0bd810d24b6085457c811100be048c07083f28223030c0198017052a05fc0228778821b08642e8839306f20cfa05cc09f01720e9c18e410185820d0457c40b9818600142d781631eea0d7405c40dd855a0d6a05cc5e3000a16b488091270bc600cc7cc913121c6450c8a089d50e01027e0f6834506a60e440618033002e17f400e86b90a1a140404f87790b3a127410b806101721c2435a40b9818600cc00b80fd000d027e2fe801d0219007e00f809f01ba02e428c839f020207b497e830d01e9040604f8033002e037405c8ca3169e007c069823115fe043205cc033001a00cc05c8017003e034c17840f989c6128205cc033002e007c0698111020203e405c410181ba00cc00b801f01a6414c1d3839f026a416a06ec033001a00cc00b801f01a64b3409380dd0066005c00f80d30f9a09fa06ec033002e007c069827f0066005c00f80d3259a03741c7905c81bb00cc00b801f01a64b342f08363024d034e06e8026813f04a4069801f013e091c01380352599034e019801f013e091c013812901a6040400f80d3013e04a41238027062e049a094c14f01a6007c09485fd003a06261d3905a821b0e9c086414f803e04a409ac3a70bfa007418e412981a6453a04fc01f01a6027c0948033002e053c06e8111806a0442094c3a70bfa0f6c00e9068813f034c00f80c322ba027c4018dbf10a60aa41b89312824f1bbc82e4101801a040206ec7ef005d034e6ea92a1003e414c05cc0350469007e06180b901ba007c0f29208803f02e4061914f01a6037440b81290172030c0198017003e049c0c985af000a047c30c85ad0459049e19582bd024e0cfc057401f8252030c1ce801f0dae18143048459000a105a094c0dd018604a40e2914e8253146454687f925560494094843681bb02e406e803b06610446088906681bb030c0198017007643140f281351baa09aa069c1e903d6081c57c40bf869e45ba05cc03b006602fc0ca82e305de3d3405c81891e9a030c01d81e51baa037205cc1fb19460fe42fe80bf05c60bbc0ca803b016612ac0ec80d30172030a0fdc0bf0066005c0ca803b05c60bbc7a6826a83b320c483e41118bc6427205fc39b07460e4c01d8111017e0764156930f02f6) (q (ReplayFast.packedGroup 6 0x14dc36c8281252e04720dac1b520d1071e2039080836b0104002906f00823d7c24384650646420424f82f7036a421411990888083010481541b7803a0a220d2c0350445064e01a91a2832300d40db418f962a00c20c6c73306d505d6395825e82bb007481541599eaa0c2458a40cb88f6032a096c00124a9047e823803b20f9043e6e481408213402c17590da820f0a8488140ff82a2009a077c2650649031e131829a80b301640ac40999cb20d1c760407183ca049c0cc40538002012c029826900e2079422f923102f2174402c407180a617f413483930b5e0004002804b10a2140428690ab0412167425c814900b1014e002804b0b5a07140298195162a01c4428813b09f608242ce80990b5e1a940ba865b02ba072204cc053032a2c5417b800100e6054400490f31d2a09b47594071838a0014025806c80a701cc03881cf038a001402985ad000200247568eaf18123ac2043c57f262d01c611288ab02c901b6428851d07e6425429c808680a7000407140458cf6196a01ed24501fe11da01ac0350b5a0c5c0294035807a014c0228517009e00d401d852d065d011601e809900a600ec036804f00b601148228141231210041dc847b090a063a022c03b00e100f601e80c70bfa00740c681070b5e14640b380ef008a0f3435c40ef8bfa328c1fc8099007a03bc86e8fd71efa439c93690d4818f00f4013800102ce026407780c1a1be435486d819102590116963871d06320c341568195018205ec10c800117463d3409280c7008a12e4087828e820f07a40c9811e81df026402981090182041c0778ca31f22447413385ad0b5e0692083c18d020d03be0fa81c700020fe406080ee83eb0304084809921f206342d785ad00ad071e01e8026834b43e488e9117223e4454345830a82130f940848107807a009c2d68107013208b208cc0091d620fa474d41098b5a030404c85af0212015e88190fd1f1643ec02b910482130da419840ef8b5a036614f817f13aa071a060c0990211014e08c80d901de40aa023c421008e06f4035805303f20302079c0f320f9046604c906f0bfa4a6483d86c720b5036604c906f007a046483e85fd1a724a6483d847b20b603643184119813241bc08c907b058604ba08cc09920de03ce1b38f5e813300f40028027023203cc0d290830132416c06c92f2834b00f40028027023241a2079c0f302330014027807681e700f40028027205503be01d81a520f903060328efe807b00f418a83d5015900f616b88031b7e0b843e683db063e00f41bf83710d6a0ddc028834b0b4e08f4145902504020082028c6090c0a11648e1403d9982203c01d82d7100636fc170825d07b60c7c02881ff0b424d24195907b06fe421401e84ef0a2207d40778af900760fec30283f90d7a0302077c237048618d4218806501dd030612f82e3071241ca028c2d7101e129466088031b7e0b8418f834d00a216b48ea842318861a840008af9089612fc36a8a6d1b460f7407984ed0a220cb40bc863501520912028c80f00760b5c401825d07b60c7c6df837f20f6421401e811909de3bfc06086bd00a20e241f6838287131f443ea876d1a062f346698f5c80a341cc0289092869b0b5c407803b07b6205c1a6837f20f6421477f84ef195a0e0e7b382bd21250dfe18f86b90daa1b5c087831f01e90b5e18f82d70a2e0dd435c4315900636fc170831f01821b3c36b80050515030606086810d6906967af800520de06941fc8ca303470d9c83d416183460c440b041a5890e0a7a0a2cd2920d1034e06c808a814735fc260408f8146023c00189e0811f023c05184991c62000c00280d30b5a1e3430f408f8146023c84440a3811e000c0518033034a321a06ccf5f04c641a2051c5fd092a126469c800518ce11d42dc862f09de142406c86e301460c5206ccc670a1213bc2fe84991a72001431785b9092a0f0c06c8145062b07740328e3106fe41ec8408f5f062a40aa1bfc015041a10121bcc01f20d107ee0fd90fa86cf121c1984363890a0cc21b0c485053d0d6e002906e86ab465c398840318e61da42c9412d880205fa07bc50b025a03da109c1d106a5007e00f821280af007c02b4353803e45c2014c01f0051077e00f81de868f007c4fa433f803e215219ec01f12690cee00f8abe8663007c3094327803e4c2a067c01f019d0c9600f85268647007c571431d803e1832185c01f0aed0c0600f847e85eb007c6ca42f1803e347a177c01f22f90b2e00f82ca85d7007c2ea42e9803e343a171c01f23190b1e00f868c857b007c6f142b5803e303a14fc01f0fe90a6e00f8d6c852b007c8da4291803e466a141c01f232509fe00f8bb284e7007c8bb426d803e4692135c01f0bed097e00f83ea837b007c0de4241803e28fa0fbc01f1dad02be431855f081e15549a0838707420cb405781f68463007c589406380c61b3c2098698843f09946ae420b803e2052103c01f052107fe15a829a827b075c17f40ef81ea04f407741fb8c224352041c36d01060c920f9c2ab065507660e7808a834b001401741838b5a060a0cec5af0257322c09582b10b9506662d6802f01b6000400281828313007c6ce85be83073c847698f19090e01ba0bfc01f243505a60028f18829f46e40a0c01f0f8d04de243812e826b007c2d4412f803e1542094c01f091904461958ce705e5) (ReplayFast.packedGroup 6 0x48ac1e184c30c0e137427481e10cba021c3434091812200c401681f71ad1026625b80b68123026403d809103d200c401680110e1e04dc78c40a78b2e102c130409180f603d40188167105e00ec047934d021a16c4003814d01ca00c40b3882f00f6102c06683f302e2024407880a6821b4c9c1428249014e102c0e186068133043404c80da821b00c41d3807b106a00443878f190aa604ba066c59d08160fcc18180cd08aa210a07ac0f50816114a07ac03102ce0a0470c85ff0c6607240e5830f043503c603d81e1006200ec0b381c30436469c1b9825281cb00c40b3882f00f64a8418d8d5f03c219bc3b5407b80f600c41d3914480f700b4078807b00620e9c8968bdb026a003468192251d6e384c0a9407b805a01ec018803b00ee039407885f3264e13bc17b83a701f624c44978755000646bc577805a81e300c41d3913e81cb00c403d83a70442407a04cc011006101ee018802d007601dc0fb807580620e9c874407384fe340c0a091891d36384c04c40718d3e1762037d301055212cc059405383ee00b2025c00d006100b6018803b059200b2020c47505f611da018c0410062012c029806f00e205941a1818e80e30104025818f008201c40b98211006201bc029804b00020c2402c805f0ba220dc6a44071a39601be029804b008200c4717832b041e0722029c04b008200c4717815e809701bc0258041006200040028e2f00a60e6c2d6807102c601cc0b4807b042205e403a805901ca120c19681ab096a388c05940e5a5f616e424b891e80f7012c018807102c601cc0b4804100de16bc000819502f6073415682e719ce06ac09d929908f21304199856904de0162039c031000a01042d781950726012c000805300e605ec156805900f20e048d0806501ca2bd203cc58f0b3a4782039c06f0062001402085ad00e2058c025839b0b5e06541c9800100a608440e18059055a48ec039807b096a1a9c35a80f1026a465c08c8f2c80e704340594071808200c42d6819500e60004002805302ca09740e582f704161e6c12680c080df012c0208031000a38bc2d681e5030e07240e5838d032a16bc0b2827d0266202c03c404b808200c40008e2f00de16b403881e5030e012c0e481cb071a0654918816502f209f403c80350ba2016203cc03103ca01042d68e2f03dd01ce0208073006101be03780310002001402080f5023609a40ca8149042205ec1568078829300c400280091e31046e07a806f0062001408d80091e39046e07a806f006200140058fdf008208440a580311c5e052431c806f00020014029886502da1524887910b0236443488086270522343430e8c40829701bc018800500a643e207ac06f0062000400280531d3a3a7c7528ea301ea052475040f588060b340a581cf045d01be07a803100020014029806f0292053c75d82071d71053e09a9225029e3afc9169216829f121c33b8585053d01be07a80310082053c1348149032a01bc004800b1e4205d47f1406f806201041348487006201040ca8001000a0024118800b00de394c0bac21125e1053e020814f0b5a03d40298175026a489488a91250ff6448a0bac0410b5a121c00581751fca3f9c3478fe882eb01040188211000238bc029816d0af60a520a7c041006200040028009030503d602085ad006200147c580530062001400080f502a23e5409a9225080247ec87940f59f463e347d280f51cad05262d6804080f74c043724075883201ec1ee8074806300c402040f5880e00a206ac4210521010684480d52102010483e8f5f00a641ec07a902b046a1f348018403029d03d60a4835a81ab052483780f50082014c84480d5000a06da0a7c05320f613d407d82c702ea1f540e78759251a24c20a4cf5f008241f402981a281eb014c83d80f5080642040a4803521110526029907b008241f4842836320de03d4201908107f2400c27a8293000a40aa07ac04120fa421407a84891ebd03d6844804120fa4214029907b05d6400c1b1906f1baa0c840a480f509de11ac8ca825e82930d44002819280830b548348149000a01020a4d06f00a60c7483d406d829e482a029c06d00a6052483e41698926197426f847482b34c9c18781f304ad05260368053054902c605883f4824f072c2f980b10266102c70c860481631eb40e54053806202c40e28071006a014a058c5ad02920564058931f024d0566018804b0d7e014a0a4d1230062000400290fb026a48940ea9248824f00c40008e2f03fd01b60da8465003a38bc0b481c5034a05240ac806d024e057e0af81e3070a0caa0a4c1a508ca00740a481f500e6065478c821109aa05ec17b828d048243520fac1a508ca0074000814901c5069623280ac82d3119400e8269032a16bc00081491c5e173c0298169072608440fa817a82930524232801d076206940e2820110a2140c104859d094213bc2d785ad05da275414a420188ca00740a48159032a01cc10884d502f60bdc1468135048248943078e131ef90526232801d1c5e00040a481ff824e08440af81e3070a05ec19581f5855a08a457a842d010105260a481cd08ca00740298071076201b442882690a021abc27782090b3a0ba425092971e510526232801d0002014c03883b100da214428085af0a1a4cd4104859d0972052402c41b585aa06d20f4c2212652103c95882610b2e)))) (q (q (ReplayFast.packedGroup 6 0x4c022803f004e11942fe80350de2013c83d808f009e020a01fc013011e011403a8079007e02641d1835d252a0bdc0448013011e011403a8079007e02641d1835d0f61026600980450762026404d81b12055026e04c8013011e011403a8079007e4a5417b80888133004c047804500ea01e401f82e104ba4a5417b837d074611942fe80350de200440bd81f903da3d8c35e813308ee11ec1778099002242ea04cc01105de4d5c7b84089809e004c0478011210a008c1658f5e80f30c1c36b846101d2191435a403f8026023c02280750bfa00d4145832b04b2095c01f8685066601e4017867502f202242b48068811301f440484310a7901f62c787ae807f004c0478479007e04cc20986350c0501e6009808f008a0a2c03a832b091e03ac0cb80b9082618d430382390b620f442ec407587220e4c8ea82c1250e0a2c0cb4045800a004e01a807d0026032402285af02564c3c8ea880b15f2144c28480510266206c03c80d2808b004c03e803b013201d484286cf04f60114645407580fa0264044803b0c8202ac04d84ef00e9026e23c83750e0d026603e8089007602647af80a50802026c83d40a5868e421204cc07d00261b3c13d809b191609644058ce706262be40284075864e122c7af401380fa00042fe808900fa01d42d680c1006a0264009901104fe36e4008911d21622ac47c840138112004c40584ef08020a0a009c08900fa16bc05282050025029601d907b08020c04009409980fa00d400886cf014a16bc0df80d10ada01440f580b70d6a4724334836f013103460438144816f1b3c37a867315f209f432d40a581360294043802108f6022440584ef064e436a052c0210d9e01f404d880b08de014405b85b1014a00d4008870901b502de2d680dd0166044c06b408980fa00d400880890b5e032406880210d9e04ac405846f0a26014405b87ab0246036e35a836f0cd103460688089019216bc01a82bb00f2144c28480d38862103402c40d180fa02242d780350bfa202c068881b020204cc02840d18022429c806910321aa44042948f8a8193000403e40b7810e4352044c2d300fb01f405b8011011102de05b807d80fa0324027831d0121032603e804f20dd02de03e902a815717f483d409b8a26202a041c0832109004e009806c80fb16bc00a91d50b5a026c1ce807d015605dc0cf81b280fb17f403e823b0c0e2a3c6f640ab806a00548ea802f013608347688af4813700542d6840506ba108c12e825b00ee202c09981d922dd022600f9036810741a4008874b20b501be03780a7010612cc2fe881300220224055813f015e0adc03b90890022007c8038011003e04d43a280712176026c7b840ab802a01b2044c0a7010602ac2d7806c80df029c041803b00de02ac8f2406f8a0e029c041803b096602dc03785ad20d101be27d80a7000a000425985fd00224a9c037813f0b5a0acc57c86090c0a0fbc81e8633011102de40985fd002216c48748b1725de04fa058c28d0481020e2fe88130022091c29084b304820a3498080b2804b021c2d784b7048e00440928ba31b1e092c15f802500c2020c10b839d24b1021e0098247004e021c2fe80b6810f02c406480870d8e002c16f40cd841a085419540b1816201dc002808700020952064c011016240dc0968086818f000474640b78162021c829800113bd02c6009824701fd029e28380b48027021c0098c57014e004c0e8824701a5004e0098086814f021c0088c4c810f021c7f085fd1fdd0246152907a810f0c747ec80910cc6091c0438fcb000a0052048d24d1f96021e01d8fc7009e3fba03dc1d1037901d618e83a480e72b5c25a87aa80e30044853801f20dd01b60088379213d0176008903680a72b5c09c401180620044006803100a6013c08a40118062004418e805a80a700c401d8011063a042a026c299018d004602e803908ca00c401d804d04421bc47c89045002600447f080db000643e410580530e8e446404d811d10b2447202ec0390da200c2029c031007600e482281db1f220134232820b00da1ccc678911d02b6023c12e90f9094e101c8c286f0809b00e486d8031007641140fb8f908097012c75b4039806200ec03b803900a601d201cc07b005a024408e808700721f3c9a680b500de01340e7805c809b00c405883f9009901760368031074e4522026c2d1053e122c9294039810e01ec048811d07360e8c1c98031009a0e9c0b38039044209d4179811100ba16c417386d90cba098425080f9028e01c202ec39b074603441bd4039810e01ec048811d073600c401683a7014e0fd41fb83f908224604901833900e6032405b81cf03920a1c02e83d7034e00e205bc06d019212941058cf102b6055c12e817d030a06b42ff913307ae01c2039c031001a01ca053c4ef010e00c41d3802d014e0af489640a7805a04d430783352251021e03d802d052e000c20781e90162073c0368cdd0061013603d809100620e9c0268387045602dc082404d80a600b403d8091009a029c04385f30a0e02d42ce8248814f0a1408e4087a1aa04dc86e404d80a600b403d80910b56021c105814119e2013401883a7023a088415580a704ae386412e815b039e4672043c031074e17cc283822b016a1674258856b09ca049c34381e103ce469c043832b02b20abc92040b79c4e10b420785ab2696) (ReplayFast.packedGroup 6 0x9487d402f801e41a2012ce9b0b5e12240058fd90b5a001c882805721fa43540d782f4803f001c2d78247220e06e47ba80350042366c12e900d08f613bc17e81fa802b001c0ae400d800600341d38eb68007001c0158025005e007c8598003002a429a017c031004b001c012802f20f50096003802f066e001c012907c806300ec16e402d8e660122015c02b006200b401f878e805b00ac0019329009500ae0198041006200ec03b803f0062013c8748221000e00c401c802d009e15ec13981350fa6183c178802a805b00e4018803b005a4112020c0070062059c172811e807f00c401f804f02523e7a01fc1bb006100f618b90528067016c018402f80020072016c367005900ae9458f90804f16b483e4025800e000400e81371ebd005609b8f708027400c01a809c8023001c00e8c8b04f6067440782b9257e16b41ab400f815a001e00785ad0022008c0039083007641340279144800f001c00982a50076025c05e904a8027004c003908120f6075c2018135028209cc8cb881922f6148c0de40138076001c00880ec801f003c0028025002600540128013000e44e413c904a8027001c007808f00223edc85b90b9216a42ec009905b00764a2481b8f7123722952009c08f002242ec00390b70b5e42f494481892372001481b818b002500960078011004a427c85a81412372009c022905a804f004401d90371a623dc2012c007001e023c01390e122760094840803b01de412a013c00f000a003c047802500da01dc01382cf2109009e0a091b901750096022800e802b06a403b400f804a0054003800f21c24354871880121bd003e0128007001e44048989139080e06a401481c12099003e0128007001e43f487f91070bfa0a8c87c400f804e0094003800f005617f489b8801227d00ae01280072232200488b400f800e074c200881d001e44dc09e913e801f111c00383d50056412c000800f07fd00ae1ea840103ae0eac17f8733202a0d7c7ca4027804a007c003807120fe420c8408627038e075c135881d03a60242012c007002242dc8538407217242d46008029210d00560038011048e00942d78015026a489401390b7214e101c00082da804f001c09a802721fe44fc2fe81d32231009e017802700564512017c27322f643f4191845d08f644dc69c9014804f050440c862703ae0a8c1358407220e17f487c4025800e00440a08819004a41fc841908120de416c31381c703ae09aa012c3170076009c012801f0076004485e804d206d0096105879b048e001c00880250a42093403b8fbd04c60d4c7b84027804e00ac0198007002200bc85b90a70b4a01fa017c27322f600cc003802f21fe17f43639118805f080c1ac402b800e004485c9139100e17f488d4027a28a004485f8007227e3cb40eb8116802700440018ae51ca1003e40d830705824c3c0158365065646ec1068ed0800f001c00f801105b1001e02e8007001e009c12b8259002600441588329068a0d241ce8f62800f01742d68007073a0d2c05f400784ba0174007800707ca009c2d7802f025601dc01e817d021d00f601e8027002600440708275019a16bc0478ed1258201041958497248a18243028635082d00f601380130022038413a80cd0b5e04ac8e78de503da3b44960823d0082014c9228054805f003c01385af0026004401e803f239e01440178de503da08341ca823d1da2014c02ac60300ce050c98440518022473c013930f15f2474c1b692c0807f004c01e800707ca00fc3048a8f000a014414e403f802600f48b783a30515003e00383e5004e004c008803f001e01541d1839b054e0bcc0f68257007a3d8a02ac027000e0f94007802f00aa0e7495f84610d920c141a5834f079e03dc27780d502f201943058081065a16b4073822680ab009c007802f00aa00fc2d7832b019a016412c806b00d20184984823b0a1602a4218406b95ae3bbc4044059804e003c01780590b5a01542d7801304a20f3c07b84ff00d6019411d82430c0e46740478dec80d7004c8bf843100fa113c2ae847480b301542d7825b07b24cb411f92bd00ca3bbc9844055807e19d415b87ef024a060423082c4801f009c01f8013261e09dc0618af908960cac00781651da200f4914403f8622474a007c013004e030c13b930f0b5e2be42258165000a00f402882ba800f001c98f800e800f001c007c0132241001e0088013217e009c003800f00aa46ec98785af000200fc15b8073162e12cc051403f80aa000402c400f800e01dc01385f3014e00fc2ce84fb0a0e16bc00985ad02560004953840d07de15cc2da40078026003c9a680b5000e3fbc01fc0750be5001e013800f0be6004c0a880af269a00440498007033614f41f981dd03f20fe403581d1109e01ea013c013004e00fc01d9088807f009c0368011007e416c81b8083009a16ac85e404d802201347b84083802242d40c2810f04c63dc201fc01320a6004c013908903a2033c1054027807e009a037c33d03e100fe01f801321d100fe01f801300de000475b9121220e100403cc029026101be000801300de037c0cc406f810e21840098011010e204c290806f07ea0fdc2088339096611cc27380b1016501d631f806e807f023c01f8151008a01b4042832500bb004c844404581fe00fe00280768027011401f80270026017400f902a8027)) (q (ReplayFast.packedGroup 5 0x1004012d0e9000e003c86d90dd001200d480581090a86032a00fc009049e003c754800708023aac1b08eb3053e17b475b40098012003c88c801f000a031200fc009003e001487f401f80120a7c0039125090e3e5a004c007000a009400490dd21aa19dc7be4009804a00140048007003637f46fc90fb03ae100c191803707760d4c0bf85250a9e0bf421f84cf196100260128005003600b400f8009005e3c648d484f5026a403400583551fb100be201803b067e00a4948401f80660cfc00f9148805b0094201801b03ae0014320802f006619dc2eb8a1d005a0ad2019c0011d3500be012801b000a00bc4039106805f1904201801b03ae19dc2db803702fe351423e848106a60ad427983c705f2040a012c007000a003c88a90f90646121c7c8401f900e006e015801b000a429a00dc007005642cc00d84871ee1006e015801b216a0cf4063401b805600ec2d6905a801f00ec01583e5000600fc007905b1d1a001401c90a6801f007c007801b004a00ec019802f21a900ce00f800f003600941f280031d2a010401f848700dd006e00d803b2006007c1bc800f04f60964188803f00820014837848707ca000c73e833d064641fc840816115f2002c1a08fca803f0014020803f0076007c019906f040e4202019c01f008200fc00d8049006616bc28c87f90b22048c3594049a01a081c80b40458b5a0cf480a401f808200fc01d801f026e41ba00fc007001e00fc02083e5000604dc071801f0305010600d8f4902a243cc00580091e863b4c09287f91f3d00fe00383e500063aac00d90131446002479081250ff244b2013c0070076009a019c137220d00c601887ef1fb209c47f240318012066200dc007001e0f94001803b0056006c83e90b3004a437417e820b06a609043ae81cf051a3e4c01f8a22803700141f28003001e00c4019802b0036429c74d90d505fa0d4c00481d71e32007c87f401b805600c41f2800302a2006c74a8e8d05fa02541058353048243cc733875d039e0a3401fc0fb2622017a00dc3e5000600cc015801b007304d491285ad1ee209c485a401b8416001c00780310e321e6c00d8f7d05fa093422e825d1f2e3dd47cf4033807639f4002820b1ebe41bc00dc747090e08c407d801b011900c6003800f07ca000c01d8005004a39f48378f5f090e42240d0852b038e0632012c27b04b2322c00285af033a16b40fe813b0b21003e1f28003001e00c400380248063003c1f280030062001c01d907d1f2616b40ef403185d213bc2f88360804b00ec84291291d6604d491285ad226609c47cd400f804a440c01d800f2109009600383e5000600ec002906f1f16) (q (ReplayFast.packedGroup 4 0xc73e400b8016001c000801d0056001482d8a650029002e0038001003a00ac002905b06f206a400a4009800e0644367806301f90016000803d000a05ac0038001003a00ac0114005800600343684001800e003c002800b0012445420080011d5600a410e4009801e00247c880091bc2002c0028401001200a40aa4009800a002400d8401004a006c00b800b002216b40038001000a100406c401b800a121c005800f0035005e00284870016003c00b801b80063aa419e92dc802f0014243800b08020ecc00080451cd5002e0038005001e00ec079907a800b00ec1ad8009005a006c00285ad00023a6c00390fb1f1604d43079225002e002c0188fd9201a027c083401b801e007a004c00f0012006c00fc00521f1006e01380090036091c000802e803700ec1ad4009804e003c01d801f20f60d8c84290890076003c83d82470012006c01a816f2005007e2d68027048e003c000801f005e445c1e482311f21009e003800f222a001c09080070802009c8918029014100be0168005003e002400d802f006a00cc0b7900d0b5a10040149014806700240178035000a00cc2009103201a13d415e8f8a806700240178035000a00cc80684f5050500ce1b0901b07663e6a017c005005e1004883402f800a441c03c801e805b001400790db21aa) (ReplayFast.packedGroup 3 0x70056000400e8005002a416c0e8800320de002420088e904e61cb48bd80468013001c0028001003a41ec00482f7002a00ac82d81d101160974005825906f1002e003800905ee000c000801d0056001482d82fd00264222004c00700020074015800520b6084c00a4003800e000400e80052112001c0008005003a000c84280070002001400a801d0056416c0e8814106a646e417b821f1aba1fac1bc4003800e0004002801d1ebe001c0008005002a0074015905b03a241f40059081006a0084004900308f60bdc07d833b0f161cc43a2875b00860234498801909ea)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35185 : (runProg 6 (evenMask 217) (s35185,get4 s35185 0) p35185).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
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
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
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
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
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
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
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
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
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
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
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
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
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
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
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
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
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
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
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
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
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
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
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
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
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
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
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
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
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
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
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
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 12] [63] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6133 := (m.poolC false [6, 34] [15] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6135 := (m.poolC false [6, 34] [63] 0 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6137 := (m.poolC false [6, 36] [15] 0 0 (by decide))
  have Z6139 := (m.poolC false [6, 36] [63] 0 0 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6193 := (m.poolC false [9, 33] [15] 0 0 (by decide))
  have Z6197 := (m.poolC false [9, 34] [15] 0 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 36] [63] 0 1 (by decide))
  have Z6205 := (m.poolC false [9, 40] [15] 0 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6221 := (m.poolC false [9, 57] [15] 0 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6263 := (m.poolC false [10, 36] [63] 0 0 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6313 := (m.poolC false [12, 34] [15] 0 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6315 := (m.poolC false [12, 34] [63] 0 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [63] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 33] [15] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 33] [63] 0 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6457 := (m.poolC false [20, 34] [15] 0 0 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6463 := (m.poolC false [20, 36] [63] 0 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [63] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6553 := (m.poolC false [33, 54] [15] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 57] [15] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [63] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 40] [15] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 40] [63] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 57] [63] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6641 := (m.poolC false [40, 57] [15] 0 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 60] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  intro h3 h6 h9 h35 h50 h51 h57 h61 h66 h70 h74 h99 h115 h119
  have u3 := posOk (f:=f) (i:=3) ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mpr h3)
  have u6 := posOk (f:=f) (i:=6) ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mpr h6)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u35 := negOk (f:=f) (i:=35) (fun eq => h35 ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := posOk (f:=f) (i:=66) ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mpr h66)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u3 (R u1 Z3 1) 3)
  have u5 := (R u3 (R u1 Z8 1) 3)
  have u17 := (R u3 (R u1 Z10 1) 3)
  have u33 := (R u3 (R u1 Z11 1) 3)
  have u67 := (R u66 (R u65 Z19 65) 66)
  have u69 := (R u66 (R u65 Z20 65) 66)
  have u73 := (R u66 (R u65 Z21 65) 66)
  have u81 := (R u66 (R u65 Z22 65) 66)
  have u97 := (R u66 (R u65 Z23 65) 66)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u114 := (R u115 (R u113 Z2506 113) 115)
  have u117 := (R u115 (R u113 Z2511 113) 115)
  have u121 := (R u115 (R u113 Z2512 113) 115)
  have good : Claims4 f s35185 := ⟨⟨⟨⟨⟨⟨(R u66 (R u65 Z64 65) 66),Z3760,Z7413,(R u66 (R u65 Z64 65) 66)⟩,⟨Z1163,Z5081,Z1163,Z1163⟩,⟨(R u6 Z1931 6),Z5526,(R u6 Z1931 6),(R u6 Z1931 6)⟩,⟨Z2780,(R (R Z6580 u35 35) u99 99),Z2780,Z2780⟩⟩,⟨⟨(R Z405 u70 70),Z4741,(R (R Z7600 u35 35) u99 99),(R Z405 u70 70)⟩,⟨(R Z1354 u74 74),Z5178,(R Z1354 u74 74),(R Z1354 u74 74)⟩,⟨Z2141,Z5671,Z2141,Z2141⟩,⟨(R u115 Z3043 115),Z6812,(R u115 Z3043 115),(R u115 Z3043 115)⟩⟩,⟨⟨(R u6 Z680 6),Z4847,(R (R (R Z7737 u35 35) u99 99) u119 119),(R u6 Z680 6)⟩,⟨(R Z1490 u61 61),Z5288,(R Z1490 u61 61),(R Z1490 u61 61)⟩,⟨Z2329,Z5851,Z2329,Z2329⟩,⟨(R u48 (R u32 Z3274 32) 48),Z7099,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z991,Z4960,Z991,Z991⟩,⟨(R u32 Z1629 32),Z5397,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2465 48),Z6344,(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3515,(R Z7241 u74 74),Z3515,Z3515⟩⟩⟩,⟨⟨⟨Z160,Z3820,(R Z7467 u61 61),Z160⟩,⟨(R u32 Z1209 32),Z5103,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z1977,Z5552,Z1977,Z1977⟩,⟨(R Z2810 u51 51),Z6641,(R Z2810 u51 51),(R Z2810 u51 51)⟩⟩,⟨⟨(R u3 Z530 3),Z4763,Z7635,(R u3 Z530 3)⟩,⟨Z1382,Z5200,Z1382,Z1382⟩,⟨(R Z2184 u74 74),Z5712,(R Z2184 u74 74),(R Z2184 u74 74)⟩,⟨Z3099,Z6842,Z3099,Z3099⟩⟩,⟨⟨Z746,Z4881,(R (R (R Z7775 u35 35) u61 61) u99 99),Z746⟩,⟨Z1512,Z5314,Z1512,Z1512⟩,⟨Z2346,Z5992,Z2346,Z2346⟩,⟨Z3337,(R (R Z7138 u35 35) u99 99),Z3337,Z3337⟩⟩,⟨⟨Z1028,Z4998,Z1028,Z1028⟩,⟨(R u96 Z1651 96),Z5422,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2483 112),Z6411,(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3572,(R Z7265 u74 74),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u6 Z267 6),Z3852,Z7528,(R u6 Z267 6)⟩,⟨(R u96 Z1245 96),Z5131,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u48 Z2038 48),Z5577,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2946,(R Z6731 u74 74),Z2946,Z2946⟩⟩,⟨⟨Z591,Z4790,Z7660,Z591⟩,⟨Z1407,Z5233,Z1407,Z1407⟩,⟨(R Z2240 u99 99),Z5767,(R Z2240 u99 99),(R Z2240 u99 99)⟩,⟨Z3176,Z6866,Z3176,Z3176⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4914,(R (R (R Z7791 u35 35) u99 99) u119 119),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u32 Z1535 32),Z5342,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 Z2386 112),(R Z6188 u74 74),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3412,(R Z7178 u74 74),Z3412,Z3412⟩⟩,⟨⟨(R (R Z1068 u5 5) u17 17),Z5038,(R (R Z1068 u5 5) u17 17),(R (R Z1068 u5 5) u17 17)⟩,⟨(R u66 Z1756 66),Z5459,(R u66 Z1756 66),(R u66 Z1756 66)⟩,⟨(R (R Z2651 u50 50) u51 51),(R Z6480 u119 119),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,⟨Z3637,(R (R Z7298 u35 35) u99 99),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R (R Z347 u67 67) u69 69),Z3876,(R Z7574 u119 119),(R (R Z347 u67 67) u69 69)⟩,⟨Z1313,Z5150,Z1313,Z1313⟩,⟨(R u112 Z2076 112),Z5618,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R Z2998 u114 114),(R Z6762 u74 74),(R Z2998 u114 114),(R Z2998 u114 114)⟩⟩,⟨⟨(R Z641 u9 9),Z4816,(R (R Z7700 u35 35) u99 99),(R Z641 u9 9)⟩,⟨(R u96 Z1440 96),Z5260,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u112 Z2275 112),Z5819,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3208,Z7053,Z3208,Z3208⟩⟩,⟨⟨(R u66 Z923 66),Z4938,(R u66 Z923 66),(R u66 Z923 66)⟩,⟨(R u32 Z1578 32),Z5375,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2428 112),Z6263,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3454,(R Z7219 u74 74),Z3454,Z3454⟩⟩,⟨⟨Z1125,Z5064,Z1125,Z1125⟩,⟨(R Z1869 u99 99),Z5489,(R Z1869 u99 99),(R Z1869 u99 99)⟩,⟨(R u49 Z2693 49),(R (R Z6536 u35 35) u99 99),(R u49 Z2693 49),(R u49 Z2693 49)⟩,⟨Z3701,(R (R Z7362 u35 35) u99 99),Z3701,Z3701⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z89 1) 3),Z3764,(R Z7430 u119 119),(R u3 (R u1 Z89 1) 3)⟩,⟨Z1175,Z5087,Z1175,Z1175⟩,⟨Z1951,Z5537,Z1951,Z1951⟩,⟨(R (R Z2785 u114 114) u117 117),(R (R Z6591 u35 35) u99 99),(R (R Z2785 u114 114) u117 117),(R (R Z2785 u114 114) u117 117)⟩⟩,⟨⟨Z478,Z4745,(R (R (R Z7604 u35 35) u61 61) u99 99),Z478⟩,⟨(R Z1358 u74 74),Z5183,(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨Z2146,Z5683,Z2146,Z2146⟩,⟨Z3052,(R Z6817 u61 61),Z3052,Z3052⟩⟩,⟨⟨(R (R Z718 u70 70) u74 74),Z4860,(R Z7747 u61 61),(R (R Z718 u70 70) u74 74)⟩,⟨Z1500,Z5293,Z1500,Z1500⟩,⟨Z2333,Z5859,Z2333,Z2333⟩,⟨(R u112 (R u96 Z3300 96) 112),(R Z7106 u61 61),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z1002,Z4970,Z1002,Z1002⟩,⟨(R u32 Z1638 32),Z5402,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u48 Z2471 48),Z6361,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3522,(R (R Z7247 u61 61) u74 74),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u66 Z180 66),Z3826,Z7491,(R u66 Z180 66)⟩,⟨(R u32 Z1216 32),Z5109,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2001,Z5562,Z2001,Z2001⟩,⟨Z2852,(R Z6670 u61 61),Z2852,Z2852⟩⟩,⟨⟨Z545,Z4768,Z7644,Z545⟩,⟨Z1389,Z5204,Z1389,Z1389⟩,⟨(R Z2188 u74 74),Z5733,(R Z2188 u74 74),(R Z2188 u74 74)⟩,⟨Z3104,(R (R Z6848 u35 35) u99 99),Z3104,Z3104⟩⟩,⟨⟨Z763,Z4888,(R (R Z7779 u35 35) u99 99),Z763⟩,⟨Z1516,Z5320,Z1516,Z1516⟩,⟨(R u48 Z2351 48),Z6008,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3343,(R (R Z7142 u35 35) u99 99),Z3343,Z3343⟩⟩,⟨⟨Z1036,Z5012,Z1036,Z1036⟩,⟨(R u96 Z1655 96),Z5431,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),(R Z6436 u119 119),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57)⟩,⟨Z3589,(R (R Z7271 u61 61) u74 74),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u6 (R (R Z272 u2 2) u5 5) 6),Z3858,(R (R Z7533 u35 35) u99 99),(R u6 (R (R Z272 u2 2) u5 5) 6)⟩,⟨(R (R Z1275 u9 9) u17 17),Z5136,(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,⟨(R u48 Z2047 48),Z5584,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2965,(R Z6744 u119 119),Z2965,Z2965⟩⟩,⟨⟨Z611,Z4795,Z7670,Z611⟩,⟨Z1411,Z5242,Z1411,Z1411⟩,⟨(R u48 Z2247 48),Z5775,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R Z3181 u61 61),(R Z6882 u61 61),(R Z3181 u61 61),(R Z3181 u61 61)⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4919,(R (R (R Z7795 u35 35) u61 61) u99 99),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1549 96),Z5353,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2390 112),(R Z6204 u74 74),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3432,(R (R (R Z7193 u35 35) u74 74) u99 99),Z3432,Z3432⟩⟩,⟨⟨(R (R (R Z1091 u69 69) u81 81) u117 117),Z5046,(R (R (R Z1091 u69 69) u81 81) u117 117),(R (R (R Z1091 u69 69) u81 81) u117 117)⟩,⟨Z1834,Z5467,Z1834,Z1834⟩,⟨(R u115 Z2661 115),(R (R Z6500 u35 35) u99 99),(R u115 Z2661 115),(R u115 Z2661 115)⟩,⟨Z3654,Z7314,Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R (R Z352 u67 67) u69 69),Z3880,(R (R Z7579 u35 35) u99 99),(R (R Z352 u67 67) u69 69)⟩,⟨Z1321,Z5155,Z1321,Z1321⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z5634,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨Z3009,Z6783,Z3009,Z3009⟩⟩,⟨⟨Z648,Z4822,(R (R (R Z7704 u35 35) u61 61) u99 99),Z648⟩,⟨(R u96 Z1450 96),Z5264,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u112 Z2285 112),Z5827,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3229,(R (R Z7059 u35 35) u99 99),Z3229,Z3229⟩⟩,⟨⟨Z941,Z4942,Z941,Z941⟩,⟨(R u32 Z1582 32),Z5381,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2432 112),Z6274,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3465,(R Z7224 u74 74),Z3465,Z3465⟩⟩,⟨⟨Z1134,Z5068,Z1134,Z1134⟩,⟨(R (R Z1894 u5 5) u33 33),Z5505,(R (R Z1894 u5 5) u33 33),(R (R Z1894 u5 5) u33 33)⟩,⟨Z2736,(R Z6553 u119 119),Z2736,Z2736⟩,⟨Z3708,(R (R (R Z7366 u35 35) u99 99) u119 119),Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z100 1) 3),Z3771,(R (R Z7453 u35 35) u99 99),(R u3 (R u1 Z100 1) 3)⟩,⟨Z1186,Z5092,Z1186,Z1186⟩,⟨Z1958,Z5542,Z1958,Z1958⟩,⟨Z2791,(R (R (R Z6598 u35 35) u61 61) u99 99),Z2791,Z2791⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z4751,(R Z7611 u61 61),(R (R Z484 u2 2) u9 9)⟩,⟨Z1364,Z5188,Z1364,Z1364⟩,⟨Z2164,Z5689,Z2164,Z2164⟩,⟨Z3078,Z6824,Z3078,Z3078⟩⟩,⟨⟨Z724,Z4864,(R (R Z7765 u61 61) u119 119),Z724⟩,⟨Z1504,Z5303,Z1504,Z1504⟩,⟨Z2337,Z5870,Z2337,Z2337⟩,⟨Z3318,(R Z7114 u119 119),Z3318,Z3318⟩⟩,⟨⟨Z1015,Z4975,Z1015,Z1015⟩,⟨(R u96 Z1643 96),Z5407,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2475 112),(R (R Z6367 u35 35) u99 99),(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3553,(R (R (R Z7257 u35 35) u74 74) u99 99),Z3553,Z3553⟩⟩⟩,⟨⟨⟨Z184,Z3830,(R Z7497 u119 119),Z184⟩,⟨(R u96 Z1229 96),Z5116,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R (R Z2024 u99 99) u119 119),Z5566,(R (R Z2024 u99 99) u119 119),(R (R Z2024 u99 99) u119 119)⟩,⟨Z2878,Z6684,Z2878,Z2878⟩⟩,⟨⟨(R (R Z560 u67 67) u73 73),Z4778,(R (R Z7652 u35 35) u99 99),(R (R Z560 u67 67) u73 73)⟩,⟨Z1397,Z5217,Z1397,Z1397⟩,⟨Z2218,Z5746,Z2218,Z2218⟩,⟨Z3147,(R (R (R Z6852 u35 35) u99 99) u119 119),Z3147,Z3147⟩⟩,⟨⟨Z768,Z4901,(R (R (R Z7783 u35 35) u99 99) u119 119),Z768⟩,⟨(R u32 Z1521 32),Z5330,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u48 Z2361 48),(R Z6026 u61 61),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3378,(R Z7148 u119 119),Z3378,Z3378⟩⟩,⟨⟨Z1040,Z5017,Z1040,Z1040⟩,⟨Z1712,Z5439,Z1712,Z1712⟩,⟨(R (R u115 (R Z2626 u99 99) 115) u119 119),(R (R Z6457 u35 35) u99 99),(R (R u115 (R Z2626 u99 99) 115) u119 119),(R (R u115 (R Z2626 u99 99) 115) u119 119)⟩,⟨Z3615,(R Z7275 u74 74),Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z309,Z3862,(R (R Z7537 u35 35) u99 99),Z309⟩,⟨Z1281,Z5141,Z1281,Z1281⟩,⟨(R u112 Z2061 112),Z5589,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2984,(R Z6752 u74 74),Z2984,Z2984⟩⟩,⟨⟨(R Z617 u74 74),Z4800,(R (R Z7684 u61 61) u119 119),(R Z617 u74 74)⟩,⟨(R u32 Z1419 32),Z5250,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u48 Z2254 48),Z5785,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3190,(R Z7042 u74 74),Z3190,Z3190⟩⟩,⟨⟨Z883,Z4926,(R Z7812 u119 119),Z883⟩,⟨(R u96 Z1559 96),Z5359,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2404 48),(R Z6221 u74 74),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3437,(R Z7208 u74 74),Z3437,Z3437⟩⟩,⟨⟨(R u6 Z1101 6),Z5056,(R u6 Z1101 6),(R u6 Z1101 6)⟩,⟨Z1856,Z5476,Z1856,Z1856⟩,⟨Z2671,Z6516,Z2671,Z2671⟩,⟨Z3661,Z7337,Z3661,Z3661⟩⟩⟩,⟨⟨⟨Z360,Z3886,Z7589,Z360⟩,⟨Z1333,Z5166,Z1333,Z1333⟩,⟨(R (R Z2130 u97 97) u121 121),Z5649,(R (R Z2130 u97 97) u121 121),(R (R Z2130 u97 97) u121 121)⟩,⟨(R (R Z3025 u51 51) u57 57),Z6795,(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨(R (R Z666 u69 69) u73 73),Z4828,Z7720,(R (R Z666 u69 69) u73 73)⟩,⟨(R u96 Z1457 96),Z5269,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2300,Z5835,Z2300,Z2300⟩,⟨Z3236,Z7070,Z3236,Z3236⟩⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z4948,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨(R u96 Z1602 96),Z5385,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2436 112),Z6288,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3491,(R (R (R Z7229 u35 35) u74 74) u99 99),Z3491,Z3491⟩⟩,⟨⟨(R Z1144 u70 70),Z5072,(R Z1144 u70 70),(R Z1144 u70 70)⟩,⟨(R (R Z1918 u97 97) u117 117),Z5512,(R (R Z1918 u97 97) u117 117),(R (R Z1918 u97 97) u117 117)⟩,⟨Z2749,(R (R Z6569 u35 35) u99 99),Z2749,Z2749⟩,⟨Z3715,(R Z7376 u61 61),Z3715,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 Z146 3),Z3810,(R (R (R Z7457 u35 35) u99 99) u119 119),(R u3 Z146 3)⟩,⟨(R Z1198 u119 119),Z5097,(R Z1198 u119 119),(R Z1198 u119 119)⟩,⟨(R Z1973 u70 70),Z5547,(R Z1973 u70 70),(R Z1973 u70 70)⟩,⟨Z2801,(R Z6616 u119 119),Z2801,Z2801⟩⟩,⟨⟨Z519,Z4757,(R Z7627 u119 119),Z519⟩,⟨Z1375,Z5196,Z1375,Z1375⟩,⟨Z2170,Z5703,Z2170,Z2170⟩,⟨Z3092,Z6836,Z3092,Z3092⟩⟩,⟨⟨Z738,Z4876,(R (R Z7771 u35 35) u99 99),Z738⟩,⟨Z1508,Z5308,Z1508,Z1508⟩,⟨Z2341,Z5943,Z2341,Z2341⟩,⟨Z3328,(R (R Z7128 u35 35) u99 99),Z3328,Z3328⟩⟩,⟨⟨Z1019,Z4993,Z1019,Z1019⟩,⟨(R u96 Z1647 96),Z5416,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2479 112),(R Z6388 u119 119),(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3560,(R (R (R (R Z7261 u35 35) u74 74) u99 99) u119 119),Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R Z192 u67 67),Z3847,(R (R Z7513 u35 35) u99 99),(R Z192 u67 67)⟩,⟨(R u96 Z1238 96),Z5120,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R (R Z2029 u99 99) u119 119),Z5573,(R (R Z2029 u99 99) u119 119),(R (R Z2029 u99 99) u119 119)⟩,⟨(R Z2888 u119 119),(R (R Z6698 u61 61) u119 119),(R Z2888 u119 119),(R Z2888 u119 119)⟩⟩,⟨⟨Z565,Z4785,(R (R (R Z7656 u35 35) u99 99) u119 119),Z565⟩,⟨Z1401,Z5228,Z1401,Z1401⟩,⟨(R Z2236 u99 99),Z5761,(R Z2236 u99 99),(R Z2236 u99 99)⟩,⟨(R (R Z3156 u117 117) u121 121),Z6856,(R (R Z3156 u117 117) u121 121),(R (R Z3156 u117 117) u121 121)⟩⟩,⟨⟨Z773,Z4906,(R (R (R Z7787 u35 35) u99 99) u119 119),Z773⟩,⟨(R u32 Z1531 32),Z5336,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u112 Z2376 112),(R (R Z6136 u35 35) u99 99),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3394,(R (R Z7169 u61 61) u119 119),Z3394,Z3394⟩⟩,⟨⟨Z1051,Z5029,Z1051,Z1051⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z5445,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨Z2647,Z6464,Z2647,Z2647⟩,⟨Z3619,(R (R Z7287 u74 74) u119 119),Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z334,Z3868,Z7568,Z334⟩,⟨(R (R (R Z1305 u73 73) u81 81) u121 121),Z5145,(R (R (R Z1305 u73 73) u81 81) u121 121),(R (R (R Z1305 u73 73) u81 81) u121 121)⟩,⟨(R u112 Z2070 112),Z5597,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R (R Z2993 u114 114) u121 121),(R Z6757 u74 74),(R (R Z2993 u114 114) u121 121),(R (R Z2993 u114 114) u121 121)⟩⟩,⟨⟨Z628,Z4806,(R Z7696 u61 61),Z628⟩,⟨(R u32 Z1426 32),Z5254,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u48 Z2261 48),Z5814,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3201,(R Z7047 u74 74),Z3201,Z3201⟩⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z4932,(R Z7823 u119 119),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨(R u32 Z1574 32),Z5363,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2408 48),Z6244,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3446,(R Z7212 u74 74),Z3446,Z3446⟩⟩,⟨⟨(R u6 Z1112 6),Z5060,(R u6 Z1112 6),(R u6 Z1112 6)⟩,⟨(R Z1865 u99 99),Z5482,(R Z1865 u99 99),(R Z1865 u99 99)⟩,⟨(R Z2680 u114 114),(R Z6532 u61 61),(R Z2680 u114 114),(R Z2680 u114 114)⟩,⟨Z3670,(R (R Z7353 u35 35) u99 99),Z3670,Z3670⟩⟩⟩,⟨⟨⟨Z386,Z4736,(R Z7596 u61 61),Z386⟩,⟨Z1340,Z5172,Z1340,Z1340⟩,⟨(R (R (R Z2135 u73 73) u97 97) u121 121),Z5665,(R (R (R Z2135 u73 73) u97 97) u121 121),(R (R (R Z2135 u73 73) u97 97) u121 121)⟩,⟨(R u115 Z3033 115),Z6807,(R u115 Z3033 115),(R u115 Z3033 115)⟩⟩,⟨⟨Z671,Z4837,(R (R Z7733 u35 35) u99 99),Z671⟩,⟨Z1471,Z5277,Z1471,Z1471⟩,⟨(R Z2319 u61 61),Z5842,(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨Z3260,Z7083,Z3260,Z3260⟩⟩,⟨⟨(R u115 Z980 115),Z4954,(R u115 Z980 115),(R u115 Z980 115)⟩,⟨(R u96 Z1606 96),Z5393,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2458 48),(R (R Z6315 u35 35) u99 99),(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3500,(R Z7235 u74 74),Z3500,Z3500⟩⟩,⟨⟨Z1148,Z5077,Z1148,Z1148⟩,⟨Z1924,Z5522,Z1924,Z1924⟩,⟨(R Z2759 u50 50),(R (R Z6573 u35 35) u99 99),(R Z2759 u50 50),(R Z2759 u50 50)⟩,⟨Z3738,(R Z7382 u61 61),Z3738,Z3738⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u66 (R u65 Z65 65) 66),Z3761,(R (R Z7414 u35 35) u99 99),(R u66 (R u65 Z65 65) 66)⟩,⟨Z1164,Z5082,Z1164,Z1164⟩,⟨(R u6 Z1934 6),Z5528,(R u6 Z1934 6),(R u6 Z1934 6)⟩,⟨(R (R Z2781 u114 114) u117 117),(R (R Z6584 u35 35) u99 99),(R (R Z2781 u114 114) u117 117),(R (R Z2781 u114 114) u117 117)⟩⟩,⟨⟨Z471,Z4742,(R (R (R Z7601 u35 35) u99 99) u119 119),Z471⟩,⟨Z1355,Z5179,Z1355,Z1355⟩,⟨Z2143,Z5673,Z2143,Z2143⟩,⟨Z3044,Z6813,Z3044,Z3044⟩⟩,⟨⟨(R u6 Z688 6),Z4848,(R (R Z7738 u35 35) u99 99),(R u6 Z688 6)⟩,⟨Z1497,Z5289,Z1497,Z1497⟩,⟨Z2330,Z5852,Z2330,Z2330⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7100,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z992,Z4965,Z992,Z992⟩,⟨(R u32 Z1630 32),Z5398,(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨(R u48 Z2466 48),(R Z6348 u61 61),(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3517,(R Z7242 u74 74),Z3517,Z3517⟩⟩⟩,⟨⟨⟨Z161,Z3821,(R Z7482 u61 61),Z161⟩,⟨(R u32 Z1210 32),Z5104,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z1980,Z5558,Z1980,Z1980⟩,⟨(R Z2813 u51 51),Z6656,(R Z2813 u51 51),(R Z2813 u51 51)⟩⟩,⟨⟨Z531,Z4764,(R Z7639 u119 119),Z531⟩,⟨Z1383,Z5201,Z1383,Z1383⟩,⟨(R Z2185 u74 74),Z5720,(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨Z3100,Z6843,Z3100,Z3100⟩⟩,⟨⟨Z749,Z4883,(R (R Z7776 u35 35) u99 99),Z749⟩,⟨Z1513,Z5315,Z1513,Z1513⟩,⟨Z2347,(R (R Z5994 u35 35) u99 99),Z2347,Z2347⟩,⟨Z3339,(R (R Z7139 u35 35) u99 99),Z3339,Z3339⟩⟩,⟨⟨Z1030,Z5000,Z1030,Z1030⟩,⟨(R u96 Z1652 96),Z5423,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2484 112),(R (R Z6414 u35 35) u99 99),(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3575,(R Z7266 u74 74),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u6 (R (R Z268 u2 2) u5 5) 6),Z3854,(R Z7530 u61 61),(R u6 (R (R Z268 u2 2) u5 5) 6)⟩,⟨(R u96 Z1247 96),Z5132,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u48 Z2039 48),Z5581,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2958,Z6734,Z2958,Z2958⟩⟩,⟨⟨Z599,Z4791,Z7662,Z599⟩,⟨Z1408,Z5234,Z1408,Z1408⟩,⟨(R Z2241 u99 99),Z5768,(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨Z3177,(R Z6877 u61 61),Z3177,Z3177⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4915,(R (R (R Z7792 u35 35) u99 99) u119 119),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1546 96),Z5343,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2387 112),(R Z6193 u74 74),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3417,(R (R (R Z7179 u35 35) u74 74) u99 99),Z3417,Z3417⟩⟩,⟨⟨Z1070,Z5040,Z1070,Z1070⟩,⟨(R (R Z1759 u97 97) u114 114),Z5464,(R (R Z1759 u97 97) u114 114),(R (R Z1759 u97 97) u114 114)⟩,⟨(R (R Z2652 u50 50) u51 51),Z6484,(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,⟨Z3639,Z7300,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R (R Z348 u67 67) u69 69),Z3877,Z7575,(R (R Z348 u67 67) u69 69)⟩,⟨Z1315,Z5151,Z1315,Z1315⟩,⟨Z2079,Z5620,Z2079,Z2079⟩,⟨Z2999,Z6764,Z2999,Z2999⟩⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z4817,(R (R (R Z7701 u35 35) u99 99) u119 119),(R (R Z643 u5 5) u9 9)⟩,⟨(R u96 Z1444 96),Z5261,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u112 Z2279 112),Z5824,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3210,Z7056,Z3210,Z3210⟩⟩,⟨⟨(R u66 Z926 66),Z4939,(R u66 Z926 66),(R u66 Z926 66)⟩,⟨(R u32 Z1579 32),Z5376,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2429 112),Z6264,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3456,(R Z7220 u74 74),Z3456,Z3456⟩⟩,⟨⟨Z1126,Z5065,Z1126,Z1126⟩,⟨Z1870,Z5493,Z1870,Z1870⟩,⟨(R u49 Z2694 49),Z6540,(R u49 Z2694 49),(R u49 Z2694 49)⟩,⟨Z3703,(R (R Z7363 u35 35) u99 99),Z3703,Z3703⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z90 1) 3),Z3765,(R (R Z7435 u35 35) u99 99),(R u3 (R u1 Z90 1) 3)⟩,⟨Z1177,Z5088,Z1177,Z1177⟩,⟨Z1953,Z5538,Z1953,Z1953⟩,⟨(R Z2786 u114 114),(R (R Z6592 u35 35) u99 99),(R Z2786 u114 114),(R Z2786 u114 114)⟩⟩,⟨⟨(R (R Z480 u2 2) u9 9),Z4747,(R Z7608 u119 119),(R (R Z480 u2 2) u9 9)⟩,⟨(R Z1359 u74 74),Z5184,(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨Z2156,Z5684,Z2156,Z2156⟩,⟨Z3054,Z6819,Z3054,Z3054⟩⟩,⟨⟨(R (R Z719 u70 70) u74 74),Z4861,(R Z7753 u61 61),(R (R Z719 u70 70) u74 74)⟩,⟨Z1501,Z5294,Z1501,Z1501⟩,⟨Z2334,Z5861,Z2334,Z2334⟩,⟨(R u112 (R u96 Z3306 96) 112),Z7108,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z1005,Z4971,Z1005,Z1005⟩,⟨(R u32 Z1639 32),Z5404,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R u112 Z2472 112),Z6364,(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3524,(R (R (R Z7248 u35 35) u74 74) u99 99),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u66 Z181 66),Z3827,(R (R Z7492 u35 35) u99 99),(R u66 Z181 66)⟩,⟨(R u32 Z1218 32),Z5110,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R Z2002 u35 35),Z5563,(R Z2002 u35 35),(R Z2002 u35 35)⟩,⟨Z2864,(R Z6672 u61 61),Z2864,Z2864⟩⟩,⟨⟨Z548,Z4773,Z7645,Z548⟩,⟨Z1390,Z5206,Z1390,Z1390⟩,⟨Z2189,Z5743,Z2189,Z2189⟩,⟨Z3134,(R (R Z6849 u35 35) u99 99),Z3134,Z3134⟩⟩,⟨⟨Z764,Z4892,(R (R Z7780 u35 35) u99 99),Z764⟩,⟨Z1517,Z5321,Z1517,Z1517⟩,⟨(R u48 Z2352 48),Z6012,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3372,(R (R Z7143 u35 35) u99 99),Z3372,Z3372⟩⟩,⟨⟨Z1037,Z5013,Z1037,Z1037⟩,⟨(R u96 Z1656 96),Z5433,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u115 (R u113 Z2603 113) 115),Z6440,(R u115 (R u113 Z2603 113) 115),(R u115 (R u113 Z2603 113) 115)⟩,⟨Z3596,(R Z7272 u74 74),Z3596,Z3596⟩⟩⟩,⟨⟨⟨Z300,Z3859,(R (R Z7534 u35 35) u99 99),Z300⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z5137,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨(R u48 Z2048 48),Z5585,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R (R Z2968 u50 50) u57 57),(R Z6748 u74 74),(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩⟩,⟨⟨(R Z612 u74 74),Z4797,(R Z7678 u119 119),(R Z612 u74 74)⟩,⟨Z1412,Z5246,Z1412,Z1412⟩,⟨(R u48 Z2248 48),Z5776,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R Z3182 u61 61),(R Z7039 u74 74),(R Z3182 u61 61),(R Z3182 u61 61)⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4921,(R (R (R Z7796 u35 35) u61 61) u99 99),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1556 96),Z5354,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2401,(R Z6205 u74 74),Z2401,Z2401⟩,⟨Z3433,(R Z7202 u74 74),Z3433,Z3433⟩⟩,⟨⟨(R (R (R Z1093 u69 69) u81 81) u117 117),Z5049,(R (R (R Z1093 u69 69) u81 81) u117 117),(R (R (R Z1093 u69 69) u81 81) u117 117)⟩,⟨(R Z1840 u35 35),Z5472,(R Z1840 u35 35),(R Z1840 u35 35)⟩,⟨(R u115 Z2662 115),Z6504,(R u115 Z2662 115),(R u115 Z2662 115)⟩,⟨Z3656,(R (R Z7323 u35 35) u99 99),Z3656,Z3656⟩⟩⟩,⟨⟨⟨Z353,Z3881,Z7580,Z353⟩,⟨Z1324,Z5160,Z1324,Z1324⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z5635,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨Z3018,(R (R Z6784 u35 35) u99 99),Z3018,Z3018⟩⟩,⟨⟨Z654,Z4824,Z7707,Z654⟩,⟨(R u96 Z1451 96),Z5265,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u112 Z2287 112),Z5832,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨(R Z3233 u61 61),Z7061,(R Z3233 u61 61),(R Z3233 u61 61)⟩⟩,⟨⟨(R u3 Z942 3),Z4943,(R u3 Z942 3),(R u3 Z942 3)⟩,⟨(R u96 Z1599 96),Z5382,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2433 112),(R Z6278 u119 119),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3467,(R (R Z7226 u61 61) u74 74),Z3467,Z3467⟩⟩,⟨⟨Z1139,Z5069,Z1139,Z1139⟩,⟨(R (R Z1896 u5 5) u33 33),Z5506,(R (R Z1896 u5 5) u33 33),(R (R Z1896 u5 5) u33 33)⟩,⟨Z2737,(R Z6556 u119 119),Z2737,Z2737⟩,⟨Z3710,(R (R Z7367 u35 35) u99 99),Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z102 1) 3),Z3773,(R (R Z7454 u35 35) u99 99),(R u3 (R u1 Z102 1) 3)⟩,⟨Z1188,Z5093,Z1188,Z1188⟩,⟨Z1962,Z5543,Z1962,Z1962⟩,⟨Z2795,(R (R (R Z6600 u35 35) u61 61) u99 99),Z2795,Z2795⟩⟩,⟨⟨Z512,Z4752,(R Z7614 u119 119),Z512⟩,⟨Z1371,Z5189,Z1371,Z1371⟩,⟨Z2165,Z5691,Z2165,Z2165⟩,⟨Z3080,Z6829,Z3080,Z3080⟩⟩,⟨⟨Z735,Z4866,(R Z7767 u61 61),Z735⟩,⟨Z1505,Z5304,Z1505,Z1505⟩,⟨Z2338,Z5871,Z2338,Z2338⟩,⟨Z3322,Z7115,Z3322,Z3322⟩⟩,⟨⟨Z1016,Z4979,Z1016,Z1016⟩,⟨(R u96 Z1644 96),Z5412,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2476 112),(R (R Z6368 u35 35) u99 99),(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3555,(R (R (R Z7258 u35 35) u74 74) u99 99),Z3555,Z3555⟩⟩⟩,⟨⟨⟨Z185,Z3831,Z7498,Z185⟩,⟨(R u96 Z1232 96),Z5117,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R Z2025 u99 99),Z5568,(R Z2025 u99 99),(R Z2025 u99 99)⟩,⟨Z2879,(R Z6686 u61 61),Z2879,Z2879⟩⟩,⟨⟨(R (R Z562 u67 67) u73 73),Z4779,(R (R Z7653 u35 35) u99 99),(R (R Z562 u67 67) u73 73)⟩,⟨Z1398,Z5224,Z1398,Z1398⟩,⟨Z2219,Z5753,Z2219,Z2219⟩,⟨(R (R Z3152 u117 117) u121 121),(R (R Z6853 u35 35) u99 99),(R (R Z3152 u117 117) u121 121),(R (R Z3152 u117 117) u121 121)⟩⟩,⟨⟨Z770,Z4902,(R (R Z7784 u35 35) u99 99),Z770⟩,⟨(R u32 Z1522 32),Z5331,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u48 Z2362 48),(R (R Z6133 u35 35) u99 99),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3380,(R Z7151 u61 61),Z3380,Z3380⟩⟩,⟨⟨Z1041,Z5019,Z1041,Z1041⟩,⟨Z1723,Z5441,Z1723,Z1723⟩,⟨Z2628,(R (R Z6458 u35 35) u99 99),Z2628,Z2628⟩,⟨Z3616,(R (R Z7279 u74 74) u119 119),Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z310,Z3863,(R (R (R Z7538 u35 35) u61 61) u99 99),Z310⟩,⟨(R (R Z1301 u73 73) u81 81),Z5142,(R (R Z1301 u73 73) u81 81),(R (R Z1301 u73 73) u81 81)⟩,⟨(R u112 Z2064 112),Z5591,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2985,(R Z6753 u74 74),Z2985,Z2985⟩⟩,⟨⟨Z618,Z4801,(R Z7686 u61 61),Z618⟩,⟨(R u32 Z1420 32),Z5251,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u48 Z2255 48),Z5787,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3191,(R (R (R Z7044 u35 35) u74 74) u99 99),Z3191,Z3191⟩⟩,⟨⟨Z894,Z4927,(R (R Z7814 u61 61) u119 119),Z894⟩,⟨(R u96 Z1560 96),Z5360,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2405 48),(R Z6224 u74 74),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3439,(R Z7209 u74 74),Z3439,Z3439⟩⟩,⟨⟨Z1102,Z5057,Z1102,Z1102⟩,⟨Z1858,Z5477,Z1858,Z1858⟩,⟨Z2672,(R Z6520 u119 119),Z2672,Z2672⟩,⟨Z3665,(R Z7339 u119 119),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u6 Z365 6),Z4733,Z7590,(R u6 Z365 6)⟩,⟨Z1335,Z5167,Z1335,Z1335⟩,⟨(R (R Z2131 u73 73) u97 97),Z5651,(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,⟨(R u115 Z3030 115),(R (R Z6797 u35 35) u99 99),(R u115 Z3030 115),(R u115 Z3030 115)⟩⟩,⟨⟨(R Z668 u69 69),Z4829,Z7724,(R Z668 u69 69)⟩,⟨(R u96 Z1458 96),Z5270,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2306,Z5836,Z2306,Z2306⟩,⟨Z3249,(R (R Z7073 u35 35) u99 99),Z3249,Z3249⟩⟩,⟨⟨Z967,Z4950,Z967,Z967⟩,⟨(R u96 Z1603 96),Z5389,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2437 112),(R Z6290 u61 61),(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3493,(R Z7230 u74 74),Z3493,Z3493⟩⟩,⟨⟨(R Z1145 u70 70),Z5073,(R Z1145 u70 70),(R Z1145 u70 70)⟩,⟨(R (R (R Z1920 u69 69) u97 97) u117 117),Z5514,(R (R (R Z1920 u69 69) u97 97) u117 117),(R (R (R Z1920 u69 69) u97 97) u117 117)⟩,⟨Z2750,(R (R Z6570 u35 35) u99 99),Z2750,Z2750⟩,⟨Z3716,Z7377,Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 Z150 3),Z3813,(R (R Z7458 u35 35) u99 99),(R u3 Z150 3)⟩,⟨(R Z1199 u119 119),Z5100,(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨(R Z1974 u70 70),Z5548,(R Z1974 u70 70),(R Z1974 u70 70)⟩,⟨Z2802,Z6620,Z2802,Z2802⟩⟩,⟨⟨(R u3 Z521 3),Z4758,(R Z7628 u119 119),(R u3 Z521 3)⟩,⟨Z1376,Z5197,Z1376,Z1376⟩,⟨Z2176,Z5704,Z2176,Z2176⟩,⟨Z3093,(R (R Z6839 u35 35) u99 99),Z3093,Z3093⟩⟩,⟨⟨Z739,Z4877,(R (R (R Z7772 u35 35) u99 99) u119 119),Z739⟩,⟨Z1509,Z5309,Z1509,Z1509⟩,⟨Z2343,(R Z5951 u61 61),Z2343,Z2343⟩,⟨Z3331,Z7129,Z3331,Z3331⟩⟩,⟨⟨Z1021,Z4994,Z1021,Z1021⟩,⟨(R u96 Z1648 96),Z5417,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2480 112),Z6392,(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3561,(R (R (R Z7262 u35 35) u74 74) u99 99),Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3848,(R (R Z7522 u35 35) u99 99),(R u6 Z261 6)⟩,⟨(R u96 Z1241 96),Z5122,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2030,Z5574,Z2030,Z2030⟩,⟨(R Z2890 u119 119),Z6704,(R Z2890 u119 119),(R Z2890 u119 119)⟩⟩,⟨⟨Z567,Z4786,(R (R Z7657 u35 35) u99 99),Z567⟩,⟨Z1402,Z5229,Z1402,Z1402⟩,⟨(R Z2237 u99 99),Z5764,(R Z2237 u99 99),(R Z2237 u99 99)⟩,⟨(R (R Z3157 u117 117) u121 121),Z6858,(R (R Z3157 u117 117) u121 121),(R (R Z3157 u117 117) u121 121)⟩⟩,⟨⟨Z774,Z4909,(R (R Z7788 u35 35) u99 99),Z774⟩,⟨(R u32 Z1532 32),Z5337,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u112 Z2377 112),Z6137,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3395,(R Z7174 u74 74),Z3395,Z3395⟩⟩,⟨⟨(R (R Z1063 u5 5) u17 17),Z5030,(R (R Z1063 u5 5) u17 17),(R (R Z1063 u5 5) u17 17)⟩,⟨Z1749,Z5447,Z1749,Z1749⟩,⟨Z2648,Z6468,Z2648,Z2648⟩,⟨Z3620,(R (R (R Z7289 u61 61) u74 74) u119 119),Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z335,Z3873,(R (R Z7569 u35 35) u99 99),Z335⟩,⟨(R (R (R Z1306 u73 73) u81 81) u121 121),Z5146,(R (R (R Z1306 u73 73) u81 81) u121 121),(R (R (R Z1306 u73 73) u81 81) u121 121)⟩,⟨(R u112 Z2071 112),Z5603,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R (R Z2994 u114 114) u121 121),(R Z6758 u74 74),(R (R Z2994 u114 114) u121 121),(R (R Z2994 u114 114) u121 121)⟩⟩,⟨⟨Z634,Z4807,(R (R Z7697 u35 35) u99 99),Z634⟩,⟨(R u32 Z1430 32),Z5256,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u112 Z2269 112),Z5815,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3202,(R (R Z7049 u74 74) u119 119),Z3202,Z3202⟩⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z4935,(R Z7837 u119 119),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨(R u32 Z1575 32),Z5368,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2409 48),Z6252,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3447,(R Z7215 u74 74),Z3447,Z3447⟩⟩,⟨⟨(R u6 Z1114 6),Z5061,(R u6 Z1114 6),(R u6 Z1114 6)⟩,⟨(R Z1866 u99 99),Z5484,(R Z1866 u99 99),(R Z1866 u99 99)⟩,⟨(R u49 Z2682 49),(R (R Z6533 u35 35) u99 99),(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3680,Z7355,Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R Z400 u70 70),Z4737,(R (R Z7597 u35 35) u99 99),(R Z400 u70 70)⟩,⟨Z1342,Z5173,Z1342,Z1342⟩,⟨Z2136,Z5668,Z2136,Z2136⟩,⟨(R u115 Z3034 115),Z6808,(R u115 Z3034 115),(R u115 Z3034 115)⟩⟩,⟨⟨(R u6 Z676 6),Z4839,(R (R Z7734 u35 35) u99 99),(R u6 Z676 6)⟩,⟨Z1472,Z5280,Z1472,Z1472⟩,⟨Z2326,Z5847,Z2326,Z2326⟩,⟨(R Z3261 u119 119),(R (R Z7086 u35 35) u99 99),(R Z3261 u119 119),(R Z3261 u119 119)⟩⟩,⟨⟨(R (R Z983 u67 67) u81 81),Z4956,(R (R Z983 u67 67) u81 81),(R (R Z983 u67 67) u81 81)⟩,⟨(R u96 Z1607 96),Z5394,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2460 48),Z6328,(R u48 Z2460 48),(R u48 Z2460 48)⟩,⟨Z3509,(R Z7238 u74 74),Z3509,Z3509⟩⟩,⟨⟨Z1152,Z5078,Z1152,Z1152⟩,⟨Z1925,Z5523,Z1925,Z1925⟩,⟨Z2774,(R (R Z6574 u35 35) u99 99),Z2774,Z2774⟩,⟨Z3756,(R (R Z7394 u61 61) u119 119),Z3756,Z3756⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u66 (R u65 Z71 65) 66),Z3762,(R Z7419 u119 119),(R u66 (R u65 Z71 65) 66)⟩,⟨Z1167,Z5083,Z1167,Z1167⟩,⟨(R u6 Z1937 6),Z5529,(R u6 Z1937 6),(R u6 Z1937 6)⟩,⟨(R (R Z2782 u114 114) u117 117),(R (R (R Z6586 u35 35) u99 99) u119 119),(R (R Z2782 u114 114) u117 117),(R (R Z2782 u114 114) u117 117)⟩⟩,⟨⟨Z472,Z4743,(R (R Z7602 u35 35) u99 99),Z472⟩,⟨(R Z1356 u74 74),Z5181,(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨Z2144,Z5679,Z2144,Z2144⟩,⟨(R u115 Z3045 115),(R Z6814 u119 119),(R u115 Z3045 115),(R u115 Z3045 115)⟩⟩,⟨⟨Z694,Z4852,(R (R Z7739 u35 35) u99 99),Z694⟩,⟨Z1498,Z5291,Z1498,Z1498⟩,⟨Z2331,Z5857,Z2331,Z2331⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z7103 u119 119),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z993,Z4967,Z993,Z993⟩,⟨(R u32 Z1633 32),Z5399,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u48 Z2468 48),Z6349,(R u48 Z2468 48),(R u48 Z2468 48)⟩,⟨Z3519,(R Z7243 u74 74),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u66 Z178 66),Z3823,(R (R Z7485 u61 61) u119 119),(R u66 Z178 66)⟩,⟨(R u32 Z1212 32),Z5107,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z1991,Z5559,Z1991,Z1991⟩,⟨Z2840,(R Z6660 u119 119),Z2840,Z2840⟩⟩,⟨⟨(R u3 Z532 3),Z4766,(R Z7642 u61 61),(R u3 Z532 3)⟩,⟨Z1385,Z5202,Z1385,Z1385⟩,⟨(R Z2186 u74 74),Z5728,(R Z2186 u74 74),(R Z2186 u74 74)⟩,⟨Z3101,(R Z6844 u119 119),Z3101,Z3101⟩⟩,⟨⟨Z761,Z4885,(R (R Z7777 u35 35) u99 99),Z761⟩,⟨Z1514,Z5317,Z1514,Z1514⟩,⟨(R u48 Z2349 48),(R (R Z5996 u35 35) u99 99),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3340,(R (R Z7140 u35 35) u99 99),Z3340,Z3340⟩⟩,⟨⟨Z1031,Z5001,Z1031,Z1031⟩,⟨(R u96 Z1653 96),Z5424,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2485 112),(R (R Z6416 u35 35) u99 99),(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3578,(R Z7267 u74 74),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u6 (R (R Z269 u2 2) u5 5) 6),Z3856,(R (R Z7531 u35 35) u99 99),(R u6 (R (R Z269 u2 2) u5 5) 6)⟩,⟨Z1250,Z5133,Z1250,Z1250⟩,⟨(R u48 Z2041 48),Z5582,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2959,Z6737,Z2959,Z2959⟩⟩,⟨⟨Z600,Z4792,(R Z7663 u119 119),Z600⟩,⟨Z1409,Z5236,Z1409,Z1409⟩,⟨Z2242,Z5770,Z2242,Z2242⟩,⟨(R Z3179 u61 61),(R Z6878 u119 119),(R Z3179 u61 61),(R Z3179 u61 61)⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4916,(R (R (R (R Z7793 u35 35) u61 61) u99 99) u119 119),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1547 96),Z5345,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2388 112),(R (R (R Z6197 u35 35) u74 74) u99 99),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3418,(R Z7181 u74 74),Z3418,Z3418⟩⟩,⟨⟨(R (R Z1089 u69 69) u81 81),Z5043,(R (R Z1089 u69 69) u81 81),(R (R Z1089 u69 69) u81 81)⟩,⟨Z1818,Z5465,Z1818,Z1818⟩,⟨(R u115 Z2659 115),(R Z6492 u61 61),(R u115 Z2659 115),(R u115 Z2659 115)⟩,⟨Z3641,(R Z7306 u61 61),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R (R Z349 u67 67) u69 69),Z3878,Z7576,(R (R Z349 u67 67) u69 69)⟩,⟨Z1316,Z5152,Z1316,Z1316⟩,⟨Z2083,Z5624,Z2083,Z2083⟩,⟨Z3005,Z6768,Z3005,Z3005⟩⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z4819,(R (R Z7702 u35 35) u99 99),(R (R Z644 u5 5) u9 9)⟩,⟨(R u96 Z1445 96),Z5262,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u112 Z2280 112),Z5825,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3211,Z7057,Z3211,Z3211⟩⟩,⟨⟨(R (R Z931 u81 81) u114 114),Z4940,(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,⟨(R u32 Z1580 32),Z5378,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2430 112),Z6270,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3460,(R Z7221 u74 74),Z3460,Z3460⟩⟩,⟨⟨Z1128,Z5066,Z1128,Z1128⟩,⟨Z1871,Z5497,Z1871,Z1871⟩,⟨(R u49 Z2700 49),Z6541,(R u49 Z2700 49),(R u49 Z2700 49)⟩,⟨Z3704,(R (R Z7364 u35 35) u99 99),Z3704,Z3704⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z91 1) 3),Z3767,(R (R Z7444 u35 35) u99 99),(R u3 (R u1 Z91 1) 3)⟩,⟨Z1180,Z5089,Z1180,Z1180⟩,⟨Z1955,Z5539,Z1955,Z1955⟩,⟨Z2789,(R (R Z6594 u35 35) u99 99),Z2789,Z2789⟩⟩,⟨⟨(R (R Z481 u2 2) u9 9),Z4749,Z7609,(R (R Z481 u2 2) u9 9)⟩,⟨Z1360,Z5185,Z1360,Z1360⟩,⟨Z2159,Z5685,Z2159,Z2159⟩,⟨Z3075,(R (R Z6820 u35 35) u99 99),Z3075,Z3075⟩⟩,⟨⟨(R Z721 u70 70),Z4862,(R Z7758 u61 61),(R Z721 u70 70)⟩,⟨Z1502,Z5297,Z1502,Z1502⟩,⟨Z2335,Z5865,Z2335,Z2335⟩,⟨(R u112 (R u96 Z3309 96) 112),(R (R Z7109 u35 35) u99 99),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z1010,Z4972,Z1010,Z1010⟩,⟨(R u32 Z1640 32),Z5405,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u112 Z2473 112),(R (R Z6365 u35 35) u99 99),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3525,(R Z7249 u74 74),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u66 Z182 66),Z3828,Z7493,(R u66 Z182 66)⟩,⟨(R u32 Z1219 32),Z5111,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2007,Z5564,Z2007,Z2007⟩,⟨Z2865,(R Z6676 u119 119),Z2865,Z2865⟩⟩,⟨⟨Z557,Z4774,Z7649,Z557⟩,⟨Z1394,Z5211,Z1394,Z1394⟩,⟨Z2205,Z5744,Z2205,Z2205⟩,⟨Z3135,(R (R Z6850 u35 35) u99 99),Z3135,Z3135⟩⟩,⟨⟨Z765,Z4899,(R (R (R Z7781 u35 35) u61 61) u99 99),Z765⟩,⟨Z1518,Z5326,Z1518,Z1518⟩,⟨(R u48 Z2359 48),Z6018,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3375,(R (R (R Z7144 u35 35) u61 61) u99 99),Z3375,Z3375⟩⟩,⟨⟨Z1038,Z5014,Z1038,Z1038⟩,⟨(R u96 Z1657 96),Z5434,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u115 (R u113 Z2605 113) 115),Z6444,(R u115 (R u113 Z2605 113) 115),(R u115 (R u113 Z2605 113) 115)⟩,⟨Z3613,(R Z7273 u74 74),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u3 Z305 3),Z3860,(R (R (R Z7535 u35 35) u99 99) u119 119),(R u3 Z305 3)⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z5138,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨(R u48 Z2050 48),Z5586,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R (R Z2970 u50 50) u57 57),(R Z6750 u74 74),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨(R Z614 u74 74),Z4798,(R Z7681 u61 61),(R Z614 u74 74)⟩,⟨(R u32 Z1414 32),Z5247,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u48 Z2249 48),Z5783,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3184,(R Z7040 u74 74),Z3184,Z3184⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4923,(R Z7808 u119 119),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1557 96),Z5356,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2402 48),(R Z6212 u74 74),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3434,(R Z7205 u74 74),Z3434,Z3434⟩⟩,⟨⟨(R (R (R Z1094 u69 69) u81 81) u117 117),Z5052,(R (R (R Z1094 u69 69) u81 81) u117 117),(R (R (R Z1094 u69 69) u81 81) u117 117)⟩,⟨(R Z1843 u35 35),Z5473,(R Z1843 u35 35),(R Z1843 u35 35)⟩,⟨(R u115 Z2663 115),Z6510,(R u115 Z2663 115),(R u115 Z2663 115)⟩,⟨Z3658,(R (R Z7334 u35 35) u99 99),Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u6 Z356 6),Z3882,(R Z7584 u119 119),(R u6 Z356 6)⟩,⟨Z1327,Z5164,Z1327,Z1327⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z5647,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨(R (R Z3021 u51 51) u57 57),Z6787,(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩⟩,⟨⟨Z660,Z4825,(R Z7708 u119 119),Z660⟩,⟨(R u96 Z1452 96),Z5266,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2292,Z5833,Z2292,Z2292⟩,⟨(R Z3234 u61 61),Z7063,(R Z3234 u61 61),(R Z3234 u61 61)⟩⟩,⟨⟨(R u3 Z944 3),Z4945,(R u3 Z944 3),(R u3 Z944 3)⟩,⟨(R u96 Z1600 96),Z5383,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2434 112),(R Z6280 u119 119),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3488,(R Z7227 u74 74),Z3488,Z3488⟩⟩,⟨⟨(R Z1142 u70 70),Z5070,(R Z1142 u70 70),(R Z1142 u70 70)⟩,⟨(R (R Z1897 u5 5) u33 33),Z5507,(R (R Z1897 u5 5) u33 33),(R (R Z1897 u5 5) u33 33)⟩,⟨Z2743,Z6557,Z2743,Z2743⟩,⟨Z3712,(R (R Z7368 u35 35) u99 99),Z3712,Z3712⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u3 Z113 3) u35 35),Z3774,(R (R Z7455 u35 35) u99 99),(R (R u3 Z113 3) u35 35)⟩,⟨Z1191,Z5095,Z1191,Z1191⟩,⟨Z1967,Z5544,Z1967,Z1967⟩,⟨Z2796,Z6608,Z2796,Z2796⟩⟩,⟨⟨(R u3 Z517 3),Z4754,Z7615,(R u3 Z517 3)⟩,⟨Z1373,Z5192,Z1373,Z1373⟩,⟨Z2167,Z5692,Z2167,Z2167⟩,⟨Z3081,(R (R Z6830 u35 35) u99 99),Z3081,Z3081⟩⟩,⟨⟨Z736,Z4867,(R (R Z7769 u35 35) u99 99),Z736⟩,⟨Z1506,Z5305,Z1506,Z1506⟩,⟨Z2339,Z5872,Z2339,Z2339⟩,⟨Z3324,(R (R Z7119 u35 35) u99 99),Z3324,Z3324⟩⟩,⟨⟨Z1017,Z4981,Z1017,Z1017⟩,⟨(R u96 Z1645 96),Z5413,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2477 112),Z6372,(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3557,(R (R (R Z7259 u35 35) u74 74) u99 99),Z3557,Z3557⟩⟩⟩,⟨⟨⟨Z186,Z3832,(R Z7500 u61 61),Z186⟩,⟨(R u96 Z1235 96),Z5118,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R (R Z2026 u99 99) u119 119),Z5570,(R (R Z2026 u99 99) u119 119),(R (R Z2026 u99 99) u119 119)⟩,⟨Z2882,(R Z6692 u119 119),Z2882,Z2882⟩⟩,⟨⟨(R Z563 u67 67),Z4783,(R (R Z7654 u35 35) u99 99),(R Z563 u67 67)⟩,⟨Z1399,Z5225,Z1399,Z1399⟩,⟨Z2228,Z5754,Z2228,Z2228⟩,⟨(R (R Z3153 u117 117) u121 121),(R (R Z6854 u35 35) u99 99),(R (R Z3153 u117 117) u121 121),(R (R Z3153 u117 117) u121 121)⟩⟩,⟨⟨Z771,Z4903,(R (R Z7785 u35 35) u99 99),Z771⟩,⟨(R u32 Z1523 32),Z5333,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2364 48),(R (R Z6134 u35 35) u99 99),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3392,Z7155,Z3392,Z3392⟩⟩,⟨⟨Z1042,Z5020,Z1042,Z1042⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z5442,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨Z2645,(R (R Z6460 u35 35) u99 99),Z2645,Z2645⟩,⟨Z3617,(R Z7280 u74 74),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u3 Z318 3),Z3864,Z7549,(R u3 Z318 3)⟩,⟨(R (R Z1302 u81 81) u121 121),Z5143,(R (R Z1302 u81 81) u121 121),(R (R Z1302 u81 81) u121 121)⟩,⟨(R u112 Z2065 112),Z5594,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2988,(R (R (R Z6755 u35 35) u74 74) u99 99),Z2988,Z2988⟩⟩,⟨⟨Z621,Z4803,(R (R Z7688 u35 35) u99 99),Z621⟩,⟨(R u32 Z1424 32),Z5252,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u48 Z2259 48),Z5801,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3192,(R Z7045 u74 74),Z3192,Z3192⟩⟩,⟨⟨(R (R Z904 u2 2) u17 17),Z4929,(R Z7817 u61 61),(R (R Z904 u2 2) u17 17)⟩,⟨(R u96 Z1561 96),Z5361,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2406 48),(R Z6228 u74 74),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3441,(R Z7210 u74 74),Z3441,Z3441⟩⟩,⟨⟨(R u6 Z1103 6),Z5058,(R u6 Z1103 6),(R u6 Z1103 6)⟩,⟨Z1860,Z5480,Z1860,Z1860⟩,⟨Z2673,Z6524,Z2673,Z2673⟩,⟨Z3666,(R Z7342 u61 61),Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u6 Z366 6),Z4734,(R Z7593 u119 119),(R u6 Z366 6)⟩,⟨Z1337,Z5168,Z1337,Z1337⟩,⟨(R (R (R Z2133 u73 73) u97 97) u121 121),Z5652,(R (R (R Z2133 u73 73) u97 97) u121 121),(R (R (R Z2133 u73 73) u97 97) u121 121)⟩,⟨Z3031,Z6803,Z3031,Z3031⟩⟩,⟨⟨(R (R Z669 u69 69) u73 73),Z4831,(R Z7726 u61 61),(R (R Z669 u69 69) u73 73)⟩,⟨Z1463,Z5272,Z1463,Z1463⟩,⟨Z2313,Z5839,Z2313,Z2313⟩,⟨Z3250,Z7076,Z3250,Z3250⟩⟩,⟨⟨(R u115 Z969 115),Z4951,(R u115 Z969 115),(R u115 Z969 115)⟩,⟨(R u96 Z1604 96),Z5390,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2456 48),(R (R Z6313 u35 35) u99 99),(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3495,(R Z7231 u74 74),Z3495,Z3495⟩⟩,⟨⟨(R Z1146 u70 70),Z5075,(R Z1146 u70 70),(R Z1146 u70 70)⟩,⟨(R (R (R Z1922 u69 69) u97 97) u117 117),Z5520,(R (R (R Z1922 u69 69) u97 97) u117 117),(R (R (R Z1922 u69 69) u97 97) u117 117)⟩,⟨(R Z2755 u50 50),(R (R Z6571 u35 35) u99 99),(R Z2755 u50 50),(R Z2755 u50 50)⟩,⟨Z3733,(R Z7379 u119 119),Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨Z158,Z3816,(R (R Z7459 u35 35) u99 99),Z158⟩,⟨Z1201,Z5101,Z1201,Z1201⟩,⟨(R Z1975 u70 70),Z5549,(R Z1975 u70 70),(R Z1975 u70 70)⟩,⟨Z2807,Z6624,Z2807,Z2807⟩⟩,⟨⟨Z522,Z4760,(R (R Z7629 u61 61) u119 119),Z522⟩,⟨Z1380,Z5198,Z1380,Z1380⟩,⟨Z2179,Z5706,Z2179,Z2179⟩,⟨Z3094,Z6840,Z3094,Z3094⟩⟩,⟨⟨Z740,Z4879,(R (R Z7773 u35 35) u99 99),Z740⟩,⟨Z1510,Z5311,Z1510,Z1510⟩,⟨Z2344,(R Z5964 u74 74),Z2344,Z2344⟩,⟨Z3333,(R Z7136 u61 61),Z3333,Z3333⟩⟩,⟨⟨Z1022,Z4995,Z1022,Z1022⟩,⟨(R u96 Z1649 96),Z5418,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2481 112),Z6408,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3564,(R (R (R Z7263 u35 35) u74 74) u99 99),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3849,Z7524,(R u6 Z262 6)⟩,⟨(R u96 Z1242 96),Z5127,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u48 Z2032 48),Z5575,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R Z2891 u119 119),(R Z6710 u61 61),(R Z2891 u119 119),(R Z2891 u119 119)⟩⟩,⟨⟨Z588,Z4788,(R (R Z7658 u35 35) u99 99),Z588⟩,⟨Z1403,Z5230,Z1403,Z1403⟩,⟨Z2238,Z5765,Z2238,Z2238⟩,⟨Z3158,(R Z6862 u61 61),Z3158,Z3158⟩⟩,⟨⟨Z775,Z4910,(R (R Z7789 u35 35) u99 99),Z775⟩,⟨(R u32 Z1533 32),Z5338,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u112 Z2378 112),Z6139,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3397,(R Z7175 u74 74),Z3397,Z3397⟩⟩,⟨⟨(R (R Z1065 u5 5) u17 17),Z5032,(R (R Z1065 u5 5) u17 17),(R (R Z1065 u5 5) u17 17)⟩,⟨(R u66 Z1751 66),Z5448,(R u66 Z1751 66),(R u66 Z1751 66)⟩,⟨(R (R Z2649 u50 50) u51 51),Z6472,(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,⟨Z3632,(R (R Z7291 u61 61) u74 74),Z3632,Z3632⟩⟩⟩,⟨⟨⟨Z336,Z3874,Z7570,Z336⟩,⟨Z1307,Z5147,Z1307,Z1307⟩,⟨(R u112 Z2073 112),Z5608,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R (R Z2996 u114 114) u121 121),(R (R Z6760 u74 74) u119 119),(R (R Z2996 u114 114) u121 121),(R (R Z2996 u114 114) u121 121)⟩⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z4812,(R (R Z7698 u35 35) u99 99),(R (R Z639 u5 5) u9 9)⟩,⟨(R u32 Z1431 32),Z5258,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u112 Z2273 112),Z5816,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3206,(R Z7050 u74 74),Z3206,Z3206⟩⟩,⟨⟨Z920,Z4936,(R (R Z7845 u61 61) u119 119),Z920⟩,⟨(R u32 Z1576 32),Z5373,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2410 48),(R (R Z6258 u35 35) u99 99),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3449,(R Z7217 u74 74),Z3449,Z3449⟩⟩,⟨⟨Z1117,Z5062,Z1117,Z1117⟩,⟨(R Z1867 u99 99),Z5487,(R Z1867 u99 99),(R Z1867 u99 99)⟩,⟨(R u49 Z2687 49),(R (R Z6534 u35 35) u99 99),(R u49 Z2687 49),(R u49 Z2687 49)⟩,⟨Z3697,Z7359,Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R Z403 u70 70),Z4738,(R (R Z7598 u35 35) u99 99),(R Z403 u70 70)⟩,⟨Z1348,Z5174,Z1348,Z1348⟩,⟨Z2138,Z5669,Z2138,Z2138⟩,⟨Z3035,(R (R Z6809 u35 35) u99 99),Z3035,Z3035⟩⟩,⟨⟨Z678,Z4840,(R (R Z7735 u35 35) u99 99),Z678⟩,⟨Z1483,Z5285,Z1483,Z1483⟩,⟨Z2327,Z5848,Z2327,Z2327⟩,⟨(R Z3262 u119 119),Z7095,(R Z3262 u119 119),(R Z3262 u119 119)⟩⟩,⟨⟨Z989,Z4957,Z989,Z989⟩,⟨(R u96 Z1608 96),Z5395,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2461 48),(R Z6336 u119 119),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3510,(R (R (R Z7239 u35 35) u74 74) u99 99),Z3510,Z3510⟩⟩,⟨⟨Z1160,Z5079,Z1160,Z1160⟩,⟨Z1929,Z5524,Z1929,Z1929⟩,⟨Z2775,(R (R Z6575 u35 35) u99 99),Z2775,Z2775⟩,⟨Z3758,(R (R Z7402 u35 35) u99 99),Z3758,Z3758⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u66 Z87 66) u70 70) u74 74),Z3763,(R (R Z7425 u35 35) u99 99),(R (R (R u66 Z87 66) u70 70) u74 74)⟩,⟨Z1168,Z5086,Z1168,Z1168⟩,⟨(R u6 Z1943 6),Z5534,(R u6 Z1943 6),(R u6 Z1943 6)⟩,⟨(R (R Z2783 u114 114) u117 117),(R (R (R Z6588 u35 35) u99 99) u119 119),(R (R Z2783 u114 114) u117 117),(R (R Z2783 u114 114) u117 117)⟩⟩,⟨⟨Z475,Z4744,(R (R Z7603 u35 35) u99 99),Z475⟩,⟨(R Z1357 u74 74),Z5182,(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨Z2145,Z5681,Z2145,Z2145⟩,⟨(R Z3048 u121 121),Z6815,(R Z3048 u121 121),(R Z3048 u121 121)⟩⟩,⟨⟨Z707,Z4854,(R (R (R Z7740 u35 35) u61 61) u99 99),Z707⟩,⟨Z1499,Z5292,Z1499,Z1499⟩,⟨Z2332,Z5858,Z2332,Z2332⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7105,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z999,Z4969,Z999,Z999⟩,⟨(R u32 Z1636 32),Z5401,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2469 48),Z6356,(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨Z3521,(R Z7245 u74 74),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u66 Z179 66),Z3824,(R Z7487 u61 61),(R u66 Z179 66)⟩,⟨(R u32 Z1215 32),Z5108,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z1993,Z5560,Z1993,Z1993⟩,⟨Z2841,Z6664,Z2841,Z2841⟩⟩,⟨⟨Z544,Z4767,(R (R Z7643 u35 35) u99 99),Z544⟩,⟨Z1388,Z5203,Z1388,Z1388⟩,⟨(R Z2187 u74 74),Z5731,(R Z2187 u74 74),(R Z2187 u74 74)⟩,⟨Z3103,(R Z6847 u61 61),Z3103,Z3103⟩⟩,⟨⟨Z762,Z4887,(R (R (R Z7778 u35 35) u99 99) u119 119),Z762⟩,⟨Z1515,Z5318,Z1515,Z1515⟩,⟨(R u48 Z2350 48),Z6004,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3341,(R (R (R Z7141 u35 35) u99 99) u119 119),Z3341,Z3341⟩⟩,⟨⟨Z1035,Z5007,Z1035,Z1035⟩,⟨(R u96 Z1654 96),Z5430,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2487 112),Z6432,(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3579,(R (R Z7268 u74 74) u119 119),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u6 (R (R Z270 u2 2) u5 5) 6),Z3857,(R (R Z7532 u35 35) u99 99),(R u6 (R (R Z270 u2 2) u5 5) 6)⟩,⟨Z1254,Z5134,Z1254,Z1254⟩,⟨(R u48 Z2045 48),Z5583,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2962,(R (R Z6739 u35 35) u99 99),Z2962,Z2962⟩⟩,⟨⟨Z601,Z4793,Z7667,Z601⟩,⟨Z1410,Z5238,Z1410,Z1410⟩,⟨(R u48 Z2243 48),Z5772,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R Z3180 u61 61),Z6881,(R Z3180 u61 61),(R Z3180 u61 61)⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4917,(R (R Z7794 u35 35) u99 99),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1548 96),Z5346,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2389 112),(R (R (R Z6198 u35 35) u74 74) u99 99),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3420,(R Z7185 u74 74),Z3420,Z3420⟩⟩,⟨⟨(R (R Z1090 u81 81) u117 117),Z5045,(R (R Z1090 u81 81) u117 117),(R (R Z1090 u81 81) u117 117)⟩,⟨Z1831,Z5466,Z1831,Z1831⟩,⟨(R u115 Z2660 115),(R (R Z6498 u35 35) u99 99),(R u115 Z2660 115),(R u115 Z2660 115)⟩,⟨Z3652,(R (R Z7311 u35 35) u99 99),Z3652,Z3652⟩⟩⟩,⟨⟨⟨(R Z351 u67 67),Z3879,(R Z7577 u61 61),(R Z351 u67 67)⟩,⟨Z1317,Z5153,Z1317,Z1317⟩,⟨Z2084,Z5628,Z2084,Z2084⟩,⟨Z3006,(R (R Z6770 u35 35) u99 99),Z3006,Z3006⟩⟩,⟨⟨Z647,Z4820,(R (R Z7703 u35 35) u99 99),Z647⟩,⟨(R u96 Z1446 96),Z5263,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u112 Z2281 112),Z5826,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3228,Z7058,Z3228,Z3228⟩⟩,⟨⟨Z936,Z4941,Z936,Z936⟩,⟨(R u32 Z1581 32),Z5380,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2431 112),Z6272,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3462,(R (R Z7223 u74 74) u119 119),Z3462,Z3462⟩⟩,⟨⟨Z1130,Z5067,Z1130,Z1130⟩,⟨Z1879,Z5498,Z1879,Z1879⟩,⟨Z2734,Z6552,Z2734,Z2734⟩,⟨Z3706,(R (R Z7365 u35 35) u99 99),Z3706,Z3706⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z99 1) 3),Z3769,(R Z7452 u61 61),(R u3 (R u1 Z99 1) 3)⟩,⟨Z1185,Z5091,Z1185,Z1185⟩,⟨Z1956,Z5541,Z1956,Z1956⟩,⟨Z2790,(R (R Z6596 u35 35) u99 99),Z2790,Z2790⟩⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z4750,Z7610,(R (R Z483 u2 2) u9 9)⟩,⟨Z1362,Z5186,Z1362,Z1362⟩,⟨Z2162,Z5687,Z2162,Z2162⟩,⟨Z3077,Z6821,Z3077,Z3077⟩⟩,⟨⟨(R (R Z723 u70 70) u74 74),Z4863,(R Z7762 u61 61),(R (R Z723 u70 70) u74 74)⟩,⟨Z1503,Z5298,Z1503,Z1503⟩,⟨Z2336,Z5869,Z2336,Z2336⟩,⟨(R u112 (R u96 Z3310 96) 112),Z7110,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z1014,Z4973,Z1014,Z1014⟩,⟨(R u32 Z1642 32),Z5406,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2474 112),(R (R Z6366 u35 35) u99 99),(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3528,(R (R Z7253 u74 74) u119 119),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u66 Z183 66),Z3829,Z7496,(R u66 Z183 66)⟩,⟨(R u32 Z1221 32),Z5113,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2018,Z5565,Z2018,Z2018⟩,⟨Z2866,Z6680,Z2866,Z2866⟩⟩,⟨⟨(R (R Z559 u67 67) u73 73),Z4777,(R Z7651 u61 61),(R (R Z559 u67 67) u73 73)⟩,⟨Z1396,Z5212,Z1396,Z1396⟩,⟨(R Z2214 u35 35),Z5745,(R Z2214 u35 35),(R Z2214 u35 35)⟩,⟨Z3141,(R (R Z6851 u35 35) u99 99),Z3141,Z3141⟩⟩,⟨⟨Z767,Z4900,(R (R Z7782 u35 35) u99 99),Z767⟩,⟨(R u32 Z1520 32),Z5328,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u48 Z2360 48),Z6020,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3376,Z7145,Z3376,Z3376⟩⟩,⟨⟨Z1039,Z5015,Z1039,Z1039⟩,⟨(R u96 Z1658 96),Z5436,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u115 (R u113 Z2616 113) 115),Z6456,(R u115 (R u113 Z2616 113) 115),(R u115 (R u113 Z2616 113) 115)⟩,⟨Z3614,(R (R Z7274 u74 74) u119 119),Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z308,Z3861,(R (R Z7536 u35 35) u99 99),Z308⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z5139,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨(R u112 Z2058 112),Z5588,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R (R Z2971 u50 50) u57 57),(R Z6751 u74 74),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨Z616,Z4799,(R Z7682 u119 119),Z616⟩,⟨(R u32 Z1418 32),Z5248,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u48 Z2253 48),Z5784,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3189,(R Z7041 u74 74),Z3189,Z3189⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4925,(R Z7811 u61 61),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u96 Z1558 96),Z5357,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2403 48),(R (R Z6220 u74 74) u119 119),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3436,(R (R (R Z7206 u35 35) u74 74) u99 99),Z3436,Z3436⟩⟩,⟨⟨Z1095,Z5053,Z1095,Z1095⟩,⟨Z1844,Z5474,Z1844,Z1844⟩,⟨(R u115 Z2664 115),Z6512,(R u115 Z2664 115),(R u115 Z2664 115)⟩,⟨Z3660,Z7336,Z3660,Z3660⟩⟩⟩,⟨⟨⟨(R u6 Z357 6),Z3885,(R (R Z7588 u35 35) u99 99),(R u6 Z357 6)⟩,⟨Z1329,Z5165,Z1329,Z1329⟩,⟨Z2110,Z5648,Z2110,Z2110⟩,⟨(R (R Z3023 u51 51) u57 57),Z6794,(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨(R (R Z665 u69 69) u73 73),Z4826,(R Z7711 u61 61),(R (R Z665 u69 69) u73 73)⟩,⟨(R u96 Z1456 96),Z5267,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2295,Z5834,Z2295,Z2295⟩,⟨(R Z3235 u61 61),(R Z7064 u119 119),(R Z3235 u61 61),(R Z3235 u61 61)⟩⟩,⟨⟨(R u3 Z953 3),Z4946,(R u3 Z953 3),(R u3 Z953 3)⟩,⟨(R u96 Z1601 96),Z5384,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2435 112),Z6282,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3489,(R Z7228 u74 74),Z3489,Z3489⟩⟩,⟨⟨Z1143,Z5071,Z1143,Z1143⟩,⟨Z1899,Z5511,Z1899,Z1899⟩,⟨Z2748,(R Z6566 u61 61),Z2748,Z2748⟩,⟨Z3713,(R (R (R Z7369 u35 35) u61 61) u99 99),Z3713,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨Z141,Z3794,(R (R Z7456 u35 35) u99 99),Z141⟩,⟨(R Z1196 u119 119),Z5096,(R Z1196 u119 119),(R Z1196 u119 119)⟩,⟨(R Z1972 u70 70),Z5545,(R Z1972 u70 70),(R Z1972 u70 70)⟩,⟨Z2797,Z6612,Z2797,Z2797⟩⟩,⟨⟨Z518,Z4755,(R Z7626 u61 61),Z518⟩,⟨Z1374,Z5194,Z1374,Z1374⟩,⟨Z2168,Z5702,Z2168,Z2168⟩,⟨Z3088,Z6833,Z3088,Z3088⟩⟩,⟨⟨Z737,Z4875,(R (R Z7770 u35 35) u99 99),Z737⟩,⟨Z1507,Z5306,Z1507,Z1507⟩,⟨Z2340,(R Z5887 u74 74),Z2340,Z2340⟩,⟨Z3326,Z7125,Z3326,Z3326⟩⟩,⟨⟨Z1018,Z4992,Z1018,Z1018⟩,⟨(R u96 Z1646 96),Z5414,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2478 112),Z6384,(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3559,(R (R (R Z7260 u35 35) u74 74) u99 99),Z3559,Z3559⟩⟩⟩,⟨⟨⟨Z187,Z3842,(R (R Z7503 u35 35) u99 99),Z187⟩,⟨(R u96 Z1236 96),Z5119,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R (R Z2028 u99 99) u119 119),Z5571,(R (R Z2028 u99 99) u119 119),(R (R Z2028 u99 99) u119 119)⟩,⟨(R Z2887 u119 119),(R Z6696 u119 119),(R Z2887 u119 119),(R Z2887 u119 119)⟩⟩,⟨⟨(R (R Z564 u67 67) u73 73),Z4784,(R (R Z7655 u35 35) u99 99),(R (R Z564 u67 67) u73 73)⟩,⟨Z1400,Z5227,Z1400,Z1400⟩,⟨Z2231,Z5760,Z2231,Z2231⟩,⟨(R Z3155 u117 117),(R (R (R Z6855 u35 35) u61 61) u99 99),(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩,⟨⟨Z772,Z4904,(R (R (R Z7786 u35 35) u61 61) u99 99),Z772⟩,⟨(R u32 Z1530 32),Z5334,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u112 Z2375 112),(R (R Z6135 u35 35) u99 99),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3393,(R Z7159 u119 119),Z3393,Z3393⟩⟩,⟨⟨Z1044,Z5028,Z1044,Z1044⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z5444,(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨Z2646,Z6463,Z2646,Z2646⟩,⟨Z3618,(R Z7284 u74 74),Z3618,Z3618⟩⟩⟩,⟨⟨⟨Z320,Z3866,(R Z7561 u119 119),Z320⟩,⟨(R (R (R Z1304 u73 73) u81 81) u121 121),Z5144,(R (R (R Z1304 u73 73) u81 81) u121 121),(R (R (R Z1304 u73 73) u81 81) u121 121)⟩,⟨(R u112 Z2067 112),Z5596,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2991,(R Z6756 u74 74),Z2991,Z2991⟩⟩,⟨⟨Z622,Z4804,Z7690,Z622⟩,⟨(R u32 Z1425 32),Z5253,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u48 Z2260 48),Z5813,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3193,(R Z7046 u74 74),Z3193,Z3193⟩⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z4930,(R Z7819 u119 119),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R u32 Z1573 32),Z5362,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2407 48),(R (R Z6230 u61 61) u74 74),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3445,(R (R Z7211 u74 74) u119 119),Z3445,Z3445⟩⟩,⟨⟨(R u6 Z1105 6),Z5059,(R u6 Z1105 6),(R u6 Z1105 6)⟩,⟨Z1864,Z5481,Z1864,Z1864⟩,⟨Z2674,Z6528,Z2674,Z2674⟩,⟨Z3668,(R (R Z7344 u35 35) u99 99),Z3668,Z3668⟩⟩⟩,⟨⟨⟨Z378,Z4735,Z7594,Z378⟩,⟨Z1338,Z5170,Z1338,Z1338⟩,⟨(R (R (R Z2134 u73 73) u97 97) u121 121),Z5658,(R (R (R Z2134 u73 73) u97 97) u121 121),(R (R (R Z2134 u73 73) u97 97) u121 121)⟩,⟨Z3032,(R Z6805 u61 61),Z3032,Z3032⟩⟩,⟨⟨(R (R Z670 u69 69) u73 73),Z4832,(R (R Z7729 u61 61) u119 119),(R (R Z670 u69 69) u73 73)⟩,⟨Z1466,Z5273,Z1466,Z1466⟩,⟨(R Z2318 u61 61),Z5841,(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨Z3253,Z7082,Z3253,Z3253⟩⟩,⟨⟨(R u115 Z971 115),Z4953,(R u115 Z971 115),(R u115 Z971 115)⟩,⟨(R u96 Z1605 96),Z5391,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2457 48),(R (R Z6314 u35 35) u99 99),(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3496,(R Z7233 u74 74),Z3496,Z3496⟩⟩,⟨⟨(R Z1147 u70 70),Z5076,(R Z1147 u70 70),(R Z1147 u70 70)⟩,⟨(R (R (R Z1923 u69 69) u97 97) u117 117),Z5521,(R (R (R Z1923 u69 69) u97 97) u117 117),(R (R (R Z1923 u69 69) u97 97) u117 117)⟩,⟨(R Z2757 u50 50),(R (R Z6572 u35 35) u99 99),(R Z2757 u50 50),(R Z2757 u50 50)⟩,⟨Z3735,Z7380,Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨Z159,Z3817,(R (R (R Z7460 u35 35) u61 61) u99 99),Z159⟩,⟨(R u32 Z1206 32),Z5102,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R Z1976 u70 70),Z5550,(R Z1976 u70 70),(R Z1976 u70 70)⟩,⟨(R Z2809 u51 51),(R Z6640 u119 119),(R Z2809 u51 51),(R Z2809 u51 51)⟩⟩,⟨⟨(R u3 Z529 3),Z4761,(R (R Z7634 u35 35) u99 99),(R u3 Z529 3)⟩,⟨Z1381,Z5199,Z1381,Z1381⟩,⟨Z2183,Z5707,Z2183,Z2183⟩,⟨Z3098,Z6841,Z3098,Z3098⟩⟩,⟨⟨Z745,Z4880,(R (R Z7774 u35 35) u99 99),Z745⟩,⟨Z1511,Z5312,Z1511,Z1511⟩,⟨Z2345,Z5972,Z2345,Z2345⟩,⟨Z3335,(R (R Z7137 u35 35) u99 99),Z3335,Z3335⟩⟩,⟨⟨Z1023,Z4996,Z1023,Z1023⟩,⟨(R u96 Z1650 96),Z5421,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2482 112),Z6409,(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3566,(R (R (R (R Z7264 u35 35) u61 61) u74 74) u99 99),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3850,(R Z7527 u119 119),(R u6 Z263 6)⟩,⟨(R u96 Z1244 96),Z5129,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u48 Z2035 48),Z5576,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2892,(R Z6712 u61 61),Z2892,Z2892⟩⟩,⟨⟨Z590,Z4789,(R (R (R Z7659 u35 35) u61 61) u99 99),Z590⟩,⟨Z1405,Z5231,Z1405,Z1405⟩,⟨(R Z2239 u99 99),Z5766,(R Z2239 u99 99),(R Z2239 u99 99)⟩,⟨Z3175,Z6863,Z3175,Z3175⟩⟩,⟨⟨Z777,Z4911,(R (R (R Z7790 u35 35) u61 61) u99 99),Z777⟩,⟨(R u32 Z1534 32),Z5339,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u112 Z2385 112),(R Z6176 u74 74),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3399,(R Z7176 u74 74),Z3399,Z3399⟩⟩,⟨⟨(R (R Z1067 u5 5) u17 17),Z5036,(R (R Z1067 u5 5) u17 17),(R (R Z1067 u5 5) u17 17)⟩,⟨(R u66 Z1753 66),Z5453,(R u66 Z1753 66),(R u66 Z1753 66)⟩,⟨(R (R Z2650 u50 50) u51 51),Z6476,(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,⟨Z3635,Z7295,Z3635,Z3635⟩⟩⟩,⟨⟨⟨Z346,Z3875,Z7571,Z346⟩,⟨Z1312,Z5149,Z1312,Z1312⟩,⟨(R u112 Z2074 112),Z5610,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R (R Z2997 u114 114) u121 121),(R Z6761 u74 74),(R (R Z2997 u114 114) u121 121),(R (R Z2997 u114 114) u121 121)⟩⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z4813,(R (R Z7699 u35 35) u99 99),(R (R Z640 u5 5) u9 9)⟩,⟨(R u32 Z1432 32),Z5259,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u112 Z2274 112),Z5817,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3207,(R (R Z7052 u61 61) u74 74),Z3207,Z3207⟩⟩,⟨⟨(R u66 Z921 66),Z4937,(R (R Z7850 u61 61) u119 119),(R u66 Z921 66)⟩,⟨(R u32 Z1577 32),Z5374,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2411 48),(R (R Z6260 u35 35) u99 99),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3452,(R (R (R Z7218 u35 35) u74 74) u99 99),Z3452,Z3452⟩⟩,⟨⟨Z1122,Z5063,Z1122,Z1122⟩,⟨(R Z1868 u99 99),Z5488,(R Z1868 u99 99),(R Z1868 u99 99)⟩,⟨(R u49 Z2688 49),(R (R Z6535 u35 35) u99 99),(R u49 Z2688 49),(R u49 Z2688 49)⟩,⟨Z3699,(R Z7361 u61 61),Z3699,Z3699⟩⟩⟩,⟨⟨⟨Z404,Z4739,(R (R Z7599 u35 35) u99 99),Z404⟩,⟨Z1351,Z5177,Z1351,Z1351⟩,⟨Z2140,Z5670,Z2140,Z2140⟩,⟨(R u115 Z3042 115),Z6811,(R u115 Z3042 115),(R u115 Z3042 115)⟩⟩,⟨⟨(R u6 Z679 6),Z4842,(R (R Z7736 u35 35) u99 99),(R u6 Z679 6)⟩,⟨(R Z1488 u61 61),Z5286,(R Z1488 u61 61),(R Z1488 u61 61)⟩,⟨Z2328,Z5849,Z2328,Z2328⟩,⟨Z3264,(R (R Z7098 u35 35) u99 99),Z3264,Z3264⟩⟩,⟨⟨Z990,Z4959,Z990,Z990⟩,⟨(R u32 Z1628 32),Z5396,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2462 48),Z6340,(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3512,(R Z7240 u74 74),Z3512,Z3512⟩⟩,⟨⟨Z1161,Z5080,Z1161,Z1161⟩,⟨Z1930,Z5525,Z1930,Z1930⟩,⟨Z2776,(R (R Z6576 u35 35) u99 99),Z2776,Z2776⟩,⟨Z3759,Z7411,Z3759,Z3759⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35185 ok35185)
