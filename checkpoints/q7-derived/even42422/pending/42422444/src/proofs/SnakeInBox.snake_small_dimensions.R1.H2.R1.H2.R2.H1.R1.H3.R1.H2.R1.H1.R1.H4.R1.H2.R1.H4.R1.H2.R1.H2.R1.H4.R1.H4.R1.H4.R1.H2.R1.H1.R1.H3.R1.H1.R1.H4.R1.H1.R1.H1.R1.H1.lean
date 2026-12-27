import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1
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
private def s40258 : Store4 := (node (node (node (node (node (node (lf 2113540) (lf 3211529) (lf 130852219371546) (lf 2113540)) (node (lf 126455515512999) (lf 7600842268271616311320) (lf 126455515512999) (lf 126455515512999)) (node (lf 57729796874311) (lf 8043618185729653817398) (lf 57729796874311) (lf 57729796874311)) (node (lf 761937) (lf 15570108449) (lf 761937) (lf 761937))) (node (node (lf 112711552966797) (lf 3359031) (lf 111063962566726) (lf 112711552966797)) (node (lf 16040452263) (lf 8043492070646436053020) (lf 16040452263) (lf 16040452263)) (node (lf 121509793800333) (lf 9298276037806919712880) (lf 121509793800333) (lf 121509793800333)) (node (lf 9150666052579047833768) (lf 1157560360003092588) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 1252047977422454807) (lf 3375473) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 8120639513) (lf 7600842271570151194654) (lf 8120639513) (lf 8120639513)) (node (lf 14698602643) (lf 725164211931660302) (lf 14698602643) (lf 14698602643)) (node (lf 1007735) (lf 6125057699778824273932) (lf 1007735) (lf 1007735))) (node (node (lf 990879889489084556) (lf 9150404794865009737744) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 516153) (lf 8855274917277769089064) (lf 516153) (lf 516153)) (node (lf 67626206978075) (lf 1157560354231730198) (lf 67626206978075) (lf 67626206978075)) (node (lf 139654890217658) (lf 891802890870751252) (lf 139654890217658) (lf 139654890217658)))) (node (node (node (lf 13221568645) (lf 3490065) (lf 8560036937906308562980) (lf 13221568645)) (node (lf 128104447402149) (lf 6863008534118911098904) (lf 128104447402149) (lf 128104447402149)) (node (lf 128107668906181) (lf 9371909859828724056118) (lf 128107668906181) (lf 128107668906181)) (node (lf 2105561) (lf 16778535034) (lf 2105561) (lf 2105561))) (node (node (lf 96217938927759) (lf 3211591) (lf 135255500439656) (lf 96217938927759)) (node (lf 11879702673) (lf 8043564128240474112028) (lf 11879702673) (lf 11879702673)) (node (lf 52232104501263) (lf 88519813005320) (lf 52232104501263) (lf 52232104501263)) (node (lf 139104127590605) (lf 738665108095533064) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 13745439023113) (lf 3506553) (lf 13745439023113) (lf 13745439023113)) (node (lf 12685107355) (lf 9371765731446508404766) (lf 12685107355) (lf 12685107355)) (node (lf 14564368581) (lf 1157555955648282638) (lf 14564368581) (lf 14564368581)) (node (lf 69827109511223) (lf 9396191244) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 87421577519247) (lf 6420169582758764707864) (lf 87421577519247) (lf 87421577519247)) (node (lf 1548449) (lf 9371909852132142661672) (lf 1548449) (lf 1548449)) (node (lf 138003407790235) (lf 1125988427864424474) (lf 138003407790235) (lf 138003407790235)) (node (lf 1153060609606910172) (lf 15972810772) (lf 1153060609606910172) (lf 1153060609606910172)))) (node (node (node (lf 84122371432581) (lf 3244315) (lf 891802893958037540) (lf 84122371432581)) (node (lf 12483674284) (lf 9371783742546483036184) (lf 12483674284) (lf 12483674284)) (node (lf 181425459019851) (lf 9150566947541339553850) (lf 181425459019851) (lf 181425459019851)) (node (lf 15638257863) (lf 1044943976006484038) (lf 15638257863) (lf 15638257863))) (node (node (lf 82209907429036952849072140) (lf 3457357) (lf 1107993268392460356) (lf 82209907429036952849072140)) (node (lf 103366442524836) (lf 8043618171436002656284) (lf 103366442524836) (lf 103366442524836)) (node (lf 131405532717199) (lf 1157555955245629448) (lf 131405532717199) (lf 131405532717199)) (node (lf 1648386740299874350) (lf 107761266884616) (lf 1648386740299874350) (lf 1648386740299874350))) (node (node (lf 50029859676187) (lf 3539327) (lf 50029859676187) (lf 50029859676187)) (node (lf 12685107381) (lf 7896134291938117009438) (lf 12685107381) (lf 12685107381)) (node (lf 14967038151) (lf 2105364) (lf 14967038151) (lf 14967038151)) (node (lf 1117028512710705334) (lf 91268994875406) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 1319069) (lf 7600770210677578252312) (lf 1319069) (lf 1319069)) (node (lf 125907840344261) (lf 7600869301964008489006) (lf 125907840344261) (lf 125907840344261)) (node (lf 16980353243) (lf 141298250973220) (lf 16980353243) (lf 16980353243)) (node (lf 140204578824383) (lf 6125012669280108625942) (lf 140204578824383) (lf 140204578824383)))) (node (node (node (lf 42333143965709) (lf 3227943) (lf 9076680881059448520742) (lf 42333143965709)) (node (lf 11611185293) (lf 8043744270026546003992) (lf 11611185293) (lf 11611185293)) (node (lf 100344237589254090412032012) (lf 9371927886321861476428) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1621357445551554600) (lf 111061479882826) (lf 1621357445551554600) (lf 1621357445551554600))) (node (node (lf 1269907) (lf 3490145) (lf 1269907) (lf 1269907)) (node (lf 135802505322663) (lf 9372080982320913285148) (lf 135802505322663) (lf 135802505322663)) (node (lf 7583965257) (lf 882794047046451212) (lf 7583965257) (lf 7583965257)) (node (lf 62129856946281) (lf 9076861008551869251592) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 981886983952629915) (lf 7379409277394614468624) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 4228309023) (lf 7600842277067709333544) (lf 4228309023) (lf 4228309023)) (node (lf 8120901705) (lf 738678859641421846) (lf 8120901705) (lf 8120901705)) (node (lf 9445854497302006923448) (lf 909805197839646734) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 1026919682631073957) (lf 7822176175558769311768) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 179226167279687) (lf 9371909855430677545006) (lf 179226167279687) (lf 179226167279687)) (node (lf 6375989279) (lf 1071947981584711718) (lf 6375989279) (lf 6375989279)) (node (lf 3219847) (lf 882787998121885718) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 872488965) (lf 3244301) (lf 882790197145141274) (lf 872488965)) (node (lf 26940786663461) (lf 8855220865286147522584) (lf 26940786663461) (lf 26940786663461)) (node (lf 99135754527527676485861384) (lf 9150485880549023481910) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1056849) (lf 15839010924) (lf 1056849) (lf 1056849))) (node (node (lf 918828892453732493) (lf 3408193) (lf 13288505414) (lf 918828892453732493)) (node (lf 105015105872015) (lf 9371657643955939688476) (lf 105015105872015) (lf 105015105872015)) (node (lf 8707800064226900869260) (lf 88519813898248) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 68727060930605) (lf 1157560360137310318) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 100615582834835) (lf 3482023) (lf 100615582834835) (lf 100615582834835)) (node (lf 16711622839) (lf 6862999530218191224862) (lf 16711622839) (lf 16711622839)) (node (lf 14631469202) (lf 10805690382) (lf 14631469202) (lf 14631469202)) (node (lf 8121131061) (lf 91268860657676) (lf 8121131061) (lf 8121131061))) (node (node (lf 1302559) (lf 7822320286348798918672) (lf 1302559) (lf 1302559)) (node (lf 499761) (lf 7896107275837910876200) (lf 499761) (lf 499761)) (node (lf 12765696389844770185242) (lf 1157516374034399258) (lf 12765696389844770185242) (lf 12765696389844770185242)) (node (lf 2072701) (lf 1071946878649925652) (lf 2072701) (lf 2072701)))) (node (node (node (lf 882795696314450053) (lf 3326229) (lf 111061680865316) (lf 882795696314450053)) (node (lf 128105521160359) (lf 7822239225953552613400) (lf 128105521160359) (lf 128105521160359)) (node (lf 8560262142083443769540) (lf 9298276005921082507318) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 9445732885817342951584) (lf 1044942876494856260) (lf 9445732885817342951584) (lf 9445732885817342951584))) (node (node (lf 95668115996815) (lf 3342663) (lf 135255768875116) (lf 95668115996815)) (node (lf 16174686381) (lf 6863008536317934354460) (lf 16174686381) (lf 16174686381)) (node (lf 100949364644900102929432590) (lf 738678858701897736) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1135039063399366860) (lf 1044909887320129544) (lf 1135039063399366860) (lf 1135039063399366860))) (node (node (lf 84628054252200188107210772) (lf 3375485) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 1126004373065261210) (lf 7822257243650597011486) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 48934106488855) (lf 1157560353694859278) (lf 48934106488855) (lf 48934106488855)) (node (lf 140204444672231) (lf 909804098328018956) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 122606218043535) (lf 7379400274593406222360) (lf 122606218043535) (lf 122606218043535)) (node (lf 2105529) (lf 9298239969427482083368) (lf 2105529) (lf 2105529)) (node (lf 6241869901) (lf 11006910500) (lf 6241869901) (lf 6241869901)) (node (lf 1153060608667254972) (lf 891820483057057812) (lf 1153060608667254972) (lf 1153060608667254972)))) (node (node (node (lf 110512261111941) (lf 3440925) (lf 9076707901557701165092) (lf 110512261111941)) (node (lf 1523886) (lf 9150485864056349065240) (lf 1523886) (lf 1523886)) (node (lf 13826097355) (lf 9298239979323086733370) (lf 13826097355) (lf 13826097355)) (node (lf 16040911015) (lf 1157555959406379078) (lf 16040911015) (lf 16040911015))) (node (node (lf 97316511015053) (lf 3391829) (lf 1062958371496099910) (lf 97316511015053)) (node (lf 103366442524836) (lf 9371783744745506291740) (lf 103366442524836) (lf 103366442524836)) (node (lf 131406606491791) (lf 1125988426656464904) (lf 131406606491791) (lf 131406606491791)) (node (lf 140203907735727) (lf 129751499767816) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 1270064574955225115) (lf 7379382255796850196496) (lf 1270064574955225115) (lf 1270064574955225115)) (node (lf 12685058221) (lf 9371873817837565493278) (lf 12685058221) (lf 12685058221)) (node (lf 14430036119) (lf 141300532297748) (lf 14430036119) (lf 14430036119)) (node (lf 66528440393817) (lf 127552879132686) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 29140078370853) (lf 8855148807692109463576) (lf 29140078370853) (lf 29140078370853)) (node (lf 125908377247941) (lf 8043618181331607306286) (lf 125908377247941) (lf 125908377247941)) (node (lf 14832803997) (lf 11141390374) (lf 14832803997) (lf 14832803997)) (node (lf 2105473) (lf 91269531746326) (lf 2105473) (lf 2105473)))) (node (node (node (lf 9887797112474236461060) (lf 3424553) (lf 8707908129171172032550) (lf 9887797112474236461060)) (node (lf 15906218125) (lf 9372080980121890029592) (lf 15906218125) (lf 15906218125)) (node (lf 130306155323595) (lf 9150548944137946316878) (lf 130306155323595) (lf 130306155323595)) (node (lf 136905372803301) (lf 1157554862176436328) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 46732801155093) (lf 3211625) (lf 46732801155093) (lf 46732801155093)) (node (lf 1107989974287310998) (lf 7379454321087469649950) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 14027448521) (lf 1157552656979132428) (lf 14027448521) (lf 14027448521)) (node (lf 111225898279995991730552880) (lf 8707502790911056789516) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 15944730714125) (lf 8043492064049366286352) (lf 15944730714125) (lf 15944730714125)) (node (lf 8523341855) (lf 7379508369780556333096) (lf 8523341855) (lf 8523341855)) (node (lf 14564384969) (lf 10805755926) (lf 14564384969) (lf 14564384969)) (node (lf 69827377979483) (lf 9076861011850404134926) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 1368103) (lf 9150341748868272947224) (lf 1368103) (lf 1368103)) (node (lf 127008023060679) (lf 7896026217641687826484) (lf 127008023060679) (lf 127008023060679)) (node (lf 17114587355) (lf 1157560355305472038) (lf 17114587355) (lf 17114587355)) (node (lf 3285391) (lf 9224443976037650251798) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1409392645) (lf 3211535) (lf 8707908122574102265882) (lf 1409392645)) (node (lf 57727112241161) (lf 6715425574329711493144) (lf 57727112241161) (lf 57727112241161)) (node (lf 110514274869385) (lf 9371864823832450269238) (lf 110514274869385) (lf 110514274869385)) (node (lf 1827025) (lf 950305) (lf 1827025) (lf 1827025))) (node (node (lf 25840603766799) (lf 3522881) (lf 129755928952906) (lf 25840603766799)) (node (lf 3288719377) (lf 8043537106642709839900) (lf 3288719377) (lf 3288719377)) (node (lf 1695823) (lf 88520753422358) (lf 1695823) (lf 1695823)) (node (lf 1639378441600868396) (lf 141304022384756) (lf 1639378441600868396) (lf 1639378441600868396))) (node (node (lf 118208171532435) (lf 3391859) (lf 118208171532435) (lf 118208171532435)) (node (lf 12416524441) (lf 8043591150937750011934) (lf 12416524441) (lf 12416524441)) (node (lf 64327672045637) (lf 891801246435426318) (lf 64327672045637) (lf 64327672045637)) (node (lf 68727597867093) (lf 747674511742386188) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 34636696870927) (lf 8043708236831480463376) (lf 34636696870927) (lf 34636696870927)) (node (lf 96718788214909369626001440) (lf 9371846801737359360040) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 138003542139083) (lf 891801247240732698) (lf 138003542139083) (lf 138003542139083)) (node (lf 68727732019293) (lf 11140382740) (lf 68727732019293) (lf 68727732019293)))) (node (node (node (lf 40133315338245) (lf 3277079) (lf 11006804004) (lf 40133315338245)) (node (lf 128105521160329) (lf 9297978751853001097240) (lf 128105521160329) (lf 128105521160329)) (node (lf 8560262142083443769480) (lf 8855337977568157040698) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 15638241477) (lf 1071964474259128388) (lf 15638241477) (lf 15638241477))) (node (node (lf 113261375897743) (lf 3539273) (lf 137454926381166) (lf 113261375897743)) (node (lf 8855234388183685070992) (lf 8043600157037493141532) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 131405666967751) (lf 891801246032773128) (lf 131405666967751) (lf 131405666967751)) (node (lf 1135037413527748780) (lf 6125057697579801018376) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 119309428007049) (lf 3473789) (lf 119309428007049) (lf 119309428007049)) (node (lf 4094124061) (lf 9150422816960100646942) (lf 4094124061) (lf 4094124061)) (node (lf 65426780905495) (lf 141297310679060) (lf 65426780905495) (lf 65426780905495)) (node (lf 136905775308983) (lf 78073110364174) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 8191210140627843104910) (lf 6198817661073102192664) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 9445588753034933305504) (lf 9372080988917983051816) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 8389369941) (lf 891802896977936420) (lf 8389369941) (lf 8389369941)) (node (lf 115457138711704186634747998) (lf 909835981346619412) (lf 115457138711704186634747998) (lf 115457138711704186634747998)))) (node (node (node (lf 110512261243017) (lf 3490079) (lf 127554489745446) (lf 110512261243017)) (node (lf 59926403915789) (lf 7822347312344609701912) (lf 59926403915789) (lf 59926403915789)) (node (lf 44535388921925) (lf 9371873840927309676616) (lf 44535388921925) (lf 44535388921925)) (node (lf 9076870068535266164902) (lf 1157560357452955718) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 114908697043081) (lf 3539287) (lf 1107996566927343690) (lf 114908697043081)) (node (lf 34638307581975) (lf 8855355975473992138780) (lf 34638307581975) (lf 34638307581975)) (node (lf 8781650092566125297806) (lf 141296639574028) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 131407143362735) (lf 137448081276936) (lf 131407143362735) (lf 131407143362735))) (node (node (lf 102814874558611) (lf 6862891436130552741904) (lf 102814874558611) (lf 102814874558611)) (node (lf 16980091053) (lf 8855419026968287068190) (lf 16980091053) (lf 16980091053)) (node (lf 9076798002144061472918) (lf 129753177489428) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 113643749955258445145505848) (lf 135249460641806) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 99517413531813) (lf 6346436649659320827928) (lf 99517413531813) (lf 99517413531813)) (node (lf 954875284611965060) (lf 8043699246124900122670) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 1826911) (lf 891803996489564198) (lf 1826911) (lf 1826911)) (node (lf 1056881) (lf 108861718052886) (lf 1056881) (lf 1056881)))) (node (node (node (lf 95117487743109) (lf 3391789) (lf 108864805060676) (lf 95117487743109)) (node (lf 61026049777679) (lf 6641539521041959993372) (lf 61026049777679) (lf 61026049777679)) (node (lf 112713566560397) (lf 9372062995410194464846) (lf 112713566560397) (lf 112713566560397)) (node (lf 136905372803273) (lf 141302814376040) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 10182981059645284720644) (lf 3244397) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 1515577) (lf 8855193846986918133790) (lf 1515577) (lf 1515577)) (node (lf 16174948557) (lf 1157555955514064908) (lf 16174948557) (lf 16174948557)) (node (lf 132507192074449) (lf 9395404812) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 51129237069837) (lf 7600815242275805528080) (lf 51129237069837) (lf 51129237069837)) (node (lf 17114325179) (lf 7379517376979811090472) (lf 17114325179) (lf 17114325179)) (node (lf 16711885013) (lf 1157552657650221078) (lf 16711885013) (lf 16711885013)) (node (lf 8523833435) (lf 10066509844) (lf 8523833435) (lf 8523833435))) (node (node (lf 161631833489447) (lf 7379472332187444281368) (lf 161631833489447) (lf 161631833489447)) (node (lf 126457663258823) (lf 8855364995867386429492) (lf 126457663258823) (lf 126457663258823)) (node (lf 14967038111) (lf 13154656324) (lf 14967038111) (lf 14967038111)) (node (lf 3350935) (lf 738675009069023258) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 4630683653) (lf 3375377) (lf 9224480007033692536858) (lf 4630683653)) (node (lf 89464347826477860678565896) (lf 7896017195049270280216) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 119310502125705) (lf 9371873831031705026614) (lf 119310502125705) (lf 119310502125705)) (node (lf 1810641) (lf 16509747233) (lf 1810641) (lf 1810641))) (node (node (lf 1215997190170869775) (lf 3227973) (lf 137452510462026) (lf 1215997190170869775)) (node (lf 7583703081) (lf 9297933718055750565916) (lf 7583703081) (lf 7583703081)) (node (lf 43435743043599) (lf 725156514947497992) (lf 43435743043599) (lf 43435743043599)) (node (lf 132507057823917) (lf 76974940848136) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 963870386017198226) (lf 3408249) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 1531963) (lf 7379517371482252951582) (lf 1531963) (lf 1531963)) (node (lf 12544200349672429617172) (lf 1157552657113350158) (lf 12544200349672429617172) (lf 12544200349672429617172)) (node (lf 2023543) (lf 111060070252556) (lf 2023543) (lf 2023543))) (node (node (lf 52228882882575) (lf 9150548910053085855760) (lf 52228882882575) (lf 52228882882575)) (node (lf 1564833) (lf 9150512894450206359592) (lf 1564833) (lf 1564833)) (node (lf 138003676356811) (lf 88521021751322) (lf 138003676356811) (lf 138003676356811)) (node (lf 114852675792889672658288700) (lf 13288128532) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 40134926082057) (lf 3473689) (lf 8560172045895129923620) (lf 40134926082057)) (node (lf 8560118005452542083208) (lf 7896044216647034552344) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 1486237360290627659) (lf 8043708259921224646714) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 15369543845) (lf 1126007669787672644) (lf 15369543845) (lf 15369543845))) (node (node (lf 44531361898505) (lf 3260747) (lf 8707755023276515573828) (lf 44531361898505)) (node (lf 64324987297813) (lf 7527109337371195686940) (lf 64324987297813) (lf 64324987297813)) (node (lf 131405532717255) (lf 1157552656710696968) (lf 131405532717255) (lf 131405532717255)) (node (lf 62129856700463) (lf 91268592222216) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 7969822190145161576584) (lf 3383707) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 8389107765) (lf 7896107270340352737310) (lf 8389107765) (lf 8389107765)) (node (lf 16577667287) (lf 91270269943828) (lf 16577667287) (lf 16577667287)) (node (lf 135805189939383) (lf 8707556835206096961550) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 270365) (lf 6715326495137909162008) (lf 270365) (lf 270365)) (node (lf 1459208065542299652) (lf 8043618180232095678508) (lf 1459208065542299652) (lf 1459208065542299652)) (node (lf 8389369885) (lf 1062939682818326564) (lf 8389369885) (lf 8389369885)) (node (lf 115457138711701987074490430) (lf 127551134302228) (lf 115457138711701987074490430) (lf 115457138711701987074490430)))) (node (node (node (lf 900812294652502148) (lf 3309861) (lf 135251071254566) (lf 900812294652502148)) (node (lf 11879686309) (lf 9150512885654113337368) (lf 11879686309) (lf 11879686309)) (node (lf 42336231399437) (lf 9372026963314640552008) (lf 42336231399437) (lf 42336231399437)) (node (lf 62129453998121) (lf 1157552661139882058) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 7674638256168252850312) (lf 3375457) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 101717107859607) (lf 8855419025868775440412) (lf 101717107859607) (lf 101717107859607)) (node (lf 5436465169) (lf 1157515273583230988) (lf 5436465169) (lf 5436465169)) (node (lf 1080995317645164718) (lf 7453376393276635529224) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 120407194820755) (lf 6198817656675055681552) (lf 120407194820755) (lf 120407194820755)) (node (lf 4228341807) (lf 9372062969021915398174) (lf 4228341807) (lf 4228341807)) (node (lf 8120901719) (lf 17247928340) (lf 8120901719) (lf 8120901719)) (node (lf 136904835801273) (lf 7453376396575170412558) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 125905424130181) (lf 6862945483724127797272) (lf 125905424130181) (lf 125905424130181)) (node (lf 1630279) (lf 9150512897748741242926) (lf 1630279) (lf 1630279)) (node (lf 6376087583) (lf 1044926383820439590) (lf 6376087583) (lf 6376087583)) (node (lf 2105585) (lf 130851950936086) (lf 2105585) (lf 2105585)))) (node (node (node (lf 112711552868493) (lf 3522861) (lf 130855037943876) (lf 112711552868493)) (node (lf 16040468655) (lf 7526983236581629083676) (lf 16040468655) (lf 16040468655)) (node (lf 130306155323589) (lf 9372062999808240975958) (lf 130306155323589) (lf 130306155323589)) (node (lf 9150666052579048063176) (lf 1157562558757945448) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 47830836387863) (lf 3244399) (lf 47830836387863) (lf 47830836387863)) (node (lf 3825639449) (lf 6641611579735509680158) (lf 3825639449) (lf 3825639449)) (node (lf 16174948497) (lf 1125988426924900364) (lf 16174948497) (lf 16174948497)) (node (lf 9445818464106941382832) (lf 6124994649384040972300) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 85837127663781805736280076) (lf 8855220860888101011472) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 12819226783) (lf 9150404808059149271080) (lf 12819226783) (lf 12819226783)) (node (lf 16711884953) (lf 1157555956185153558) (lf 16711884953) (lf 16711884953)) (node (lf 140204713140411) (lf 84670180179988) (lf 140204713140411) (lf 140204713140411))) (node (node (lf 127005875314855) (lf 6715398552731947221016) (lf 127005875314855) (lf 127005875314855)) (node (lf 44535120453701) (lf 9150666023434607001652) (lf 44535120453701) (lf 44535120453701)) (node (lf 778333) (lf 13556596769) (lf 778333) (lf 778333)) (node (lf 3514795) (lf 108861986488346) (lf 3514795) (lf 3514795)))))) (node (node (node (node (node (lf 1204357) (lf 3293449) (lf 10335715354) (lf 1204357)) (node (lf 126456052383911) (lf 7822203197156533583896) (lf 126456052383911) (lf 126456052383911)) (node (lf 57729259986953) (lf 9297996782744185028662) (lf 57729259986953) (lf 57729259986953)) (node (lf 1056861) (lf 15570575464) (lf 1056861) (lf 1056861))) (node (node (lf 774704907479523460) (lf 3359035) (lf 127556637229126) (lf 774704907479523460)) (node (lf 12819226767) (lf 8855148809891132719132) (lf 12819226767) (lf 12819226767)) (node (lf 130305886822541) (lf 9372063014101892137072) (lf 130305886822541) (lf 130305886822541)) (node (lf 9150666052578913616040) (lf 1126029660020228204) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 1252047979033067543) (lf 3408241) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 12416639157) (lf 8043564129339985739806) (lf 12416639157) (lf 12416639157)) (node (lf 14631485652) (lf 738678859104550926) (lf 14631485652) (lf 14631485652)) (node (lf 203417839386740) (lf 90169349013516) (lf 203417839386740) (lf 203417839386740))) (node (node (lf 990895282853224602) (lf 9371765723749927010320) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 516145) (lf 9150422822457658785832) (lf 516145) (lf 516145)) (node (lf 52232909840411) (lf 1125988427595989014) (lf 52232909840411) (lf 52232909840411)) (node (lf 1144052860663316666) (lf 909817289648668692) (lf 1144052860663316666) (lf 1144052860663316666)))) (node (node (node (lf 11074117765) (lf 3522833) (lf 9076545771971115532324) (lf 11074117765)) (node (lf 97318121824393) (lf 7379517368183718068248) (lf 97318121824393) (lf 97318121824393)) (node (lf 119310502109321) (lf 9298140897932261146678) (lf 119310502109321) (lf 119310502109321)) (node (lf 1777825) (lf 17249026170) (lf 1777825) (lf 1777825))) (node (node (lf 113810124972175) (lf 3227975) (lf 137454523727976) (lf 113810124972175)) (node (lf 16174686383) (lf 6862999529118679597084) (lf 16174686383) (lf 16174686383)) (node (lf 61028197523471) (lf 141296371138568) (lf 61028197523471) (lf 61028197523471)) (node (lf 139104127590573) (lf 747672307484491784) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 31337759301641) (lf 3539321) (lf 31337759301641) (lf 31337759301641)) (node (lf 16845873339) (lf 7379535385880762466334) (lf 16845873339) (lf 16845873339)) (node (lf 14832804037) (lf 88520216444942) (lf 14832804037) (lf 14832804037)) (node (lf 66528440148023) (lf 135249326424076) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 122606218076303) (lf 6641530511643681980440) (lf 122606218076303) (lf 122606218076303)) (node (lf 2105533) (lf 8855419032465845207080) (lf 2105533) (lf 2105533)) (node (lf 9224371956933029609626) (lf 747687708901818404) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1153060609606910140) (lf 950292) (lf 1153060609606910140) (lf 1153060609606910140)))) (node (node (node (lf 92918464454789) (lf 3277083) (lf 8560199067492894195748) (lf 92918464454789)) (node (lf 12483674284) (lf 7600959361861928157208) (lf 12483674284) (lf 12483674284)) (node (lf 120410416455883) (lf 9298140900131284402234) (lf 120410416455883) (lf 120410416455883)) (node (lf 15638257831) (lf 1157552660871446598) (lf 15638257831) (lf 15638257831))) (node (node (lf 82209907429036952849072136) (lf 3490125) (lf 9224480030123436720196) (lf 82209907429036952849072136)) (node (lf 12617973941) (lf 8855274910680699322396) (lf 12617973941) (lf 12617973941)) (node (lf 131406606491847) (lf 88519813791752) (lf 131406606491847) (lf 131406606491847)) (node (lf 140203907735783) (lf 108860778528776) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 50031738724379) (lf 5756068777307456864272) (lf 50031738724379) (lf 50031738724379)) (node (lf 12685107373) (lf 8043708244528061857822) (lf 12685107373) (lf 12685107373)) (node (lf 16577716439) (lf 107762944606228) (lf 16577716439) (lf 16577716439)) (node (lf 1144050110474928310) (lf 107761669537806) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 1319065) (lf 7822131139562495524888) (lf 1319065) (lf 1319065)) (node (lf 125908377215173) (lf 7600878309163263246382) (lf 125908377215173) (lf 125908377215173)) (node (lf 14832853149) (lf 1107975679092113444) (lf 14832853149) (lf 14832853149)) (node (lf 9445881521099733975230) (lf 84672461881366) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 42334217707533) (lf 3260711) (lf 9224254833649393369126) (lf 42334217707533)) (node (lf 15906218149) (lf 9150548914451132366872) (lf 15906218149) (lf 15906218149)) (node (lf 100344827939109294114947084) (lf 9372062994310682837068) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1621361843598065704) (lf 1107996569813041226) (lf 1621361843598065704) (lf 1621361843598065704))) (node (node (lf 15944596496389) (lf 3514795) (lf 15944596496389) (lf 15944596496389)) (node (lf 135801968320663) (lf 6641584558137745408030) (lf 135801968320663) (lf 135801968320663)) (node (lf 5436416017) (lf 891801246301208588) (lf 5436416017) (lf 5436416017)) (node (lf 111225898279995991999184976) (lf 639588114242846732) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 981886983818403986) (lf 7526983229984559317008) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 8523341879) (lf 8855220874082240544808) (lf 8523341879) (lf 8523341879)) (node (lf 5973286937) (lf 1157515274254319638) (lf 5973286937) (lf 5973286937)) (node (lf 1153058409375531192) (lf 9076707889463073259534) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 1026915284316102788) (lf 7895963151853741735960) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 179226167328839) (lf 9150666020136072118318) (lf 179226167328839) (lf 179226167328839)) (node (lf 8523603999) (lf 1157555957258895398) (lf 8523603999) (lf 8523603999)) (node (lf 3227907) (lf 9076680872263355498518) (lf 3227907) (lf 3227907))))) (node (node (node (node (lf 1409359877) (lf 3293453) (lf 9076680874462378754074) (lf 1409359877)) (node (lf 31338833174565) (lf 9150368770466037219352) (lf 31338833174565) (lf 31338833174565)) (node (lf 114912455614661) (lf 9371846809433940754486) (lf 114912455614661) (lf 114912455614661)) (node (lf 106390194915959185433296928) (lf 17248911468) (lf 106390194915959185433296928) (lf 106390194915959185433296928))) (node (node (lf 918828892453707908) (lf 3440961) (lf 135253218738246) (lf 918828892453707908)) (node (lf 131404458746023) (lf 6641584557038233780252) (lf 131404458746023) (lf 131404458746023)) (node (lf 8707854109071898132620) (lf 88520082333708) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 62129722466349) (lf 1126030759531855982) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 118207768879251) (lf 3506545) (lf 118207768879251) (lf 118207768879251)) (node (lf 12416622761) (lf 7379508364282998194206) (lf 12416622761) (lf 12416622761)) (node (lf 14631485586) (lf 9530515470) (lf 14631485586) (lf 14631485586)) (node (lf 8389566549) (lf 7231871351402665394188) (lf 8389566549) (lf 8389566549))) (node (node (lf 17044242358287) (lf 7896107262643771342864) (lf 17044242358287) (lf 17044242358287)) (node (lf 1056829) (lf 8043681228427855724584) (lf 1056829) (lf 1056829)) (node (lf 14832853195) (lf 10805788698) (lf 14832853195) (lf 14832853195)) (node (lf 68727732084845) (lf 90167738400788) (lf 68727732084845) (lf 68727732084845)))) (node (node (node (lf 1122313) (lf 3162391) (lf 127554355527716) (lf 1122313)) (node (lf 128104447402121) (lf 7896026202248525037592) (lf 128104447402121) (lf 128104447402121)) (node (lf 7969930299079227113608) (lf 9372062982216054931510) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1892581) (lf 1157552660737228868) (lf 1892581) (lf 1892581))) (node (node (lf 113260302041231) (lf 3424585) (lf 137454792163436) (lf 113260302041231)) (node (lf 11879653521) (lf 7379517370382741323804) (lf 11879653521) (lf 11879653521)) (node (lf 114912858300615) (lf 747686057956655112) (lf 114912858300615) (lf 114912858300615)) (node (lf 1135039063399366828) (lf 82472499068936) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 84628054252200188107210760) (lf 3391869) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 1548349) (lf 7896044219945569435678) (lf 1548349) (lf 1548349)) (node (lf 65427317907527) (lf 1125988427059118094) (lf 65427317907527) (lf 65427317907527)) (node (lf 140204444672215) (lf 738668406630416398) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 7010483411371519295630) (lf 7600761203478323494936) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 1450145) (lf 9372026945722454507560) (lf 1450145) (lf 1450145)) (node (lf 8389369947) (lf 17248321572) (lf 8389369947) (lf 8389369947)) (node (lf 2089087) (lf 909834881834975252) (lf 2089087) (lf 2089087)))) (node (node (node (lf 92919001391241) (lf 3473693) (lf 107763280150566) (lf 92919001391241)) (node (lf 1417261) (lf 9298059816646293913624) (lf 1417261) (lf 1417261)) (node (lf 14631403723) (lf 9372080998813587701818) (lf 14631403723) (lf 14631403723)) (node (lf 16577781959) (lf 108862456627270) (lf 16577781959) (lf 16577781959))) (node (node (lf 114908697059469) (lf 3424597) (lf 8707908148962381332554) (lf 114908697059469)) (node (lf 1499191) (lf 7822320292945868685340) (lf 1499191) (lf 1499191)) (node (lf 8781650092566125297862) (lf 725157614727577612) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 132507191861423) (lf 130851011411976) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 1270064576834273307) (lf 7822104113566684741648) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 12685058205) (lf 8043735266125826129950) (lf 12685058205) (lf 12685058205)) (node (lf 16577650839) (lf 111061479538708) (lf 16577650839) (lf 16577650839)) (node (lf 66528440393785) (lf 129751902421006) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 1315075283132653572) (lf 9150296712871999160344) (lf 1315075283132653572) (lf 1315075283132653572)) (node (lf 117111747289221) (lf 7600959373956556062766) (lf 117111747289221) (lf 117111747289221)) (node (lf 16980353229) (lf 11141128230) (lf 16980353229) (lf 16980353229)) (node (lf 1056895) (lf 8560036930209727168534) (lf 1056895) (lf 1056895)))) (node (node (node (lf 9887797121270329483268) (lf 3457321) (lf 9224434977634488516646) (lf 9887797121270329483268)) (node (lf 130303739076749) (lf 6198817663272125448220) (lf 130303739076749) (lf 130303739076749)) (node (lf 114912724082829) (lf 9371909873022863589454) (lf 114912724082829) (lf 114912724082829)) (node (lf 136904835899593) (lf 1071984265468428392) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 46732801187861) (lf 3309929) (lf 46732801187861) (lf 46732801187861)) (node (lf 1107986675685179542) (lf 7600815249972386922526) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 16174948559) (lf 1062938032141598732) (lf 16174948559) (lf 16174948559)) (node (lf 111225898279994892218925104) (lf 693631310173995020) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 33537051025429) (lf 8855148803294062952464) (lf 33537051025429) (lf 33537051025429)) (node (lf 12819325111) (lf 7527082322370501181480) (lf 12819325111) (lf 12819325111)) (node (lf 16711885015) (lf 882794047717539862) (lf 16711885015) (lf 16711885015)) (node (lf 69827377979451) (lf 1071934784425279502) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 30239724216359) (lf 9297915701458217795608) (lf 30239724216359) (lf 30239724216359)) (node (lf 127008023109831) (lf 9297978767246163886132) (lf 127008023109831) (lf 127008023109831)) (node (lf 14967070879) (lf 1125991177113255974) (lf 14967070879) (lf 14967070879)) (node (lf 3293443) (lf 90170288537626) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 2483134469) (lf 3244303) (lf 1044919783730774042) (lf 2483134469)) (node (lf 26940786647049) (lf 7379508360984463310872) (lf 26940786647049) (lf 26940786647049)) (node (lf 128107132035271) (lf 7896134305132256542774) (lf 128107132035271) (lf 128107132035271)) (node (lf 2105567) (lf 1319028) (lf 2105567) (lf 2105567))) (node (node (lf 43432789811215) (lf 3547567) (lf 130855440597066) (lf 43432789811215)) (node (lf 3288702993) (lf 8855193845887406506012) (lf 3288702993) (lf 3288702993)) (node (lf 61028331806735) (lf 141302814277665) (lf 61028331806735) (lf 61028331806735)) (node (lf 1639371844329504812) (lf 1157562559697469558) (lf 1639371844329504812) (lf 1639371844329504812))) (node (node (lf 118209782210711) (lf 3539315) (lf 118209782210711) (lf 118209782210711)) (node (lf 16711622825) (lf 8855247890182446678046) (lf 16711622825) (lf 16711622825)) (node (lf 51132995510293) (lf 909815644944941070) (lf 51132995510293) (lf 51132995510293)) (node (lf 68727597867061) (lf 9076545758776975998988) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 52228882915343) (lf 8855364976076177129488) (lf 52228882915343) (lf 52228882915343)) (node (lf 1564861) (lf 9298077839840896450600) (lf 1564861) (lf 1564861)) (node (lf 14967070923) (lf 909815645750247450) (lf 14967070923) (lf 14967070923)) (node (lf 68727732019261) (lf 882796790993436692) (lf 68727732019261) (lf 68727732019261)))) (node (node (node (lf 22541666230281) (lf 3293463) (lf 135250937036836) (lf 22541666230281)) (node (lf 6789194545579406164104) (lf 9371765728147973521432) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 8560262142083443753096) (lf 9150485882748046737466) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 15638241445) (lf 1157555959272161348) (lf 15638241445) (lf 15638241445))) (node (node (lf 1187857) (lf 3162443) (lf 16509747316) (lf 1187857)) (node (lf 1482805) (lf 8855256896282189807644) (lf 1482805) (lf 1482805)) (node (lf 114912858267791) (lf 1157533965012746248) (lf 114912858267791) (lf 114912858267791)) (node (lf 1957999) (lf 90169080578056) (lf 1957999) (lf 1957999))) (node (node (lf 828750302635278472) (lf 3506557) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 8389107771) (lf 9297996769550045495326) (lf 8389107771) (lf 8389107771)) (node (lf 12618104422856315822150) (lf 88521021014036) (lf 12618104422856315822150) (lf 12618104422856315822150)) (node (lf 140204310323415) (lf 1107963581577723918) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 8191210140627843072142) (lf 6346391613663047041048) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1613893) (lf 7822230229749414133804) (lf 1613893) (lf 1613893)) (node (lf 6241820701) (lf 909817295487451172) (lf 6241820701) (lf 6241820701)) (node (lf 115457138711704186634747966) (lf 1062958370958917652) (lf 115457138711704186634747966) (lf 115457138711704186634747966)))) (node (node (node (lf 756688309946753156) (lf 3178789) (lf 129753513033766) (lf 756688309946753156)) (node (lf 11068316686594672459788) (lf 7896134288639582126104) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 59928820162635) (lf 8855401035659521736776) (lf 59928820162635) (lf 59928820162635)) (node (lf 1908841) (lf 1126008769299300422) (lf 1908841) (lf 1908841))) (node (node (lf 114910844559497) (lf 3359067) (lf 9224480033421971603530) (lf 114910844559497)) (node (lf 65425170161687) (lf 8043708243428550230044) (lf 65425170161687) (lf 65425170161687)) (node (lf 8781650092566125265038) (lf 725162012774154252) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 140203773255855) (lf 7453367386077380771848) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 120407060603027) (lf 7379400270195359711248) (lf 120407060603027) (lf 120407060603027)) (node (lf 16980091037) (lf 9150566932148176764958) (lf 16980091037) (lf 16980091037)) (node (lf 1777753) (lf 141303082745876) (lf 1777753) (lf 1777753)) (node (lf 113643749955257345633878072) (lf 137448483930126) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 95119098552453) (lf 6420223625954293252120) (lf 95119098552453) (lf 95119098552453)) (node (lf 1026932878649892996) (lf 9371864819434403758126) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 6376087639) (lf 1157533967026012198) (lf 6376087639) (lf 6376087639)) (node (lf 2105599) (lf 111060741341206) (lf 2105599) (lf 2105599)))) (node (node (node (lf 112709673787525) (lf 3440941) (lf 111063828348996) (lf 112709673787525)) (node (lf 91277957943850287122137102) (lf 6715326497336932417564) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 130306960629963) (lf 9372081009808703979598) (lf 130306960629963) (lf 130306960629963)) (node (lf 136905372803241) (lf 1108013062487457896) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 10182981059645553156100) (lf 3309933) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 3825655861) (lf 6862963501421172195358) (lf 3825655861) (lf 3825655861)) (node (lf 14027432081) (lf 88520082227212) (lf 14027432081) (lf 14027432081)) (node (lf 9445818464107210014928) (lf 882782497342128140) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 51131384569877) (lf 6715398548333900709904) (lf 51131384569877) (lf 51131384569877)) (node (lf 12819292335) (lf 7527091329569755938856) (lf 12819292335) (lf 12819292335)) (node (lf 14564368537) (lf 1062938032812687382) (lf 14564368537) (lf 14564368537)) (node (lf 8523833403) (lf 909809593067159572) (lf 8523833403) (lf 8523833403))) (node (node (lf 161631833538599) (lf 7600833261072361553944) (lf 161631833538599) (lf 161631833538599)) (node (lf 126458200129735) (lf 7896161325630509187124) (lf 126458200129735) (lf 126458200129735)) (node (lf 17114587343) (lf 13154394180) (lf 17114587343) (lf 17114587343)) (node (lf 3416479) (lf 9076536759274302636058) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 4630814725) (lf 3408145) (lf 91270471270436) (lf 4630814725)) (node (lf 97318121824421) (lf 8043591147639215128600) (lf 97318121824421) (lf 97318121824421)) (node (lf 128106595147913) (lf 9371900852629469298742) (lf 128106595147913) (lf 128106595147913)) (node (lf 2105565) (lf 16510099574) (lf 2105565) (lf 2105565))) (node (node (lf 1216014782356914191) (lf 3293509) (lf 129757942218856) (lf 1216014782356914191)) (node (lf 7583703057) (lf 6715398554930970476572) (lf 7583703057) (lf 7583703057)) (node (lf 61029271330891) (lf 1157502079175065608) (lf 61029271330891) (lf 61029271330891)) (node (lf 139104396091597) (lf 7231754255613330292744) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 963870386419859607) (lf 3424633) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 67624059232283) (lf 7600878300367170224158) (lf 67624059232283) (lf 67624059232283)) (node (lf 12544308438262711230484) (lf 1062938032275816462) (lf 12544308438262711230484) (lf 12544308438262711230484)) (node (lf 8523817079) (lf 127552744914956) (lf 8523817079) (lf 8523817079))) (node (node (lf 52231030431767) (lf 9372080975723843518480) (lf 52231030431767) (lf 52231030431767)) (node (lf 2105535) (lf 9371873823335123632168) (lf 2105535) (lf 2105535)) (node (lf 16846119115) (lf 141297579884570) (lf 16846119115) (lf 16846119115)) (node (lf 114852675792889672121417788) (lf 13556596756) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 9740205143287027277828) (lf 3490073) (lf 882795694703280164) (lf 9740205143287027277828)) (node (lf 8560118009301034123400) (lf 8043618169236979400728) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 1486237360290627659) (lf 8043735281518988918842) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 1062977070777794724) (lf 1157562556342026308) (lf 1062977070777794724) (lf 1062977070777794724))) (node (node (lf 26939175837705) (lf 3293515) (lf 909834884653596740) (lf 26939175837705)) (node (lf 11363464596172608667668) (lf 7600896313666168111132) (lf 11363464596172608667668) (lf 11363464596172608667668)) (node (lf 113813078204559) (lf 1062938031873163272) (lf 113813078204559) (lf 113813078204559)) (node (lf 69826438094895) (lf 7231871349203642138632) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 972878685320454280) (lf 3441023) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 4094009373) (lf 8043681222930297585694) (lf 4094009373) (lf 4094009373)) (node (lf 14564384919) (lf 141298384551956) (lf 14564384919) (lf 14564384919)) (node (lf 1144050661371723990) (lf 90169483231246) (lf 1144050661371723990) (lf 1144050661371723990))) (node (node (lf 270361) (lf 6862900447727854010392) (lf 270361) (lf 270361)) (node (lf 1459212463588810756) (lf 9372026947921477763116) (lf 1459212463588810756) (lf 1459212463588810756)) (node (lf 105181121517887267174711324) (lf 1071946882073083940) (lf 105181121517887267174711324) (lf 105181121517887267174711324)) (node (lf 140204578889967) (lf 129750157590548) (lf 140204578889967) (lf 140204578889967)))) (node (node (node (lf 900812294652559497) (lf 3326245) (lf 137450094542886) (lf 900812294652559497)) (node (lf 11879686285) (lf 9298086838244058185752) (lf 11879686285) (lf 11879686285)) (node (lf 59929625469003) (lf 9372062992111659581512) (lf 59929625469003) (lf 59929625469003)) (node (lf 66527500509225) (lf 1157554860163170378) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 7674638256168252833928) (lf 3408225) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 135802102669479) (lf 9150566931048665137180) (lf 135802102669479) (lf 135802102669479)) (node (lf 5436448841) (lf 747686058225090572) (lf 5436448841) (lf 5436448841)) (node (lf 1144046262788145326) (lf 8560181037701221892104) (lf 1144046262788145326) (lf 1144046262788145326))) (node (node (lf 120409073901723) (lf 6346391609265000529936) (lf 120409073901723) (lf 120409073901723)) (node (lf 4228341791) (lf 9372080983420424912926) (lf 4228341791) (lf 4228341791)) (node (lf 5973401625) (lf 135250735710228) (lf 5973401625) (lf 5973401625)) (node (lf 1153058410315186392) (lf 8707754993589701623822) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 125906229502117) (lf 7379454317788934766616) (lf 125906229502117) (lf 125906229502117)) (node (lf 47834058006599) (lf 9298086850338686091310) (lf 47834058006599) (lf 47834058006599)) (node (lf 8523604055) (lf 1157552658723962918) (lf 8523604055) (lf 8523604055)) (node (lf 3162371) (lf 10067279894) (lf 3162371) (lf 3162371)))) (node (node (node (lf 95118293049477) (lf 3506479) (lf 13154287684) (lf 95118293049477)) (node (lf 97318524477583) (lf 7600770212876601507868) (lf 97318524477583) (lf 97318524477583)) (node (lf 114912724033677) (lf 9372081014206750490710) (lf 114912724033677) (lf 114912724033677)) (node (lf 9150666052579048063144) (lf 1157555961956515948) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 47832447000599) (lf 3285391) (lf 47832447000599) (lf 47832447000599)) (node (lf 8120639541) (lf 6715398556030482104350) (lf 8120639541) (lf 8120639541)) (node (lf 14698602709) (lf 88520215658510) (lf 14698602709) (lf 14698602709)) (node (lf 9445818463007429755056) (lf 82472767504396) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 85837127663781805736230924) (lf 9297969740255699828752) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 17114325167) (lf 9371765736944066543656) (lf 17114325167) (lf 17114325167)) (node (lf 9150562459341049888920) (lf 88520753315862) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 139105067032763) (lf 747687700647411732) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 127005875364007) (lf 6862972505321892069400) (lf 127005875364007) (lf 127005875364007)) (node (lf 48933166964805) (lf 9298239976024551850036) (lf 48933166964805) (lf 48933166964805)) (node (lf 778329) (lf 13557309514) (lf 778329) (lf 778329)) (node (lf 3547567) (lf 111061009776666) (lf 3547567) (lf 3547567)))))) (node (node (node (node (node (lf 1196164) (lf 3326217) (lf 135250265948186) (lf 1196164)) (node (lf 126456052433063) (lf 7895990173451506008088) (lf 126456052433063) (lf 126456052433063)) (node (lf 57729259970569) (lf 7896107283534492270646) (lf 57729259970569) (lf 57729259970569)) (node (lf 729169) (lf 15570313320) (lf 729169) (lf 729169))) (node (node (lf 918820095555379332) (lf 3350935) (lf 129755660517446) (lf 918820095555379332)) (node (lf 16040583343) (lf 9150296715071022415900) (lf 16040583343) (lf 16040583343)) (node (lf 8707854109071898132676) (lf 9372081028500401651824) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1941613) (lf 130852689182830) (lf 1941613) (lf 1941613))) (node (node (lf 1252047979033116695) (lf 3441009) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 12416639145) (lf 8855220868584682405918) (lf 12416639145) (lf 12416639145)) (node (lf 119861130461330) (lf 1157515273717448718) (lf 119861130461330) (lf 119861130461330)) (node (lf 8389599349) (lf 7231862344203410636812) (lf 8389599349) (lf 8389599349))) (node (node (lf 8117414157133615939724) (lf 8043618164838932889616) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1056831) (lf 7527172394363048755240) (lf 1056831) (lf 1056831)) (node (lf 67626341195803) (lf 738678859909857306) (lf 67626341195803) (lf 67626341195803)) (node (lf 138555311210682) (lf 1044925280483049492) (lf 138555311210682) (lf 138555311210682)))) (node (node (node (lf 13221601413) (lf 3178773) (lf 107763145932836) (lf 13221601413)) (node (lf 128104984289447) (lf 7527091320773662916632) (lf 128104984289447) (lf 128104984289447)) (node (lf 128106595131529) (lf 9150666024534118629430) (lf 128106595131529) (lf 128106595131529)) (node (lf 2105553) (lf 1157533969039278148) (lf 2105553) (lf 2105553))) (node (node (lf 113811198713999) (lf 3260743) (lf 130857722298476) (lf 113811198713999)) (node (lf 11879686313) (lf 7600869292068403839004) (lf 11879686313) (lf 11879686313)) (node (lf 61029271330831) (lf 725162012505718792) (lf 61029271330831) (lf 61029271330831)) (node (lf 130307497500845) (lf 9126969352) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 48929945346057) (lf 3187075) (lf 48929945346057) (lf 48929945346057)) (node (lf 16845889723) (lf 7527109338470707314718) (lf 16845889723) (lf 16845889723)) (node (lf 120960776315076) (lf 141296774578190) (lf 120960776315076) (lf 120960776315076)) (node (lf 8523800631) (lf 137448349712396) (lf 8523800631) (lf 8523800631))) (node (node (lf 122608365592731) (lf 6715317487938654404632) (lf 122608365592731) (lf 122608365592731)) (node (lf 1515697) (lf 9150566937645734903848) (lf 1515697) (lf 1515697)) (node (lf 1810525) (lf 11006148641) (lf 1810525) (lf 1810525)) (node (lf 1153060609606779068) (lf 16509747220) (lf 1153060609606779068) (lf 1153060609606779068)))) (node (node (node (lf 110510650499205) (lf 3375389) (lf 8707773020082839044132) (lf 110510650499205)) (node (lf 1425580) (lf 7822320290746845429784) (lf 1425580) (lf 1425580)) (node (lf 119860593524939) (lf 9371927876426256826426) (lf 119860593524939) (lf 119860593524939)) (node (lf 16577847527) (lf 1157554859894734918) (lf 16577847527) (lf 16577847527))) (node (node (lf 82209907429036952849055752) (lf 3359055) (lf 8707773038774536716358) (lf 82209907429036952849055752)) (node (lf 12349513892) (lf 9150422815860589019164) (lf 12349513892) (lf 12349513892)) (node (lf 122609439662223) (lf 141296371925000) (lf 122609439662223) (lf 122609439662223)) (node (lf 132507192058031) (lf 111059801817096) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 50031738740763) (lf 5829855753602429288464) (lf 50031738740763) (lf 50031738740763)) (node (lf 12685107357) (lf 8855364983772758523934) (lf 12685107357) (lf 12685107357)) (node (lf 14967038103) (lf 141300398063636) (lf 14967038103) (lf 14967038103)) (node (lf 2039929) (lf 108861181181966) (lf 2039929) (lf 2039929))) (node (node (lf 1319057) (lf 7895918115857467949080) (lf 1319057) (lf 1319057)) (node (lf 117111478853765) (lf 7896026214343152943150) (lf 117111478853765) (lf 117111478853765)) (node (lf 14832804045) (lf 1125990077601628196) (lf 14832804045) (lf 14832804045)) (node (lf 9445881521099197104318) (lf 6125057705276382412822) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 42334217805837) (lf 3309863) (lf 8707755006783841157158) (lf 42334217805837)) (node (lf 12684992653) (lf 9371909843336049639448) (lf 12684992653) (lf 12684992653)) (node (lf 100344827939109294114897932) (lf 9372081008709192351820) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 132506789404841) (lf 1157560357721391178) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 29139004497941) (lf 3539297) (lf 29139004497941) (lf 29139004497941)) (node (lf 855785096552431766) (lf 6715371534432717832222) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 7583965201) (lf 909815644810723340) (lf 7583965201) (lf 7583965201)) (node (lf 111225898279995991999184944) (lf 78074720927756) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 981886983952621714) (lf 7600770206279531741200) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 4228243487) (lf 9150368779262130241576) (lf 4228243487) (lf 4228243487)) (node (lf 8120901657) (lf 747686058896179222) (lf 8120901657) (lf 8120901657)) (node (lf 2056315) (lf 8781713106670514438158) (lf 2056315) (lf 2056315))) (node (node (lf 1026919682362613892) (lf 8043537104443686584344) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 118211393167559) (lf 9372062977818008420398) (lf 118211393167559) (lf 118211393167559)) (node (lf 14967070935) (lf 91270270582822) (lf 14967070935) (lf 14967070935)) (node (lf 3252619) (lf 909809595886157846) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 2483101701) (lf 3326221) (lf 8707755000186771390490) (lf 2483101701)) (node (lf 22542605918217) (lf 9297942723055982067736) (lf 22542605918217) (lf 22542605918217)) (node (lf 119310502125765) (lf 8855355989767643299894) (lf 119310502125765) (lf 119310502125765)) (node (lf 1827037) (lf 15973228654) (lf 1827037) (lf 1827037))) (node (node (lf 7527046286980976582788) (lf 3473729) (lf 137452242026566) (lf 7527046286980976582788)) (node (lf 131403384938639) (lf 6862945485923151052828) (lf 131403384938639) (lf 131403384938639)) (node (lf 8707854107422429315212) (lf 88520216551438) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 68726792233005) (lf 1157562559160598638) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 100615985504407) (lf 3539313) (lf 100615985504407) (lf 100615985504407)) (node (lf 12416622745) (lf 7822230222052832739358) (lf 12416622745) (lf 12416622745)) (node (lf 1744981) (lf 17248141326) (lf 1744981) (lf 1744981)) (node (lf 8389566517) (lf 8560036924712169029644) (lf 8389566517) (lf 8389566517))) (node (node (lf 34636696870935) (lf 8043681215233716191248) (lf 34636696870935) (lf 34636696870935)) (node (lf 466993) (lf 8855337967672552390696) (lf 466993) (lf 466993)) (node (lf 16846135515) (lf 17248239642) (lf 16846135515) (lf 16846135515)) (node (lf 68727732084829) (lf 1107975676205760532) (lf 68727732084829) (lf 68727732084829)))) (node (node (node (lf 13745036271621) (lf 3211543) (lf 129753378816036) (lf 13745036271621)) (node (lf 97318121808009) (lf 8043600154838469885976) (lf 97318121808009) (lf 97318121808009)) (node (lf 8560226109437932765320) (lf 9372080996614564446262) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1884388) (lf 1062957275004371012) (lf 1884388) (lf 1884388))) (node (node (lf 113261375783055) (lf 3457353) (lf 15972860014) (lf 113261375783055)) (node (lf 16174686377) (lf 7527091322972686172188) (lf 16174686377) (lf 16174686377)) (node (lf 131405666967755) (lf 10805641224) (lf 131405666967755) (lf 131405666967755)) (node (lf 1080994217999302828) (lf 7453160220494521352200) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 84628054252200188107194376) (lf 3416479) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 4094124085) (lf 8043618172535514284062) (lf 4094124085) (lf 4094124085)) (node (lf 52232641372183) (lf 1157562552718147598) (lf 52232641372183) (lf 52232641372183)) (node (lf 140204444672183) (lf 9529622542) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 8191075032088930599054) (lf 7895909108658213191704) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 2105521) (lf 9298275998224501112872) (lf 2105521) (lf 2105521)) (node (lf 6241869853) (lf 882795697723179044) (lf 6241869853) (lf 6241869853)) (node (lf 69827243729007) (lf 107759924707348) (lf 69827243729007) (lf 69827243729007)))) (node (node (node (lf 110511187435657) (lf 3490077) (lf 108862791794726) (lf 110511187435657)) (node (lf 59926672416805) (lf 9371846792941266337816) (lf 59926672416805) (lf 59926672416805)) (node (lf 14631420107) (lf 8855365006862502707272) (lf 14631420107) (lf 14631420107)) (node (lf 16577781927) (lf 141300532674630) (lf 16577781927) (lf 16577781927))) (node (node (lf 97316511015049) (lf 3359063) (lf 1044946172009840714) (lf 97316511015049)) (node (lf 31339772698647) (lf 8043681221830785957916) (lf 31339772698647) (lf 31339772698647)) (node (lf 8191291231262545068174) (lf 1157503178955145228) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 140203773452495) (lf 9127755784) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 1270064576834289691) (lf 7895891089861657165840) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 16980091061) (lf 8043744273325080887326) (lf 16980091061) (lf 16980091061)) (node (lf 135804653068487) (lf 127554154201108) (lf 135804653068487) (lf 135804653068487)) (node (lf 66528306077753) (lf 130851414065166) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1315079681179164676) (lf 9297870665461944008728) (lf 1315079681179164676) (lf 1315079681179164676)) (node (lf 125908377182341) (lf 8855337970971087274030) (lf 125908377182341) (lf 125908377182341)) (node (lf 14832738461) (lf 17248337958) (lf 14832738461) (lf 14832738461)) (node (lf 1056893) (lf 747680009300525078) (lf 1056893) (lf 1056893)))) (node (node (node (lf 9887797121271134789636) (lf 3506473) (lf 9224443984833743274022) (lf 9887797121271134789636)) (node (lf 8707709976289488437388) (lf 6346391615862070296604) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 121509793849541) (lf 9150666037728258162766) (lf 121509793849541) (lf 121509793849541)) (node (lf 136904835899561) (lf 1157555961688080488) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 10182836931263069331460) (lf 3342697) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 9076653869361651826838) (lf 7895963155152276619294) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14027448465) (lf 1157554856002420748) (lf 14027448465) (lf 14027448465)) (node (lf 132507192107241) (lf 738667307118788620) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 51129237069845) (lf 6715371526736136437776) (lf 51129237069845) (lf 51129237069845)) (node (lf 12819325103) (lf 7822230227550390878248) (lf 12819325103) (lf 12819325103)) (node (lf 14564384921) (lf 909815645481811990) (lf 14564384921) (lf 14564384921)) (node (lf 8389615675) (lf 9076870019049658892302) (lf 8389615675) (lf 8389615675))) (node (node (lf 1324087980348211239) (lf 9371702677753190219800) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 1035945575865450695) (lf 9371765743541136310324) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 14967038159) (lf 1157562554328760358) (lf 14967038159) (lf 14967038159)) (node (lf 3318163) (lf 7231862351899992031258) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 4630618117) (lf 3260687) (lf 1062934182240288794) (lf 4630618117)) (node (lf 57727112224777) (lf 7600869289869380583448) (lf 57727112224777) (lf 57727112224777)) (node (lf 114912455614601) (lf 8855364996966898057270) (lf 114912455614601) (lf 114912455614601)) (node (lf 1826977) (lf 1056884) (lf 1826977) (lf 1826977))) (node (node (lf 43433863553039) (lf 3178821) (lf 13556940874) (lf 43433863553039)) (node (lf 7583703085) (lf 6862963500321660567580) (lf 7583703085) (lf 7583703085)) (node (lf 52232104534087) (lf 141303082745889) (lf 52232104534087) (lf 52232104534087)) (node (lf 1639378441399271468) (lf 630578715964833800) (lf 1639378441399271468) (lf 1639378441399271468))) (node (node (lf 819742003801809042) (lf 3252619) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 16711622809) (lf 9297969747952281223198) (lf 16711622809) (lf 16711622809)) (node (lf 64327672045589) (lf 1157536164438687758) (lf 64327672045589) (lf 64327672045589)) (node (lf 66528305913909) (lf 107761535320076) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 52231030431771) (lf 9150512881256066826256) (lf 52231030431771) (lf 52231030431771)) (node (lf 1564857) (lf 7896134297435675148328) (lf 1564857) (lf 1564857)) (node (lf 16846151899) (lf 1157552657918656538) (lf 16846151899) (lf 16846151899)) (node (lf 68727329366109) (lf 1044926379994693652) (lf 68727329366109) (lf 68727329366109)))) (node (node (node (lf 40133852274697) (lf 3408153) (lf 137449960325156) (lf 40133852274697)) (node (lf 8560118009301034123428) (lf 7379535382582227583000) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1663051) (lf 8043699252721969889338) (lf 1663051) (lf 1663051)) (node (lf 15906676933) (lf 141300398456900) (lf 15906676933) (lf 15906676933))) (node (node (lf 9346855575561) (lf 3195211) (lf 16778215540) (lf 9346855575561)) (node (lf 33538661720085) (lf 9371765730346996776988) (lf 33538661720085) (lf 33538661720085)) (node (lf 131405666967695) (lf 909815644542287880) (lf 131405666967695) (lf 131405666967695)) (node (lf 69826572574799) (lf 7231862342004387381256) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 972865490711134344) (lf 3539325) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 4094074925) (lf 9371783745845017919518) (lf 4094074925) (lf 4094074925)) (node (lf 12618104422856315822102) (lf 90170758299668) (lf 12618104422856315822102) (lf 12618104422856315822102)) (node (lf 140204310323383) (lf 82472901722126) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 1318945) (lf 6420178589958019465240) (lf 1318945) (lf 1318945)) (node (lf 46734412161093) (lf 9297969755648862617644) (lf 46734412161093) (lf 46734412161093)) (node (lf 8389369933) (lf 1044925284308811812) (lf 8389369933) (lf 8389369933)) (node (lf 115457138711704186634616894) (lf 111058459639828) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 900803498022609028) (lf 3195173) (lf 130853024677926) (lf 900803498022609028)) (node (lf 11068532865974057410572) (lf 8043708241229526974488) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 51132458688581) (lf 9150548940839411433544) (lf 51132458688581) (lf 51132458688581)) (node (lf 66528037642313) (lf 1157562556476244038) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 6493974569610265067656) (lf 3178845) (lf 9076870070726705397868) (lf 6493974569610265067656)) (node (lf 65424633159703) (lf 8043735265026314502172) (lf 65424633159703) (lf 65424633159703)) (node (lf 8781650092016033906830) (lf 725164211797442572) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1144046262788341966) (lf 8560172030501967134728) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 120409073885339) (lf 7600761199080276983824) (lf 120409073885339) (lf 120409073885339)) (node (lf 1564735) (lf 9298140884738121613342) (lf 1564735) (lf 1564735)) (node (lf 5973401685) (lf 141303216979988) (lf 5973401685) (lf 5973401685)) (node (lf 136905775456473) (lf 8707745986390446866446) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 125905692598437) (lf 6641584554839210524696) (lf 125905692598437) (lf 125905692598437)) (node (lf 1026937276696404100) (lf 7896134300734210031662) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 6376087631) (lf 909818394999078950) (lf 6376087631) (lf 6376087631)) (node (lf 2105597) (lf 127553416003606) (lf 2105597) (lf 2105597)))) (node (node (node (lf 95118293082253) (lf 3457325) (lf 127556503011396) (lf 95118293082253)) (node (lf 11879702695) (lf 6862900449926877265948) (lf 11879702695) (lf 11879702695)) (node (lf 121509793849485) (lf 9372081013107238862932) (lf 121509793849485) (lf 121509793849485)) (node (lf 132506789159081) (lf 1157560359734657128) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 1237015) (lf 3342701) (lf 1237015) (lf 1237015)) (node (lf 3825655833) (lf 7527046288075924013086) (lf 3825655833) (lf 3825655833)) (node (lf 16174948553) (lf 141296640360460) (lf 16174948553) (lf 16174948553)) (node (lf 9445818464107210014896) (lf 1107962482066096140) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 85835946946058649289785356) (lf 7379481334988652527632) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 12819292319) (lf 7896026211044618059816) (lf 12819292319) (lf 12819292319)) (node (lf 16711885001) (lf 1157554856673509398) (lf 16711885001) (lf 16711885001)) (node (lf 69827243499579) (lf 738675003700232212) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 100617059377319) (lf 7895981166252251250712) (lf 100617059377319) (lf 100617059377319)) (node (lf 126458200178887) (lf 8855392017465150701620) (lf 126458200178887) (lf 126458200178887)) (node (lf 14966972575) (lf 13288874054) (lf 14966972575) (lf 14966972575)) (node (lf 3449251) (lf 91269800181786) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 9463472261) (lf 3440913) (lf 7231871364596804927524) (lf 9463472261)) (node (lf 101716168335525) (lf 9150395792063801491480) (lf 101716168335525) (lf 101716168335525)) (node (lf 128107132035269) (lf 8855401025763917086774) (lf 128107132035269) (lf 128107132035269)) (node (lf 1810593) (lf 16509837430) (lf 1810593) (lf 1810593))) (node (node (lf 1216014783430656015) (lf 3342661) (lf 130857453863016) (lf 1216014783430656015)) (node (lf 11879702701) (lf 6862972507520915324956) (lf 11879702701) (lf 11879702701)) (node (lf 52232104534031) (lf 725157614459142152) (lf 52232104534031) (lf 52232104534031)) (node (lf 139104396091565) (lf 639585915219591176) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 963870386419851410) (lf 3449251) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 67624193450011) (lf 8043600158137004769310) (lf 67624193450011) (lf 67624193450011)) (node (lf 12544308438262509764628) (lf 1157554856136638478) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 8121147447) (lf 129751768203276) (lf 8121147447) (lf 8121147447))) (node (node (lf 86441664369572614550798350) (lf 5829873772398985314328) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 1548473) (lf 8855401018067335692328) (lf 1548473) (lf 1548473)) (node (lf 14698504347) (lf 1107974029354909722) (lf 14698504347) (lf 14698504347)) (node (lf 114852675792886373586534460) (lf 15570108436) (lf 114852675792886373586534460) (lf 114852675792886373586534460)))) (node (node (node (lf 9740205152083120300036) (lf 3522841) (lf 9076680879959936892964) (lf 9740205152083120300036)) (node (lf 8560118009301034107016) (lf 9150422813661565763608) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 181424653697099) (lf 8043744288718243676218) (lf 181424653697099) (lf 181424653697099)) (node (lf 16040927463) (lf 909835987185123398) (lf 16040927463) (lf 16040927463))) (node (node (lf 44533509398537) (lf 3342667) (lf 1071964471239229508) (lf 44533509398537)) (node (lf 93091568025198314593222676) (lf 7822257242551085383708) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 131406606491851) (lf 1157554855733985288) (lf 131406606491851) (lf 131406606491851)) (node (lf 1648386740367253582) (lf 8560036922513145774088) (lf 1648386740367253582) (lf 1648386740367253582))) (node (node (lf 1269787) (lf 3473791) (lf 1269787) (lf 1269787)) (node (lf 8389107757) (lf 9150485867354883948574) (lf 8389107757) (lf 8389107757)) (node (lf 135804250415303) (lf 1318932) (lf 135804250415303) (lf 135804250415303)) (node (lf 1144050661371723958) (lf 7305649321597894688782) (lf 1144050661371723958) (lf 1144050661371723958))) (node (node (lf 270353) (lf 7379409281792660979736) (lf 270353) (lf 270353)) (node (lf 1459212463857246212) (lf 9372080991117006307372) (lf 1459212463857246212) (lf 1459212463857246212)) (node (lf 14832853205) (lf 1157555957124677668) (lf 14832853205) (lf 14832853205)) (node (lf 140204578889951) (lf 1108015258624950292) (lf 140204578889951) (lf 140204578889951)))) (node (node (node (lf 1155085) (lf 3162407) (lf 8560172046994641551398) (lf 1155085)) (node (lf 15906250925) (lf 9371873814539030609944) (lf 15906250925) (lf 15906250925)) (node (lf 59928551710733) (lf 9372081006510169096264) (lf 59928551710733) (lf 59928551710733)) (node (lf 1621361844068098120) (lf 1071967772794011722) (lf 1621361844068098120) (lf 1621361844068098120))) (node (node (lf 10403111059) (lf 3440993) (lf 10403111059) (lf 10403111059)) (node (lf 135802102669463) (lf 9298140883638609985564) (lf 135802102669463) (lf 135802102669463)) (node (lf 7583965261) (lf 10805673996) (lf 7583965261) (lf 7583965261)) (node (lf 1144045712428351662) (lf 8707773004689676255240) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 837756402579759250) (lf 6715326490739862650896) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 8523341883) (lf 7379472340983537303592) (lf 8523341883) (lf 8523341883)) (node (lf 8120901717) (lf 141303753916436) (lf 8120901717) (lf 8120901717)) (node (lf 1153058410315186360) (lf 891790799330131982) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 125905692565637) (lf 7527028270378879615000) (lf 125905692565637) (lf 125905692565637)) (node (lf 1468220762757857351) (lf 9371873826633658515502) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 6376054815) (lf 1062940782329954342) (lf 6376054815) (lf 6376054815)) (node (lf 3187075) (lf 135249997512726) (lf 3187075) (lf 3187075)))) (node (node (node (lf 112710479093893) (lf 3391797) (lf 135253084520516) (lf 112710479093893)) (node (lf 12819226791) (lf 7822131141761518780444) (lf 12819226791) (lf 12819226791)) (node (lf 130306155323533) (lf 9298239996915272777818) (lf 130306155323533) (lf 130306155323533)) (node (lf 8855486620552901755048) (lf 129753177555052) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 47832447049751) (lf 3309935) (lf 47832447049751) (lf 47832447049751)) (node (lf 3825541145) (lf 6862972508620426952734) (lf 3825541145) (lf 3825541145)) (node (lf 14430150803) (lf 141296773791758) (lf 14430150803) (lf 14430150803)) (node (lf 974965) (lf 8707538819708075819020) (lf 974965) (lf 974965))) (node (node (lf 121506572230797) (lf 7379517363785671557136) (lf 121506572230797) (lf 121506572230797)) (node (lf 17114325151) (lf 7379535391378320605224) (lf 17114325151) (lf 17114325151)) (node (lf 1794139) (lf 141297311449110) (lf 1794139) (lf 1794139)) (node (lf 140204578660539) (lf 11006148628) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 100067236446375) (lf 7379481339386699038744) (lf 100067236446375) (lf 100067236446375)) (node (lf 57729259987013) (lf 9372026952319524274228) (lf 57729259987013) (lf 57729259987013)) (node (lf 778321) (lf 13557047370) (lf 778321) (lf 778321)) (node (lf 3383707) (lf 127553684439066) (lf 3383707) (lf 3383707)))))) (node (node (node (node (node (lf 1089541) (lf 3178765) (lf 137449289236506) (lf 1089541)) (node (lf 1384489) (lf 8043564126041450856472) (lf 1384489) (lf 1384489)) (node (lf 99135754527527676485877768) (lf 8855337975369133785142) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1056857) (lf 17248878696) (lf 1056857) (lf 1056857))) (node (node (lf 918828891648401540) (lf 3375425) (lf 130855172161606) (lf 918828891648401540)) (node (lf 16040452239) (lf 9297870667660967264284) (lf 16040452239) (lf 16040452239)) (node (lf 8117504253868195217548) (lf 9372081032898448162936) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 68727060930637) (lf 141303217029230) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 87421443301523) (lf 3457393) (lf 87421443301523) (lf 87421443301523)) (node (lf 12416639129) (lf 6715425577628246376478) (lf 12416639129) (lf 12416639129)) (node (lf 14363033746) (lf 747686058359308302) (lf 14363033746) (lf 14363033746)) (node (lf 8121131093) (lf 9224110704167666089996) (lf 8121131093) (lf 8121131093))) (node (node (lf 990895282853224588) (lf 7600959357463881646096) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 499769) (lf 7600959370658021179432) (lf 499769) (lf 499769)) (node (lf 67626072629275) (lf 747686059164614682) (lf 67626072629275) (lf 67626072629275)) (node (lf 139654822838458) (lf 1062939679260966932) (lf 139654822838458) (lf 139654822838458)))) (node (node (node (lf 13221798021) (lf 3277077) (lf 108862657576996) (lf 13221798021)) (node (lf 101716168335497) (lf 7600878297068635340824) (lf 101716168335497) (lf 101716168335497)) (node (lf 128107668906121) (lf 9372026953419035902006) (lf 128107668906121) (lf 128107668906121)) (node (lf 1712289) (lf 909834887673495620) (lf 1712289) (lf 1712289))) (node (node (lf 113811198828687) (lf 3293511) (lf 15838642284) (lf 113811198828687)) (node (lf 11879686289) (lf 8043591149838238384156) (lf 11879686289) (lf 11879686289)) (node (lf 100948774286038799349235726) (lf 725164211529007112) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 139104127393965) (lf 882780298318872584) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 84626873552489231146975240) (lf 3219847) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 16845856923) (lf 7600896314765679738910) (lf 16845856923) (lf 16845856923)) (node (lf 1761367) (lf 1107974028549603342) (lf 1761367) (lf 1761367)) (node (lf 69826975031351) (lf 8707754992490189996044) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 105014031999119) (lf 6862891440528599253016) (lf 105014031999119) (lf 105014031999119)) (node (lf 1515681) (lf 9150666016837537234984) (lf 1515681) (lf 1515681)) (node (lf 6241869909) (lf 11007172644) (lf 6241869909) (lf 6241869909)) (node (lf 9445872513899808129212) (lf 16778215444) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 92919001325701) (lf 3391773) (lf 909817292467552292) (lf 92919001325701)) (node (lf 1523884) (lf 7896107267041817853976) (lf 1523884) (lf 1523884)) (node (lf 119860593524939) (lf 9150666026733141884986) (lf 119860593524939) (lf 119860593524939)) (node (lf 16040911047) (lf 1071965573770756166) (lf 16040911047) (lf 16040911047))) (node (node (lf 79724190736521) (lf 3457359) (lf 909835984165224518) (lf 79724190736521)) (node (lf 12617949348) (lf 9297996768450533867548) (lf 12617949348) (lf 12617949348)) (node (lf 131405532684431) (lf 1107974028146950152) (lf 131405532684431) (lf 131405532684431)) (node (lf 140203907735759) (lf 127552476479496) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 1270046982769180699) (lf 6198790635077291409424) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 16980091067) (lf 9150512888952648220702) (lf 16980091067) (lf 16980091067)) (node (lf 16577650887) (lf 108862456250388) (lf 16577650887) (lf 16577650887)) (node (lf 66528440393833) (lf 111060204470286) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 1351717) (lf 8043492068447412797464) (lf 1351717) (lf 1351717)) (node (lf 125907571875973) (lf 9150404811357684154414) (lf 125907571875973) (lf 125907571875973)) (node (lf 16980353237) (lf 1157562554194542628) (lf 16980353237) (lf 16980353237)) (node (lf 9445881518900173848766) (lf 90170020102166) (lf 9445881518900173848766) (lf 9445881518900173848766)))) (node (node (node (lf 9887652997286160605188) (lf 3326247) (lf 8707773021182350671910) (lf 9887652997286160605188)) (node (lf 15906349229) (lf 9372062965723380514840) (lf 15906349229) (lf 15906349229)) (node (lf 114912724082885) (lf 8855401038958056620110) (lf 114912724082885) (lf 114912724082885)) (node (lf 128108608430249) (lf 1062977066213671016) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 46731190542357) (lf 3178857) (lf 46731190542357) (lf 46731190542357)) (node (lf 1107989974287311014) (lf 6862945487022662680606) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 14027448525) (lf 1044923633632083980) (lf 14027448525) (lf 14027448525)) (node (lf 111225898279995991998988336) (lf 7305550241306580729868) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 1286173) (lf 7895918111459421437968) (lf 1286173) (lf 1286173)) (node (lf 8523341871) (lf 9371729708147047514152) (lf 8523341871) (lf 8523341871)) (node (lf 14564384981) (lf 1157516373765963798) (lf 14564384981) (lf 14564384981)) (node (lf 8523849851) (lf 1062927585170522126) (lf 8523849851) (lf 8523849851))) (node (node (lf 1026919682631049348) (lf 8855193843688383250456) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 127007486189767) (lf 9372080992216517935150) (lf 127007486189767) (lf 127007486189767)) (node (lf 14967070927) (lf 141298385190950) (lf 14967070927) (lf 14967070927)) (node (lf 3260675) (lf 9076870023447705403414) (lf 3260675) (lf 3260675))))) (node (node (node (node (lf 4630585349) (lf 3162383) (lf 8707773014585280905242) (lf 4630585349)) (node (lf 57727112241189) (lf 9371729699350954491928) (lf 57727112241189) (lf 57727112241189)) (node (lf 128106595147973) (lf 9150503894947532996662) (lf 128106595147973) (lf 128106595147973)) (node (lf 1827033) (lf 17248927854) (lf 1827033) (lf 1827033))) (node (node (lf 1171471) (lf 3506497) (lf 127556905664586) (lf 1171471)) (node (lf 8781505959783715618958) (lf 7379454319987958022172) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 8707854109071898083468) (lf 10805583892) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1639378441600868428) (lf 137449758998644) (lf 1639378441600868428) (lf 1639378441600868428))) (node (node (lf 100615985488019) (lf 3359091) (lf 100615985488019) (lf 100615985488019)) (node (lf 16711622837) (lf 7896017198347805163550) (lf 16711622837) (lf 16711622837)) (node (lf 64327403610181) (lf 882794047180668942) (lf 64327403610181) (lf 64327403610181)) (node (lf 7852433461) (lf 8707610877302113878028) (lf 7852433461) (lf 7852433461))) (node (node (lf 52228882915351) (lf 9150485859658302554128) (lf 52228882915351) (lf 52228882915351)) (node (lf 1056817) (lf 9298059825442386935848) (lf 1056817) (lf 1056817)) (node (lf 14832853147) (lf 882794047985975322) (lf 14832853147) (lf 14832853147)) (node (lf 68727732084797) (lf 1125990074983677972) (lf 68727732084797) (lf 68727732084797)))) (node (node (node (lf 22541129293829) (lf 3227927) (lf 130852890460196) (lf 22541129293829)) (node (lf 128104447385737) (lf 9150404799263056248856) (lf 128104447385737) (lf 128104447385737)) (node (lf 8560262138234951729288) (lf 8043681238323460374586) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15906709733) (lf 1157554859760517188) (lf 15906709733) (lf 15906709733))) (node (node (lf 927837191354318991) (lf 3490121) (lf 135255903092846) (lf 927837191354318991)) (node (lf 16174686353) (lf 7896026204447548293148) (lf 16174686353) (lf 16174686353)) (node (lf 114912858300559) (lf 882794046778015752) (lf 114912858300559) (lf 114912858300559)) (node (lf 1135039063399170220) (lf 84671522357256) (lf 1135039063399170220) (lf 1135039063399170220))) (node (node (lf 119307280507017) (lf 3441021) (lf 119307280507017) (lf 119307280507017)) (node (lf 4094124077) (lf 8855274911780210950174) (lf 4094124077) (lf 4094124077)) (node (lf 65427317907479) (lf 88520752545812) (lf 65427317907479) (lf 65427317907479)) (node (lf 136905775440055) (lf 891790796242714638) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 8191210140627843104918) (lf 8043483061248158040088) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 2105505) (lf 9372062974519473537064) (lf 2105505) (lf 2105505)) (node (lf 6241820749) (lf 1157532867380150308) (lf 6241820749) (lf 6241820749)) (node (lf 69827243663423) (lf 1107993268392067092) (lf 69827243663423) (lf 69827243663423)))) (node (node (node (lf 110512261177481) (lf 3359007) (lf 111061815083046) (lf 110512261177481)) (node (lf 59927477723173) (lf 7600977376260437671960) (lf 59927477723173) (lf 59927477723173)) (node (lf 1679437) (lf 9150512912042392404040) (lf 1679437) (lf 1679437)) (node (lf 15503777959) (lf 1107994370789785670) (lf 15503777959) (lf 15503777959))) (node (node (lf 114908697059465) (lf 3424599) (lf 1062960570519355466) (lf 114908697059465)) (node (lf 65424767508503) (lf 8043699236229295472668) (lf 65424767508503) (lf 65424767508503)) (node (lf 8781587041621250719886) (lf 88520081440780) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 140203773452463) (lf 135249057988616) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 87421711769747) (lf 5829873768000938803216) (lf 87421711769747) (lf 87421711769747)) (node (lf 12684992669) (lf 9150548917749667250206) (lf 12684992669) (lf 12684992669)) (node (lf 135804116066455) (lf 141302814277652) (lf 135804116066455) (lf 135804116066455)) (node (lf 113643749955258445950812216) (lf 9530408974) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 1315079681447600132) (lf 9371657641756916432920) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 1026937276964864197) (lf 9150485876150976970798) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 16980353181) (lf 882796797234806822) (lf 16980353181) (lf 16980353181)) (node (lf 1056889) (lf 107762206408726) (lf 1056889) (lf 1056889)))) (node (node (node (lf 86321394720901) (lf 3522857) (lf 1125991174495961126) (lf 86321394720901)) (node (lf 1433647) (lf 6420178592157042720796) (lf 1433647) (lf 1433647)) (node (lf 130305886871749) (lf 9298239990318203011150) (lf 130305886871749) (lf 130305886871749)) (node (lf 128108474212521) (lf 127554154299496) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 10182981046451145187332) (lf 3178861) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 1107989974220062870) (lf 8043537107742221467678) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 14027432137) (lf 1071945231396356108) (lf 14027432137) (lf 14027432137)) (node (lf 132507192107217) (lf 747674506507747340) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 33537051025421) (lf 7379454313390888255504) (lf 33537051025421) (lf 33537051025421)) (node (lf 12819325087) (lf 8855247895680004816936) (lf 12819325087) (lf 12819325087)) (node (lf 14564368585) (lf 1044923634303172630) (lf 14564368585) (lf 14564368585)) (node (lf 68727731871803) (lf 747680004065902612) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 161631296618535) (lf 6420241640352802766872) (lf 161631296618535) (lf 161631296618535)) (node (lf 117661570236615) (lf 8043618184630142189620) (lf 117661570236615) (lf 117661570236615)) (node (lf 17114587351) (lf 13153894433) (lf 17114587351) (lf 17114587351)) (node (lf 3326211) (lf 7305649328194964455450) (lf 3326211) (lf 3326211))))) (node (node (node (node (lf 2483200005) (lf 3293455) (lf 1107970178648277018) (lf 2483200005)) (node (lf 89464347826477860678582280) (lf 7822230218754297856024) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 128107668906183) (lf 9150512902146787754038) (lf 128107668906183) (lf 128107668906183)) (node (lf 1810649) (lf 2105460) (lf 1810649) (lf 1810649))) (node (node (lf 43433863667727) (lf 3195205) (lf 135253487173706) (lf 43433863667727)) (node (lf 3288670225) (lf 8043555121041219354652) (lf 3288670225) (lf 3288670225)) (node (lf 61028197556295) (lf 10805583988) (lf 61028197556295) (lf 61028197556295)) (node (lf 139104396091621) (lf 6124949611188743929864) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 963857191877664914) (lf 3375481) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 9150418326558640242840) (lf 6863008537417445982238) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 64327135043605) (lf 1044923633766301710) (lf 64327135043605) (lf 64327135043605)) (node (lf 68727329169461) (lf 108861046964236) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 34636696838159) (lf 9371873810140984098832) (lf 34636696838159) (lf 34636696838159)) (node (lf 1564849) (lf 8855364989270316662824) (lf 1564849) (lf 1564849)) (node (lf 14967070875) (lf 1157555956453589018) (lf 14967070875) (lf 14967070875)) (node (lf 68727329366077) (lf 13153894420) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 40134926016521) (lf 3424537) (lf 7305793448880598712356) (lf 40134926016521)) (node (lf 8560081976655523119240) (lf 7600896311467144855576) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 50033081294923) (lf 9371864826031473524794) (lf 50033081294923) (lf 50033081294923)) (node (lf 15906676901) (lf 1157560357318737988) (lf 15906676901) (lf 15906676901))) (node (node (lf 26939175854089) (lf 3244363) (lf 137455463252086) (lf 26939175854089)) (node (lf 64325524299813) (lf 7379535384781250838556) (lf 64325524299813) (lf 64325524299813)) (node (lf 122609439695047) (lf 1044923633363648520) (lf 122609439695047) (lf 122609439695047)) (node (lf 69826572574767) (lf 738665113464373256) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 972878685320454294) (lf 3359103) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 4094074909) (lf 7600959365160463040542) (lf 4094074909) (lf 4094074909)) (node (lf 14564384967) (lf 141298250317844) (lf 14564384967) (lf 14564384967)) (node (lf 140204310192311) (lf 84671925010446) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 270367) (lf 6641539518842936737816) (lf 270367) (lf 270367)) (node (lf 1459212463857270853) (lf 9371765739143089799212) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 6241755165) (lf 1157552658589745188) (lf 6241755165) (lf 6241755165)) (node (lf 115457138711704186097745982) (lf 1107996566926999572) (lf 115457138711704186097745982) (lf 115457138711704186097745982)))) (node (node (node (lf 900812294115631236) (lf 3227941) (lf 11141021734) (lf 900812294115631236)) (node (lf 90673421238059478307602444) (lf 8855364980474223640600) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 59928551710789) (lf 9298239987019668127816) (lf 59928551710789) (lf 59928551710789)) (node (lf 66528037642281) (lf 1044946175029739594) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 7674638256168252850316) (lf 3318163) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 11437512784544570728470) (lf 8043744272225569259548) (lf 11437512784544570728470) (lf 11437512784544570728470)) (node (lf 7583965263) (lf 738678858970333196) (lf 7583965263) (lf 7583965263)) (node (lf 1144046262788341934) (lf 9076680864566774104072) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 102815008776339) (lf 8043483056850111528976) (lf 102815008776339) (lf 102815008776339)) (node (lf 4228341815) (lf 9371927861033094037534) (lf 4228341815) (lf 4228341815)) (node (lf 5973401673) (lf 10805477396) (lf 5973401673) (lf 5973401673)) (node (lf 136905775456441) (lf 8781532962685419290638) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 125906229469349) (lf 6715371531134182948888) (lf 125906229469349) (lf 125906229469349)) (node (lf 1026937276964839556) (lf 8855364992568851546158) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 8523604059) (lf 1157536166049300518) (lf 8523604059) (lf 8523604059)) (node (lf 2105593) (lf 129752439291926) (lf 2105593) (lf 2105593)))) (node (node (node (lf 112710479126669) (lf 3506477) (lf 129755526299716) (lf 112710479126669)) (node (lf 11879702671) (lf 7379409283991684235292) (lf 11879702671) (lf 11879702671)) (node (lf 130305886871693) (lf 9150666042126304673878) (lf 130305886871693) (lf 130305886871693)) (node (lf 136904835670185) (lf 1126027460996972648) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 30238650343447) (lf 3211631) (lf 30238650343447) (lf 30238650343447)) (node (lf 8120639543) (lf 8043555122140730982430) (lf 8120639543) (lf 8120639543)) (node (lf 14027399313) (lf 1107974028415385612) (lf 14027399313) (lf 14027399313)) (node (lf 9445818464107209818288) (lf 1125976880844013580) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 85837127537679366701088780) (lf 7600842263873569800208) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 17114325175) (lf 8855256902879259574312) (lf 17114325175) (lf 17114325175)) (node (lf 14564270233) (lf 1071945232067444758) (lf 14564270233) (lf 14564270233)) (node (lf 8255135803) (lf 10334978068) (lf 8255135803) (lf 8255135803))) (node (node (lf 127005338443943) (lf 6641611576436974796824) (lf 127005338443943) (lf 127005338443943)) (node (lf 1646665) (lf 9298113875234985246772) (lf 1646665) (lf 1646665)) (node (lf 17114587295) (lf 17248600134) (lf 17114587295) (lf 17114587295)) (node (lf 3482023) (lf 107762474844186) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 11074084997) (lf 3457297) (lf 7305658340891777351716) (lf 11074084997)) (node (lf 92919941079177) (lf 9371756720948718764056) (lf 92919941079177) (lf 92919941079177)) (node (lf 114912455598217) (lf 9150548930943806783542) (lf 114912455598217) (lf 114912455598217)) (node (lf 1777873) (lf 17248993398) (lf 1777873) (lf 1777873))) (node (node (lf 1216014783430770703) (lf 3162439) (lf 15570206824) (lf 1216014783430770703)) (node (lf 11879702697) (lf 7379481341585722294300) (lf 11879702697) (lf 11879702697)) (node (lf 61028197556239) (lf 1157503178686709768) (lf 61028197556239) (lf 61028197556239)) (node (lf 132507057627309) (lf 78074452492296) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 1253401) (lf 3473785) (lf 1253401) (lf 1253401)) (node (lf 11585104751533025091610) (lf 9150404802561591132190) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 102762974726248130400518164) (lf 1071945231530573838) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 69827109511255) (lf 130851279847436) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 86441664369572614550765582) (lf 6198808653873847435288) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 1548465) (lf 9150548923247225389096) (lf 1548465) (lf 1548465)) (node (lf 16846119067) (lf 1157560354500165658) (lf 16846119067) (lf 16846119067)) (node (lf 139105067180253) (lf 15838576660) (lf 139105067180253) (lf 139105067180253)))) (node (node (node (lf 9740205152083657170948) (lf 3195163) (lf 7453376408669798318116) (lf 9740205152083657170948)) (node (lf 12550791341) (lf 9297996766251510611992) (lf 12550791341) (lf 12550791341)) (node (lf 181425459003467) (lf 8855419042361449857082) (lf 181425459003467) (lf 181425459003467)) (node (lf 16577798375) (lf 1157536168196784198) (lf 16577798375) (lf 16577798375))) (node (node (lf 82208726765350394861289480) (lf 3391821) (lf 9076870048736472842308) (lf 82208726765350394861289480)) (node (lf 103366442524836) (lf 7896044218846057807900) (lf 103366442524836) (lf 103366442524836)) (node (lf 122609439694991) (lf 1071945231127920648) (lf 122609439694991) (lf 122609439694991)) (node (lf 1648379043718479918) (lf 8707610875103090622472) (lf 1648379043718479918) (lf 1648379043718479918))) (node (node (lf 32437673631771) (lf 3506559) (lf 32437673631771) (lf 32437673631771)) (node (lf 8389107741) (lf 8043699237328807100446) (lf 8389107741) (lf 8389107741)) (node (lf 119311441649815) (lf 1056788) (lf 119311441649815) (lf 119311441649815)) (node (lf 1144050661371592886) (lf 738668411999256590) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 1319071) (lf 7526983234382605828120) (lf 1319071) (lf 1319071)) (node (lf 117111747322053) (lf 7379508373079091216430) (lf 117111747322053) (lf 117111747322053)) (node (lf 14832853197) (lf 90170758955044) (lf 14832853197) (lf 14832853197)) (node (lf 140204578889919) (lf 130849669234708) (lf 140204578889919) (lf 140204578889919)))) (node (node (node (lf 24740957921293) (lf 3211559) (lf 882796794214907942) (lf 24740957921293)) (node (lf 12684992677) (lf 7896161310237346398232) (lf 12684992677) (lf 12684992677)) (node (lf 59928551661581) (lf 8855365009061525962828) (lf 59928551661581) (lf 59928551661581)) (node (lf 1621361844068098088) (lf 1157555959674814538) (lf 1621361844068098088) (lf 1621361844068098088))) (node (node (lf 1237139) (lf 3473761) (lf 1237139) (lf 1237139)) (node (lf 105015642742935) (lf 9371927859933582409756) (lf 105015642742935) (lf 105015642742935)) (node (lf 5436448785) (lf 17248124940) (lf 5436448785) (lf 5436448785)) (node (lf 1974385) (lf 9076707886164538376200) (lf 1974385) (lf 1974385))) (node (node (lf 981871590655615122) (lf 6862900443329807499280) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 4228309039) (lf 7379481348182792060968) (lf 4228309039) (lf 4228309039)) (node (lf 5973385241) (lf 725164212468531222) (lf 5973385241) (lf 5973385241)) (node (lf 1153058410315055288) (lf 8707773007988211138574) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 810742502202318980) (lf 7600815246673852039192) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 179225630408775) (lf 9150548926545760272430) (lf 179225630408775) (lf 179225630408775)) (node (lf 8523604047) (lf 1157554857747251238) (lf 8523604047) (lf 8523604047)) (node (lf 3195139) (lf 137449020801046) (lf 3195139) (lf 3195139)))) (node (node (node (lf 112711552835717) (lf 3424565) (lf 137452107808836) (lf 112711552835717)) (node (lf 11745419407) (lf 7895918118056491204636) (lf 11745419407) (lf 11745419407)) (node (lf 130306960629957) (lf 9372081016405773746266) (lf 130306960629957) (lf 130306960629957)) (node (lf 9150634525732254580904) (lf 141303082811500) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 1252030385236410391) (lf 3342703) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 8120639529) (lf 7379481342685233922078) (lf 8120639529) (lf 8120639529)) (node (lf 14698586259) (lf 725162012908371982) (lf 14698586259) (lf 14698586259)) (node (lf 1007733) (lf 84671790792716) (lf 1007733) (lf 1007733))) (node (node (lf 846764701413228684) (lf 7896026197850478526480) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 516157) (lf 8043618178033072422952) (lf 516157) (lf 516157)) (node (lf 51133398212635) (lf 1107974029086474262) (lf 51133398212635) (lf 51133398212635)) (node (lf 139654890217690) (lf 882795691481792532) (lf 139654890217690) (lf 139654890217690))) (node (node (lf 1035927981531660455) (lf 7527055291976643887128) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 40136939708425) (lf 9372080995515052818484) (lf 40136939708425) (lf 40136939708425)) (node (lf 761945) (lf 17248632906) (lf 761945) (lf 761945)) (node (lf 3178761) (lf 129752707727386) (lf 3178761) (lf 3178761)))))))
set_option maxRecDepth 524288 in
private def p40258 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3c00581bd005e0d7c05b82cd23123bdc777827d23770c94124413381ea04ca8c4c18b2311094e42587f710ea094a8dcc6770ec546268c089b1231226cc19d91b719a23bb46678eef04360ec41a689cd0b7223be129817b11de21d28dbcef31dda18e40f35189854a33447768ccf04be0ec266cc2a50692074466bccd919ae0ec28c0c0f523450d7e0b3818b027a03d4018802d005e02dc0de80b3011e002c004800d0056001c041808523020bc41ca839d075246748db89b106160c144db89b9235e465411f8269136a0d7c8bc9188a35f0cdc8d751b7874e46d618891b395d246c62bb8134a30302cc0b38083011e46648c08397073204cc4d88261046608f413e8643040a467e1b58248a31346244e6519189de15bc1df919f1f25460609e825b04ca09848c88233047a190c8c089bd1b8f19bc3164dc59b8a371c1d851818386460431083b0a343001c0025199827a023c0df81ab027a46640a191a0a34f07448d34ae386620bc41868311060e2b8c57291af86ae46b643f82baa357190c31651a98c5e18b28d3c3490581469615283b0a347070c09951a18732023c0d683790c1e17ac2fa9181140e025452a519f844210ca8cec1bf0355466e1df8432a3330e6404781ad06de0de430785f52302465e51b809513f5465657383111375464e69c8d3b0761460e4f59183171d46468c781ab076226c43109180a31f06fc0e189b08f831f0436b518d95fe460c4da518b8f0a1f548c4c5cb0f51461e3278204a30b1bf48235183838615dc09c5181838604e28bfc64f07e945f60df836f035520c604f843d1023204449388b4859b0b34017802d031620c4018800f001200347918f031e2a18e4316864b0c8a3c5c78f84a307be09c404f9173114545ee323862ca2f30cfc43151778c8a18b28bac09f10c245ce48a8812a2db18e4316516b8f7619143a1483185aa20c28b4c64b07e923be484884a8f731f2c2ef87b8919b1f2c3dc48638f9a16e41c8817b111220ae49688468c071f4437485338722241c484888c859b062c05b860310c602540b38031005a00bc0de80b3059a0cfc003800d001e02cc8b68533010a113c21e916911651fa60a688430fd222e4220453381060214130902508e240a2166c007001a059c8b6916b1062002c00482d5059a221c44487fd0fe62334423817b0bf217fc2db85b911de0f7c299882a91df45a444f48638316180c0b380b3001a001c8b58863067e23bc8b6c08304c209a481648ef805e07bc00380b310ba1f744778085089e1a528b5cda922cf09840414863805e00b40c591670c06059c05b81bd0016002416688890fe6211c0bd85ad0b6e16e443181ee90571a5408088ef124a20aa431c0b3001e0034003885d10be1f743f088ef116a1a548b6843f22d6020a301c02d005e02dc0de800b0012003419d825310e221d43f987f71112212c0bd8603059a20c607f88310fd2218c0f842cd859a0b441c8517192722332462c939118945be49288eea2db0214238847720ed45ae848826b205145a63ee88ef0d2921fe43e887f0fe61fd444488490722180c0bd516783da03fc431916591f620c28b1c6250c3600140109161803a123a8afc3ad0746009c012826c970318941d783ad00f2035a5bec7d90fae2e0c5be86551701457646b88a6a2b7447422047e38fc600028acd12110b9454e88d884098ef1f643eb8c768fe31fc444e47ed80021fae3f687ea98bf317c0f491532255455e220910ba2160f7a8aac7f110cd454e3229124a2a3219c1f1914f8fe222a28a6c09f107e452e4938810a293152408e51478fb21f5c33c867b07ee081c1ef81ef114e235c4325145804200128a1c7d90fae196432d8c2498ef196432d8c76916f245445b4c5f8faa1f4c62f877ea2831fc442d513f8fb21f5489a513d804a11c41eb513b82d2004403651398fb21f5489c50f5800243d40e74825924a20920a5c1690295305635d86b7182944e613186aaa26f103c33c513588de1aa2899c27103e5317e62f912ea2630ff41ef512f83d24494895512d804a0012892c7d70fa60ea41cd873b0e7a152c1724c5f8faa166c2be87d90c56383c6ff8c5f1c161aa4355844f0496098c134843f1b56337c45980131c2e1f7442981cb041e1bf4703863f1c3d317e62f91251c2e44b437e8e1ea25b36ac6ff81e90fb2189430983ad0752192c31f84cb1bee381c11a84970dc2083c5cb4c5f98be44ae70f86fd1c2d44a60b4801101e5317e6ff8cdf08ba1a1430d862509161f64309864b0c7e132c6fb8e07092e1b8462f51278dfa3492892c62b07520e8c011826122470b0c0f35121924a214a403c925100d447e21f911d800222dc88dc9150fc5446687281eea22f1c9c5f251158e4631c2889c01b0395444688283b89177235c45d510f888244361f1910ba1da22d2884c43f220f0ef4882c8b32207249444a51018fae1f4c2a3873aa1ff031c05650fd8dfa0b546be50eba1d63a1a874d0e91c9943ee16a81f0a1f3073487bc00121eb214c49287daa1e7005c128845d02d201b2878c457077943be00b81cea1db249c45050eb8dfa3a22874c6fd1ca12f063eb87d517822f643898bdaa1cf152428550e5924e217a871c49707c543863ec87d305021b5a86fc3fd1c65437628b83bca1b7193439e50d989c20a6432c86e8a1af189431083e50851) (ReplayFast.packedGroup 6 0x29324d1c40d0999094e07a808f000e46741298863829e0012129c0f5011e06fc0d985f70bd6184c30685d111c206ac016802f037a002c004886304a6267c4f689e50b5a05dc42287fd11a616243b287750ed227644f583410f49094e0068009001602dc01680f5035623844318253011e46740df81b30bd603840b14253811e06fc0d985f50c2606f41a083b1054a0a7c4d089a30676094c0ba49a393de02544f9486381ea023c0df81b30bee17c42f585d111c206ac018802d005e02dc05c81bd0016003c004800d0056001c8ef8a1b10c627544cf89e913ca278c19b91e690c700b447080f5011e06fc0d985f7000e00ac0068009001e002c05c80b7005e00c40d591df143617c42f586130ba206f405991d71346218a50dc7cb0f9e299a4d1c0f5011e06fc0d985f70be20ba4172864d0e75218e8db91a50656268c1a88863057628cc51789a514620d748e04863934e28f45108a41147e0bec1b188629347286c4d18a19143a479e2d681750ab246d28f2c7fb11c9477e07a808f037e06cc2fb85eb0c2618342e881bd23be27544cf89ed13ca0cdc0ba85ad108a1ff446985890eca1dd43b489d913d60d1c3d251df811e06fc0d985f70bea17c430986110c1e06f405991d723be466452691e123c71f2c8ee51e183ea0b928efc677086245a43b051dd9446284c15d8a34a3af06fc8db82a506860ec28dbc083236d23860df80f5011e00ac47083950366183c09a51cd8fea246a8dac60b108e24b446d48e1837e04ca28cc5a70a3120b649688708fc308cc11e82cd8c8608120d5c0f5006200b401780b7017206f4047800b001e003409e818b059a06ac1ca839d074e4674470899d13620c2c1828313136e26e44e587cf0576051c41f87e1105a04040c191818b4a170c2e489c7138614662e985189f5b0efc04342bb86ae0aea470c3a701ea00ac8da438b8f9e0af443e87f3111224641c882d30e9d06ae166818b027a00c4016802f016e02e40078009001a00ac8c081ab133a26c44de81c11f5a0e4c1cb839b0716060c2e485cd0b9e270c4df89cd059207444d9833d0b5e475c4e484f50cea1bec34291cc8a3b07042e6808103090e2e7d68393031600b4015800f001606f405c80b7027a0b348c081ab133a07044db81830b4a170c2e485cd0b9e271c4e189bf139a0e2c3e6871711c21dbc3cc892f0fea232c28e45198aaa182c28c91db91b624b446448e186aa26ec0a3836b06e220fc4dc89cf0fc20bcc3e5882d0722040444785550bb61fa63fc88e10c1511861b691db13750e2e2d78fad06aa06ac0158009001e06f405c802d0062062c166918101ea0e2c19689bb028e0dac1b8836d107e26e44e7918d0fc2025441681010aaa176c393860b11b2236c3fe87f3126e22fc3da84610b0e1fa28edc35506e60dec4dc89cf23b31f2c15d4fad831600b4015800d0012003c05c80b7005e00c409e82cd230206ac4ce81c1137a26c40038fad0696060c2e485cd0b9e36bc4df89cd13660cf48e751d78b5e1a2c8e651d38c1e1332439c7d50fae1f644e689cb139216c419e87110aba1a2428f8257119624744394daf86960a9466c81d1010236bc11e91c58cde0f5a7d6c02b001a0024007800b037a02e405b802f005a00c409e818b059a46040d589bd1362267400389b7238a474c195834f06a626cc4e691cf23a226fc2e691d513861c5c7c581e70c723eb28eac3bf0a49474e0e08183076217342e782a5137e27344d98339239d47462a985690aea15bc4e289cb13860bec38a85b106bd473e2da868d239b095c23288771187238c46151cb872223348e4c887238f24e449b51c5801600343e487d30faa1f5c4e789cd13960ce438982fb057a21f43f9888907220d741b1814701fe20fc8e1c927105946fe3e487d30faa1f5c4e789cd13960d9c8d7c33905f62b8e3898ae2835700ac016813d059a460407a808f037e06ac0d68379072618342fa8183134146664fe8095148523be390872714c50aee19682f3072223bc15d5191941e025452e517993f2025451349ab93ee025450a49a1934202544d54ae3857a0e44477c87d125a22221afc7cf0a3e23243f988db1232182c297874e859b062c09e80f5005a00bc05b81bd011e002c004800d06be1d9416682f1072a0e748ce88ef13620c2c18289b7137246bc194919491df0e741ca831115c60ca457342cd801600241668ef090ff15d43b04841922a2102166c02b005a03d48cc818b0062001c0068009001e002c017835f23020b3405b91bf072621fc16480b3037a062c07a9199230226c44de816703a202344d991910676270c2d988ee90ff00ac0068009001606f405b802d005e26c401889bd07360e5c1c983550eca26dc19b91c3047a19dc4e582fb22f221fc15e89cd0e2a1e942e389c2a387059c059800722cd470617d8862a37f00ac016919902ce46fa6d7cdaf1b5a0ec28dfc02d005e26c43b280b30016003c006800722ce3dfc8df8265010546fe69a8d3707620a94156808d1366272424084831f0e1e9c8df51898c620f521afc2cd031604f407a802d005e02dc0de808f0016003c004800d000e0d7c8c48395233a47044d88eef043a3bb28e0c30d06220c1c5718ae72382077c78151c19e06079431586391e1608fc0ff51bf8d1227328dec64f0c594626015802d01ea4664003800d0012)) (q (ReplayFast.packedGroup 6 0x1c8435a88cd126e1ff4443890107221ba419e8653034a26ca1aac9fb13720a7c1a581c107620d541bd836d139e26ec2ef8a092372272c3908ae31386157451f8daf138e170c8bc4daf8f96169c3ba8a0f8c16283c3da4ae389fa0012504c34b03820a7c1d8837b139e1f2c4fd89b9138a1c9c504873f063e270c28c89c70b8622264448004947f177c3e584ef09ea26fc4e485af0d6a182c4668a0fa38e236218fcfaf077e0c7a504c29f0cee1d8411d81f70e8521ce0de808f15fe21cc4ffc6170ad215d42b789c51396270c3e78519138e27be2838889869607040a9818290e713a42e889c52302272c3e7887d138614644e382f3073621cc6d789b290fb0d2c0e085c9105f28f40c144618fa61cfc6ae42f3838221f215ec00700560034004800f001602e405b802d006205d44698133035603d40de808f08c2065c0cc8093105e22242a986210ad215d42b789ff1346478414f81c1057a28ac5318a5f05e61f3c38a82bb071628e419591c0857b0a7c0e080fd145e28a43e782fb057a1c5428c83b106be28b42d78eeb1449268e52989fb1345222614f80f5141227bc274918113ee27ec0e088891456298c3e782bb14720d141b683b10fa61cfc53287211ab9222607e8a2f057a22243e98a330e7e1c7c6ae488983820ec41bd836d1466288438f87b9145a21f62e191a4857b0bec3e7832b06a60e4451888890e261fcc43e82bc93df0a7c0e089fb144e0bcc507918114b21f3c15d8a37068a0ec43ea89ef14b5283e1bd836d14ba476451b4a0981ea28544fb89ff943203f450889fb86e646324fbc4e90bda0f942a884310c7e371a417c091038203d40de808f15fe27dc274882f0aa6183c30b86210ad215d42b78a051416280c3e782fb0e2a14641af8a070b6216bc50689ff08862684243848501021a8400281e71107054c7f6482f89d202440cc819701ea06f4047918114161f3c17d85d1140a03f44708883105e1f5450689ef86722b8a417c1c1105e18a2441c5c30b92281c28c8a02905f156417d87cf0bce17cc5038a0f0e3e1ee44fd91e7054a0ab44f78a09066a0e44443888911161ff43f987f5126e21c448d88cd04ae1f9637087508f730bec3e788828ba313a42f683e50aa2471421884d30c7e1f4c3ec86d688c3001c015800d001e002c05c80b7005a00c40ba88d3026606f404789b70ba209bc14f8461231a26e43dc8a3f13951ee646981c102ea00b405b81bd001600343e782fb05761ee44dd809f068a204c1d887e50faa20bc4e6810106721c4c2ac838aa31b0a7c0fa828f047618f46e347b985f61f3c0e082bb13760d141d887d30faa1f644e789cd13920d8c39083390d6a16243dc51818fae46e22e8c9b7038203d40de8aff231a174430b85690aea15bc8e889c51396270c4e687cf0a320d4c4e3818302a600122e8c9b7237e13a40e091c5138a46048dc89cb0f9e17428c0d1c5138a26dc4dc91b913961f3c15d89bb230247ae1a291e98382060c0a8c1510009472e28e89be8ba317448c086288ba30bec3e785d10bce17cc4e389cf0e3e0d9c8e591e71376220e19687751105479e0e0834506d60ec28e5c36705f61f3c15282ad1366272419a86b72395471627481c10bda0f943148431085617242e691c48267070409951e186e647828f1c63507a9477e27483a9074a1f2c3e787d113da27a44f386d323af19c437c51b181ea46c28e4c63903c926d604a8093136947061b683b0a36f0efc21551ad83a20afa8d2c5e70c512bfe57f8a1ea3230a948c8519989d2179c52689a10c52110c8cbc56f07ad46460e88349148145e62f286288df71f6427a86fa9f1b0efc2e284869deb199c6e34eeb8bce13a41cd83990b7e110c31484d1099a105c145823a94cf1f6437d48d394ce234a57fc09501264632526c5bd0b7e0f5a520cd371a6a0ec251fc7d7149928761bd836d06e6287250fc9c101222802469c1ab0166002c004800d000e234a4fcc889072126ae37086be934703f451349a189d2268c31448e1937202444fc48d39eea459c775486390c602540498afe90c72cdc0488bca84a715b42b9850682eb06ac07a802d005e02dc047800b001e0024006800711c205d41ca919d10c6094a441c7b50b1347241c8425381ea023c0df8395036617dc2f5860d0ba20ea41ce81bd04a6267c4f689e50b5a05dc42287fd11a616243b287690f4a27aa129c0f5011e06fc1ca81b30bee17d42f885eb233a0bc40de80b306160c14129830506261cfc50d830b1106055c8db89a1135623bc515871f145d26ae7c682611de9268650f8a41057628ca441c30b02c608fc8db4253837a46444d089ab22f20cdc1b191ac834b074411e417582ea094c1c981bf110618340d28182910705d40df80f5011e001c43181ac863f3e3477a81d1010d05d6129837d06f20dd41b7839b06aa23840df81ab006200b401780b7037a002c0048a3f13b6267c4f689d913ae274c3e58331012a05d44ef8845108e17d427487fd0fe6220c444839105ee27a418f85750eea1dac31489e50b8227aa51fc25311c206fc0d580f5006200b405b808f0016002451f85f514ce06b251fc37d06f20dd41b7839b06aa28fa533c0e1234128fe0de9179233246448cb89a10f960cc40ba88470fe622241c882f7147e29362ba91b8947f296404a8a0a947b03840024a1da3c6) (q (ReplayFast.packedGroup 6 0xe8c0c34461830e2ad21c5c3a30736317c19443638c8a1b521afc64707e90d5642e834b924a1ffa037c0030c360ebc1d1815f00de061a18fc867229e0f8217bc54907e90bce15c90ee857b1f643ea87d305e60bc4357862b057a18d431b824b04d21b542be8e331d0e36f46788e5f08b20bdc3ee88b3087d0bde00d8853112a073c38b83bc85e71f643e98e5b1cf61b5436d8647050e391424c8d1c85e31f643ea86a8857b1f643ea87d30c561b543bf8e5f1cf63a34357863504d238cc6788459057a31845e9876f047e30da15ec76b0ed230d411f8bd085771f4c2f98628835719cc3b141a58b5a174c05c4185830a0ccc1978a98830b2a5419e8ac682eb1f3c2ac85d30c1504ce27791b6817346d40bd40318736184c0d8402f806200b401780b7017206f4047800b001e00340158007035605d446981c102660bc41d481a5030a26c44ed8091032e066404989d313be477c27482bb13c20c7c2a9860f0c2e15a42ba89e313d203f428c89d713ca0c0c4ea871506be16bc4ee84431342121c04081df1106001215dc4e9075207042e4856f0c520bcc2f985ed13ca27b44f180fd13ae0c2418189e913aa1c7c3dc835513b106160d2839d05e206f4059808f06160c1418982bd06c6065c0cc80930576288c5218a13149203f43e78a4723ba054417b8a450aba1c541c58335067227c4525851d0b9e061217bc5ed075207042e48567030a139c3144185873a070417b818485770c4c182830b07520bc407a834b08c20aec2d2855514562864531855d0e2a0e2c19a89f5065a08fc51c45a58ad227da15dc313060a0c2c1788a15144e296452887cf0aba1c5415d838b146e0cd411f89f288c3070429380fd0aaa289c5088a2f0aba1c541af84e90f9e16942d885af08c228c451285e7088626842688487090a1b4c04086a10e7e28cc00281e70e3e054c7f9434b86260c14185839d01ea15bc2e887e513ee28ac50c8a630f9e0aec1a58a388fcb0c4c182830b073a28545138a590f9e0aec1a58a368ba315bc2e48313060a0c2c1d4839d038203f45138a11145e13a41798629145a17cc519871f0f720d2c510436386260c1418582f1037a26dc4dc89cb0f9e0aec8ca83551386157438a838b066a08fc4d94355873a0d2e2e491e885ef08fc04342bd860a069407a808f136a238450f82bd012203f44fe8a050ad2174215ec1a5136a287c18288e106260c2c1d4839d05e206f44de89b713961f3c15d9195057a270c2ae871507160cd44d982f70ad2271428c835f138e16bc0aa91ca85ef13a48e282f3138a14644e342bd8b9247aa0d2c1c101ea0c4418382bd034a2dc407e8b890ada04d215ec311038203d48d941a5838246c2099c8d302ea03d4018802d005e02dc05c81bd0166023c005800f001200340158007034a04cc4d889db0122065c0cc809313a6277c15e82f70f921f543eb918313d20d2c1aa89e086971f644f38cd11a6e351431c83bf03c6277413586871aa50bde17b834b13c20c7c30b856913c614644f789e486970d2c27481c10b9215bc31481870bda278c07e89d706e60ec414e8087077e10cc7bf863303c50af607a89d5057a1f243ea87d7230646bc4f442bd93aa276c27481c105ee0af44f0831f0aa6183c30b85690aea278c4f4851905f61c544f2835f0b6216bc4f589dd088613344d0848507ce0d4e350862c863f278427482f3063e279428c89e2857b276c2b782bc85ef1f3c17b89e8863f13a40e085ed07ca18a4218842b0b9a18c41eb42f789d21f2c3e889ed13ce1b4c15191d6857b276c27481c101ea172431485ed13c603f44eb8373057a0ec414e85c9038247540438186857b17244ed832b069e0d4c4e89183239e47544ee41a591a605d407a8031005a02dc0de800b001a00ac09981a5137a02440cb89fd057a0d2c16142bd853e07045098a1d057a0ec43e487d50fae292c8d78a48857b0d141a98a4b0f9a47848ee41a5800e00ac0068009001e002c05c80b7005a00c40ba88d30266070407a81bd057a0d2c0d2819703320bdc2a986170c4215a42ba856f063e0a7c1d8837b06da0dcc2aa83631456299451c88ef1b5e27bc530436386f60dcc50d89ef08c10c7e04881bd140a282c50187cf0a3227bc50342f7812606640cb80f5037a02cc047831f05ee1f243ea87d706c61f944fb8a5914b629441aac55d06a91f964fd87d70fa61cfc3f28a2b14ca23bc6ae47e58f92186c44484608aab28a407e8a5e86c70e6c6688d4523223eb217bc29f0696070407a83b106f60db41b991b914360d8c4fb8a5d146e289c52c872105ee2b8c528855d1b5e29542e185e50c5213bc27a8a4f14ae16bc30588d911b623743fe87f30fea24dc45f891b119a1f9423243638696070414f83b106f60db41b991b91436268c27482f306c611845158a6314ca28e452f8a610aba23bc6d7446181fa28a428c8a2c86c70d2c0e085c9030603840b2431f8332024407a81bd011e2bfc2e88a0510fa280c2aa831f0f921f543eb8a0d14160d5638885b10c16476c28f431f89d20bcc50385190f9e46e450541a5837a02cc047887313fe27ec4dc81a5138227dc4e2918113961c8c23089b9138a272c39187cf09d20a7c1a581c107620bcc1bd89c70e7e146418f89c2834b27ec4dc829f06aa1f243e987d50fae1f644e789cd139627242ef836305ee) (ReplayFast.packedGroup 6 0x28cc18087d9184e126c60586550ac2138423086250c360eb41d1848f04da0ecc0e381d108122dec45882990432220e3fd886e82f31f4c3eb8c2b0a5e28cc18087d9184e126c60586550ac2138423087d5185a1f24312861b1cfe1d4c343891f18221fdc45686e5081205e41d9848e8dcb1f4c2978a330936302c01580351106260a297c4610a5e1f94310861b075e0ea4292813722be156606f80048a5f1f943e987d9184e1f5c615849b1816195423087d5185a188430d83af07520e8c5db86891cd239fc3898bed0a4a0b2409d86310042147e11781e282f301743e987d9184e1f5c615849b181619542b084e10f920c043a9891b0fea05e40dd881d156a01d44c1829b018905e602e87d30fb2309c3eb8c2b0936302c32a85610faa30b43e488cd02f21a1c4c180791821126e23087d30fae30ac3ec8c270faa30b428f8c110d0e126c60d87111cfd126e312849b005618842ac84310ca614bc1d987d30fb2309c28f8c1109ba1f5461686870b6a1f5c61587c907520e8c44a805d08ca22fc46087f30fee240c49886eb07120a5414c879d176e2dec38991ad17d9156629783c5076611843e987d9184e1f54616851f18221a1c64a84dd0b6a126c01587d718561f241d683a9081e39a432b8b7b047a08ec3278205112a017423286e5117e1fcc46d860b0ab2098404345598fa618941d783ad01b202940508558912b1f4c28f8c11093600ac31283af075a036c4dc89828a5f126c01586210c4a10ac3e987d9184e1f54616851f18221a1c23083af0752354c09d8a33024235d406f85490231147e310861b23aa1f4c3ec8c270a3e2dec24d802b0faa30b431083af075214bc3448895176d222603f80048a5f1f543e98c2d0fae30ac60d871108c239fa28fc4610a3e14bc73f47f981ba0012297c7d30fae30ac3ea8c2d0c42186c38891d51835147e24d802b08c21f4c3ec8c270faa30b431286210c361a2449b8bb71106260c28f848f086601740408653156a14bc2928c1a8dcb126c01587d30fae30ac31083af0752159444441798faa1f4c616833f0b721f6461384e5053606f43eb8c2b0f920ebc0bc452f8faa1f4c616833f0b721f6461384e5053606f43eb8c2b0f920ebc388855d02f31d4c48c891b0fe61fd4423881d11ba05e4060860b027a064c04780311641147e3e987d9184e1f546168689176e24dc24d802b0fae30ac3e486210c360ebc1d483a307660efc60d87110aba16c429786530ea624643f988c90a3e04ec51980e711a514be3ea87d3185a0efc60d87d718561c443ec8c27093600ac3128621075a0ea4218823b0c9e081473886e105023a1a24dc4610fa61f5c61587d9184e1f5461683ad07521b94329865716f6126c65e823d0d122edc0e88bed0e26331224dc7d30fb2309c3eb8c2b0dca195c5bd865308c21f5461687c912562684028804f1466260c0dd856509ca23bc60885b50d0e26e402e80c51036207440f88210fe61fd43fb87f9117e20dc46f890b08ca118c095860b0dce0ecc24d8c1921ae308439f852f1d0126e63e987d9184e1f54616868708c233b40308519156923be3e987d9184e1f5c61586e50cae2dec027898300a228cc02489a112561184312861b11de123c1df87e491df1f4c3ec8c2709ca1f5c61585650376186c1d783a300ba031440d881d103e1fcc3fa87f7108e20dc44688df0256066c4178ab4833703d43ea87d3185a1f2430983af073616e419f860b02f20e440cd813d035e2c82372c9370dca23bc3fe49378fa61f5c6158621075e0ea418089a111111b963e987d71856306c3ea8c2d0e2233143e987d71856306c2ae87d5185a1c443e4875312361fd440e87d9184e1b943438c110d122edc23086250c3624ac2a9848f084a39c22a9c05d00f2260c0de85528dcb11843e987d718561f6461387d5185a1f2465e8e690836109449586e5120a1fd448d89a1126e306c388855d0ea526d61f089b38776268e881889e93430bfc1808b7b00a228ca49bc461197a39a421287fc8dcb11843e987d9184e1f24312861b0c261bac37284dd09ae13943598c111832260c24780c709a524ae14c829b16f6013c4c148ef88c21f4c3ec8c270faa30b41df8c110d0e32f42128e688ffb188430d85248aa7139406244618fa61f5c61587d5185a0ea41d187fd08c218dc31785531ce1238614d84e50dd50ce619c879c91a72ad40408186919b0cfc2dc87530f3a226e48c87ff925a24aa230c7d90faa1aa435587fd0d0a1f4c3eb8c2b184e30b43e4861b075e0e8c3ff8b7b05fe0a6444d88cd0ea6246448d87f30fea24ac48286eb0c0213943ce8983067e01e423048cd8fb21f5435487d30fae30ac310861b0aba158460d91d51815226e3ea87d30fae30ac3828c2c912b220c4c18033111304ec51948838c4a0ebc1d6807901b521f68ac81f090e7216442dc8d711351ffe3e987d90faa1aac1d488730ffd1fc600d885b0fe20ef2439c7d30fae30ac3ea855518591ffe8d38bec8ffb1f4c3eb8c2b0faa30b43ec8c270cae2dec1d487ff0d56469c3fe47ff8fa61f5c61587d5185a0ea41d1863705821ff62aa8bec8fcb1f543e98c2d0fae30ac60d87111c2d1f763fd883c8f73012400246a19aba1d1c6a745d187460ea416145a587520e8c16045599832178459045558e26385a2a9c71305822fb228cc61b075e)))) (q (q (ReplayFast.packedGroup 6 0x13744cd8c6501ae013c026807900ee01745d88a69177a2b8417f833b126e039c52c44d78096126c4f687d50fa61f241d786250c42184c1d68d190852390c41e86e30dd2139426b84dd133631cc63280d708e21332371c04b1ce2126c01587d50fa61f5c64383a90746241c4868909112621bc3718a6900a22ec417f8219038e22b66a782c905722ffa371c839123e324c72187d50fa61f5c64387c90c42184c18085650ea204ac38c853101ea292224dc9ed0faa1f4c14c829b1762013c4cd404b80561f543e987d7190e27b43e48c5d09c2158424d8a690dc639c468c8e431a9e206c20488af11c6242c41e86e921b20a6c5d8804b133520f63ea87d30c4a184c35984a309a631ca40dc7d50fa6188430d83b30a2e2962371c7d30faa126c53487d7190e31742b089ed09c21f643e483a9074614bc115822f00960b244cd8bff05360bec25086b30c7a1ba433c89070c622424295881a8943189430983ad0736295a24dc49b01ea1f543e987d7190e31742b089ed09c200ac3ec87c903760c04095883b107a238c449892111621d4c20483b3094214bc117852b8faa1f4c3eb8c870c42186c1d483a3059214945ff871518e912863ea87d30fae321c3e4830118ba1584015849b01ea06ec095883b11c624843a889ed09c220f444988b1080e239448583af0c4a184c1cd8d19115a182c48d84a10a562d6c6398c7b022206c426684d30b3a1acc22586e30d0a458a48dcd190faa1f4c31286130bc217640c98c7318fe36542ce84cc915b27b43ea87d318ba138401587d7190e158407a81bb060204ac41e8893116210241d987c91076238c49087530c42186c2888a5889371f543e98c5d00560ebc309839b03662d6c4ef8a69093639c468c88ad1ae1126e3e987d513be29a462e802b0fb21f5c297822f14b61f543e987d7190e0c044f687c90c42186c1d483a305922ffc48d849b1ab20ecc0748a5894b71f4c3ea89df14d2184c1cd83af03662d6c62e802b0aa6358c4568d0492371f543e9861307360ebc0d98b5b057234c467e88ad833206dc3ea87d30fae321c2b089ed0caa13843e486210c36184c18080f918f6154438c87511236247c490891d1212238c46e88ad1076182c204812d0a2a0ecc52cc52518e9295e269828f0faa1f4c63989ed17ce1ae43ea87d318e61f645f386db012a348252ac8e31041294614d84e50181293e0d9819916b529262a88c7a94871f5c3e9863f0e75260e3ea87d307520e6c4c14895912a2ec251fc45f091e319251cc2ff06022ec40288a688937138432a85610935260e1748983185926864d08c5c946f09fc05848718a92045a346c7d90faa1a344384a3193da1f543e9868900be2b82510c02108220f4a4c1c7d50fa6260c5108c7a909b238c4264a2d87ea0fbc320843294531f643eb86410cf528962088058944303ec6c04a0d941a2b7c5648145151128365068b350282311250fcce91b2a05a46a74a1d877e123a50dc0df21cd14ce29986ea941b050c09f8b569417104402a468d8d5e1a3467642f185e209b2504ca0503f9281e0108524940b0ea41cd82e50c9a0ba244dc33f0b721e6444d874e9407166c19449ff8c6627ee31f862c93ef18e41eb49f58c720f524f8ca3d13e127ce0dd85b901ca274a4f8c61b075e0e8c0c146a18d423562435c90910d524de0dd893693df151c1744837923a20da4ecc9d91c99222e4458390829f186c1d783a3029e060a4f6c3a907460b0c3ec87d317fa1f543e987d9190a1f5c2aa8c8293d706ec09680c513d320dc48e881c93cb18cc33c4881927222024f0c621075e0ea400e813a93bf0ebc1d48621026d2776471883a93b333141ff8e34934319644d049d3867e05ea19cc7130671270e17d875293731f643e989b90caa270a4dcc7d90fa626e462c48958cae22524e8c9cb11b1273e30589cd906e247446e47f78fee207a4e5c939109d24de09687e502f51a363ec87d50fa61a3449b8c849387196c5d549b98cae2e424d0c0371971260e3eb87d50fa6321c3918c7a926f1a2c5de468d8fb21f4c343868d177524ae1d483a307360ba40fa80dd11df0ca412448d3884a0f4a464c3bd10e721cc0e648bf84fe08023fdc7fb104522560198cb890e31f4c3eb8c630faa31943828e16908f382c6e6878b18be388a40dc91f0ea51fd614386d68fe70ee443981ca8fcb211c49688348dcb195c73846838fee241a340c01d04d9154e3ec87d71ce23704117852f8d0618ac340449b8ea6102448f8909115911861d683a9046a08ec0edc01f000905e63ec87d70faa1f4c3e486210c3630b46138c2b0936302c27085610caa1f940bc8bb7052a1a2437589050fea22ac0ed833d8aa610220edc1db00ba1f4c2978a330936302c31283af075a00ac01a80db1305076e3e987d9184e126c60584e10fae30ac32a87d5185a05e45db86890f920a5437589030fe621c42308e7f0e262fb419e83a90746095c0cdc1c7059105e63e987d9184e1f5c615849b1816195423087d5185a0ea41d181790e262fb40cd8c110d0e39a416487d90fae076c0e886828aa70ecc292419b8fa61f5c615852f14660c040dd849b181615843ec8c2709c21b9444a805d010201e455a89830536154c40d881d103e1fcc3fa87f7108e20dc44688df033604aa44ac6e50fa61f5c61587d5185a05e43898bed0a5e) (ReplayFast.packedGroup 6 0x224c47284fd09fe31ec63f85a902e904e61e883d50c6a122a026c04d13da1f543e987d7190e317432a8e0680fb09fc124404d882201f4013800501c21f543e983af0c42186c1d483a3027616940c182c3009a29a203ec7d50fa61f5c64389ed075a0ea411e8bb10cae144a025c07d009604e428c841b081e13863ea87d3075e188430d83a907460b2409d852b0a4a2ffc53484e11ab1146609c807d00961f543e987d7190e27b4310861b075a0ea41d182c90a262ffc32b8bb1047a10440288d410a4a29a4270c0e918e904e603e87d50fa61f5c64389ed18ba195409c84e10a2739c46db87d50fa60ea41d188ac89c327b43ea87d318ba13843eb8c870ac2012c1ec8655080e22bc471892100fa1f643e483a90746190433c8631059214ac4e18bfe82731f543e98c5d00fa012c1d786250c420eb41d4802b01b2266c01a803714d22ec409c823d0c820bfe2a483f282e718dc89c408d85fe086203ec1c700961f543e987d7190e27b43ec83af0c4a0eb41d483a300fa266c06c80d7003e05cc62e86550aa6144c046864113c9144e31c83d300f2448a0b9c7d50fa61f5c64389ed0822106c027808d0dca2ec203ec04b0faa1f4c3eb8c8713da0ebc310861b074601f400f8173030e2b842898411083614940468c751ce2356467a80eb0cae017c5ff8bb103a22ef2289c7d50fa60e8c30d83af00fa007c0b9818715c227b405987d7190e18841d48c5d00aa015c32a8137045e1fe450f4173805627b4272829b037a012c1ec87d50fa61f5c643805d018a208c40f889312122394458883902e6317432a8561080d05ce015804b0faa1f4c3eb8c8713da1f241d786210c36184c1cd84110836149463a855d0a3202346928e711c6a195c2898bb10c16014453485590602293c095408d8faa1f4c3eb8c870a32206c7158747094238da03ec04b0faa1f4c3eb8c870c42186c1d483a300fa0174011817318ba02346ac85a5081e1494346cc750ccf1c5426b45a58faa1f4c3eb8c870a331a84250c64b220102363ea87d300ba05cc62e83af0752188409d8a690166012c3eb8c8713da186c4f88ae101ce31d4292840f011a22520b9c7d30faa0ebc1d48621027629a43eb8c8713da00d42508cc51036328a03ec7d30faa0ebc1d48621027629a40e3804b13da186c1d1818702e62b8407380e518ea2ffc292863900fa017c0308bbd18ca07441df8bb11452268203ec3b30faa1f4c3eb8c8713da0ea41cd8c9b094200cc62e8bb1077e3364346404b8faa1f4c1d786250c42186c1d683a90746012c06c899b00fa04ec0c38a6915c205cc07284d785862ffa0b9ccd1194602d467e407d80961f543e983af0c260e6c03e8b5b036606c40b987f8833311c4042407d8faa1f4c03e8ae100ba18941d683af009603644cd87d7190e27b431083a9027629a40b981990766128462e84310c62135c0198bb10cce023467e8d490122024c41e91471aaa438469d44d780961f4c3ea8625075a0ebc06c899b00fa2b840cc862113da1f5c643805d075204ec53483b309423174218863102e61f6464f8cb319460244049883d011a2f9c6398cc10da219ea250c56509ca0a6c0de8655006a03142048823112622c20ccc7d30faa0ebc1d48621027629a4312861b0856149462e8c75006a039c65141738faa1f4c3128621004a008c215852b13b2317203ec7d50fa605cc002802500fa01ec5248bbc82e70ebc30d83a301c2060a025c7d50fa61f5c64389ed075e1894310861b074600ac02586530caa195c62e8bb1093610a4028804f009229a44cd81bb0602159427284a1018a27ac4108823103e238c4498909111e239441c812b02e620bc046c7d50fa60ea41d18ae101ce039463a8bff077e0b240e8808c82e71f543e9861307360ebc07a81b316b61f2430d83a3199a061c0cb819915c20e440b9860a89431f4c3ea89ed0fae321c025865518ba195c5d8804f1336014453486250c42194c214849b00560ebc30d83a300ba135c10f84a10d6614640c38ae100be03945de81d117fd146602e89ed09ca1f543e987d7190e29a42b2830103761f24096883b11c6242c373851915c228c40308bbd18ca07441df8bff18ea1c546ac44d780ba27b43e987d50fae321c025865518ba195c5d8805114d235043ea87d3075e186c1d483a3030e0b24026cae101ca2ffa025c7d50fa61f5c643804b1472012c24d84d7084a1b8c3e987d5009a266c0de802b0b4a238c41080c3018a277c486889310de241c484891f0fae321c3e487fd176201441178a690aca14ac3a949df80ba27b43ea87d30f92189430d86e90dd620f43428a3f1c491ff6103805d0fb21f5c3ea87d30c4a186c1d683a3042e08640f481c7094218f433d862f091e09b46328063177916963e987d5009a266c02584d7084a1b8c24d802b0fae321c4f687c910da242c37486b3094207a41158bb105fe085a026c04b09ae109424d802b0faa1f4c3eb8c87075e18941d680d7009e013402e8bb114d20bfc0dd856513be1ff463a8a49177a01d457080e7123604b419b883b17fe238c2d2886d038e0862524c7d30faa31944f687d904961a2c3578e7f1c5e206c6a949df8faa1f4c3eb8c870aca0174310861b00f201dc5de8ae10676296448dc0e70b6624da371c02b0faa1f4c3eb8c8713da0ebc31286210c360eb4302860109ca)) (q (ReplayFast.packedGroup 6 0x193c32486250c260ea41d1839b16c609fc5ad8245049200141948a3105d206844cd80a900de132a518c0050c9a193c32486210c2607f451881d30aa2296c52e4041822e01040544b638a3a193444a8d2c96b714741d1839b04fe09240708328964301c41364aff93a2315432b8b888a3b2bfc5ad851c8ee71eb40bc89b91bb60b546b8404b8ee6012c5904b5b8c96241a590c7d502f21dcc3b58c228a3b147457fcc5f1b99298e47c88a294bb18ac3ec87d5075e189430d8613075a0e8c26580ad00e2036c1368021090e1aa251cc7d90fa61fe247cc91511f128160b48aae93c3439444b48b18b0e1102423c65b18d91476686851d120d01064f083af0c4a0eb4020476d82d2019a28ecdf70c7e19143eb87d30a3a038423088ad0eda1cfc7118a05108e3732429c7d90fae2972423ce0f0a4e038445684610c561f643ea8e07137228e45318853047e1aac70586e11162211c70b485393721f643eb824510a62972531c9b9048e214c5324a398fb2189430986bb14c607ac35b859d09962e5a502c9e51c0d1db607086450c4a184c39c8a0514b606842658a388a3b18fc3eb87d307460e6c194824904de147439f82cb140a037c00280071642381c3b68afe964337b4582c1f30fd700043f588648a3b18fc322854b1c1e37341cd8613075e06bc29383a30652091c3ec87d51c46381c28e8853160a312457f87690a0230fa582c7d90faa012c3b58c7d0a02118445688b090a7092c35a86e107c6382c44f817304d224946d58cdf10a6083c580c013039514767038d8d048e18ac3ec87d50fa60eb41d483a313da1b8470586a902e6147411a8a0d137214044564aff8fae11844568b7d14ca196432b8c3295c705a40a84ae182b602c256fce4915933a242988d7894630ebc31283ad034204540028a3101512ad635b8c6c93431f643e989a117a92a666098a898e4231a24e8c7d913a128a65148dcc94d326e47034a6593721f643eb88b10ed62df4623865b186122c63ec87d70faa22c2531c7d90faa07ac35b8ba90ed22e8a4e8cb9d18ee314a4dcc7d70fa627b44dc89d10cb2316a530c6570cb22f3a52fc12113b529765f18b630cb62f32037c59d00dd296e2ce850a94b316742264a578fae1f4c4f68c790cae2e82527c53114930f8c51fc0011142249c3ef4a39875e18941d68117000a02ac518c9e10083010406d49e58fb21f5c4f29143180e195c6044a29a1fa387a4f8c8951cf127963ec87d716ee2de432a8b7093bf30745ba8657183d27665cb8b990caa2e1a4e8c7d70fa626e45d7442f8fae1f4c21749cd912a3a4a4e1c7d90fae2f645eb86551795268663586b718cd10be21789a10e421c7c5e249a18fa61f5c21781790e462f824cdc1a1016123de49388f6930745440f949798caa2e7a483c8951045234e29383e2916332045d4865b18ad22b631286210852451421848958e02387a3b9c7d502f230043b48c0280971dd43b7804a8edb1dcc3b6804a8ecf1d9c621486f8d6a25e40498b04909f189430986490c9e132a41ec2cb03e520ee1fe83b88d771aec35c89ec905f449c69448239d261bf4748482181260254581481f8fb21f4c5a48b450d6e2c0240dc3e707a51ff631587d90faa120c35447f99796314435b8c4c8f93218c4c347158316027c000911b10251ba60dc80e705fa04b2372c0350526017c4f546e3869e061a346c2a701ad199e35f843d117623f2217cbc7222e2f7a216c42d0c3e10ba2e8c4ef0b7e18a22d2c7d10dd113de27b80d68ac3171c3d241878382061a2aec33f0f35154e010863111a514ae31a83d28a3318d41eb45138c1a184424544e18ad217b4274862889af182c4e8819e893706e419d805f02f505d615c8f9882a300048a98146829f0c042b2860b139a04a2026c56d026d012e1d183a90c3618841d787d30faa0134292804b02ea31d40c3849b15c1012e270804b011e1f543e989ed075e186c1d185130056031c002899b09ae06f414d84e501862b8440c818302a2053c0a98939027a312c5ad8c7f109e0d6c2ec819c8a270ea41d187d30faa1884026861b0a4a31d43eb8c870cce1f4c3ea83af0752188409d8a69009a186c2928c7509c20e8c6628d5901ce04845708d7d0ff2060a270c04d003a008c27044d7809a1f543e986210c360ea41d1852518ea05d424dc0eb09ad05d63ea87d30c42013430d852518ea1f5c64383a90746199c6ac404d809a1f543e987d7190e0ebc31286210c360eb41d483a300420094013818701b60b2409d8ae113362ffc53480e51ab2328c38a803518ea0f1462e404d809a0012027c31f03e1013624d804d0faa1f4c3eb8c87075e18841d483a3009e3564212813b14d205d4346449b809a1f543e983af0c420ea40278425027629a40ba8c7501ce27c4570417589fa037c5218982809f013431887d50fa61f643eb83af0c420ea41ea86790c7e13f406f8983026e29a2026c04b011e1f543e987d7190e27b4312862107520e8c026817518ea157428986550cae31745d88431009e0144015849b133629a40de84e501860c0440f8909107204b407484d68a271f4c3ea817518ea1f5c6438e710e2a17445ff417582ea381a26ec027000905d6026804b011e1f543e987d7190e27b431286210caa195c62e8bb108620efc1e2804f0056126c6328005133613740de80c31046) (q (ReplayFast.packedGroup 6 0x8d411d801f147a18f41d682bd075208d411d801f000a18f4322896b01ba26041cd83a905ce0eb415e823500de023c31086130746037c5148551009611245bc8329048e09845c089cd0fae217c0bc83a3075e186c0c186a10e3e287c557404b8c26191431080df0aa228a431e896b01ba26043ec87d30db60e6c1d482e7075a0af411a806f0c36261c62f838b0b46091c02584611d25261e6e984991bad11860bc806f011e1f543e983af0c4a186c30983ad047e09843c080d70b461a840258e7881bb0af4037808f01ba11824c0c3ad057a0ea411a823b003e00141cd83a905ce0ebc310861301be28a42a881371636289c60980f90ffa36024b5c63d057a01bc04786250c260e8c1cd84cd0da22de4124832901c21182456c3af011e00c440f87fd1b3e062c6c0486f90de02444c38655132521be5a28655166d213e6f482711d1120be5a48091132d204e5a3809113291c9e00281d3140e08ca350c3a3075e186c0c187d70e4e217c3a3871f0d42366c5028cf48e4f1c843938b4f012626623fec7d70fa61ff488a81788ffb1c7c3938c168d770ebc31283ad01b2007406b42bd857a1aec3b9c6431c0d1aee15e864f0c261894037808f0c92134c32686bb04de1dcc7288e890946196c1fb842f07be037c07088a31b02367c48a818b1026027a3b9c2bd0d7607ec32786130c4a01bc047864909a61f5c1d783a307361ff44dc865b13ca14743938721089211345bc8a59105e0ca40188501048e00145c08b630ee6213c72487ad1ca9213e25190de8ffb0af435d81fb0c9e184c312806f011e1924269864d0c8618ac1d78621075a0ea41d18429086210bc01080df026e0b0c02981e501ae1ff4427851d10a711c4224484f8c2618842a887d70aaa214c4278a5715122742429ce490dc23912427cac90a621b846ba46bb857a1aec21780df14111aee1d7806f011e0af432786130c4a1924269865b0a3a296401884490fb209144298b81012a025c4b589610cb22562217c64f0c8622b215ecdcd00de023c1cd83ad085e0a3c32286bb18be01bc047839b075a10bc14786450c7a27c4037808f07360eb4217828f0c8a0ea41738c5f0c8e18f436887d70faa0ebc1d182bd14d2196c4f287211c4637dc24c8dff089229641948031048e29945c087730cb2213c5c142bd80de023c1cd83ad085e0a3c323863d0c4a1884214843100420af4002485f963e024c4c042bd8c4201bc047839b075a10bc14786470c7a18942148431004219141d482e70d661b4413787d90fae1f541d786130746037c0708551145204dc19489d102f2014c123871f1702305c6128c2908920af43438c0e8ee72cf4049898e8cb71f644ec87730cb6195c62647738fb21f5c6368659189d10be037808f0fb21f5c3e983af048a10bc3b986470c82192c6f48e751d1209c442983e716b6127c732844914b22e04018886f15fd1dce217806f011e1894309877310be37a4322863f09a625e45ad8dda90bf1dcc217824900de023c3ec87d70faa1f4c312861318be0e2c0708a9909a6296428e8bdd16b62f6c42f863f0a5e39447498e6507ee1da48ab485f80de147462f87d70fa619447218e6d1cf239643b48441116a249c450885f07c644cc29382cb0e7d2a6631e86451cea22b442947738ee6373252ec21103e11dce2178b7b0c8a1aee62f89cc885f1aec52e8641153210bc3b983e918be214c6ed4a998e322d7a3b9c6410c8e10bc1f4854910a639b43b98e7894bb373435d8719049201bc04786250c260ea41cd82e70716038452e863d09a6266c52c851c94bb22b44298e0693372f0c3eb87d317ba1c845ec46bb8d76266c6e64a398faa1f4c1d1839b06521dfc5bc857d0882375a4cdc63d00de317c13887011d19211e312861b02e6098424746bb8e320924037808f075e0ea41cd899b0c8e0b9c5be8de31bb61aec51c8a99108e0c9c1f480311b12207c0c58d6701be047251cc3e7147229725bec64716f701bc1388e0e93371c64124806f011e1f643e986250c26194436d84cd133637325bcc7d50fa62dde2cd877e93371c641cd83a905ce317c1c580e10b3a22b45348e070fb21f5c3ea89e503d61c845d68ba713361da47114b678e0237b25b2c01b07792d8e315913f22bd2d7e1d4839b05cd2d6e3ec87d716c22f6432b8bd695ff27b45f2865716cd2a663eb87d30d7609c46ed8de91bda1eb44f68c710cae2e6a51cc3a90736376c6f489b90e4e2a6206ec3af0c260e6c0d880dd0365211e51c87d90fae211c4dc4a9985ce279252ec06f011e193c1cd83ad0c8e0a3c325864107520f9c1f5882f1bb639b473a827105ce10ba518c64d0c92190c3ec87d70fa6319c6358c6913423a2473687210cae304c0fc8b948aab0ea41d182bf0fb21f5c3ea8c6d18de15545f8484793b2211c4e149df953231aa023c0470479214e3eb8852908f1adc42349d98fb21f5c4ec49d18fb21f5c4ef49799ba6128c6f1451d92f21474724485390a629845b2865516bd266e5d28655171520be3eb882f15fd25e624f84a31c7d213e3b58bac905f1f5c4e88c7712f1147624c8e5e80df1474326882f0fa61f54037877f0a3a193c32483af0c4a0eb413f8245133600142cd884f14ba02b400f826101b5266e28e827f00de1f4c3ea8781064e1dfc1d786130736166c06f884f035e02c2037c51d0c9a) (ReplayFast.packedGroup 6 0x21e2419c8e3115d20be47188508f4b22143d24829910a20a2406c885101920164428804904f235c419480b91ae202a401c8d71005208e48488c6903f24244604817921221d2409c91d119d202648e88ca9003247445547c7925a1f1a3e9c9390fa51ff647d88428fdf23ec41347e7922a23c23efc91510111f6e49388e88fb3249c40045bb924a16ea3eac92511cd1c0e48987028fa7243c38147c792221c0a305c8e50c151f1646f860a8f87237430547b991b6182a3d4c8d90c1516ee46a85ba8723223c1c847a7911a0e42000c7db00011e963f780008dc71f7c000419d836e0672061c1bd0185067e0db819e80f701ec37145618faa15823d1c7d710fd1a360e2868c89ef071427b4199804a0662026c1c300991e8601389f48ee706f452847638fa22382099c56f02651d862778f8c8ebf008c8b3475d8616469a06dc1c501b503560e280d481b3071406c41838382060a06bc1c501ad06060e0818082ff07040bf41b3837e06ca0d7c1bf035d1be63ec86f88def1f6437b46f58fb21bd2379c7d90de504ee0e1813a826b070c09a4137838604da3adc7d50f511c9e3eb87628d6f1f4c3e3465b8fae1d82312c7d70ebd18863eb875c8c371f5c3ad41ad837e06b20d8c1bf0361184e3e987c48aab1f4c3e1451d8faa1e9a26ac7d50f49133e3ea87a2875f1f543d043a9923a21a21cdc3910c16479444842f1910e0e4215ec39111262242089c647098e0fd2025c0c7010d010626a8611099d00c66fb804b0fa6044c3ea877f0b36010401883a90c4a0af430984cb224a0e6c521854b075e0bc419381af146e15f4293865a87530af470743a389461c52089d0e9120e0104018862d0c661f4c3ea877f0b36189415e8613099618bc2be8c5f1b9a0ea406f83a321d6044c2aa89271142234c06f8041006218b431886210c360eb6292850687470eb41d1827f000a091459080ac8753241c62f87d30faa1dfc2cd8dcd0062189415e8613099618841d4839b0aa20ba435d851d02261ee470f451d8c2618942698e891a4214743dc46a188e209b21c5d0ed10a901066fb80410fae1f4c018873b0a96149c15e87d5075e1894309839b00960bc43bf912506320c9c2be859b035e132c51b838b0cb7044c1f188a1124e155645a84411bfd0e2e6bc8d971a4214740c583e3029a2284493883e8097388c37f8e16808f2b8422640418faa1f4c0238b77008e225435082bd0c4a188430983ad07520e8c1cd8e931d1a39e46f6804106520924123827f09a634b422484a30ee610a471d88470e4e3714293801b1491011e44a86a1057a00c43ea87d3075e189431086130736132c6e687fd0fce044c411862d0efe167c0d88e1f0096154428080471c0e00c431686250c4200141c581f50cb60f1c214438b80620804018862d075a0ea4002838b03b208f402489c30d6e1552023c031075a0ea41018115008e0012025c3a907361ee417480df0a0e012c70387278f721f643eb865b0e4e07d44d089c30e3e2ad23f3c0310fce18b23fec2bd21d51f9e01883ad07520e6c13f86bb016202b4122820105d2043c0ea8005008608f23dcc7fd0fae1f4c4ef477380620eb41d1846f08e245b4136404783b2011a393c7d70fa627b4638865518a10e2e3eb87d30c4a18844f68c710cae19545cd838b18a1068613482468227147424b8d1480830af401886250c260eb41d4839b01c22964269827f0d7601041228201000a0ba408981d3047a010c054404180620ea41cd827f0d760804174892b0342010400247218fce000235dc27f04091a86018912e88c326cc1ef442f80360eea1c5c7b908610bc63ea87d30f010af601890e1224a18943e980310fb21b5430986d7050e133487082bd1bd21f543e98b7716cd0af662f890683f3235c40b4179803623220b9c0150e2901be29883e28097189431083c3085100c601883a90c9e0af41d68641047608d400f800501c20e6c037808f0c8e0a3c124838b1b9900c6309862500de023c025864909a60af40fb86430c56186c1d683a907460914124803101c2296400281d3047a008400e848705e100c6309862500de023c025864909a60af40fb87d90fae1f543e983af07460e6c018877306521dfc5bc851d02e6001421786bb138621bc40941738c261894037808f0096192426982bd03f207dc32680df0a0228c44568ade81bb038452d404b80de023c3128613075a0e6c02584d3051e092406e851d12f229641c540dd80de023c1cd83ad00960a3c12482450c26189426982bd0c42186c1d480dd02e6038452c83271bee11840bc815b0e4e1422230c63f00de023c1cd83ad051e0af410387d50fa6213c6f48e651d262f745ed81ef0ed2219c2208885117905e6037839b075218fc173808f075a0a3c15e82070fb21f5c3e983af0c4a266c3fe83e3114e235c4328179045e0364230417987360ea431f82e700de023c1d6828f13360af410387d90fae1f4c119817908c320bc4098721182a07c46f14179857a010c002417387360ea406e863f05ce01bc04783ad00960a3c12486130c4a134c1c58dd31bd228e43fe910c81bb01bc047839b075a012c1478249048a184c31284d3057a0ebc1d4823501ba05cc13081d103a6035c0bc8a3d071505e6047839b075a0a3c3ec8de31bb6377c6f3881f0dc22f04048899280970af41d683a90c7a))))) (q (q (q (ReplayFast.packedGroup 6 0x60a640c0db05420912397c309140a1c9c39791a898ff1cc450242958d120a5263ec0df0a96141a63dc313230131e6416825485f70bec389874e852b0a543734c778bde0ddc39b855498eb09241228343054e09b2639c46f089115e62bc8315027531c615780da98df15e409b47e58fca04a25b6c5790e4d2a2e4ea8b6d01ce2a2a636c28117cd26ce24189b298d709141b6824698d318f437686d898cf16fc2e2850898cb022c04282a701b12dee37686ac9157452c8e1809f11560412018c03116f529460188a50922700c44894a31806228c24e1c0311385174601885d089c300c42704629806246621d8c0310c510b1e01883b0858b0b1c1ce82c498c71be437982a318c309741224c5f920e0eea62ec44f18b712442244c59988e2d5262bc141158d21ce43983ba98ab12ec2264a0f8bc60da45074c5386d21eda4d6ca7f01ee26b24d2ca7301f22692628cacf167e04fc61a4af781c2167c0af4af394da2bdc0a18af2989f031c02a4bf5864e091a5d9cbb317e9313600e8a3c809f14c416a804e98972b945ba80f913ad31262a782e6988f310c09f8adc97671a245d94c45a2de22ca025c01d009530de00b8c0e9867006c1dc4c31a39a1f0a616c7e70d2530ae0fc809e985316742254c2796562c5c07d89ba966b1da459a466f80a619bc02a4c258f2e0e6a611c4991843442c21e4c1f84c2008c0f14c1d8e361ed260dc7190f6930663f48367127e1ed260bc01f043e0162608c01f1821305610781ee9823087c0f14c0f857207323f9c01b0fe512861348486806344ac2508030981745640f74c09a2aa23b25edcbdb0dcd301e0c5809e9807081c8894bff85d2080a5fec20f03e12fb613881ee97cf09a41224be5821e06ba5f1c7ff0f712f86193824894730ecc00d8a3897bf1fac0f84bdd80121fb25edc68312792f6610f820097ab216438781ce97a711dc2244bd187fa0ee44d1c9a307bd1ebe31b862c8e9b0a6c272833f0b7206e4499890b0f361e7437386eb0e9a1ebc1c84bcf8da61ada5e6c5bd0b452f2e01383d2978f0a8c37b4bc586f206c2028c051062204ea5e0c56f0ace0fb25dec59f01c214225ddca3f07bd2ede15080da915b09bc4564bb1892e10f25d7c11f00b12eb61fb83f2975735c46b783b0974b1ffc4fc4ba388ae0ef421f8ba18a1a15f42844b9f8596080a5cec169173701b43ef87e29733037c7ec4b978a4e2e562868506971718f43164b878a1a140a5c1c59f01c2142a474c24b11d12e0639087fd02912df60d780b096f70d2414e83b096f3191c1f84a078f0e1e042e08a068f830a2c3e04b778e8e198a5b3c4f114cd2d8e30e862703820714242808496bf117422b8f1496b7117422b8f0a969f15cc09b4b4985521bda59bc643166d2d1e7a183ff1d3d2cf627583f0966f088410045898b121eda57fc40511992b86185823a8d1b13cc3464adf80460012564c52707e52ad622783d68d1710f434586be953318ac1f84a898c820fc2534c01d000929963f081fc924f10944934a518a920bdc1f984e914a1296e286850894af003c3f14a5187e6142c20b89c294871f8c4cc88b713b128e651c800f00163dfa51cceb500323a82518c5090a0e14dc4e14a29896224b2512d0f70395287e3c3877f068e1d6a504c5a70779281e1a6875a940b0c243124879893221e2177c5090a06000c29383d507ee0f82175c2ef072a0baa43cc87907bd27d600c8f7c93e309bc0f949ed8f121eac3bf49e58a1a277e48383bc93b30fdc44249d38afa2746293850a9337266c28449cd846a014a4e1c58d0b2a18a24dcc0171f2526ce01283d293431e143ad83930d6d266e00183d69333241c1dc499780161c824cac4eb0ded264e3708660931f008402b4987877201ac406889c93030fd41f9849107ee444421e497985aa07ca4b5c02108220f5249cc301073524b620583f09257190420783f0915f083445749278042462248ac6411229249600687ec923b20bc1c8491b8922062405849198afa110248ac40f07e5244e318802523120f4c2b385c50c5124462b58624921f18c43164909a20a10f2483d103000123ee00887ec91e31e2434748e9840e078a473c21f03bd239624c910d0879238e090800b11c3040c8b2872091bf002c3d248dd860a0ba246dc63910fd236627980d891af24643ff879891ab12041eb48cf80161fb2466c457001e0ee2465c0b500d5231e27588c6910b22141f848c7855a299a460c215115f00340e548ad85960812455c527114f12441fa48a186a21d6a44dc20700b1225628683d0912702d400487e30fbe01aa448c26f0401223e34186e6911b1fa449f48878c72009c1eb4885892210f243fc02703cd21e621e83f7089e0f4a43ac6e321da0f82437c45d087921a624c83e290cf1b9c42fc6830f8902e60dc80b8834b06e40d246e589c61b92428c7cd1135053e0dd814e909f1f3446648478abe246a374c55f0dd1210e0108a248abb1f342ae43398f9e0ce23ebc1b913a506ae3eb81aa8ea71f3c3a947518f9e1d420bbc1b902ed05ee0dc817a8f6b1f2c3da47b78f961eda3d8c7cb0f611ece3e587b2817f06f405f474f8f9e1d3a062c1bd018903060de80c08dd71f44375412d837604b2094c1bb0251049e0dd8126825706ec09547998f9a1e623cec7cd0f391e6e3e6879a8dcf1f44373483f9126) (ReplayFast.packedGroup 6 0x5de31181c5038218740e18fad02ee254c4a4819701ce3fb20cbc1c502ee070c4a481c112a6337400e80231f5a000c00383a707420eac1cc8ca1191e350c52088090a3613ec0cb89890b66157c30281c5038625240e08953036a067458582fd04260cdc09487e5906e222a302c37f07021f940bd451b838a06fc4b081c112a6057c4c681411a65065e1d38cdd07420e641d5802314820074650800702ee3eb46a1851b041a464c10981c5037e25840e189490246000c4048c8f0382254c0da84fb131216cc585833702f621341c881970c0920260e281bf12c2070c4a48117131603e4697417799ba00745228ca102ee00cc1d083a700460eac1cc8a411f5a350c003819c8c0b334467d451b87420e9c1d58399148206760e281c100022664890844f1556072a0bbccdd148a3eb46a181c3038226a40df89bd02ee04fc51a819d000e071411f8089089e26620cec1c3037e26f40e280a913fa024467d4177838607044d48a451f5a001c0ce85b302ed067662f8d4282ef06fc0e0800319ba2914699815f0b3e008c1d383a10c3a070c0bb82c909aa284c38b8a4a82ef29140e181c1135205dc42587f71092202442289cb1a6606fc4de8003000e146c2fd860516d206741c180c096d306fc0e0815f0b3a352c2be81c3137a024c8ad4a9f867e1e62522ca9f1f5a337401181c3038226a4311861d16d203ac2928a44977f0d2c0004b69874e0e840e182c914252c2e0009121038a07044cc81cf089e2aae1258088953f3eb46f8800700063374011801d153e00cc6564a9f96160e9c0df81c10756070c4398a77151e08cc54f81f5022a2aac07b8d68953f07040df8a77038a02a454f80911a112c2e1d381c5037e07041d581c3195204840198d61022a2c2c53b8a8f046607d405490d9153d2c2e0e181bf195204846b0811500660e9c0e283ab01ca435c5b48b0b046607d40548bbf21b3024468150d7874e0e8415f487381ce03944394ff3837e070c57480f713b53fb6292898892fb07140e18b71144600cc4be4fad804a3372658c40507fa32c2185c30b0606080a7c9c4050e8e0eec73d86629f1b106c1f849679e56062c7ba494d92ce03dc4a64f0b8c5e2e2a775c4991491261e22c89869d27128c8984e91853613942d249e98602159409589e901853a360488365033d3a26182829f03ea08ea2fbc5f703653a1e2b7856707e53a063a1873d0a7a1c9a73fc60d0c32134273dc85b11d539e625d8448967b0f947058bcb0b8a1e8237dc6fb167a299a73ac64f197a0fd42b484329ce319343164e6d89821122734c56b0c350b7e16f82049ccb145c1dd80f11cbf20a444e4e5b8b9e060a72cc4eb0de5367e1018373060600c2615cc2b11f913de00f84f7061a0c1c6cf81e4982f098412344f780a613dc60b4e4d9c9a36ae6d5849f094642026d5d0930932421a473c8e7060636aa463c649118d3956123824904be0964728c27d058d39367a68f45092e3d1a724c64304420c241014e3b84c238ea722c4eb1982091412c826314cd390e13186370d5938fe18482c69c7709141238c6b1bb538de1308263091d38d62f4877d0aa938ce1bd8371049138be2ba85710f4138ae1b9919e979f0dec5e74e25804e18e46f44e23868e091a4fbc9f70891387e36a8e178dba0a8c5334e0f8bca0ec42b485670f41382e27085ed0f42159c1d849f7804e18e44fb844b179615bc2f385bd09d20ec2703c4491bff11341f883f51a9f17946a74df78dc21a4a6f3c2630c6e1ac26edc02304c2307c6ed8de703cd37b613782449bd3091c12281e303ce378c1a08de89bcf0d046f3490988b224241de4de986da379e14f82c6830f17340c34de383ce0c2c0f14ddf880a0ee26edc2610046307c18581e69baf02d401e4dd388921aac23486f89b9b007c10f8dbc9b8f192414682049b8b420c1ff90749b8317141d84dbd83c60d240f24db78442190c1014daf84be091a6d5cc11043e367e3158202891b139c2684489891a186424448e7803e239a6cdc75f0046022c0ef84f3043e03626cbc73d0e8615ac3934d958be6184a6c6c34501053626402889c8d4311bc3504d8187fe0ee25e7c5f3179d35f618881149af3089c0fe403f824200fa6bac5e71ae317b42854d6f84fe1924694cd2900f9359e2cd850a9ac709241a182449abb09d415682009ab30a041224d55845608026a9c6490db931de3be8c769a9f15a42e84d49893e11026a2c4870d59350618487269a77099c69bc323048d055613481a101120d140aa81829a6311b420683b09a5b193c1248d29840209141b5830519f934961248cfd048934862f881b29a3b1104408809e9a330a043248d0d1a2a0dbc0d98245040a080416c8cfc9a2b0a041244d0d8bea17dc36e4d05816602b267ec2a506860b1a67ac517077533c611086430cfd33b68cf81fc99d309641224cdf838a070c00f821f00a533660e281bf19a309fc0544ccd840e0fdc02d4a53892202aa4e2c1c5037e070c529894d01262712662c6ab0d5a0d342e584d4998313ac36582a30df132f632783f099731aac278c4f10df132ce14086490409328e27a86f2993f17c40d64c9b8ace32562f683b0992719143dd873a918f1b5c36e88c70401321e2cd844a82b70dbc2f5815b035d2c861538b208e47439487683e10e4607c2642c0c7003a012c0428c83869e)) (q (ReplayFast.packedGroup 6 0xa5c3f2812c8b0300ac21842d7837e0704540835b138e0ccc16b8adb060215942c087890f0916063e681c1038a255c0df8a81017a18540da862707560e6474185810aaa28342f187670ca6299c56c829b0dc216223b3c1bf03822a042f187cd038a255c0da876715b20a6c27282bd0736248c3ca87528ecf06fc0e08a810bc61f340e28957036a189c1d586f70d661edc49d893f1282473415e875305221e5455087e90d96136456945818f9a07040e28957017a06fc0da86270e3216043298751122e248c8e382bd05260a4414d8a9715422b645a486c90d661ecc50645818e3202f474187cd038207144ab81b50c4e0eac5338e7715b20a6c32b8689057a2a4454b892305f61d7455342d78f12271c31183a705ae1e0c39380bd1d0607040e28957037e160456c86870d12314454b8681199200d40198acd0cee2a42340c1c50c4e18740e185850cee10948b080528b0b07141d083ab0386016c02a822f0d0116060e081c512ae070c8b38671152214d602d803319910b5e3c4861507320b5c178c7850aa90b5e3c481bf03822a044e380bd03861cb43958ab1023603dc3c28d82817b18540df81c1074218741cc81c30eca14743b3855505ae1cb4395811b017a16044e382f1027e311c56b853515610bc60df81c3023618741d087650a3a2d5458e8b4d01f60bc22c0c1bf0386046c30e83a10eca14745968c43187a300429ac0fd05e335cc3c58d7a817b1d9430a83990aaa1c64309861d074214740df81b5038616042c2831b070a315c3e680bd02821e446138b2b0ab61f0c4098534817b1f340df81c3023607140da81c114ea25445548abf01ee0bd41b0855b0a6a35cc46891710f261f7417887a9017a04aa18dc1bf03821e3a16bc7670c3a0e843b2851d037e070416b831b0f1f05140a1876f150d0c6e3b286150732155438c8613038a07048bc831b0f1e1e440a0895109ca136456186c715751e3e1c28565060218741d087650a3a315c3e685850b0207140da81c10c4e0eac61887e90ca62484533874f0f1e0e6c4d3814112a20a6c56149a7838a06fc4af829b165d0c6e30e83a10eca147462b83850c2a0e6430986b30aaa1c644d3831aa2f306fc0e08b3102822b1262bc1bf0382315a4d3c1c503821e440a0836512a22a7427286c915851e460e281bf12be139426c8b2f0d8e2c9a1c2c1bf0382070c4d3814113750c6e1c18381070a16142c081bf036a070431383ab0aca30c43f486531242242c533874f0f161b9c597814115850b5e3b2861507321d9c30986b30aaa1c6430e83a10a3a07140df81b50c4e0eac0e182d714ce2a6c18d8b2d130a310c51d8c41187e1f3419f83010aca0a6c27287910ff61f7415e8191031a247e3b9816902510c6e0e281bf036a0c6c18e89c7027e2d4c5aa8969123e2d4254dc1c5036a07040e18ac115ba2b6c4ab89af15b20c6c18e891f8f9a0c042b2829b09ca0af43c8c923121a1d3c3c586e685af1d9430a83990ece155438c86130c3a0e8428e81bf0382194c8bc831b063a1e4416b888195b604fc5a942d7938e1c640e281b503821f3c18085650ea2245c48f892311021a0c15e91831862463409f85e10bba063c4ab8ad315ae0b5c14886d30e6e2a6a8c6c6b3038a06fc4b48e9105222d443648b02a3071acc0e281bf230604fc4b48e9109b22d443638b42a3071acc0e281c112ae3a4426c8ad90d8e2b4a3c8c61d07421d9428e81bf0382460456e878d0f2239f28c0c13f0b722d524e3c1bf0382070c4e3813f135d30c63e783010aca30c43a851798d6607140df81b50382070c596898518862b0451d8c410f9a16e418085650ea2247c49086831d2230fc3638c390bc213643f451678c4e0eac3398a668ecf06fc0e087671419458e06187f70f4d1d9e30e83a10eca14748af91590ecd247607b82f5123a067a8afc1bf03821dd43b58c58a2b306fc0e0876918af315c5995157838a07041d083ab04da0094042515388e20094429844b1cf218a41e9514f81be000c11586430406016433f830718dd451e2cd8c870a06171474383b0a287006407583bca27f0dec367828f0c9a1ada89cc29d04d944c62e18c82a25f06e40db8b80a25715cc09d51278026006c23251258be206ba187c30f0e4d446e15380daa22f11bc2255115850e0922888c35f1a9e2de2886c4ab089900be24f844121c222d4017914b0139347624f82711a39442e1f984e907e9440609a856d8ada15cc28150fd8896139c22650ef80420f42875c5bf091543a627586f8a1cf10441f94d81801e3602870c49f22b50a0e1418277058d235601288d4945b183c3088a2ca1bf092c18c8246a1b309243c38283050e1ada86bc40d07a9326e2738c670a16326c2844fed8a4246227d6cc730bce112a699c63f121d34be320840f0c6219f2647c003010931261288b0096d30e9c0df839903860454624811686c71eec1b14b0b80b62aae02a801f0469292e32482810db129160e281c3003a01524e0c1bf0386270407d8b40946b189c30e890f0c5a18bc2474a1384c609124fec1c5037e02aa4d4c623038a189c0e1805300b600842144953838a06fc14384c1015d25260e281bf097602aa438c3f700a921162cd8da10dfe3662404d1590395181610687f28a370ffc0bb4213994a08346b0419d837e070c06f8870832f375465a88af1b65) (q (ReplayFast.packedGroup 6 0x2b9c01982fd043109ce0df81c114ea0e8430e8a9f03db1d6c599411b874218743ad82f1038a070416b814112a209cc56184e5053606fc08d8a0d0f9607b42ec8385017a06d462b87830b563a0c74586890d0e1b8454a8ab91cee14d48bc83010aca0e6c3f4879712421d4a29ac1c5038225443408cc9006a00cc55b867715190bc60e281c105ae05044a882731586139414d81bf023628343e581ed0bb20e1405e8623074e06d41d0861d0d661edc49e893f0d06169432987870a3a315c2d587e90aca1c9c8bc4273837e070408d8a0d0f9607b40e282d7028225442ec8385017a189c1d581c30dee299c3598653122e1edc62b8783127624fc4a085ab1d064734139917922ce19c429a8a8c84e707140e08951036a0c042b287530fd21e5c26c82bd15760a443658a9c823707b40e281c105ae05044a885d9017a188c1d381bf036a189c1d5811b15861bdc44686c7122e2a7455d80af0bbe315c148809109b2346c69587cd0f76349c3128d2322f21d243a58c24823707b40e082d702820e1405e8623074e06fc0e182f1123e09cc8bc872d0e562aa408d80f71b061eec31242738d6607140e0814112a22a7404884e505361f442ec8385036a15942ef87e90f52182c43d890b13961fec13985a51d1a030c32b80f703e200b43f5491f8c2a0e6448f42f183da0b5c30a839905e2247e309888b8742187426bc75b0f090bc60e281c10282254427287d10bb20e140da86b30da62aec04985df05e245e4396872b15522afc07b855b09ad0bc62b282f08bbf07041d0861d0b561d6c56342f1838a07044a884e505361f4431181b50c4e1fa43d4860b121623143fd85a50952030c329865507b200ac2188ab683db07140e082d7028225441c280bd037e0e0c1b48191031a0d941b08a0d153a2aa4446872d158645e427289e9006600b43f68a8d10ca245c0fa81ed154e37ac3dd82f085af06fc0e082d7165a247c61f85df06d20d94506888d1791177e0e082d7158206fc59686270756247c61f86f7122e311c19f85b90d66070c51d85df18821594180888b038a261405e81b516a628342f187b7127e25043f482bd09b20a4461c86cb17912d4e31383ab0dee07144c281bf165a06d444686c7179230e414885e109b20e6a507c5e318a5235e46b8752923f070c16b8a3b0bbe310444581c1158207144c281bf165a06d41d0861d029e309a0cac19509ca0a6c1cd839102da05c452a89dd0ee6062c0944195853606520a7c29b0aca0c0419f814f032b06540c9818f072229544ee891e829f0cfc2dc84e505361594180839b0c1606440c687fb0ee605a40a745df91160b5c0e18a3b03822b040e28985037e2cb405e8623074e06d41d0861d0bbe0bf417a8b7f1802459c3968c3f141a13943ad862518f6311c38c8c2f0b72158c507488b85ae06fc59681c1074218743e68c268bbf0b5c61e8c310bbe070c51d81c1158207144c281bf165a02f431183a7036a0e8430e83ab072227e44458a5516221ffc1d48c2f16a62dfc019875b0e4e311c32986710b72157410c8c3f038e139434480c5177201741364b5385ae30f461885df16a530f60df8b2d03820da41b08a0d0e5a3002618c1c105ae2b040df8b2d0742187419f8c278eb6311a5a9c1c31476070456081c5130a188c0da8391162231ec6174b1193ba29542b187e48bbf07144c2829705362dfc8b38c3e85af02f40e281bf036a07044e382d7027e0cc44b485df0bf6181c2ad85630aca2d3459d8b530f261cac506886b15ba0af414b829b15de204c5a84add8c4606fc17e8c7b15dd21ae31183a7128220e63da87190c491cae31183a70e5618923c9c1bf03820d5c1ae8b1d0f1f1cb450645df837e0b5c09f81c512d20cc44e380bd074e06d40e083a10bbe2bbc019829705fa1e3c5068add16a21f44272876706ae2c743968b530cae1e4c4f580c501ca207458883a9033602323c9c2fd052e00cc0df81c107420eac02e805f02d22bcc096826d1072071c435808c8ecf0bf414b803307221d9c52a879295bb07140df8969036a189c1d586f70d8e22345a180af160613644108359191a458a3c7c9c705fa07140df813f12d20a5c0198331036a189c1d587cb06ba1d9c15e839102d2250452a80c50bfa13943db8b510d661bda2efc1bf05ae04fc0e28969138e02f40da81c1074218743c785df07020bd41808b1d16a6459c5a884e50e5a283456d87190e622d342ed87b5127e1fa43ad918095b7188c502472d8c461cb450245df85ae04fc0df80bd0382177c1ab835d163a283448b8b5515b60bc630a839905e12b6e0df87190e5a2d4c3828850954f18541cc88d0922f0e8430e875a91a31e14309488d8c4e0eac36486f68bbf0b5c09f878f038a06fc4b480bd036a07041d086270c3a0eac468829105362c0c5a886f710261acc36586c916762d0c506878709c6177c28e87b723022232468c2d7027e1e3c0e281bf12d20cc44e38623036a222c1c8883714aa1f9459d88d118f62d4a468c2d7027e06fc4e381c512d206d43c78331111620dc1c88a550fca2cec4098b51057a24d41d0861d0eb60b5c198813f017a06fc0e0918116aa15743cc87130d122c443ae8af29027189c1d5867514cd1f9601a84e30f6704b43c9c16901891e3e0df87d10f9e2d448b38b5285af07041d0861d05ae1d6c56e47678066) (ReplayFast.packedGroup 6 0x194c02787190f7614747418a870b561a243e18af3239a1c9c542865705f629ac3ae8a70809f194c02781c1037e070c4ce8623074e0e8430e865b150a0c0432a865714ee29ac1ee8295033716ac0cd429583da1acc0e081c5037e253c272829b0fa2070c4ce81b5074218743e187c5106e1fdc341812d018a1b9c00887e30fbe066c14a868700d90f7631183a70c4e0eac3a4404f838207140df894f09ca0a6c0e1899d0c460e9c31e86470c92191436786cd0cb629bc0578a7b150a02546938d111a2e341c32a86570e46013c371802d13d10be61ee811b03820b5c03f8145038a06fc0a1894f011a2a0c272829b0fa2070c4ce80bd0c460e9c1d0861d0eb6247c5438785141a16ac1998e831d160d7437082f91cee159431f862515090f7608d81c105ae01fc0a281c5037e050c4a7808d1506139414d87d10386267405e83a10c3a1d6c54385ab0666247c506878306ba3a0c74586e11cee0be42b1856514ee2a14335862c85f306fc0e181c1133a188c0da87a90736471c17a83010f6a29cc5428719140907b60e081bf038626742ad856514fe1cac542411b85ae07040df8615074218741cc85d7141a14d40e082d700fe050c0a281bf0742187408d833303371d6c543411b80fe0b5c0a28143037e07042eb8a0d0baa29ec3698a6f06b21acc0e1899d0ba629fc3958a85060217ec0e2894f011a2a0c272829b0fa202f431181b50c4e180c1c886530caa29544ee8a7707ca10c4445802b1ca6031409683dd002228fa046c2d700fe050c0a281bf0382189c1d586f7011a175c2ea8a0d0d8e29ea046c2d700fe05140a181ed023606fc0e0862707561bdc5338917150e0ccc2d587cd0ca607144a781c3133a02f431183a7036a1fa43e1893310da20043cc808d14ee00d420483b303362a148b3862500b633243dd8782833706fc0e086230c3a1c442928a7c811b06fc0e086270756299c48b8a870ca607144a781c3133a0e9c1d082f110262a14535871300660a5c046819b14e107b60df81c3038226742b1856514ee0bc4542411b80fe06fc16b81450286070431383ab0dee245c54383330f9a1acc0e2894f0386267405e81b50bfa13642718a7b14ee09cc36582f1141a29bc542835d05220c042c4407f85ae02f40e281bf036a07041d086270c3a0eac1c2811b14ea257c0f6807f22f20c0417c85fd09ca13645978b270dee09cc365875b0d66283457e8c5706ce0a4419f858885f30b5c1c2807f22f2159418081ed037e070408d8a750b5a07144af80bd036a189c1d582f9141a175c3f4860b127e1fec3ee85df0dee1acc3db83830fca1c5c591803310262b9a2efc2d7070a01fc8bc8565036a06fc0e0811b14ea16b40f682f9141a175c3f48933124224fc18080bd0742187434085df0d661e1c3db87b10a3a0dfc3a3879918ad1a0638d87508bbf06fc0e2811b12be0b5c1c281c114ea01fc8bc856503da16b40da82f9141a175c59787e9017a0e8430e875b037e07045068c570f061d343708e8a85f30b5c1c2807f22f2159418081ed037e070408d8a750b5a18540da83a10c3a0e6434087e912420be435b87190e9e1d6c3828c5685f307b416b838500fe45e42b281bf0382046c53a85ad036a1a0430587dd0ff61fa44908301038a257c31383ab0e962c9c17c8a67111a194c48b8afd0ea6315c14880950e221f940608b290bbe2c8a17cc1bf02361acc0f682d7070a01fc8bc8565038229d42d681b50d02182c3ee87fb0fd2242c18081c512be188c1d3862707562cbc4d382f90b4a1f9438b8657164600ac573823d086610c431c917a8e971acc0f682d7070a01fc8bc8565037e070408d8a750b5a06d4340860b0fba1fec3f4890b060207144af8623074e189c1d582730d9a2cbc4d382f90b4a1f9432b8b2315ce1c5c3a4c02b047a45b421947178fba1fec3d9468185ae06fc08d85d5164e247c36982488cef06fc1f284b91646195472b453589ae184a1d4c6150c4e151c26542f98ca6046c4d381bf165e0b5c1c2807f22f2159418081c114ea16b40e2895f017a1acc31e89171d22315c4858903067e29543ff88d70aba1c4438986870d122ca45848b250a6a2bca139c62707561b1c37b407f83da06fc08d82d703820be403f82730ba6175c595872b141907b60df811b074218743e681ec80ff06fc08d81c105ae0e1405e8623074e157c2ad856316522cac591872b141a177c39382f1134e06fc597872b05f207144af86150742189c1d581c30ca619dc573803305fa031440e8a550752242c10c85a5038e1acc35a8b2707ca132c1238787089609b4664807f00a5177e0df81c512be070453a86270c3a01740308a1d16490bc631383ab05e10be60df81c512be189c1d584e509c62cbc59182f18ce2299a139c2d7037e070408d8a750b5a07144af8385036a189c1d587e90f72182c499886d10561fec3ee8273165e299c8b3867115ce2c8c14b82fd0fc909ce16b81bf0382046c53a85ad038a257c1c280bd0c460e9c1d086270c3a1b7c14d82730eb61c9c3128c570ca618fc2ae86870d122c9457982f1165214d458482f913e61f9402e8a1d164514d60df81c512be0e9c1d0853500ba031401982c903a22b9a29ac3a10c4e18741d5826d091e18cc0e883bf0cf90bc60df81c512be070453a83a10756039c38b87d71612017413681c703a2)))) (q (q (ReplayFast.packedGroup 6 0x6fc0b08129027e25a4027861503820e64149829105362bcc58186890d3a01fc0cac6c911a101fe0e281bf02c204a409f896905361a2402781c105262bcc34f8b3f00c21a74343878300fe068467c416b837e0584094813f0662271c0da81c1074218740b585fb0ab615942b18b4d0a6a2cec3958add141a0af4435876509aa457a0b5c1bf02c204a409f89c7009e1a140e0816b05ea0c0458e85350e5a28340bd868723021e0c8af855d126624a48e381950bb62d343988ada832b07140df8161025204fc4b481b50fd213943da86890e32196a0bdc3a10c3a05c63c384d482d707140df8161025204fc4b48331138e013c3428623036a070431387a7057a27e41c88817103e1a0c49a882b13ba2c4459d81710ece05ac0bd839b230216dc0b685b318a204b45a5869b00560efc34484330ca614ca0bdc161025204fc0df8aef167607144b48331009e1a1431383ab0bf205ec37386890cea1be40ca86870f3601fc36386c910422d0a0cac1c5037e0584094813f12d20cc44e3804f0d0a070434e869b15e62cfc02f825709361194893887282f717e404781bf02c204a409f81c512d2013c34286150382189c1cc86b3094a2d0c26884d3086a0f941f38b4d0bb62834309878506a62cfc030846282d706d4094833113f205c415e89350f4e1a0c3fb81c5037e058409f8969009e1a1430a81c1073205ac06085f900be01845798c510d4e1a7c34386890f36066c3b2807f0d66184a0b8c1c5037e0584094813f12d20cc402786850382137c2728c510d121a7c579805f18f105ae3d3839b0fee05c40604129838628ec19b85350aca1f3c0bd816b038a26140df8b2d02c206d40948c3f053613940ca8191031a0d941b089e9179214740158033006a2dfc6178ef51d1104a60df8b2d02c2013c30a81c10c4e0eac1cc812906d20d945068bc90d921be40b7c6b7029f18fc8d44129838628ec19b85350aca1f3c0bd812902d607144c2804f0d0a06d40e0862707560cfc32986f902de0af40a789351772017c67980890d361a1c2dc879c82df070c51d83370a6a15943e7812902d607144c281bf165a05840278685036a0704149829117722f240b7869f0d921a1c61a8a0d0b721e7426f85e317c50cfe3e78685109e1d4c62189230d3a0af41498bb8866f05ec094816b038a26140e18a3b02c2013c3428623074e06d461e8c970e4e194c2998c3f035619c45bf805b0066330a0bdc1c314760c0429a82f50a3a013c311872e8253070c51d804f0c4604a417a83010a3a1cbc29a41298742070c51d83a7025203940bd4129838a261419b8bb9052605ac0e18a3b02c206d409486070bfe159424d8535109a30f41c84129838a261419b8bb900be0a4c0e18a3b02c2188c0df81c10c4e1b9461781290c0216dc2d989eb18a230ec0158033077e2dfc77a8432825307144c281c314760cdc5dc86e5185e017c149816b037e2cb40b08623036a126c49b8849109a00cc41b8b7f025231ec0c685350f9e0e4219bc1c5130a188c1d383a102de1a1c0a7829705362dfc61f81ab0a6a1c4c8d68bee829f05bc34385b9038a26140df8b2d009e1a1430a8627029e30fc34f8c3509be018419b87f7103e0304231808f0122024c21a8bc918721b2c2684337838a2614027816f0d0e053c61f869f186a01840e18a3b074e0e8442589f302f70b0c5f7414f8b721f340b581c5130a070c51d81bf165a058402786850c460e9c0da81c1029e139429a8727187a194c3b1890b121a1a0c52a82bd0e0a0bd45bf851d18f61cb46178a0d0ac6178c3e2416f82d607144c281c31476013c34e86a7187e30d403085b702de212c0bd833701ca2fba19bc3a707420b0a0b7c1c5130a139414d804f0d0a185431387f7103e1a0c3b984630dce023c24f84350d66134461c416b82c2013c1c38389067605bc19b816b067e2ee45f78c430d3a30fc3a481c5130a13940e18a3b009e1a1431180c513d629542b2890b0a6a1bac329830e8e932ee45f781c5130a070c51d83a7075600ac019803516fe30bc0e88ef5047914ce14d84e50a651c6e0e081c512ae2b040b0804f05260a6c54b869d0d111c46272885f0ec51a260df81c115b204fc5a8465b837e07040b08615073215545068623074e196c4e3804f038a070c37686730ce2016c3888689006600e44c64711837e0704548813f15dd1c1601982fd018a05bc15e46899992331c3d68cbe8a6b058429a8c408d0f05840df81c118b11a061ae87b48cd709bc12145df84c6090a2c4d129104a000229ac1bf0382220228ec161037e07046008b1702822aa21eec63d121d05860df81c102c2362a17dc6ed0c7a1b5a17cc5470a150b5e7858726852b1304226419b85361b9a08dc29b09ca219a05ec5651271023623b844a809f070430e81bf02c2013c1d0875b1b321e1437f8da080ff01fc3b7876b16ad01fe59a8b2c809f188c1d381c5037e06d40e083a10c3a070c05e82d700fe05140a1899d129e023454187d10536139408d82f90d66013c506878706ba14743db8a87127a471c2d586830f5216942b286530e4e2a12027c2f90d66046c0e082d700fe05140e281bf0286253c0468a8309ca1f440da83a10c3a07b40278e911216066c3f4404f85ae01fc0a2814303da0be408d81c1038a06fc4a7808d150613943e880bd0c460e9c0da83a10c3a) (q (ReplayFast.packedGroup 6 0x158c271817b10da086410b81c7031e030c40e8837025a0ae41648a70831f07a40df81c107560e640478271051e29ba0bdc1c1038a06fc4a784e3038626742b186150c4e295441980c3080e023c1ec84a309a629ea0b5c1bf038607040b0807f028a26740e2894f00660a5c17e804f0d0a06d43e884e50ec62404485890d238e295444180c50432004c39087e30fde1f7c0b581ed141a1dd4340416b8026277417e87e9025a16a42d39129039201b2057c16100fe038c1d386230e4e194c0278685015e31ec0b581c5037e06d40e0838512a229d45618ab70bb21f4414d84e50ec6158c01a890b14aa20cc3f480c5081216a42d3801513bd05ae1d3862300fe1c9c3298161009e1a140e281bf036a07040e18145129e26745418a770fa20a6c27287630ac600d4485868314aa20cc0628409002a1e9444e813f0f8a16a4504413f80fe05840df81c10bae174c506872b14fd038e0df81c122f2051454240bb8c460e9c31240af8c460e9c0e080af03562b12057c07f02c2188c1d381bf038205140d58a8480ff058431183a7038a070403f8ac112ae02bc14b829b15221a2405d81ab0a6902ee027807f015e05840e08ac1038a255c14d868901760a4c54b8699052e2a441488aa1071a06fc54081c3135e0e9c1cc856501c604ac07a80f701f22ac456b81f505da1ce431640e380fe02bc38d8687038207144ab8293152e013c0b08ac105361a2434f8acf0b6a137c1c4838f037e2a0434281b5106a20dc3ff87c30f3617840718ad2817b062c0c989cf025502ee0e081c512ae0a5c548829115420a4c54b81c3135e0e9c31383ab005600d405d80b7159a19d411e823b0df209ac1468cca815f013c0e0807f015e02f404781bf150207144ab80911542024c569817b0267185431383ab0da644fc268812986a6112a05ec0af0742187405e876509a902f60e181c100fe26bc0e28957017a00cc5488035159a00ac0278623074e189c1d58ef5018310c411d823d0c9e1eba05ec623074e02f409f81c1038a01fc4ab8129037e2a040e189af074e0e644f480f501ee0ba455840bd8382071403f89570252030c40c91c714aa2b040df8a8106b6070c4d781610e3202f429a89e901ee03e40c78ab115ae1ed439b8a0c817b02bc0e0807f158206fc540835b009e06d405e813307220cbc54b86a3018205ea099c1c100fe2b040b0804f037e1f443e58689141a1a5c060c7290c5902f60e181c100fe26bc17a8ab10e5a05ea057c129038201fc5608161037e2a041ad81c512ae1a1c05e85f90b6a16c46288ad5015e030450687830266067c061881902d6471c60d419f838607044d781c512ae00d40168acd13320efc71c416b838201fc560868706661f340df8a8106b6070c4d78623074e06d452a8391060204fe3128534826703043c181bf0382058405e80af00fe2a040e289570c2a189c047818b0126360c5698133033a134a099c07f038206fc54081c512ae024c5698091154205840608a0d017a02bc0948ac1009e1a1435986cb141e2f6c34440c1838206fc03f8a81038a255c0608ad30266024455086d3154d04ce03f81c101822b4c34380bd0b622b540df81610b6a31442fc8ac106661f340948a8106b6070c4d781c512ae06d448e8ab10e5a14d418087a707221fdc41780c3033e00ac01a80f9159a2b5c1f281328183070403f8687017a16c456a81bf02c216d462885f915820ccc3e6812915020d6c0e189af038a255c0da8093123a2ac4396853506021e9c3fb882301860304015803500ba2b343b08133086a0f6425340af8d0e06fc0e0807f150207144ab8ac102c218541cc87650ed61e340718a0d15a6184c0498d23050e02ba05ec1c100fe2b0434383330f9a04a40df8a8106b6070c4d781c512ae05840da813f0ed628340718ad30126178448e80bd15621cb429a40e38eca18541cc81bf03820584343807f15821dac50685550e32184c359804f0c460e9c07182d7153504fe0e0807f15820ccc3e681bf15020d6c0e189af02c2013c3428623074e06d43cd8929126a471c15e82f506022ac429a872d141a178c41c4129838201fc56081bf15020d6c0e189af038a255c0b0804f0d0a188c0da86090c02137c27284d918a21a24569869f0d361a1c0c280e30f3624d415e82fd05ea0c045488ab10a6a19cc6a040e382c218540df81c107321d943b580bf941a1b1c309407f82c2013c34281c5037e04a44e3813f12d201fc12b816b07020c741ac87930a6a15941988687230215744978931126a20dc3fb8337025a1c5c095816901c6136438a80be866f0584094813f037e07144b489c700fe095c0b58381009e1a1418e833123021a1c2ae893316222cec498868306b22c0c1ab8b1d005600cc5778e890ca619d43b186888663058409489c7027e01fc12b816b0f2614d42b281bf03820d74506835916060d5c58e81c512d20cc402786850c2a06d431383370d12139419f8af30d4e1a8c59f80610b6e126c4858a5511861fa40608463093a023c21a8b430da6134224dc1c5037e25a427286150732066c1c3c6b30d6e1cd4316433f89ca017c12a8877105a295448180c50dd600ac01986531d122bba19bc6150c4e0eac1cc86970d921be44fd86b684af07140df8161025204fc4b4804f03821f443e6868916aa1a6c34e8b3f01120184645407f838a) (ReplayFast.packedGroup 6 0x15940e2894f0f9e013c34281b50eea175c1ae80bf150e16ac199879b126624d43f482bd09be13941498a7915061a7c57940bf81760d7403f85d70eea02bc0b08143037e070c0e08145133a0c040e2894f0f9e013c3428623036a189c05f85a90b4e29e453e869b0d4e2a0c579829b065e14cc15e86530caa250453b87b70f6a0efc35a871f085229ec1f28a7e817f013c0b0807f0176050c0a280bd06ba175c3ba80af037e070c0e0899d0aca1f3c0da87a9238e307205ec1c1038a06fc4a784df09ca29e434d8a82817707140e0807f02c202ec0a08951070a02f42d485a7157a02fc01980c1151902fe027816100fe02f42d58c57017605040e085a915720e8430e84d50b4e2af40e28951017e2b0c05786850186023c0488093153a2aec09987868183070455c81c512a200d40608ef5156d030e0e281c112a2139414d86230c3a030c52a890b0ec6195429283bf156d03060e281c112a2188c313802b006a466c55b40bd838a070403f8161017605044a880bf1586139414d85d9015e0e1418085650f9e013c3428623074e06d431383ab02d61c443058a8d0ca619543fd8ab7017a00ac06040bd817a030a05fc1c5038201fc0b080bb028225442ec80af070a0c042b287cf009e1a1430a81bf036a0e640b780bf151a049c30587c50fd21fec40f893302e22a54149813f15721a6c0958c57030a1d943b4839b141a0d9430986c9153905c60b781c10d0a0e9c1d0869d18ae0ce48d68aa2827f07140e089510c46189c1498063018a1194015803507662adc33a8432825705bc34281c10d3e1a6c0c2879b18ad049e03f8161017605040e080bf151a07144a880af070a0c043e7804f037e137c26c84e315722aec55b869f0cea2a540938293141a0da40bd813e817f013c0b0807f028205bc0e281c112a217640578385060215943e78615037e06d41cc816b09be136455c8abb0d36315c09587650ed202fa095c141038207144a881b5070a17640b7816b09be2ae434d8c570d3e061401982970d0a04fc3cd818d125e20dc095416f838216ac2d48c570d362ae20b5c033052e02f430587fb018504fe0e281c112a21a140da860109be2ae434f869b030a315c15e89350f3502ee057816100fe0e14180804f0c4607140df81c10c3a257c53a80bb15ce00cc09f8a0d02e205ec26f84e5164a2cbc34f869b15e61e0c19d805f19f2211c2418525165104fe0df80bb15ce07144af80af00fe05840278615073204fc26f84e50f222c9459786130d361e1209fc385037e07144af8033052e070453a85ad060215943e786850c2a06d41cc8717121a182c2ea8b2701c62cbc09386c702dd038e32b8762817706fc0e2895f02c2013c0e08627075602ec4d3829305222bcc57e869f164a137c0b880e30d921be205dc07f037e070453a85ad038a257c0578161070a0c042b287cf009e1a140da80bb141a175c09f8b2302d605ec0b884df09ca13645928b2f164e1a7c34d8cc115e6315c57e833b0f360d9c5d2417182c201fc0df81c1141a05ec2eb8a750b5a02bc1c285650f9e013c34281b5074218743f489330aba05c462b417b874218743b284d522b105ae0df81c512be06d4329867502d504fe01a84e30e2e182a05dc07f037e070453a85ad038a257c0578161070a0c042b287cf009e1a140da80bb027e194c071816b8e222cba09fc1bf038229d40e2895f0c4606d431383ab027e2cbc37c81270d661e443648b270f52182c57e88c50ff61f7438b809509521f9401583d908622c8a09fc6850c2a0e9c0da83ab0732139408d860b0d661c5c35b802b047608f4094c64d0f5d02ee0df816100fe0e14057804f0d0a18541cc85fd0b0617542e98b27165602ec0938b2f027e1adc30983a90e6604a43c2413f837e070453a81c512be0c042b286230c4e1acc33b819b1216243458887170b022c8a093c62707561b1c37c40bb837e17f4342865301761bac59780e38cca46a205dc653070a0c042b28615073224148e687510e323c2c35b40af80fe058402786850c460e9c0e281bf036a07040e180af028216b40a1895f13762cc40718c7b0e4e06ac591865301762cbc4d385630fa21d8c4858b110fd20bd42eb878f0a39038e03f8161015e05040df814315ce058403f80af0286070c0df8141137607144af8033052e2cc402786850c460e9c31287270c7e02ec07180c500ba018451a8b2481c706fc0e2895f074e188c39380bb0ca6070c4dd8033052e187440e8a55106e200448586e90dd62ca459786711646158c19e40bb89ca138c5978671164502be03f8161009e1a1431183a7038a070407180bb0e4e02bc09f838512a2049c0b584e509c62b0c3388ab682d707140e08951151a00cc14b816b0185049e0e281c112a22a34019829705fa06fc53a83a70c461c9c3298685036a0e84047818b0126064455d817b15861f443b18533121624344ee8883024e08640e382b505922a8a0bdc63f0c2a071431381c30ce21bb402d84d3194a153c1f9416b838a07044a88a8d00660a5c0df8a750bb20e9c31187270ca606d430e81c3103a29543fd880112161bac561867100b62adc64485630812182c1d985a70a4a2af209fc3a70c4601fc393865301761c640b0804f038a06fc0e083a1038605144a7899d027e29ac17e8297006605ac54186710dda016c53b8cbf1986))) (q (ReplayFast.packedGroup 6 0x2cc043471188e211dc31d433d80060ae419e4705850e09120c1ccd903051bae48381608dd3112c22786e7877a225c44c88f70fce1af44f6868e8dcb031c87f80ab0d9f0de40d7457784d2012a0c1c27f094d02060c180810aed01de0c180770aef170c2254137a34604dc2bb80568d97020c04385cd030514ce2f38bcc8457067c11582010406063c29946658c560d2433246c986a60ec425584488d47115c521468989ce1212343c2a9055e021a341c4b706a51a0604188d9011519de001841b00b119d61fe887489b311dc26c8bd28ce707040e280828ce3159c29244d98bce31b426c861909a5199618582c086930d2432dc341048d195e3f3885687170e2c1ef447d88fa03440434655892245fa112c397074a08945ff4609848e18242f084850115182612385e1011613cc04146078c561394140833b040a0924300c36b058d0d4e23583528bff12dc2a08a2c8bfb081446e82008bf708ac10145f988d6112427680851906021a2fbcf4f0a2e3cb22f1c5010a72112c23a85d48bb318ac2ec45e1868a060a2ebc77b0bad176e357808b068e396a2ecc5371d0e141a2ebc34709a9175622690fd1929174e16c8d7d040516e6315828b040a0ddc36e45b18b620b1a2dbc60d0c1e14922dac6190c3e14922d9c7bb0efd16c616d8227040516b631586d50d2e1dfa2d5cbe9160e03e450845a98bd606b22c0c581161e03dc50c45a7860e04da2c0c0fd01f626da2b2ca1701f22c322a7c5070a9e142a2adc3910a4914ce1f285330ab5157615080d88937126c7a7455b87ca14bc27586cb0ded153e2de85248a7f14dc20b81948a6b0dec3094533854614ba28ec5c1075d13de0b3808a89cb0a046b144df84a604da26cc5e718da0554254c4ed09a5101e1ac8406894f18ac1248245040208141148e2b19f9126e15c8f2c88cb0d9420d819f045612ac1008203178e063c297446384560162204c4b9089a44442244407867e166c22690fd0be6134a1d4c4170a7e0fca1c8c5bd0b8a112a1c7c3fd07c10e3640288ec871312b42358448870f225c12590e5070b091413781ee8707092c6f643818b36321c1bfcc9b08990df62de83b086d318ac44e8bad07750d9e8b582651c7e324a1b2c41b07e50d767a384571e950d6e18c826f04910d663dd833e86af1b4c3a1426584ca34da1a9c47507610cfe2cd8c87011a11d450f433d81e60bcc0b3824b01150cee12d827904890ce60dd891c866f003c7c9433384c2366a198c7d10e210cbe3258e80865b1904528431d843e13da18dc6470db10c5631c8b3c86030db46ed42fd881634c2099c63d02650b5e2378fac852f0024465429384fa33b2135d11b1901095e696918684ab09d46744239803a313a11bc239074a08da10cc4211fd9085e6b78dc683db06fc68c41d18c6633c20dac2811aa506ae32487c0817b18dc05e40af86e202ba0cfc6411f19066e1be85f6832b193c1f941938aea31ea0c8c31516d9063e2b58c7e831b13e463841858c6a26ca0bdc31518dd05c61b88e3480a315dc028416f8c722f2a03dc5c900f505ae391866282c3003c20283ba828b080c102821d043639420a1c311026d04fe27680d682671bb433d412b87fa30ca093c4a304e2260a08dc53107c1038e47c88608187193417182048183170426a40bf861a0b0a05ec02304d6078a05dc62b08ce0f4c2748448815f1df42f4861280ff46a43ad404f8c2a06fc0e08399009e1a140b0807f0176050c0a280bf141a02f405785f90bfa175453d80c1150e0ccc3cd89310d0623440e081c5037e253c35986c703362a0a060c1bf0382058405f8a0d00fe02ec0a28143009e02f405785d514f6174c53f80c10c5a1a8c12340c18c2a0e6436687330d6d02f61d0861d0eca135418d40af837e07040b080bf141a02bc03f80bb0286070c0a2899d0aca07144a787cf009e1a1430a81b5073203041bf835706b229cc53780c3017a2a1c3cd89330fd213940ca8a82817b013c05787cf02c201fc05d8143028a06fc0e181c1133a1594060837f017e28341ab8a7306b229bc06180bd107e0e0c0e2894f0d0a18540da839901c629e40938af30d3a1a8c54183870235049e031825481c71a9c12340c3837e07042d585a9150e29e406186cf06a5030e30a83990d6e1cd41a940c1837e07040b080bf141a02bc03f80bb0286070c0a2899d060215940e2894f0f9e013c34286230c2a06d43138399018224340618af3065e0a4c05e86010b5616a42d38a8714f229f434d8a830a661b9c32986550d6629dc35b83bf06a6192c21440bd926a1a140df81b50382182c3cd80bd150d030e0e081c5037e253c0da80c30c16137c2728a790d3e2a0a061c1bf0382038a060c0af02c201fc05d8143037e070c0e08145133a0c040e2894f0f9e013c0da80c315e60304071c5ab0b522a1c3538a78818305840e081bf00fe02ec0a281b5015e1f3c0a181c5129e070c4ce830101862bcc05f8a0d0aca013c3428615074e0eac1cc80c1150e02f43e286830d3a1a8c541829b02361c44071839b0d66194c535832d0d6e29c40e8862d0c9a08d2061c32f05260af2060c0af02c201fc05d8143037e070c0e08145133a0c042b281c5129e1f3c0278685036a0ccc3cd82bd12660a6c14987e915062bcc26f869f14f102fe057816100fe02ec0a181bf038607040a2899d0602) (q (ReplayFast.packedGroup 6 0x305c0418673048a31ac2e183190bc209bc3af868101660d647fb8fcf1e86412c0c58099102a45cc3fe8861029a07cc4bc857d059641f422685e306ad041e01d810703bf409400b8f96820f0b1401d80e101be0f648128ff71f9e3e5c83d8df10572060c20381070f223b04825820d186e1bfc37e885520fe41f4872833f0b361ef42f181f11c6644040d7858083070e0c0c584910fc643d42268841049615f41238319029900ee06f80e1000600ec3198261182e09142e183190bc209bc3af808b0166113c041818300323e747bb8f711e5a0ff40c58099101e20548b991030ffa228c1db814d07c214342be8804830709842e180e1182e1784001808b089e18cc0c1878d10323e720c1c819213d020e13082450b86038460b85e10ebe0a84635863300061e4406380a5089a166c194839d069208ec0ef403b81c220bc31d82b703d612a42358475089e0b14070882f01be0f6400184a70306101c0838791070e145c1de8897113222743ec87e710524504041902d1f8e3acc1ff871702421c3401d80ef07461a52041c51701be000c15c874905e603cc08f824b02ce09140418bc701420294226859b0a0213fc1d78bf317ee15945d98fd6870f3df47528f9107fe360410683870c09060e07080df03d612a422784a703061e3628b89de834b1bfc803418380ba3e8469e8f771ee206940c18f90894f0f6485690311c26400c7ed818320ae0fec0838ecd07fe1e321fdc4a307b709c438a43a38166059c125808283070f640c184a7080e09bc1d141eb83d60ade00d89f483d720cc1ac87e51072038406f805d034a145c4158feb1f8e0f6c40b41a59efa34fc7bb8f710fda062c40b86e30fc6216443283f707f60ffc1fc914b23862104752882104de0914124824b0632073c0e58151029a0adc0f581a5020920e67c8901b003220aa41bc531020920d600d80191ef51f961ec8407106e1c121acc0df01c218ac30382810fca0e641d3820506b20ba2419c0df01c2000c41a824b106e20e48188e1320063f6c30388170fda062c82b83f707fe1b8c42c88651d9a452c8e181cb1042081c0f588329073006c00c8f8a906f0f64203851d09820a1c03c80ac906b037c07083d90006091412385c304de0a1c2f08407010602cc81890031fb6006c0c586e322960262340c75f05420984001828f0d020ccc473834905851eb61fe856d803226621edc18b0dc6277c3d6914b089e0f6c2b64833975e03fa417c0030c5e11dc5e985db84d206845f38cc10bb520b6227833c9057145c3d9c7ed13be1c8442c844f0fde0cf22b6c7b30ad91c6e2cd844d09221c6a411c0170e2912a61ec844b089214742b68593011e12a21c1d0f507061c523c1c3ff0f05208600181ef0132207e10380b300ad20761038bae90330ff440bc7a5133222a42278c5b07bd204e4ef84910a1a2924402c5270a0520061fe88a9113a1ffe1ef8c5d02551f96303828109ca0e6447747dd894629222e1c00308ea112c2e1808a8faf18ac2609115050e11343be86dc8f9f1fb43e6c20f10b221943e5c1cb070630523e1c2b921e91f0625189aa8c0f18ac30382810f6f081418282008eeb1dd422647b58f561b023d9c0b301351e76248879c8f63031c02947ad93be317452447a785b608123ced14b2386027c45681048f3718ac70f4799859604123c9c20f13251e4666c878f8c5609fc69486ba8f1b30cc44b90e520ae1814106838584960e123c1c9a31b011dd688a828702b602c23b7c201040a0c1411e474fa056084480d4657912226aa28ec407020e1d3c28e876f0eea1124248844b0006037c27f856d0166029432b83f708060f4483a4657801a18ac1ef889f0696448401e803b0cae081c10a82011f2a04847e547758c6241ec3188c870ee71bfc83f476fa062321c3b4c6ff2069147622484c10ed212bc2b680c90df23b34162844b1d661da428e476b841e30da28ecec11d963b1c7528c870c6a0ae428e8ed11d921e2c3708bfa8ed318c4760474f889212443a7801b0ed20ffc1ef889f0696448432b844909220ffc1ef889f22060d2c315856d0166029401e820704023e443ae90568ed33b343b3cc870ec71bfc768474f9d660ffc2248491001e1184396d0310a2e3df238bc1210e9d195e001820d115e1c5c01e415380aa014c1fb82070fe5036632b869280ef000c22584490ada13b406c8c65073e054c03b456d800615b4040c087010a0d3c040410781c2041a2b6c0030896054c0424107880e031c39681070e2219bc0e18763089a12fc2b683528ec7110c39545f990a611c422585e7000617e23b0c00322ae19ca203cf4f0dfa1bfc7a984071ea117e62c584ff0bf20ec421190ee820f031c39687110cde070c083812f015612fc1a9466f800619ba396c0c70006112c3968c848ebb002c1ff8cf48ea71b9430686110c1e32143a683c1085218bc242474d818e000c3a6475187fe0f7a3a7c3ff1cc91a2634485f5035e0dbc05382488e9b08e40a1c14300ad1a2606380a9050e1d2c3448c848e97183430c84ca8e93005c15c851701e2397c5b24137826e014a39ccc2d11311cc61fe89a30255038e35f80e318291cbe09089e68e5b170c042472b818e1b942f580aa8dd31b8437447298c561eec70b83628e371b8435e87ab0e351c8e00b8403042a00fa38dc44b0efe113c47847178496) (ReplayFast.packedGroup 6 0x182a345c7ed10b21e9447f88bd1f3a0bcc125824504de16a47a48287213a125c34547b3817218c43b084530076423c7cd82b90dfe1bf484c90970f721ecc7a347b980763e6c00b87910f9e413a3d9c03b1f36005c6fd868507b243d41288f190706173c6d54453827a03d401d83d9213e384484a8e151f46005c3d28001115222f41a588070e4643cc7668f2108a63d3c3a9849100de22c452483df087a1f1c29685290802116c3dc44538f4a22f445484991dd610f403788b10a5a14a422d84530f531f4c3d44761817218c4342803b0f0e224400b8837092a03843d987ed0ec11ece6c582b9002e12643f687a521ea1f3c42c88fd1152092c7fa8c3707be0914303865904de1afc800449581c23ff205cc0b9092a169606f8fce8a23083c5124495903e125422b801b0f1a0932287c0e101be3f0a24ac03b049f037c7e9424d81be3dc205cc6850f66225c05c863b0ca603d40ef884f01c23c547fb8f9705721fb487a8859049630dc122826f0b523d0c3c886892096083476040b98d0a225c31d86530f66231422b801b0f4a1fb44ef8999117a23d428b85110a1e2f5438583f9087a2ec41258251049e09343478495048e1f442d283190172242c0a881b70fd1231644b801b0f66115c3c68890912f225c83d48c38932443a071c6e101c5225e3d98457003603d43428837027a1e943f18999117a1f7c1ff843d09323e8c8798f211e9e1a24766489181c23dda41bc0e120051ece01d90731122225c00d803b1f360ae428b88370f663c6244bc03b0f0d224601d90948f0f03847fd45cf8c6218ac00187bb0f0e0cec19283670a02287c3bf86190902173c533808b047e1b5a3c3c249048e0a743dd82850f0e14041b347f5892e1e9452488bd0a5a14a4220857f0dc222a447f83df13561af42008c188f3700ec1ec83af0f761e6c50f8501192645ac18482e5050a46ea3cdc6330c56183430c879b1c8a1fd4266488d889e012a445c0df1edd16a624c8714833716a48be819b0f0d220e3158d5d0de9181e30380769103433431890ba90f7411c31b90ce90ef3fc4319901290e7411c31990cc90db441441d486b837206ec07648679b1a1b2a42fc0e110be18dc7f8485f81c2405242ac85f0c6e215242fd0cb0c66411242bd0670f223d7a42ac62f2085212e45e8bb0906f117c405d1291cbe0ef23ebc80b10b11a2601d83d90d111c6e00a83fd13311a2634487528bc73fac31b8ffe8077037c41b884b0c723f3c01d85e310563e5c00887a511fe23d40708ff702d241ec319880f0c6e20540f58f430dfe41fc38d87d720f1212e2f180df1f8e00ec41b882b1efa00443d288ff11ea409431a902d0c6240ac81880e11fd605a40f58f3b0dfe40d438d87d7205d21264048f04906f00ec41b801500323bc241bc8490c6618dc01d87a51032227478d909b1f3a20dc84f48498bc600ec7818819205618bc816872d0e211f9e00a87e6906f117c86e41eb83161c840a887fd06320524124857d03d520860c58836903f037c7ed47c3802e1f0a3e0c207023e212238bd0a70c5e427a2f1c71701be178c7b880130fda21643e0881f0aca3f3c31a8fd68f83037c2f18fda8e2f178c01d865781be3bea2f1c84b002600ec38b884f01c2178c32b86351042000489086e311ee1fb43e687c11f3e414c15c879103063d2a3e0c013038e18ac128856503963e44302820700ee08047d0826f0f8120860098f7710723ffa32bc5e301c21c5c425884f00263fdc7cb82b90fda060c3e688208bc71c5c425884f0026071c01d862b20f618d485382510dc600043f688f722421f340e590570bc61ef410384a30cad213e009884f0c6218d47ce909f1072426a427c01320ea3e5c317800120ee41ec890856490730ae441c484b8e2e03d40e3803b01c220cc4258f150c6a3c8477880170572060c77285f9041e303c42a90e5182a09bc1228d6318ea09b405480ad072e21362fa81ae90973c543188f1a908f1244469483984a243d238bc01b108e20e437f87170fda207a38bc01b0076000c7788f250a2e0ae438b8c870b363a64227844d0e922324248811f040e1184424c3f700b1211e00d8846907300ec41c8f20907f03847bc481f80362164424883f00361e9440f8f9f0c5e20047ce481f8036000488187e30fbe000c22f8251133236040358b0107ee207c752484990b2038400d8f770aca3ffc3178ffd108f1e94400483f8a2e16223b0c7cd0ec120e600d909f01c218bc8018fa3214e05a422f8251173520ce0708efe90573c0c31c8f1490433d0c3c8904a902b40b431c9076901f41d431c902a9013004c0088f7e900b083c4048c148f6b1ed43a147e780323bb23f2c7911e751ef67a7879120ad1d867fa87911e6d1cae7e487911e69162615c85888e23117c4ef46059e5a1e447c845f99e121e4477245e3a15a01dc82b456584a20bca28ec17f068a0d3e1a782468953015402c82ab027d0ebe31583ae80ef18ac03b44a7855209b2023d115050e130402344759ef61e44795440788be26621dbc2a914cd0ebe14083a3848a075410043878f760a04463435988be20ea03bc28109ca091410082a504d900ee01d86390c6218d4238876106b2023c07085f900ed0d661ec87110a390d5e395844c825b273c09641eb889a041e13784910e2900ee315800301c2037c01d810704c2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1eb63de87f5106e006c315818b0fda1b8c42c87ad212a1d1412581cb040e1dd482b47ad8fea20dc00d81831f2234f43d648cb905642540c1c01b03060d6c07581ea9193151c8b548c5837e467413e82569167151c427474580361c843fe818b048e091418c826f029a1c5421b8744912f09bc04c4775840608041658774912b05a456842a5800609146b1860b04da0e9415282a7026d223e01d90650f223d6a435c7eb17d9131626284b307611eb63d68400909f18ac1fa910b096e451a415c01b0ff7115c3a247f7893e1c522d8c2750b611e4e73d87928b6309f42d8435b83161c844ef87fd089e112c224857d092205341ad87148feb00ec84447e98c561c1a3e9c4910fa309c43dc47c788b61d323e2cda70c561c1c7038f3b0922062c3dc826f04e2095c80d40b98c56372405c8f408d071a0c2cc85910d911ee661589aa8f67381c3d6c10704ad08ae11583648f370c643cac7fd02991dd613788aa82af445414384c702ae02c23a9c491013d1d163158a428d071134341844a8a7b14f420c83f28e8712e4204862719be39d2383c4bb1292381a344c4b90812112430e8627038207143af848e80ef000c3038b6300ed1006226840108911976315860709720eac37d8a4a8bef131c88a8113050e02c41b791248b9f18ac6df8e0709763cfc24883b30c76095c232826f1d6e003c38a45bb89821dd228ac65d0d7a1d143d5873a88a31d041bbc3771b2910062218cbd1a9e45fa062c53d07e502e673c84bb1bfd00ee05c8639018a169406280b90c6618dc01d824d0532093c3b0868a818b02e431c84011f2e03d43198637038e00ec1ec80e108a20044005882b1d8203147a1875308b61d34274842888b7185c30f84851909031605c863908023e5c228800b002200ec83980e11fee18dc0e388150c66203c6f98def20f6031422784010172071c31c8f9708a20044415800304c213dc05c863908023e5c228800b1d82071c008882b007641cc0708ff701ea18dc1308c170d12091418c8f4304de12640c5914d028d114601d8401017218e483980e11fee18dc0e388150c66203c6f98def20f603d437e86ff20fa41fc3fa879b20f1100605c863708023e7c00c86332136116c853440188a200642008457017218cc3b089df0a2e427a228c40108ae03d405c86331f3a22441fe813d184630844cc8491002a003c01d83d91e5a3bc43a98ea4880300ec7cd8019017218cc847845b21290a4610881ee81730a4405c902d0c6a18bc818902520563df41a5c51707fa006462f429181720a4414c862f103e1a2c1a586350b490d2e28a824c8533037c7eb429181720a4414c862b0f2a173c00b834b0c6a18bc83a80e10e8600048908c37040e083c825820104de16a43c88f4286971e542e780170c5641dc2dd80e10e8600048908c37040e083c829820104de16a43c88f4a8533006c14880b9053211441fe840107fa006c07a803b07b203843d28001133222a444e834b08b20f7c1dd87231e42124424c85f70ea63b32228c01b0e2e145c383862f092a1624390800113be114478d47078a2e006c0708fff0b121c8400089df1e3a11463f7912110590a6600d88911a7e1e94454889d11da3e8c7cf862f1f3a0ff4095887507be0eec22a84510a5a14a424b84370e0e44bc32e86630f8a0a644474795a0f618d485347439fee18d47ff45cf9f3e18d47cb45bb8c6218d484d429181720a4401d90910c6a42548398f9b0a2b006c22dc3fd0803145c62f4291807605b6848862f211d03160c5849911ca308c21e852d0a52100445a88b32296026c04f8291018a1fdc3e2857f0a2a05b43ca85ba817302e422d84a781be3f1a22dc0b9007640a47be80e10e8640ac3b090252062116c0088f0300163acc2538f3b07b203d43a984910dfa40cc37f90351b4e1a142e7860b205e1d2c13786e1190a113c33344a781723df422d800b1d660044781803b205203847f5874320561d84812903101ea369c34283d9011e12640c586ff0dfa40d4819819b0b9e40ac3428003205e01043708b450dea328c15782ad00ad116e05c803b20523df40708feb0e8640ac3b090252062369c6d28da90d0a18ac22d8f3b0dfe1bf481a87f5206640bc3dd85cf050e09146b184a70dad1d8622b87ac8e8718c481890250e57115c071c0190f1902e605c80e30c6200ec1268017049e1a2c40f874301be1f3c39547438572005c00184990fda1e9400090f510b222a445e882504a20f7c21e865707ee113c44a833c8d17037c7ea44538932456a1c1c6e11689038e07a80b90c6200ec1ec8761027a0e0c0098017001a3e742298ef11d4a3cb43a984911e5a182c302826f050e038c7d046878e86350439d460b818e43fc05482490bea17e61b781ae88a702e43188383002e3e7400987b30ec2114c09e80f5011e12640c58ef10dfe1bf47d38fa5033634f4318868500760f6400185cf1f4201043708b450dea318c23d868687071d843d980b90c62114c3f6800110b2209434586ff0dfa182c15c8c3705e61594435820f04960e0c2fc80030ce609143dc8791050e372c3fa90548f731a146858f531ea21fd42e78f4c870712641c1460b817218c43b084530f661a2c69f845b0f9e181222dc6e322961e9445e88a90932062c2d48eeb07be10f404d852d0a521004201845b08ba06f414880c50ff6) (ReplayFast.packedGroup 6 0x3f7a0c1c44f08950446263828702260444058408381be35dc7f488b31fcd01de000910300ed014604181830c6e014401d8f99210a1cac8444083807601443fa81830c6e42147cc80192112145c38890811e2e0d6c0418f44830700ec0288183204d014619d81831efa0d9c028833b01c2060c00c901b1fd6369c3c8825705023cec13787f7205d0d9e19d81831efa0ebc1b3833b01c2060c3158003003240b43d2862f113a1cb41de83bb089e11641fb85db1e050d9e19d80e103061a141ed805108ae0d9c7bd8d350f22181c12b847512ce3e24137849f10610d9e1b383db8676060c7be86e9075f0cec0c18f7d067603840c18feb03060cec00c862b1b4e40a470387e90812124479d83db205d0cee19d86371f3e038431b833b075e0064319862b214e426c7ff85170f4a1bac4ef889d1d92113c22c83bb1e3a0fdc13083f1048a012c248826f0e2a3d2a1d7c33b0c6e0ebc7cf451584e2027a1d7c019067618dc07090a721223ffc28b87e906b63d2a19dc33b00a214541d745f786820b0a1d7c63301c23e443028f771f3a0ebc10d818b1f4209bc2fb451586760d9e374805086771d0c28a8457086a18cc31b80e101ea000c1d98f771f463e743fd8015001e3bc475282610c120914306826f06763e8437086810cce3cb424886e486770984635833b1a7a1bfc37e8fa71f4a151c1b347438a2a1ba600c87fa8a2b03841d985150c6618dc3158f771f3a3e6c4658d3d0d12062c70387d31f41145600c86370c560ecc28a8e13106e42543f486891c0e3d3c856849107b51a060c5849f0fa11996349916f10b9176e2ed83f08cbb09c44d545e38dfa3e922e7c2d51f49170e0708f368a2b00643d2889d0c56145c1dd807707ee0fcc2a384658dfa425a21bc00f03d510062a386fd20650e8e82b83338dfa41620f5c4051331075e37e8f5083ab18ac4c041738e4e324a075c6ff2119039e2cd844d09221ba205cc62b11da23fc28a40778c56277c1dd844f07ee112c28083f280a3014403b80e70172413a073c03b209901de0288077209e006407090570a2e0d6c7fa40779f22014603b81d700a218dc07388570c6e1fa47a540e781ce05cc00c851701d618dc07081830c562154807818b0dc61bac3ba821f1db905ce31b8f9e81cf18dc0c1885f03aa3eea028c1d700ee060c3c88f3b00a2039c0c190290a2e0064075c0e103060d6c2f140e781c2060c3158f831f0e34d47ba882f1c0e095c776849104de05ca028c1830f22038407a862b10be21ec0c588c50cca3e2c00c835b03d61b8c07580e723861dd408089b70a4e01441f941d780ee038401d81d70c6e4324862900d1f66145c447801906b5075e0708183007640fc6d88fef1f021e3c00c8f3d086e410203bc7b300ee075c3de879110561d1210dc62b0745075e31983b30c56023c0eb821b0032145c388833303161e94371889d0f390cce0708ffb1066362c3a1825704c2305c63585c30bc21a0210dc63301c20ecc7cd8f771f3a34f41d784010316095c3d68fa083af119441b81d5803218ac0c586e30eea075c10d81d50e421ff40c5808f048e091418c826f029a051c38a857d02ce05a42488333089a3ca2232c63307663ee47da883f1aae1d0c200818b04ae1eb47df40778f66060c23287e5003201dc28b80e1030640a41ad8fea80ef1a140c183b30b9e01dc07090291fd640ac3e2902e8b9f03840c1865310e621dc2e78dbf0c0d01de32e807688cb1ecc34280e1030618ac7c18d351eea1fa430384751c0e095c4b38f89092209bc38a87b9147211947c247b380761ecc00c87f5210242246fa85170f1e0d6c7a247b380763e623cec3bb07ee0fcc1f885270f3917de24f87b8880318cc31583f507e21124200856909de337c219415782ae17da3d6c49104de1ee221bc51706b50cf600d82b90a2e202a04dc44f0006026a0c1c7ad11220cf43d98183086e1eb400d862b1e5a232c3d287ed113a2164521844f08b2115c7788f9f0c5e3e741078511039a092c387804b02c23a923d9c8910f5a0cf43d9488d84962232405c45910151ece0c18604867b145c00d85890a2e0ae400d80030fda1e9400089df10b22274412844f181e0eec078833d040e0fdc08f81210f65232e79687e91f3520ae68486fd0dfe3d444598f528e8b3d1c8278dfb0f1d060e21b88910f5a006c3d2889d0fda1d14465818310563e7c31787cd1f39232e00d8001104a1fb442c80030572145c2c48c0f13be0eec0788207041a113c1fb811f067a1ece02c8e9883071d1400d8891000220943f68859086e1eb40c1862b1a7a3e6c703840909220f6c7d04745803622443f688590dc6062c21b862b11963e443ba82072226092c3a287b29197006c4488001104a1fb442c86e30f4a22740c584370f5a18ac00182b90a2e303c1dd80f1040e0fdc08f81210eea016475c47b38036224400088250fda216421b87ad0f66060e28b85890306277c4168f188f6718ac69e8f910f663e6a21bc8910f5a00ec7cc8517003600ec2c489df0fda000478b844f10b2209419e409b810e022c0598167013610dc0a4489191221eb428b82b900361fb400090f513be2164412844f01e60cf403288328feb03847fc47ad80361eb446587f50f9e006c31587171e9e1fa4351909491a3101401f48cb8f5a20dc00d87ed0f9a1fd438b88cb1f45)) (q (ReplayFast.packedGroup 6 0x541ac42258c8608920dec1bd066124be00a89868457193c11546778c8219da01fc00b007d11f600e847c863b0e9418e46098c6e182229ec64b0a79202600a8808826718bc09949298042282a1d4c64107510d963208364842f336410b4923803a031c02b492185021924100491f84f20b1a0abccd902ad24764f08160922f101410a8dd68f4f1fbc07742898c9a09fc66c87a7051124361078854921713d45a447d18c661f422fdc6430bf523c632188f0920b43dc4574903845e007c0f24289917e09fc1448d24920312ec1fa48f79356298c1ef46c38d521b0c3bf48f199b209fc03e88bf048a0c941148cfc8fff0ff43e6915d10b61ffa477c2d91af123a6125806c91a7373466f821f1822096446948e788b2277a46ed15d0f9923662b3874085130b841448204817b02f479148d7a05a3c0c5e9902891a70a4c16342ad8cfe0ab437b48d1802a1e923e8c6430fa1139627282810c920924468820489b3136404648d186d60ca23e5d1550f95232e4328bec918b099c19082469167446437148ab823e21c233ec6ed0cf922461a386aa911f0064468487b8fd644ca43bc41907dd21ce0c588aa8feb116478746778fea0d94117810b0ced217e02883b300061824131861d0c4e19cc6a2474380061d0a42bc2631ab11d0e304826307420e9c891468f8b821aa20a6c18b029902f610380bc86ef192c1bb46098006098c6f445db8586098c0f343bd88b23bf219dc85b02c107ae0f5801b0c120cec320885f0bb61c043a182d5077a1a3c85143bd83d6006c304833b120e0ef23a1c6410c96193c323905520a2215c37245db8676190432586470c1207ac00d90a1215e1b842ed874290bf037c19d86410c96191c30481eb00362e643458fdd0dc21c042ed8fde90af1b842ed485590fa072a3bac2b9103d18260f5801b0c121dd419d864b0c82093c84b8831211d20de38090968eeb182419d864f209d182607081eb00361a141d984570c120cec323864b0c8220dc42a87a513321f8c00086e3117a0fdc3ef912121ca10f424883ef0a4e1f2c7ce90a1213a43cc16a849f1e36238c7a487751d8d215606f883f9fba1bf440f48378036143c802849510630b54347c20f17bd182622b80e103d61a141d980030676191c327864b0c82415437290510dc220c4349868f049609443c48f090c1231ac306858d10671adc3bf4831906223d206cc0d9039520c600d87a48f97083c3e543bd8b36321c226844f07790d6e44e88bd06b520be1fb8cbc8f63000c3d8482d8316041608287208f2b062c3ca872088a3114439d482b802a1fb2082d1650209060e2be81828f73062c3dc48298652013a14eccdf0539202e79b900505aa44ca332c6e10cc91fee00c8405042205846c4803e8e23005438847f5845e106c3fa86768fef161c21f47f582f619fa14ecdcd17b2087c608820303ca0a741b9830b058d1f9638090a28fa7131c0cf435b88ae0d6a3e8cb37044207946cf81e28f8f401c37f900283d707ac19d864b0c821f1685086fd213d1ef67a986ff1e9d00c618580308f671bac7ee43778e821cec1bb83f48f5b0dc435b45cb8b96123a18dc4c7051a0c6a0abc27f04ad04460888156877b0ef41f58b868f3b0e44281435b93b20ee20f5c35b00a207ac316872d8c8e3e820f5c35b03d61b8419d8f7d0c96014469e8fa51c761c047788fa7002a176a23acfa70e023e921adc1eb0676191c32586890c96037c32782eb0c8e038400c86530d0a014437085db0dca1cb43a187011fbe0b54710900706b638ec28e84751e49176e643844f0bb51e3e3a187458dfa1c0485a4743a16e1bfc859472da0661b9e38090348bb7166c226849107d6140c28686e683d707ac7cd8457049a01440018f7d1a7a0cec323864f0c963e847c88fa50dc21d0c00a8e3b1de10d9e7d286fd1f4507ae2ed81eb0676192c327864700320d9c22b8051000642bc82a8b990e860b54371899921ca19640f843678676192c32786470ca61b8422b868500a20ecc07080df05d61cb42878d8b200a3fd416a8e3b06b60d9a396c0df01c2115c342805107661cb43a28d691c760d6c32b851d091222523a2c0e108ae0064342805100060ecc3a187448eeb037c07087c68e8b372471d835b0a3a122444a8f088e870b543d286e311ea439434988e903e11cb607080510766386c71d835b0a3a122444a8f228dd71c047ef46e99ea21c047a946e5a0b61c0482c4689a15e181e37e90ac8c0b1c0480342a5a15e1c0485841eb8bb60064253833b0c8e193c32580f508ae1a140708feb205e406c819868105aa1b8c0f58f3b21ca3acc4f882a48bb70144814833b0c8e193c32587870ca61a1406f824f2126413c84b82eb0dc20b546fd813d1c760d6c28e8f1908eb05a455943dba12e0ebe37e909486d3426437f909486cf1224606435b8dea0964151c2a304890cee028862c80ef192c3164051807601dc02881d581be3f4203bc051049a014428780df00ed039e73d89928107083c43540778106006c028881f0a2e039c03b8fd281cf020c028881f067a3bec28b80830036014437e80e706d2075441491411059020e028824d0106014425386370531020e06f80510106129c319868a810701442538fdb0a2e006402886ff0dfa020c7e9845703aa039e2a38fdc81071a1400c805107661a24041805101ce) (q (ReplayFast.packedGroup 6 0x9bc6e48b691bea0c7c0f94955838606fc06f81170a4e04541658141000a0074074824504de0e9c1cc804903ea28746e48b6905ce18fc6fa8a3518b6260a074c0e91b4e007c2ac40e98282071c074844b033a07ee06f81c3037e045c08a8141074e0e841cc859d0b36152c19481fb05cd146e0e281c1003a0212074c03701d237c20a0c1c5038237ec0a08cdd0ebe369c4aa8d09033a37d424c851b010a113c21e88bd1a7a005c3d2451b99ba00740128cad0a3637c24aac19d14c5050606f81c5037e05046848cd116d2298a0a0c1410afa37ec0df81c3149505060ce81c3037e29846e481170a4e07146688d091466362c6fd86150c4e37d42668499028202d46568cdf1b4e004c5244141838a06fc0e0895512ca05044c84a638c2a07140df862713fa02a414384ca94c307a41cc83a7037e070c285854b12ed2896681801719f5273e6c88d4702d2338a4b8ca61139e37624a1cdd1144a32aa048c1c5037e250c4b8809115d5298610682111b69024e0e281bf0125297e00c87a494ab006c0e64a4b9496045a528c6350d61292e293819d118637d228dc6230c4e0f64215851a83f7337c1d083ab000a0924123801d03ea07ec13691a9135128ee31183a70c4e0eac218823b12f928ce0df81c102bd28be237852a87970f2c2844a2d8c86243a512c4031bb1176e1d381c503820e84313861d004e18e40b7875f0bb6122a511c00d041a43e250ec3a7038a0eac0e18b0a8ff3125c61046b58c4e0eac37c83a704760e6414780971a0e347c64e8d170ff208445c686b5172128661d383ab047632dc6558cbf04e22d845308bd6942f32bc6e783611b5928462079188941f081c61b4a0d8a0e149c43a4a0b88b2038a32ac5470ca928262a3917e937b06fc0e18a09144626f407e8a469413282460280f91631282607d80f71671280630a8627099a06fc35089c5182603dc5a049eb9c361bf4709471f945e28ac38f8a3293bb0b5470d49d58c46189c21881c31bea32b47018d3d0806084452f46a193aa38f43508e4693ab12642518e5c92e70f4c1fb8bba90e3007c4384093978625cc0498afa938307140df84c7015526de2a3916892ef0b9c08a4943838a070c500897700662d82422cd7b0dfa35fa3f9c18b0e9306fc4e08b1a8d4b07140e08c8e8d43125c24f8d108adb070c02a8ef500a51286691851719f50afe15c82151515054e1d383ab14c903a61d083ab0d4100de22786270c3a0ecc71b84a101be092c0a980371b4e35a41d383a1057e34f465683a7075608cc09087491bca07040e1820d115e267c4ea885910b6450a01bc1c5037e33442b6801b038a092c0e081c3195a249442c87a5133243d44ef8d3d222622748a180e9006e250a2b6c3a7037e07041d081c319523584681800f01c234d415f8d8502421e940c589b7113a450c4ce4153800607140e1805502a60fdc2b68d34894312841d986270c3a38dc125844f0c2a07140df81c107420eac0e187f3108a27ac027844d02be08fc50481170152001400e826d0d4a282c26989dd0c59282e1f5862c94130c640e281bf000a001c00e80a913da27e61d383a107560e646818d851ac234d466b818b15c527ce67d8d230fe30bcc28b87f093d727ac00249ed803607140e1899900020fdc8908c0300b527ae3f984a1088621141d986270c3a38dc1d083ab003a09b435289fd07560e6431689dd051e09241d0839914b2280a4eec3a70756191c31e8235135121161d986270c3a38dc1d083ab0fe61284002801d04da1a944228961838a06fc66886150c4e18b48de864909a52116226896114b221124b0c13d089a0e841cc859b0652092431691bd0c8607dc4d447f38766189c30e8e370496113c0e281bf07420eac444826d0d4a32b44f68cd113ba07140df8cd10c5a46f432189610fe630cc10a88990fbe27aa4eec3a707420eac1cc89dd19ad27b66d3800f049624146e449eb99ce0a5c68b49e99a0e224c66d49dd9126340a4a2c00f038a06fc0e189990002448445791131a0e359401b803903162512250c3b30c4e1874250848493b3126c68149cf842a08446d14097838a06fc04b49cb838a070c02a49759c261bfc7104961996232dc1ff8e4090c7393c3e4c6fd1c95025e43187c912ea025c4b047c9838a06fc3e449038afa0c640274153838a070c0a9430f8c66240a0c9ce2f0326103c1878956809b0c44026467f8c6219fa4e3c5c90bc126ee22c9108936715442a749af8ae2141a28cc4290862008428c49a78556036a28fc6330a3d268e2b385c7076126361ba81190359261e1a684d4930b18dc0f146a98c561aa24c0c4f3090d25a631c81e2845b096411681e2853b193c14e460180360ff45dd42df86061802145c28b05bd0d5652e821106aa223a4b3c111000916ae320862c8b0316042d5495f801a083460581cc923f0a1448f4957804e472249fc391127d0d3e32286d882bb0d3c0ae49518c2e1542426c0a9109a02b227cc4f90df103c6090800b01e1250631786ed0ac31ab435483510ac10c26649917722d60c24318872686ff0dfc225493f8ace175249ec403177524d649a83d49277116421f4939a1fa0aec22649379a9e11b4270844c926b0f5c6a785089267179c1d8493187aa0f4c2b38dc08b6311c41e94361841a0e14457409f8312027a1acc64d0b610ce61b083388663) (ReplayFast.packedGroup 6 0x62c0b48a8314d6196453b4115838a07043af80e90386045467f8d17199633ec6808211024205a44cf4115838a07043af81c701d2224c6698ce7022a335410881210316463a2b6c9e919550ce60e281c10ebe070c109805b067216842ee866f0d3215b46e7805103d6078c1318ddc8d3332bc02881eb03c6098c65d456d842215b2337cd0f00a207ac0f182631a351776714805103d6078c1318e668adb084c2b645a1838a07043af8ce100a207ac0f1826319d515b60e281bf0386002405a8959128e03dc5ef4339838a070c02d80e9074e0e841d58399194a35945d58cd319fe0ce410885dc82ef07140e1821300b600b407483a707420eac1cc80270ada0fc472285a1194a35945d58d6b02ee33fa2d0c6230c3a009c29281c503821d7c0e1805b0b4219bc6558dd91a72336c6838de5080a02d428b89888cdf07140e1805b0cde327468b8cfb09421fea337c6230c3a009c29281c503821d7c0e1805b0cde05dc6738d4d1cde02d40908517129519be0e281c10ebe32646508cc301c6113c22f8e43197505de0e28405042205dc2eec0b512dd16860e281c3195e343c7148dcf19c2350c05a82110242251a2b6c027000e07140e1821300b600b430a86270c3a0eac1cc86470c960a3c35b824517c238dc1318c8709a21ad419c856d1a1e38a47138e311b9e363c3408e2c8adb15b46558c9d197e277443d456d880a380a19cc0e9074e0e841d58399194a2eac2028d6a84270e9c0e283ab03862aac11d402d874e07140df83ab0386334401689fd04260ce42b683e7161515b63138623042600b40e281c3037e33441d383ab135208d400f805508520fdc53180a9050e09bc4fe8491190e11bc6fa8e031c1a23dc7044339842600b40e281bf19a20e9c0e086270c3a0eac31683391352298c11a8c870ebe1ebc31c848e867318b40df8213005a27f40e28cd10c460e9c1d581c312520bb4001801f046a016c1f2854e85db00140288df0842700b41098a6301d2188c30a82ed067218fc00185511acd0ce60e2856c865f07140e18021084a0152176c02d0426298c0e281c3190e18b451a866f14d10a6e19385a1009d084e01683650a8e27aa019cdfb1c2637c46d38cdd1a7a0cf46c5402d838a06fc6688cad005a252401982131b9108ce320890e842737ec32089eb074e0e84313861d075634cc4ff91a900fe12141198da71c2637c41608e09041a115c5b5870d172500ce0e281bf19a237240e281bf19a232b40168949138202a40558491006609bc1098da7001a07140e08e031b4e201412586730112009422784371be1084e4b88cdd0012023e13788b28067189c1d586f9074e08ec13781c5038218743af80330426122c176808f07ee05bc14d8e67080a38b214dc3f702de380c2028e2719c20a6c71842ed9bc2376466d8dd51bba0a6e370845d0ccd084e0e281c10ebe189c30e82630c6e1ab40f18027090d023e0e281c10ebe09bc1d3808f1cd6339c00487ed10ca23f40f989790d820b2c73987ab065d023e0e281c10ebe189c1d586f9042207bc4328861100622ec47c803f011e26ac72e886f19dd023e0e281c10ebe188c313861d011e10cc2438a8f170a084c0bb8ce119d6217c00242138012018401e408f804e18e40f182631aa100ce07483a707420eac1cc8d651756334c1088009116500b665681c5037e334407483a703820e8431383ab073237d4176842b108a3594019823b17561a6420182111aee1be44b78a8f171a1b846b9802d1ac21d7c1318cd300be2d72016ccad1bea0eac1cc83a701d20e8442280331756100c0e282ed085606fc668823b1aca08444b786270d321be45c6829b0386276c0168ae91aee324404787cd22ba0b941f083df1476177435c833912be0cd4402403381d207140df8cd1108a359464882ed085637d4656808f074e0e84313861d0756070c699863f12aa27fc6b591a9042608cc6bd807f07fe35cc4b789db15d22dc45c7879712ee254c4b286f700662e342ee829b067125de0748d731ad6189c30e8d6d090a115c5c2484585da37d4656884505da10ac6fa8cad038a06fc66880e9074e0e644bb897f05ca26f2019c1c50386262c5238033171125fe21580e9074e0e6429382e5074e0eac11d81c5038228ec7f989710ebe25fc1088e0292ff336c00488748d33189c1d582870f7609148bb86450dae1a64533497785da10ac4aa89bd12cb0bb44ff81c5037e33442938d33195a37d41f0889f115244848aa8a17001e1e924aac1c5037e334407483a707320b92215c6230c4e10c4699842a908b100c1ff8e031a6637c2176ccad1bea07140df8cd101d2188c30a855112aa219442282ed13ba3722176c845038a06fc66883a7073203a41768e1b038a070c298897f1456372401981f0908b03a44224955838a06fc8ae895514a60f8a4aac31f0a62386a18fc0e91ad107ee0748d5f0a6236720cecbbf007905061258066822b07140e08ccf0ebe34d2074c0df0282149c08a8df101d232b469e800b033a37d41d381bf0732070c2a588750806380c5168976822b03a46568d3d001606746fa83ff022a143462f4141837e070c08b4115833a37d40748cad07fe34f40058a0c81d306740a081c5037e045466880e9048a0a0430a862709a607ec2264115838a070c4aa805b07ee06fc06f81170a4e045416580e9048a)))) (q (q (ReplayFast.packedGroup 6 0x24601791771ce20e9c0e281c107420eac1cc81c3009e0ca4016862d1a66192c04880250ebe19cc11a8097032e0f5204bc02f004a017c07483a707320b94684829b09fa2222048c3990742013c194862d0c9600bc8bb8627075634cc37c8e71005a0a3c30a84d1063203a40a38623074e1874176848b065e0f041df85db13961c9c11a89f91a121a8404b8a191286083404843c1805e0eac699862d0c960e9c0e281c307aa1424215874313990cbe00183ca85db0e641d0804f065200b4738862d0c9600bc8bb8627075634cc147861509a20c7c1d3899b05da009c01083c5046a342404b82f193aa250a176c04f1ce20e641d08329005e45dc016862d0c96266c07483a707320b9400284fd04370a6c684419780a610aa0b9c00309fe0f5a0a3c007028e00bc0e2805f02e6086c0e180550782065c1cc80e9074e39c41744197843607140b981bf028e001c01781c10332017c6688197196603a43118615038624a402a83c1053639c42a8429b8d42185431384d1063e070c3a48a0101fa03e45134173843605cc003802f074e07141d581c300a60cbc11a421b82e6086c65480171941086e0b983a707420eac1cc800d001629020cbca2502e70bb40a3ccdd002234f2044c85b14b62d92032c121132e1fbc0764063803e147a017ce131be200bc22780e31a79018618f87210ffa018a017cdf1005e001c00a8cdd00bf07140e08084805f25d4643802e806f0a6c4ba402f92ea06fc0e08af71b1625d401787e3108200b4032845900be00dc67d80e31a4500de22c831f038a06fc0e081c3031600dc53c8061112605a41318d51194221c42034065863e352c689816900c7062c0a3890302a5017e468889d00be340c2508b6480bf0c7c0df81c1031600dc53c889302d232844f68d34806f07140df81c1006e29e402f8962806f07140df81c100ca018c4a7402f838a0704017875f19b900be66e8975005a00bc0e281c1011209a41258173006e344c6818d1b08ae27ca01bc6a5063e1e542be804f006e0b2c4e8882c82e707140e0808904d2146c125802d063e0e9c0df83a107560e640e181730316000489082f1032e36cc6548a4108ae04844df4197995a03a4457894508ae37520b9c0e91a26340c68d8c9d08ae2512017c975038a070418c8001224200b401781731996341c044875f0496146c1f44173800244843d2889d117a07140e0817304361a9404482690496146c1788ba3032d0bc665d8db9115e377210dc173063e062c02786e321ca15f41d383a107560e646728cd719b63474677821b04de090c125826d0a223c2c673421b863e25e460a85a90e2a33dc6738ce30922151c1b186450f763c2c1f682f10e7505ce18f818b009e1b8c872857d0c460e9c0e281c10ebe339466d8d1d19de092413789790b5233dc67189ff0a8e05ca017c02d0632013c2be81c5038200bc3af8ce51996438467786490502086c316402f8632013c371800122421e9445e857d005e3394220802d1996127c68a8cee805f00b4027857d038a0704044824b0a3609241378281005e073c889820713b20c7c38a86a10c9e2e7c439402f863e340c6d98ca9005e36ea2c2c587223d12162c3879487d3340c4578c9c80c307140df81c115ea29b4030895a80ff0eac1cc894900fd054e0c58b80806f07140e0808905da00dc11f815287cf1434884408f840e023a01bc01d006e146a19cc01321e900de01b867285db07040e2875e84e70fdc3d042138426024c01986230c4e18b431c8433003e0bb2109cdc901d235a41d383ab046a03a41cc82e50536084c2a38272853706fc0e08af684e70e9c1d5823501d20e6417286230e4e024c3a08b830427277431183a70e4e06fc139829b1c06084c6c5429b837e370c6c28db50e8e062c58f4273837e39bc6df8d990427083c0c58ae4822b07140e083a1075618d40cc826c812700cc01680e9074e0eac1cc864f0c8e192c1f383e905ca0a3c5f08d091ad237246c581c5037e27743f9818b012602544ae407f89720a3a019c033022a19041f9403381d20e9c1cc89ef0b4200b408a8641042618741d0862d00fe18cc31786310c4618541d381bf0382189c3128af70536121419c857d0a022a24268800504e61e0418c85850a3600ca2c2c007038a0704014808904960c7c68487950fda361c6538d8510b222ba19cc6150c460e9c08a86410c4a18b4319862f0c3a0e6450f86b707e209ce1d383ab0da609cc122852f0b0a1f8214dc6150c3a0e642cd8a1f089a12e435b42138c8218b431786150c4e18741cc8cbd196613442d086b70b36287a08ac115032a0e6407483a713de03a46b483a7022a193c10183ab0c5a18543138cbd005a32cc26883390bba08f414d82128bbb193c66f8639074e0eac11e86270c3a18b431b848f190d084e327820504de32f424881c50386015400382131a110ce61d381c503820eac3af8a450479084e38a8d8a822b07140e1821300b632b407483a7073204541d083ab067235945d58d61001a1f3a2d0c64b0adb151c1f94339842625c40748623074e0e6417283391b92277432587270a8e1d0219cc1c5038625f44b6803513ad05de1318984822b07140e0875f0386084c02d802d01d206fc313861d075605dc00283390c7205bc0f1844f0496098c533848b053615b408a8ca5193a32dc64c8ca1194e) (q (ReplayFast.packedGroup 6 0x128601d862c8753190417b8a1b0a9207141d485e707d2442c2c7814682bb0c840ae446386b20012113c223044e04ea21dceb308573b3415c8ea4883b139c20e83d2881317b41e984e707610fa628385330a150f2e20d8056805b00b428343c784220cda016c02d126900c60168030878300b448f43b1805a24c21d5c02d13450e9e016893e874300b449c4399805a17521bfc02d06fd0b7e01682de870300b449b437d805a1f421acc02d0c110d4e0168e3a865f00b41ac432d805a131218fc02d0d050c56016884e860f00b41c04301805a0d4a17ec02d0d910bc60168408828b00b40a242ed805a454a16ec02d1ca90a0e0168282859300b46a742c7805a0c52160c02d1a490afe0168cfc857700b4707429b805a0c0212bc02d1c1508f60168e24843700b417e4213805a381a0ffc02d04ad07ee01689f6838b00b419641c3805a244a0e0c02d146106fe01689c2833300b42e84197805a13820c8c02d0c51053601682ba828f00b41d8413b805a0b1a092c02d0c560fd42f3910b0a0e17641be41238ae2064439382dd0231045631582e304061d0433683130ae21c9a084c4670891024e2fd846302120c1c5a7406180f2446a02fc02d0c9616f42a3910b12660fd2029c307027500de01680df004210442a483ef07e618ac02983d51436319c2738521126500b601b802c80a718ac40d404f851e0922017c6350c5900b630a861d005a00bc2d18399074220a2019c9ad155d00be029802f038207140cc804f1b3a00cc7278061037e33440a6404f805a1c0437e8e8e805b014c019814700be00b46c881fb012500b6016805f005e07040e28199022a013c18f8147012d045601781c1038a017c0cc805300c1025e29880939492124403fc59b0899017e0298033028e00bc03f802500be113c01680971a22349c3d288a90125025e0198053028e1e9445e80971cc6393c074c4990879025e0a38033012e1b8c8e187a51152185431384cd00a6188c07485510f920c7c0a381c5037e070c41085310236253477589c507ee00d402a8cb4812f00cc029831f1b3a36446c98d010a62239203fc03300a6051c18f807f1b3a36446c98531149212640168d0080ff00bc0298147063e01fc37190ed005a025c030c14719ee349c6ad816900c1025e08d83f70bb601fc18f8531005a051c01980e90dc643b402986230c2a15441d381bf07420e640e182c905d216046fd886913b1024e37e831f0a6239844348d2280ff00cc0298862809f00cc0a38d91139e01846884033805e025c0138025073218541d0861d00660ca402785a30492091c89c811518e6258403f4033805e024c01983c70c59025e017823307420e6404b804f0652048c0178639012618b2091c3990742013c1948093038600bc0e28929074e0eac11e83a10732013c194802d01d2014c17482030426342204bc39901d2014c1d382e9038600bc0e2892907560a6c09186470c5a18e411e82030436025c27d8124812f025c0ff41238c2a18740cb85a3038600bc0e28929012600bc31686390c6a048a0cbc59b0732014c30a8555032e191c25c86d5005e189c1d58c730466299a0cbc39907420ca44a480e900a60e9c17483ab04920a3c3278203000a065c316429b805e245427d8a10812f025c18f421b92e232dc654820f195507fe18f81bf0386312a04bc09701fa03ec8c74097863e06fc0e189e301ee2bb2048c6412351014e0178623012e014c04881ff0a020c2427241ff812200bc8a281fe8123014c1d0861d005e024431a875b0732013c2d9832883ff014c01780910c720e8431186150c3a0e640ff83090652168c08a824683ff025c029802f012218c41d38639075608f4313863514ce18ac14086d703fe31dc1244125874e0eac11e83a1058207040e18cad1b4e380c70982bf1a79014e01780910c62188c1d387270c6a18e431587190c2a0e841cc80530eca0ca4309804f0e7614040919145005d014e0178053228a00bc31a86310c72048e1d383ab047a189c533831f038632b46d38e031c12383469e82150dc21cba029c3ab0c4e00bc31a863114ce0e8430e875b0c460e9c3938639058207140e18003032e014c0918cad1b4e380c7048e0d042a1b845b78ba90e262e9a091c3ab0c4e00bc31a863114ce0e8430e875b0c460e9c3938639063e07040e18dbf1cfa3a147378cc30dc208544f38a9317522e9c091812510a1065e01d802f0c6218e41d381c50756070c11e89291be9025e048862b005e18c431183a70e4e03a41cc82e50e82149c31c83ab046a151c6fa8147063e07140e1887507ee016c1784091a2ee02447388077012e37d40a6c02f038207140cc83a1073200b4194804f048e15f41258cdd1b1603a41d3839905ca05340b48d3c829b051c3f188410fbe0c7c0df81c103860524036844f0892124452480fd1349025e6fa83ab07320a3c30a83a10c4e0f64269824914061132048c02f1ce2051c30a861d22ee02442be85a3005a18b432587a5117a053404b802108560f3c2278d091bf61a8421d414d81d20e9c1cc82e509f6086a04bce71005e45dc048861d1a6618b432580970c4e0e9c1d083d707aa122c215814d04c60b0c43f414d874e07141d581c31399025e0a387e310821e9445e83ab0732185430e85a3005a0a3c2be831f00be113c12483191a121a840a6843b1b25) (ReplayFast.packedGroup 6 0x1fa425c849120f23d0c270907c8f7301447a186330c6e071c01d907103fe0afc13790790f722526248849f059241ca44bc0510b4a41ec31981c7101e18dc40a803b20e218ac37e86ff20fa252483f854720e60fcc340907922d6324c2ba8d4086bf02cc44b40ff8316040407f852705960d7c0838204929f03847fb47b585961ed2433c00310cd226e44d90fa8673094419c436f818e21f41b780a8929b014483a494b85c205123dcd0791e86203c3dc88149293014401d907120fa41fc2a383148cf338cc30942c98c560fc431583f5089a0b2422442ad855a19e24a3c3a5073a09b44a2c67d048d250e2c5814682d7100c10887db02d50ef6006820d07790dd61ba8be48b7b0b8c08e44e58b7a3a1c272443788b210da439c215001a073235cc0e110e5176e2ba86b88b5316a42ed479d8ade475225cc4b90f39037607080dc8753037c1d44909802a242214ec01f053924fe31a91349273191c51445b1804a16c2116c01f045919de3198676838b037c0e242bf8c920afa3a0c4c716f1035607080d4854f037c15345d78b82175a39ec6431aa90a2e324828a83db085c0f645898022162213ac7410bde1cf2085c27518c1013631583f3000a0154085804c926f000c20ec64108390afe65982811ab208043db82bf04910a861508c6b051d0c5e1628316926b005c00c884892673ccc37e8f30926313ac36e49299ed61bf47b64317846e0c5a0bad08902ea409a27cc2af09f1247e42f8f70922712645dd49119ebe3d5422c8ee890e31bf47ed47ad8dfa415a2f2c1bf0a1517762f787ac8bab175443885dc890f185c30f848681fb0aa437c40fb8b7e17940a340338066269407e80fb1339179e4288ed5041e3aea2c8c5e70b2212ac0a3481b8c96151c1f642bb9036165c0a3425783f6119c23682bb04ae1132481c3ff07c10b8617082db0275138613884e091f3166c22248f788de18d48cb8a2e8763000c1d883f28f3b192c2a3862d062a1144472858b0f3923962a384b70c96188c1f948d9837e140a463c3ff115f125c5dd429b8c6e068414d8be691130c9409d4835906a26e480e487f850e091403080ac90fb031c426406580160192439c59d088e12dc25585090a16058c2b385c9028d049e29882d5024d21862518bed04e2218447c86be883b103c20e47718ee21b02367cc870b36113c226849117a102ae05586cf015901ee03d8004852f094422e829686f30de46904871841a08547ca4863842a146a42fc2b91fb5214675a9039042240722eacea90baa3a82427c4b308160fba422c467028d20a61fe8186831f324c8bb818f22d519ce31e8672821312ac084418f8c5e063c4d78d409037142c28488058a82021e2918146810b021489880868a9b192c2a6459f80a20e3e1fe859f071d1fee2578448883b18c41f983f1083a18c41d847f3a2ca04023f0c0df0a7604bc08c44c3823215e43a044b1898612c23e8c5c5028d1576276855c8f931bf476647a18032003c75247978f2e006400a800f1d291e5e3cb8ea700123bca3cbc01100163a6a3c0c61f23a517ae2f58bc48ebf000c3adc64b0a8e1d3e28587498a0e0fd488585e70b7a3a1c0a343418a8e153a16fc34105bd0ec62f683b08e8718c40108365124e28840cf85670b8a17b420e81468adb103c320856c8e6f18cc8d545f18ae223622b4c5711925024e2128021124e024c00243458c8a15a2139c1eb0009061e00c8cf481e3009c31c887f03c60acc10380f1007e143413941658a12141c2c58539028d03762ce847108ce11b4290814702be17c406e415f82ca057c1a281868e5f117c6c0455d814a157221ec49f08b210f201ec03d03dd1c4e32782028717100c1c588c0858f32f40ca84e7058d0ef643e81cc8367115c1de416382be06cc0b1459f8a4e2e541dd43e78a0e15f41f3407b977a167c5fa832700f6058a37bc20f14a91b5e8ae885b07be31741dc40d58b3a035428541158a96045463e40cb81960212153c549024903562ce83a70a11025615380d4807b025401e4125824a142a364c3f522160532363c59b0a1115a63dd86d6886315a41f284308d73187c2b5819509a51ad6510841115311a962f384d08cfb0ca41b68244899f19f4267437b86f6155234cc5231336148c281836b07ca221c30c86170c1a18d4318850901be00ec22585510e96133434c86a1a09a3e6481390892106005c0ba820f21f11a666e3828d0e6e231a1b5c3d100061422189c631226e34bc189891112290afe1b582be8d070d1c09d467d86a2388a0d8c5eb036106ce1b781b280c313cc03040f98cfa03e44f180fd13ad03e607b80f916e919f657689b101f62b921b9c03b00090366009825108ba1b8406c4031804e193c100820312ae25a41b980308ce71bb436a466f98e618d488b8191145d19b62908146886313a4218465985aa14c4081462989da269a313c63d0c5e19f2311c5750c3b13a40a3454d8a9a0fd230ad0330dfa40c2304cecd0dfa3b3a2fdc74f041a085482845dd9ef608447c245db9d820ff476145d5841e3a8a2e8c5d11d823b0c1fe8ec68ba337142d4c403080a41c22d1c20f1d8d12c625881468b4326340d845338d8e365228fc5910895146e7ce82b9213d144683b845921211396327917f2216179c0a344e192f213160c5917482a700440b4815280a7045c08e857300a5))) (q (ReplayFast.packedGroup 6 0x125c03742ed89220fb205dc03b05d902e687e844b08e6051a04bc0970172000c2538f7d204a40ac81380bb0c7a18fc321902f2066406c093853105aa3cec1518f0311f6004443a88e111c621941fb811f11363aca151c03b227a16c442983910ade04d625f814681ff00ec07f41118702140a07fd13d08e213fc2254097817240ac31f80972065019e12580b300cd025e25390271efa00643808097206902e68158641014b00ec316404d814a00ec00183f10a9a086c0a38a4d088d00ee01d804d017218e4253403b817218e40268f7d0076013405c863900a303847f5403b8076013405c86390c5617d40288eb30802439a028c03b017218c431a862b00a21bec15482a280a3002c09080b90c6218e4026902b0076014408886e1205e1b8c87280ff2036297416a86ff059640cc464903481ff02e431c804d00761b8c8e1862b063603fc79d411181ea18ac05c803b027a186c0058639058a195409a811103f1195605c800b0c720b14026818b02223cea30dc40d0a6e0fca088c02b017218c431c804d205600ec02886350c5604443c88873205e17ec11b87a50dc22dbc47687090cbd04d607a802b024204d44e445f5809a02e431c90308a37062c09087f3132d00ee05c8639007601348134051817218d4026805110290f0e37e908a867302cc3b68f16809b013401d83391f310d7e25e81468673013401d81d5009a00ec844804d017218c431c803b0672421c15f86a08673013405c86350076421419c804d017218c431c803b0d410ce61af86e10d660ae407a8339027a005c02680b90c6218d431c803b058a1e444418f45031643d4589824b22fa091a1afc03b0172013431890828673038401d804d1ff10b26155884c83af429c0bfc6fd2151026e0eb8f4e809b000c0268967013602e431a84cf01c218e4162862b01be07e40bf82bf05921bfc82d876f1f4d0b267d1876f20ad05fe05c86310c6a1a2c7a48ffd2146427c84d851b0ca9026e070804d0006259c05c86310c6a026c3458f491ffa146c7ce909b03160ce400b86e31e3643d48a58265049609141af86ca8137013415f80b90c56026c7c88fa30f9e003475290e70a8e178a04dc0df002e1f3c00b804d05e2000c4b382bf017218d43158f41209e3fd482990571f92062c15c87a50f720ce487a86e30fc622f475c8f090496452c420841101362212062c00d00263a62052c40d0189013602683c3017218c40529055213a2e6407a82c8814b013405c86310c6a17d484f849521363e7409e80df02fe0ae419c90f51e361bf412590a1048e09144db80a510cd17d606f804d078618ac05c86350c6221cc31c82c50592414c82b8f910dc20ae43dc8eb921ce151c29b90590c361d1c5fc42c98f9e05fe05c862b002e00340098ea51de2104487385370e9901361e180b90c6201347a08f490ede3cb2076c0f701d901361e1862b017218d431888730fd205fc26780b90c6218d431c862b01c2037c16281f9009a427c24a909b0a363f5432a90a2809b02e431c82c501be038402641f9993e06b42fa83f482ff0f0c3f4862b017218d431888730c72038406f82c5033607e4026c04d1f4605fc82b41f9817218e416280df0c62414424a8f9d0a363f54138801703161c5457c849f0592423a026c0b90c6a01348298f911fea1edc7e4404d817218c431a86390006083c1388c1510ca21740fc91210faa30dc7b88f771f3e062c370899315e202641fb8237016601323f4c0b90c62415484e8fa10edf005c3e7465583161e2c58a43c38ede07fc13787910caa1fa47a786fd1ea20b241e18a088fd31e4405c81ff04de1dbc3f486fd0caa18c431582c907860fc450484111f4a3b3c15c87b921410b2605c8635059212e42cd8c87179e11b450f47e9a15a3e8c40f80170e2a124424f82c9212919563de87e91f4642d440f80170e021c5432a90b28fd31bfc37e90b701be28247d38fdf0922208a3dbc6e103160ae4589476f81721dbc0ff826f0f2218c431a849501c2400c7ff86fd200a282425c84910fd226ac757892511f91dbe0709000891b08143db876f072e0ba2240c48107a10f0e05c862b091a442c0ca86a50786140a246c3e509191fa605c862b0822439c246c7e90bda12323f4c0b900061fa2439cca31cb20fc23f4c3d109fa06523e5c0110e4105fe00b8082817301442d2817f1e8602e40e380e11fee062c7cb81df0fc61fb48b988590f96412c3e7894d0c5e41dc83d82f30aca092c78a8955048d1f2e02885a502fe3d0c05c81c701c23fdc0ef803b20e20afc0ff907904de252438a47b990e6249442c40b980a2409405c894e84b345043e5417f80a205fc83b8791209600ec83887e920e6000c7cb80e11fee02e481281df0fda000442c8865100e1f34879894d1e2a0d8483d8ec1186e031c10383ca82ff01443c8904b0c5e18dc4a6902520f6083c7cb81df21ee30da05cc03b00a241c42d280b92096055c3dc40b980a23e5c31981c7101e18dc40a803b20e204f4315800312a641cc44b8f4312ce41e437080b904de09146b1826104b205fc78a8b5f09121bec44a40b98c6601440e3880f0c6e2054001803b20e2225c7a1896720f21b844a990731f2e41ec31586fd20fa151c4db83f309220fdc33380b9089e2d7c46f826100963b024aac24506be219a4a9c0510b4a00ec83882c905e2) (q (ReplayFast.packedGroup 6 0x3ff24bbc97f0c9a3fd245fc44f07ee1eda2a2c0df0a891e4e00b86a08d7710143c98afe8d3306d44bb863f2009181624b86a088030ffc36e43e18076274a0dac1b50f8d0ba645f86bb060a38ac17443b18c0a262a0dac699076225fc699802f07c21eec14081b5068a13ac20043e193361a641d8897f1ce23fe41448f371ff612646998ffd200600bc7f5804107c2220c7bb82c505722fc24cdc699123225fa4b4c27d044d012e241804a923315b40df48af82e21bb43554847864615323b5c4970e611b7623083df0a1a228c28488b712311a6634c87c68d4329244e9915a8d3325fc7fb83b11ff63fac00d86a10ed639c43c8803b0d32195436e46999ce21dac00d8ff91ffa0ff445786988d433fec1d88feb003646a43b58e7111e23ffc22b8ff90d423cda3b5c0a510a11b76808900d12d23ce234cc7910d0a3cdc800849918da2f4422c81b8895f12643a843b187623fd21f9d0e521da1eec0f881ef059609bc8b588470db90f867ff86e120010ec61f08feb0ed63ddc8908017000106fe2a3861b07e6442c1fa8687037e0ec434c84ae87c3243c1f087c690971e9442543e187c23fda2cfc26f06890f867fd897f133a3fac4cd862d0b3e267c341801b201a0ff41f087cc933f1a0c808459f8c5a00ec4cf87bb031e14e41b18697068a09bc7fe859f18291a5e34b84eb037e1dfa1b1c03b06c5267e7fd8ffd20023fe4300c4970c01167e00d886522ba216c2cf8ff8933b46a47f5862d1ffe3fdc3418ffa933725fc4c8c5ad0c591dae7fe90030ed63dda204c02121ce104420483f0931b0834081498ba0321bfc80b498988ae03a24c2c0df05d525f64be900a9307116438d496592ca0fca4bfc977200925f637e900892ef1bf480142c783d645541a7416f858e05ba4bac64d022a18b208fc11f0cb125c61ff842e92df14344da491d923a29723a4c0df0e9125b60b089e1052125964b283f0865b0cb41f747498e92286a472c89d030d209e20288e4870318d41c04407802a101a2e5c6450f76324c2b886868287112c87e85ca820707c44328803104e040a02ac14300a91f462b9856f00a90e86247848b0a420e8450f44e789ce1f423f4c7e91e2525a61fe89128b9f173c7b849658a6e0cb24b1d15103e11ac637f8fa28b43168408b46af8d4a142a1f4c52307d1175635885d50d5d12b61cf828e82cb05942c9850886bf1114256835e92c313ac63945d58c5e3302045c02501150d4631a893f222e0d4435645618c6a1582257c4e9029904d6257813486a30d440604479881a11e2223d0e918e61bd2072c0e50ba9102e2ce84471436102a4afc03b0249257606f914892b7162c34c84468f6f000c01d83d28bb3112422584ad12850fa632587b68577148c40285e505760fa41f6440d8a42103447c85d9079d11e6084895b128612dc23c49598dfa3d821d8c64b09ce0be4281803b077e0ec2336cedf02423eda06dc5c50cd901ce0108a3c80870aac27980730086036a472c6e112b1237e2908942855f2d9c15788de895317342f044518c9623942284443897612dc2218477120e10641bf8503000615cc25445f791b6378c2fb44d787260dc426b456789de10a21f2c47101c2057a043c567010d0dae4ae85410a6e11cc25583e5100a250c1b5495d8a8214dc239895b8212250c22240bb817644b235cc4131286051c223830118ce03842c846b5828e0e440b2440b89761ae21e8c4f309da1ad209cc0210822102c47c83d118ce04e2240c0250a46120246ac52311a925661488c090ac5255e3c285dd0efd102e205896b21de18ac273892c92ab287c2ee89a0855b19042078631055923e6001803b07a91876239852311f218741e948459fa23d140c58ff88a570bc429545918156036c5db839716f911ce2368844873311242c8844a81f711cc23480fb073114ae2a385dc88f31a640a3441f88f2107c010852a92a70fdc0c245bf9cf216fc62a494f84c6236a482c63508fe148c2c6899a8a8b051c0df85450a150d3e45e834e89cb193c28384e50a15138e320910b09c60fca428c64d05f2151c27285068cc3003448245e78bce2144330821520b9253622f87398e720ee24a4c00f13c2377a4a1c5931285241e2398469028d238e16a882c91bf2d9c1db839f0d95218e431842a8cc30834428456384221982271c417028d06ee3ab8231026504b63c8862c820700fc09083f71592040a01ac5630376138c01a812c854f0a9c316489b9fc21bf47f14897807635d244ac13b050622123cac03b105a274c3ca4885819a2132439cf1d037306e431587af1e0506e60dc85ad102b3c8c37e8f208fd31bf478847d5842a0cda1f0c03b22ba216c3ea83e083731fa400d881503723c5c1fe8907085d2056286801b1029217679088238dfe3c9240ac03b0a0e149c0dc86751e2d1fce630813a8fd33c7431a8f148fab149c5ca842e8f6f1b2439d47298076076a2d6c03b0b591c2607083068df7149c377c57d118516b62a3812486c7063c3dd83630a7216b437781be83733c743178f1a836f06dc0dc81488d4300ec7758b9713bd0d8600086e3224243941b0468d90b221941b046838076006c32ac7e30f4a22dc1a7c89d174505c61b6868280f301e434640af815e0d3c0b842c9872e0b222fac62f16f5153611382008803357453343818c621ca430f83088637) (ReplayFast.packedGroup 6 0x7c487c805f0b9e30dc48f90fb2165158e7ec90fb215d04967ea86e321ca017c85088e312f2149c13881250aa745ec84e452b94360a9c2be86470f4a22f43e7908f1a92427228fc25b084f1f3c841405f85f2151c29e805f0a0d0d8e1b1917684b7096c3a18d3307030f0c844425b805601441c084270f4a1f8c3ef84cd075202441b285270a8e147c1a790f304b5147e7eb88e32151133626690710caa421226bc33d0e2e2e2a266c7a511fe01448d48f0b0c7e422c6d5908704e21b04392887a884f01441c08f99012216ac7cb86831f3d0f3e24f84e0870342041d483650a4e151c7e988e3212d0c268bb83090f020e021ccc4eb0999096e7608a691e2906f6138884b1a921afc04e845508ae160c0de419d8c6a0f3a0cbc631079d03ee48b8d891bbd01be465909280a301442cd844b08e201bc812806f13ea166c028844b08e20c1c037819700a2049c037902680a3166c0288307089605e462a806f04b6113c07d8197812e409207dcf81206e038c820405181f601bc028830682f3166c0cb411f8bda0fac26941118dfa40f207dc06f022203ec781411180de04442a9825b13360c1c04bc6cf012d0446037859b204e04441cc825a822301bc81382f1205e01bc2cd8307094e11343718f3b031612448a5851481930bc42d58091007614aa062c009016a100c108819c80df1c2406480c50b360c1c643844d21fa3154001803b01be143c25f806f1fee036c088406f9ff2124422787830e623abc7fe89fb200a15440378599084e2294103805922ca047a093c30700760bc403b8178819303246438471060e038401d859b011a031428785c31ffe3fdc2f381eb1ff21b3c7fe8b8b13f64004093900481931c24064439988f20dac4d28502832f113422589a508da23e40cb850281930e640628eff002603242a98ff6819303141cc859b060e112c7fb8ff9000600ec4d290d701910e6638483990036204a1ccc56b003603147e1859b089a0c5c7fc84b90fda2194405433f98662d941fb850d0af5064601281910b610c5e7fc82f120010ac62fc8a1e855f100c2b14283898221fc736425b8fce21220d6cd3b02760a0c63040c9835a032207dc0111ef9025e04b84a0819311cc1cc40c583d204f407d83d9018a237428f861f0b360c1c643808d052a128400184d7055e194429c8503067e15c42b987d10e6a1efc11b831704ca04ec14180c904b60ac226bc59b011a185c35b84d7067d1f4606387d08d6f183c31f86b7067d166616a853112c5147e28f8449089a1664180451f897e04d4180851e91bb031407d83070b3603fc643844d21fa113c2f389b9102623724dcc03b07b22e2c26989b90bda2e1a4dcc9df1e8616941fd9078936f037c53449b5a2ba1a324cfcf5107f642ba46ec7cf20e90bbe76b820d186e4302062c0c5133e03ec4db89b51de23c6c46e82ee936b0c1c001859b190e08644da49b7933e03ec7788f15002e204a4dac46d135f04d4226499f81f6004c2a980fb00261f3c4cf881320e9267e07d8013060e321c4cf803b089e27ec859907d01c63e924cfc7a51152166c183844d092201bc40985a4818b03ec4cf89af018a3c6c3e789b1802e3bc24d7c0130aa71e9445482ef860e00ec17740c58c62154c17780c5147d0bbe2cd8c87134a0bba4cfc99f1e2a004c4cf899b01f526b625083069337166c183844d133616942488a4f20f926a68bb90a08aa7154c49389a588ce1714237859b0741268e28685888bdf17bc50f46d787fe1b5c34649a19d963c2c764403d803608343a883ff0079267e00d80fb1027166c643844d089e204a4cec53111c5208616a88209337166c1ec803b21fa11348bb869b09a50fce32283f2913702cc66648959f423c2c7cf479d825e1682151c4710ff60a8a1e9c02508e2214c225863103220f4a368cf4511963b0a057c0af0db5179e00d81de874f225414191ba835b12dc2cc844c81f7266c07d8c870b36113487e81ad07d612dc06d8502863f359c29585410a6e241a0d6c44f0c96191c0bc859b143607a41758c550c8204f422690fd07d612dc28181ad0a1a0e4429285730742110c11b879713be226c2f380f882f3166c18f833f011a112c30785f881f7166c0f483a701f60c1c19f844b0006113423881750d9a17cc838865102f21e7207dc59b060e321c87e80fb222e11b41d08111822223e207dc307190e05d42cd844d00060e9c0f480fb0ca21b44366877f02861a9c122479d8e66140a07dc59b089a321c34d907102f2140c39985390efe03ec0a14179889e14341c8879d09ce15cc0bc8207041e083402c8eda8d37150c2dbc5b70a050e9e2cd863f0c7a0e9c19f808d089611342f985f98d6e0e4c1b8918a8ad7037c18343a78b360e9c1838003190e113487e9117043211b40a68a1e874f18fc2cd81e9133a0c1c22580df130a0b1422690fd02ea12fc2a88617091e0e9c28181970ad618f431f8d3b12ae1a9c34d82450a5e0a0c10382310f2e43e21d3c44d097e04f41d3857321b217e42c08fd08aa3139c2a888d8933b18f42cd844d21fa134c30785b70bda23624aac5170b11232e1068925119514ae3638d670b360be42a089550b8e1e14295877e86bf0f24291835e933718b401d830691bb005c46e49778afa286a0dac1b512ee262e7f586990ede3dda1f3c459143615241f346998d32))))) (q (q (q (ReplayFast.packedGroup 6 0x22aa1a0c07b0681155e3e9819f0836155a2a9c4591485119687a888d13bd0d068d08341228a08cc2c186311716451423286050fda135e3468eca88cb01448a28f9b1d8a1a3447d8552868301440da834108ca41cc30287ed09ae1a3476044d789ae00044038a691f2e3c54879907689af18bc78589fb217a1bf485f4465868201440da846507ce181432a89a10caa29a432988950aca429426b8f1c8acb3c2c78f833d215911961f384651d890f9e34683cb10b60f9a232ca6906c33e6c78c895521290d0623285650b2a0714048834106c23b021a0c6410e9e151c2cc820d0fda195443283408b33195476445958aca160e1b08ec28acb00f42b285828aaf12cc32085568b0741c401e856500a206d42328a691e2e3e6419e90888ad31e9445e845912762e844ef45658c821f4c0cf841b06ca12cc2abc9650a8e07042c685c712ad119602890810b5642542d684648aa744b478c43cb936a240a01ec051007a06d4070805e8363004c4d8406f841a3b1a02fc051007a01ec0da403d80a200f402f8553007601bc00b8f9b1e5a3e741268499041e0f2c2cc8fa122ee3e92037c06f0aae06c43e7803b0d1642744ce89a88aa700f402f803b00a2154c00d8017001a077c7cd8f2d1d4a3e647ce824d0812083c1e5872c8aa7154c2abc7cf1e91154e01d806f03621f3c2a99082898b41e48bb907c8797127c13884c517d90d6e01d80768363020c24f82710e2a1a2a037c7cf211d017e01e803b00a2037c5c5805f00de06c400d8017001a0f640ef8e4d1e5a3dc47d08ea5084a1edc138844f180e20445d841b180de017c01e805107b200ec5c580df1c9a06c479a8a4f06b506c6329803b03622e644ce835b93f6267a0d8c7a5117a22a401d800307f606c443c85a480df017c01e805100de006c00b800303be10747cc406f80de3d1449b80910c821e947a1835b1e9501be3d2803b1716037c001806f210e24dc048864120f206f61ad90a480df1f8c8b98271093e232c4358c07013a081c2b28fd101660f2a02fc05100be005c7cd405f80a200f402f8f4700762e2c12783fb2125017e01d806f00be006c00b8fb1126e3eaa037c5ab1eb1017e01d8b8b0fc645cc840806f049e017c84941b192263bac2ab84990fc645cc3d288bd0fda23f40de405f833e062c1388752807b00f40d8805e89370ffc00687a510ea22741f3c527172a25c2091c4970db9017e01e849b007a048c02f805107ce3d1c30286e30b063d341f9820f1e910f9e01e805f07ce18142b486550b8618fc4878f428ad315a431f91a91e95048e01e81230937005c7964123807a014402f85951e8e0f64302849b0136152c09183091e99048e0918f568a8b14842a2449b807a1fb442c849b0dee3d222cac05f007a0f9c2ca8013002e3b8c5348e9c8b2b18142d885c318fa152c285858d1e9a0f742ca45c392520f747a145b18766181432a85690c7e31f42a591a90a163d942c6859599261d54292456992523c2c7a5405f807a06c402f43e780a200f47a341b19e5a00343f68859041a30dc7a7409f943615242ca85070b42014c89583950361017e01e805f002e3a7400b803d0b86005c797405f807a3a7c01e809f07ce3d1401b805f0b050f9e1198f44813f00f47a18569007a027c2d8805f14d2160c1f38ee48b87017c49945b19e5e29a4773833d1eb9160e7a88f4910623cd22bdc7eb21f515a604f803d00a23d140488a691e5a19547b3891101c5027e01e80511eb200f4028805f12b23d8a01ec09f007a005c0068ea48acb3aac1d48ec2899b3f5487d90a086833f5c87d90a882db41e432a90a4807b05b412d86e321ca00f41a0820d099a147c52e82cb0aca232432382a70dc6439452e87b90b9e1d3c293851b10bd15960ba87b88a3f1fb442c8f9d09ef30dc84f44cd919608343f688591f4230dc85643418dc6439401e809f06823b2c7618ec70c8e083c31682a703e23aac16a85ad1d9d0d060418ec682db014404f87ed10b23b1410681cd1f360ae484a403d82da096c01e42ef8afa352201ec16d013e194c02887a50dc61fb445487d921ca21641778b8b0c7a243c1a0803d1d890d067698fab09ee2202037c06f1d890bbe028806f00a23b120b6c09f00a205b426682330fda21640488653013e014428f856517160d042b4865505de3eba2b4c57b0e2d0d062a383410ad2141a2bdcfbd09ee3b822b2c6410af6159483e457b8c82024432a856521aa232c77045658a8e0be41a085070c3e1a945e0451f8c82194c316851f0caa14ae37e907a8a3f1bf438b44cd813e13343188b8b0da2421a27bc20d186d1336028809f099a05b60b683a90c8213dc28f818b0e4245943a785270a8e19b4080451f87523dcc7568a2305723f9227bcfd30dc6439487d820d1d8905b67d88ed9041a249442c8c37218d04963dd864512620d12091c54b18fa048c649409f80a2049404f8013002e04765348ef0813f096c7cd80170fda216404f908f041e30dc84a409f802e1fb442c87210fde194c04f8fd307f6424c5c583dd212a05b483982b905e6159428b80e304963c64079844f003a13da04fc653002e1fb442c809f171642540b68a690aca3c6204fc6e322960f646d5909304e2027c08e425b89321a8208ec4a3149221ec29382cb023904968d0805104b6147c29587ed10b21b8c8728125041e) (ReplayFast.packedGroup 6 0x3c22079c0f3082b18cc2d543f3804e1072115c023147905fe33b81da81e703cc1f9817f045608cc0e283411f9d08ae04881c51fad05fe048822b086a08cc320865302fe0d0403d86991e863b04316895f0a4e146c7cb417f882a0244320899102fd105632086530e2e18b2209ce7f0a4a23621f9c09104661904316803b2096195482943e58c5a00ec3a7431f85e20c7a1d3c6390bed0de6290861c86c30bc422840fb802a03ea1afc52106bd06fe32581be86b700544a6435188de1582164c46f06a10a7e14f82c8809b192c026433d838e179a189c64f12310bfe290880485db16741f242ad8c1e176a114c72911a5086601d914e83e3006c3f341c388de29420dec46d12b506e634281b882e7003c6ef4163807605ca01ec1c70079051e00788c681e710d4079814702c615b432081f082c72454079415d8c820c4c1568995074a18920a3c15d01e6058c0a3905a82c715b43208312828f190420782ff126e10d437686f1122a14dc2a080870386051c0cb90eb0b9a058c49581b50922059e2c3915a81e71904153815d1e82057482d843501e6059c0da85870a8e1904453915a82cf03843ad40f3837a057421a8fc92036412c07981b50b0e1e9424288bd06321fdc49d84571e12068482940f3a09619040708001104a03cc0b385050afa165c8ad822905d9059e00091030a1a277c878844f067903ce2a080f30b1e0862079c54101c2415c0b18f9102ce0ae428b80f28453104c20b83608433190429b84b1028e1bc41ad41bd82ba10d40de81b51e82190437285470432418c83690e1235215f483581eb0a1508662c390e120a906f6070875b0dc9057621a815d0ada0afc10c415d886a05740de81b4844b1c0483e41bd857e06f43208435235208947a18f530e020d047b441bd8c8246a40de42258a8e28248858224837b08a40de8341215506f632081bc86831e940f5834e837b161c3d290e1037908a683f858721c241e2112c6a50d3613420aec53f0c82038442880050682089427291a90a8208ac11483a702b908a60a38071005105762098cbd09d607fc297827d06f208a40ae813a87cf1bf483742198c9e08621d3c625140a08a43894361828e03842c785050b92058a1adc6d906f61b521a0c5490c821d2219ec94120a50af679287011e450ad6380907e843324540f8c92b0a821344275831282fb1f94850407181c218340be858f02c501163238967098e1d0414386d9015a091427a804500e2446a08ec4b3125903360058eb280f7038403d40a986b61d6a033c0cd0151012e0638866807b086401e811d01ea07c4001803b00ce004c00b800d0bce3e740708ef11d4a099446a80c7074e012c64286cb072a3e7c227824b10fa09bc1438c150cca3e82033c1f1023a03d410c803d00a21f3c24a8f9d211e04f43d287ed000222a445e8865100e0ad478d816921e6426c69d851f041a3b1c1d38395057a25e4137824500ce213215ec36121420d6c841884b077a0f9a15ac4950fda219442c8f9d027a3804702800301ea1d94132833d041608241068ec7018e0e9c365839504962134179826f12f207cc87a870305a20ad415e433d81ea07bc1378249048a0dbc125833c83e346843e781f104320d04492868c867b198476341f18f9e0cf40f8811d01ea08640289075211e4514763820d17ba18143718865213a0fcc266433d8f9e0864028908f00f606d47ce833d213d07c620a82191f3a0864841811d002e0864028908f00f600140da875f214200043f682d5100e21940f88979041a09bc1a08ec7048a05a48a2824b00da0f9e22c9074823b086408e868b049a083c00b877521f1047620a811d0432014403d81b508ca3c6c1a0912d07ce41d2232c46520ea45147638f9d041a23ec42c84f688cb3e740eac955213d047608e81d501be0d6c41f4415800a001c3e743c590e23f7208ec03d082a0f143b7811c867714ac83e411d9ee23e642a48a1b0a0e15f4002850d000e10bc7cb89bb023a3a9419d868c885f286c2c68549109e15121e2c41504323f54841854914360014283857d0a1a001c000915b220612441f783f7078a10bc83a441580a23f4c84082a70c960f6a1e5c41507dd0d8601d90a122ee4272025c26900950d0678d8a691d8d0ce68ae88bb077908661a080510b2a0ce41b08341000600f406f846504320f2c01d8b8b01be27ec00187a50dc61fb445488bd238643941de8fd909ae42bc2b18425103a1962232c34100762e2c06f8361067227ec001803d0eca179c3d286e30fda22a48e190e50d1a20fc2c18465215e158c765811b0f821962232c7a511520c6c26d907d1d9e0ae419e851708ca3c8a26dc7a51152125c425831b21c6456c5dd8e191c3a14b4294857f09b61ea22c1cfa106363e9219cc341007a01442ca803b13f604f406f85ab1f320754845801705aa1b8c00090e5100e07cc87d826f041a09141248ec304960c941b7833910990f2e0098017001a3bc475284250e990ef624b8bb1117e0f7a1b0c341007627ec02890970682014401e824f1f36425415c803b13f607a41b0893721020b5429883bd058a26147628be909fa249a1b0c03b13f6160c1b083ca8b2b03840da4583a10202442b2d09103d641ca1e5d0731d8a093c84b853107950d8601d89fb1f36005c3c3800320e6093c84b853105aa0d8443a88e1018e)) (q (ReplayFast.packedGroup 6 0x20dc84c40c9837e064c028859b0192286c11981c100760384226910d190e18b403b819b096e047c4c28503058a14341c884e7074215cc22182ab11163be47e28fc10b123f32155c23701f216042fd843a8383064c2cd86c71ace0be40e042338b3646f42d6803b062a1b1c0e0c54112ae0eac18f84ab0889033601880cc837f049c0c9c0d7006205368148139807a413a06bc005007646f2066c05f209d00d641688ad0e2900c601a813f006210d406683e5046606fa066c5470c9614f42d690e722160fd48bb8412806b04fc01883e9006a035c004c0090016004474c40099d4a00247784035827e0fa401b83b30062001c01a8f71002e002c246814d1d5500d601880350382064a05ec0bd1d4a00347be40bd802e033201ac13f07d200dc0188007086a0aec05e814d147a06d401a801720363cec81983cf205d00d67968fa51f423e4401a84e081af00dc0188007086a104409c852100aa0f4401b80d7074a0aac5a78842830b18e41a9414d8c72235401b841112d628840c2852108f6015417f807907de236c1d3814d140d0fa6018800707e2006400a82b707d23bc21f8c031000e3e5c00b8011204a3c541f4c353007600121f2c7a11d82002c7cb41f1901224d40f88ef2875328e4812800d1d810aee2088031000e10d43278195197a186c20485410076015427682bb09a202f409c41c18dfa3b340058fa283273b3c0058fa482db3ae40048f08817b191c208861b07e2120425840718e0240ca018c0310c960ea43d7819300e100c6018809a80e300c47a183411e9500c605481c100e200c405e90af07ca127c138871500f6401205ec03100e202f41d4816d0fda23f4303849f04e21c94360416d8fda219424e40bd82da01c401880bd07cb42bc2598fdc817b05b40388031017a08cc3f688fd215e42a41f290a0817b01c41d48031017a41f20b6c3e900e2070401887ed11fa05b411980371faa3f647eb83e5893e19720b6c87101be0f940b643e980620b54038887b0c0d0a9e84d8a5d1d9101c61d486470c5a18e415387af00e23f3c1a08fd680e30ea4323862d0c721ebc1f4807121510fa60e086470c5a00c44af852711c61bf403d900283f30ad422a41c1806207040fc83e90c96151c1538fd904e2127c3f6887b11fa1ed2259c97704e2352468e88b50312439441e895c87cb1f8c8b9887b07ca0b2c0c4895c87d30fa40fc8a1b0afa1e9445e8d4905490bde2a482f687d307043d941f98382191c15383c483830fa401881c10752151c32587ed032623f40fc9079093e09c425941f98c961ebc0fc44b38f6a21ea0fcc34108a1070601883e90f4a07e416a90af216e09c40e041f9806221ec15240bd8f4a22f43f6886503f2127416a90af087a02f45f6449d83e609bc50941f986820ecc0fc82d52151125683f86ff20f5064e2b6819287d3075c3c743a9806204fc01e8f3b01520ea21f2c49f0a290ea61f28031027e00f41d483e9091b3f1c01b902487d300f481983e7205d0ea601883e5027e00f41f483a9007a40ac7e3902f094e152450d82710a0e15f428689bb12da3c0c5348eb2875310d41d48fc687d300c409f803d206600c409f83e505aa00f443d902e87cb04fc018803d1e7600c4246813f007a191c1538fc707d210d41f243e98a8e0fa21f2c03d00f6262c1f2852711c640ca1f2c64707c9123609f82330c8e18b4018803d0b5a04440188647027e18b4048803b007a12163d2834f2059115686186ff21810446088903a87cf0b5443d42c78e023f7c855907f058e43ea09fc13f0c961e3a17bd10b0d5e0bda1e2cfdf0dfe3f6a19dd0ad0dfe42c2189d0a30dfe427a17ac769206107e643d90a5068241e20ebc5ad22ed073630b860f0a6e138a0e0c49f117a23fc3b88d4882df418437e905e81e70854447409f8e020f9a01acf2d093e3e82018c435013e12140188547062616b48bb84948063027c24280f3006a193c3d781c7039a075c0fc803102de070410383f70fda23ac4c98663215e1d1c85641f983ae0d0419d41d78c9e1ebc0eb41cda1360d04407862c806b027c24280f3006a12ca038c34120f900d604d864f054e00d401781c1039a1bf43f688fd0c9e10d48578071215107363f688fd0c9e10d485690a700e3127c4d5826f01a6123201ac035086a125432781cd0dfa41f4857834121c201c485441cda0f642b41a090e1214e01c62be8957014a1e7c3388508806b193c15383c50fc645cc39091650f4a22743f688590c9e18b431d868512be39a429382a7086a07e437e907d1c3a40cc0388a43036a11540c5882d02020b2c17a8713230e081c13781cd186e1c5404c870f093a00d41dd41f98fda23ac327862d12be149c153843520f642cc03881b503f2062c41682cb0e4a1c74389918716b2081c369882f0cc5070631689390076257c17f81c080e32ef4038850d11ce21ca259c0f30f8901c65de80710ce11256327917f2216134435285b6890b027c327813f93221e3a069c64f0c36439c20480210822150401d8cbd00aa29a426880d3027d119685587012151114685586ff214d10360f58ba287d345dc2e5803b0a0d064e2a3864b032615f42818e870a461b2434341938f4a22f42a3915b087e1244227881b110e10340c983e8813f02a41d140378a92037c01b8b83013d107682d86ff20ad105e829829b0aa6) (q (ReplayFast.packedGroup 6 0xb5448682510069034e01e84648177409483b90791e2a41d4030c20f01b100ce0938103023a018401980bb0093012481440618c82034c8148fd31f363b1416a898c8067040c08e8127005201140198fd91fae3f547558fcf1fa6209c0308dec8067049c0f4823700520bac02282d5027212ec0268e7918aa16fc2c9867900c2296412382fd0952056c33e8537058a0e741f791a30f4603e4019858101ca1c7a09ccf9b1d8a41cc1aa908e823b00a40838a6901c204742b24103824e04e40a681031f8e00f43754103805201140188641017a049c081818ba04a1a8c816410385aa00f40ae820d0e02040c7d3415d8e023b420a6c127027221c405e81e905aa15ec3f685fb10ca3acc5fe8ec6827b00f438082a52156428c35d8ed0827310d4014810714d2038422d874d083604e47eb81eb1f9d04e609c81eb056e40b4418909a827340940ef883120e9012e0148a6901c2012a093c02902121eb208ec4bb06ad027e115802315be098401d81e3013e079a044c077005212ec3838e7918aa16fc2c9862b01aa02ac1a9808909e6123a03bc0290976296403b4061805212ec52c8e790bfe018405541098c9e0ba2083d145007600a4208914512d6148c29084fd06590406048802906ca05fc2ab81eb2059035e634837b0ce500c601481cd0c8204742078915006224aa069c029039a190425d89011512067c2a086b88193115c85540b7802a15a2044c029097604240448c550176164c2c8409f853e2b82041c24b01e101de2248c5517a611a42c989430b2214dc43b404d805212ec03f403192ca0bfc0cb847f02b900a60148083006100a604d8031005201341b5847908e2017c3c74029805200c4041809f0762035401840298062020c014813d00ee152406f8a1b03b617fc2c585a104a60eb203bc02900620bc404f813d00ee03341318261049602dc06487011e4642a40f5845f03b6224c76740c9813e00c417880c921610336122824706da12b433e40c9816e01dc04f8fdf216e416c1f380191f4d02de0fc809f806200a4093859b060e321c226910d00760d64316848f07d61714281407780620bc4119878f0ebe151c325803105e200a41be8a09032a16b41bb910b053a0ab421940358e023c92018c031006a01da01bc01f1d8900d601883ae805300a401a803706d611e4026847100be1ba201bc035006200dc0548f62806f00d40188958806b00a401b8035009a0266028878e806b00d401880990062461401ac037005200f401a804d0f1d022623c836b0212008420883ef12be0f5425b80da806b00dc01880a9011200f401a4089806200dc024c03d009101c601e878e806f00a401b8089013e0dac23c804d00e2408a04fc031013302a48244089806e00a4044836b08f201c480d4089806e00c48c24037805200dc044836b08f201c482c804d86d611e4238805f08da04241b0804d10360efc0b24089806e00c403bc0a9212d00de014803706d611e4238805f013e01c60ca917f096e086a02fc1791acd00de01b807b0e8900de018803721260afc8274037806200dc02f803b237a04e201bc6b3036a00dc02fc031009100de0148031029a00dc01884e501a6149c7e98f9b0a363b1201ad0d30dfe4342014c03100520bc40eb909705e20eba014c07100061d7c014803101923d1a014c05f01aa017c0388003060e00d43af87b3000600a202fc03500e21d7c0018031212e3f4c81482f70c9e01dc024403580e21d7c0018031006a0334849403580e2000c01a830700be022481a405f80e2000c01a83070ebe001c02f80d501321c041c8900481330aac803405f81aa000c183875f01320aec380805f2009026682d900700bf193c0038107042500d6038875f000600c484b9029006a413c02f8048806b00c4814907300e21d7c84b8035036a01ec024c701213100d63278df91bfa1d7c84b8003000e062c3d286e3000222748a591c322421394293882d006a040416582d3059e124425284930e26081465e820704de0fdc02490f90396026461983bb1d8a0cd405b85af0abe0e6a014c37f0b26162c00185490b42094c4a182fd005212ac1e540cd860e0a92064c3070dd101de0388003019901c606481bf01ae01c483c902f20aa01dc5cc875b054901de00d8f4d07b2066401d80e1062e070403b90ae8333006c7a683d9033207fc18b41998382066485741c18fda219416a88e321f62ff4293820d213a0d947654071837e03240388f530e023d44041c64b014a0662038c0d7037e03240188083206a406c0e084a70eb601c20e0c271204a022407081eb1efa0adc7f587150922235c22681538afa054a044c19900e1020e06b81bf0192022418a81c1044a006c002803b01be020c2d58fd4844b16943ad822483831c040e0801b05f200ec070831f00ee401218fc70104e2020c38a88cb092218b4325831e85f3006c3808391074a167417c878e874b1d6c802439184e2020c38a88cb09221d6c18fd0a1033e3b3a0e0d07d0c96070218ac089057600ec380807720b10aee380819920b1022682d907f011215647ef4089803609c4155900701c2102c227859d05f242dc4bc808910c90aae13887151196020c2488ed1033e428a0ffc59d05f20a920ccc64b0a8e0be425c85070b2611241f68bc10331070610984b90449041e08381fe837f032401883688327) (ReplayFast.packedGroup 6 0x12082c531149e246c082406784f6019a09bc0c7003a04da021c64909820a340218e6c832f0ffc08d41959d9e1d4483e4043815a010c100418b8d6605fa0c4c9e50a05060e30881ae8207037c081417f811605ce014902682bf0c1c1518178814f029c0af414b805204f2034c00b02d202d40a5818300d105be2b8873a811740bc045816f056e125c302803b17760ff481584a713f6293c819416f811627d417a808b02de025c814416f85ea0c1c814415d87fe11643fc415b88d61fea045c15d05ea409403d814d036a05bc01d80df02b6125c19c88fd017a3df481884a700223c0c045902d0dfa40cc6998e712056406c4d5868104de182c79d416f817a3df40088a691e05022e46a848304d206842f0808a82bb0bd4812815702b705348144157892e04fa0a6c30701fe05e209fc0fb0d4102a688b82d708de02a42c580890a4210840ce413d81c2167452c90fd1ae2134a09cc265065e0924192854c821b0234134847717ce0a840aa405b8352043426584e900b504be13f8a37059a06243cc407d80fa09fc19288ef0359049e89c826d04920e5c194412380223e3a08ecc7305ae0466164896109a5045e1c9839f051e358a089c3ff02450426285850912ae171c33841078a16042428440c38a96030c08385eb0b7904465c18bbd0213149c4b741078a96142a081c64d05c6152c26141018c8646a207dc7a5115222f41de40f188de321a073c46f18e6445c164816312c2250c46f819d084210c428340e58e4e365c307853481b314842f240d387821fca067cbd317ce11dc13485d48177241c2ec40a98592258463140a38bae175204fc4a317750246814901b00a20bd2044c135120e1122041c40310e901de22c80fa80e30c84120405386b2076a026c3250502211a018c23b03c100a609f80290062037c2a481c5009a141c286842f00a641cc03b80710a9e094c08c82cb211e247476240778062037c029854909ca0134827405380ee00a401880df0a92141c2178adf009a153c2438113038a16d46318e4300a60014003850d0a1615f44dd910908ae3c7203bc077007a014c01880df0a92141c28684e5038a1d6c0388eb3206640ac81885fb066d01de029803101be00a400280070a92141c217850d0a1615f4272804d038a044c03b8adf0a9e16d42b7848718c60fbc721849100ca441c21c40778062152406f84e5038a014c283850d0eb601c480d905920a23ae43ea905680a700c406f80290a92141c217850b0afa2e0c3ad807703b6153c029856f03120fbc24880a70882092445c879b12f901de01480310a92037c3ad84e50a0e10bc0b7803d022101c6014803101be1524283842f09ca1d6c2a787e1025e106408b83ef034e028c173830500b501965ad87f4806302a40184015802a00447cb404b91f61f32022c16900c900c601480450062055c044804b1fba42bc7d2909700ee41f41f98107004e428404f8ecf0012118c7918071215101de7d280771e46282c85940778536008c13990a8809700c4044802902ae011402583f3020e009c04f800508c601dc0418fd91faa3aac77d8f710532084447d86e110ca23ac52e871d0cbd020e00483f30122423c0418ec481230b540138a3d00120fcc3e480910fda1b8c3f1800110ca1f643ef882514ba0a9c7ce8ffd08ba03c4125913a81233c6c041c2110af501de0048f911f9241548278f0920a23ae482980718f4a117437086e3000223d434987d9104a020a025c031082a00c4014815705d600d40258071011201dc7e982d5027101de014803102ae0bac01a804b00e2011403b809104c6091413780bb1faa3aac77d829108b2252205dc97910ca02ec7ce88cf1d8d02ee42d82d5017605cc1aa84591de102ee74c88fb1d49024603b80911fb23f5c7ea8eab036605cc108840501cd02461f280910682426a048c2d507ca0d047cf83551d9101de7e78f971d8241d416a80ce80e30224014804502fe007c0ed8a3d08c600ec2b28489045a1bd403882731fae3e7c7ff8f1d05aa05a4288851d155901c67e7907720f241d416a8b5f0dc23032025c0891f22413c8258f090032012c75c843714ae1e9482888b7113a190420684168097007c139846320a500d656f803380760d4a018c031206600cc038905880670424014403180520114093803300ee00d402580bb1f8e40a47598f0305aa02440188f7d2056033e467886514b902468128459019e024481540cf92922972025c0350066049c5f3826f017a02ec7e387eb12f100d60198077020e00d405d9025205201267be8f03141640c201ac1a104d2012a019c127006600d40678049005212ec73c8c550b2629642c884f30155033e0248029020e12ec73c8c550b7e164c52c848f00c3033c05540358066049c0148045006a018401880d31fb23f1c7eb8fd51d563bec10880d881a700d4019802900c200240228031024e0b5405d902b1d661fac52e40bb80e2049a030c029008a049c019803500c219041d4818b007a057410682c680c310d424481e905d602ec0308fd91f8e3f5c7ea86bb1d5501860f4823705aa04f4815902d1d66084422b8b72806b00d4019810703e2049c030902502021b9a030c641007a0ad43518701215500d60148033020e07c40938045017600d47ec8fc71fae3f540308efa806b00d41a0902c806b00f406987e5007a)))) (q (q (ReplayFast.packedGroup 6 0x268c8f14093883e024c01080b080d30afc03440fd8932043a034c04d013a00e41ec8e4d01fa0084534803b01be1fb43d286e310b222a445e914b10f201a484a8a0f1f3503f604e804d07b2393401c80210f4a292445488bd0a4e04fc22988790afa03f209fd0911e32425441c8f9a813b00e4010809d0099017e291859b00be17bc1bc410f8f4a22a445e84411dd60f8443c40fd8076142a058c0f1145e23dc23780fd0a32171c26a8351073e111a04ec14d000a043c3c7409584d2318c356406980420f7c1fb898f00b202cc04e826f040207f431585a70ae60f5201cc0bd007201a403d87bc80d300e4026809500d200e402680b101aa0da2058c7091d8a02c483940b58ec63b32034c04d016a00e403d803900d20da2087c64d0941039e2d985c7143d02d601c80958932038435040698b3a052c22581ed05d900e605e8039009a3abc80180691fee1e9444e875d1eed01a680181b51d5e3cdc0a680e7200e047c26782c51eee3ffc77f82b90f1602d4128897b012a2ed201cc039009a3a7c0348f47021e2d1c7a18999028e115c22c8f4d1e9631b4772410f809a3a7c0348f471e9e1b8c3ed81571e9a1ef432483dd005e3d241c3810f1ea101a60268f4f0dfa1ef47a880418c9a26b201cc069009a00e4020813f0322126449e87a5057e22748569079213a0ffc3ae88cd02023e7a09fc041025f0afc84940418f4a22f445483d9013e1f742d48527008235242be850b007604fc738812e827f46ac76340419d8a06248394039809a1e9445e88ed032a00e4020813f0932060449e819b0c9206ac516802f070e428a0d5ca2d033b1bf4850419b945a427209fd0930c92066c516802f070e04fa0cdd097021e0f74847413f8dfe4262087c403021d010684a90ad093224f41ee909e807301343f6885907b21acc251809f008224f41628197027e0fdc8478f9b0c860ae461b8207007219fc2bc8a14832f055c84a41959d8a055c0c8c2bf1d9501a6026819100d21e9444e88a9032a065c7cb8189057e3e820cbc75d05721ee483a8643135a1dca0cad07b03120afc85640698322039c08f87ed0e42000442c87fd100e06547cf90a71e3a01a417940e7829a039a0cac7ed029a047c0ca882310b20944516819c832b00044038fa3032a3c8442983d3092224f484f4195816a09443b641919d9a06447608ea501c6113c3b3419187b2053408f8e990322092c1288d59023a3b220c8c42b21e9019e32484a100cd0626251875083031264458407d894201f2026c029009a058684686ff2111047e0c8912c80d7094422f806a8157116485c4067835e166c1af86c6809b013401d802900cd01de2cd8c87089a43f4227811f0311019e7388380809b00a40c08f45204e41c403b8ec314d23c5c183908102c2421c3248281035e02ac0268cb312421cf40338243044618ec13382e082c3006c88e843c80ef0c1c840801b00ee3c5c0ca88bd113a0d3c842810121060584636850d210e0bbc284419594be3e6203bc01b00ee420c0809085069e203414b4181805228b48419089060e01f403d8f45032a3b0c5348181210a0f0c7388975070e066c4228dab0082421c4418382832b28b4841807d060e01ec8138215225a42048138f451e2e06048428c490fae0a5a0c0cf171e8a241431a81af02ea0b147cc81811b5601040b48aa480d3437c03441918076214c23881910895062e0c58f8881570a0410081ed0ba60a2c160407d80f60c1c0da4067805217f40d585b9112e0e6202dc289008700a41c0805b007606bc0458043002e0d9a021c05b007606bc03e808b0086019c080819701561e9445481950353125c18d8bbb21420ff483e40ab81be038421a802917321a2c7e7876b08b2113c32b8c85018e18343a580aa832f016c01d81af008603ec3444195a15e41e484e85310ce9019e3c7805b00fa038413f82491ac60914192806680fb016c01d81af0116010c06f80bd0dc643b403e81951d9e3b2c18d8eaa832b04bc8578b99032e41e2097c497028e438c0ca85310b4901f637187d921da1c848b2803b035e10d40d480fb0b0642bc7658531149e1c8c248812f2139016e0148381008609fc0028007042e01f402d8be7102a068e2b481138c0a41e202dc07d042e022c02184350f1e016c13f82450496001400388f1036606fc08981a31d8d01f610b808b008610d43c7805b04fe09141258005000e23c48968815033a216447d8fa11d4a3e7424b838a80b709fc1248325048a358c002821700f600a411381fd00fa2c84668884d00b602b203ed14514d209fc12483250f2218b4478821700f601f4084884d0b1a1dec27c89810d5106fe765849b20f1068e0d18ec08227125c089838b20e906ce8528ec9022641da0d3d08d0e02422a021c1a707b61e3c2cd8c87089a12fc021827f0492091419286a7106506be324862c834f0f6c01480430222037c3c7859b190e113487e84bf0aa2185c1584111860e1e3a058c3ff0221010e0588042821f08545bb4067844e07f4033836f034e09b2033c2d9021e019c09d41ad91a220020d4c24f01f62e620d3c27b1109068e22b876a8343068c265419f9bee31145d8419d8396218c0e740fd838603f449f41998c9200ba0acc013002e3bda058c28d0c92371c14a84c1016205646868374830709fc4268629134e060c51b40438086) (q (ReplayFast.packedGroup 6 0x18e0138063045e0c3c212825f017e016201bc0270c7203a2016c035005200b400a80371e424254844907b08b2212c38d90ad213e014e3198b8a806f00b4014806d0c6e098c02990811e3241cc28b80ab1ff6297c085889d05661d7401b81e6815701ec1b4405380da00b401480531e2e282c838405386b2098c00a80ab00a6282c08940538c6e1acc5c58a0b0c6e131483a86e302d6014c76040ab9e2a038c52f8605089e015478f85f51e3501b60168015005205dc055817701a200b400a806d0246117437e81a30076212c07184c482ef00b48488f1920e6058e22f80e281a300b400a802901a202ae78b907101561e32068c02d002a034403641238a22038c83b40d1811e00ec12d8191050e00140ee8244811f1acc8bb817901a101b678a872b1e3900b6013806d1e420044016826302ee025c0478242805b00a403690891e42004484a80270c7200b409190ac805b01b484a8f21214e117400880270c7245dc0cd807b005a400c286816902160004159880711d2236a036c0270c7201b4074c263129e025c6f18daf058501b6014819f00f603a48408f17210a3fe4008845d02d20004403806c81d3067c03d80e909ba058c8488f191ff6066484988f307b627fc84786e1047a092c348870d0e16042a0b1c07b004e18e40c08163004e18e4008845d02460004800880702d201b6036824b0479058e78f8815092e27fc19c8f1b11e623f437089ab0d7a09bc3d5824504961a4c348844f0f12058c3bf419f805203ac074819e83033c740c090a4833f009c31c836910ba0cec0c0c011024503a601386390c5a03a4131894f012e378c2ef82c30d8a0602074c6390d6603a437e80fc81d318e48bb819b00f603a2016c02907aa0f5c016851309de43ac06f848b12a2140a074c3db12fe205437e8169002242a43f1845d0fbe22dc074806d0136092c04b9114833718e4080419991f63c620cbc63900bd065606a87c683233d2c7a18f4f0e563cb20c7ca5f11c906262a1850283030d343554179930641ec37e84c482df1e3c8bb833a8157117405541538d623e9a09fc45d033d042e08587ca827b1b14631413989f605bc292412f805226ca00ac0151de2006478a412587ae0f54211847280bf03c40bc805f0d8d048e24b884b089e25ca08ec46f03f504560018306821f00a40b0410b8fde44a2080d1770f1d03f6014908b22ee421a007c00f0801013e194804e81cf331437c84f10c32261c6f340d787fa1fe2068c0d10dfa42b45c5909e81a342bc5c590a0818721944f840a5850e029412240b188f6032a052d1771a660d140928635076d027663485f305f501961d98064812f009c1d34093863a004a02dc05b0025010e02180128123071c00940858b8a0e82017c02f1e7501f603e84bd0dda18bc09986270aea188c483868f017101f622680d70bd219ca017c029005e409a03cc6450c5a01e40b2861f08ce176203cc5210792176203bc4bd089900be042808b00f200a400986150c8a00bc17a83090a4e029404886ef00ed01e60b9801305ea01e4028901d060e20d404b4079a04a40a417a808b0c2a19142509177002601f403c8077203640b42be8989118622d429390e522d6324c16586690b3e07ca03ec4990116191403e84a10f7645dc0148363031e1e0434b85270a960d14434826f114645cc6038fc6810b10d4009809080f3022c31d917680d731a417d84bd1c661552033c08b204d0136014811c8027019c15b804d00263cec03590290932019c0458649094201e48158101090901e61fe86dc80d70134009806b05e9019e00982f5009a004c79d806720524094045864907b240c40cc84a10dfa40cc18486fb00ed019e0099025009a022c03382f480ef1eec073850880d7022c32489ac80ab2274454838e8073048c783401380aa005c00980391de23e8c37f86fd1f4e3e94326813880ab01ac02a87bc80d70afc02a804d00d601047a3804d07b2393432684a10d4101ae02a809a80d309441ad4055807201ac02a807b0f1e23140424055857e01e4035804d00d200e41ec80551c9a1e94454810117760ff484e908f0c0a00ec03b868a80ab0f6426c80550126053c3c740938f4a20047fe8f9d03aa3c6a03cc06920f201a402680390f4a027c45483f700f20134034803900aa1252042c10b0c9a0b841018969040901ce068808480d701a40359077009a00e403990910932456c77589130afa149c1fb83fd0a16086484d407387b20afc09e805508a101ae034804d007201ac03980930f4a22f44c4836881270134839907f0932456c3d28587117a06d44378c4d1e2901ce03d81b50f4a22a445e80730946027c1fb80791d262624847873d04de0ebc84b871512ea3f4a03cd0730c0a00ec2d2821900ef39c40d4407380e626240974073857e41e2035c04d007201a41ec82bf027a015403987ed10b21e3c32684a114d2030c4a384df10ba1f8c3ef84071892226c0354073a0f23e5c7fb907f09462924380852720fa193473884a1022a29a42858fcf02a63c5202ac2bf07b2166c4d683070ad6321c22690fd0c86000c24884d30c1e159c02a8079048a09bc0398ff70e2a1692039c077135901a6034809d057e3d1c02681571e9901a60348073007101a60348199009a00e4034802107b2024c0da8e4d1776254c07e8bbb21263e6c78c83f7032e) (ReplayFast.packedGroup 6 0x18dc31c80310929042e39486370c6600c408583130f422062085c6370062043a082c13902c904063598f9102023d0424c86a1002e061401741018202053482741019e821264080803b0c721e4c01741019e821264080800700061a82080cf4120aa45dc3f480110f4a22a445e887880bf057c08a811f00bd03c6724867a81d339c43c740c380b63e42031cfd901a23f4a029c05301850086010837307ae018c2c9818881c704843d3899681970edc5b380ca809b03c402640db860e0d64018404d81b602a402640db8c6a45dc37240d98086022c80f40d3843a0c2c0f0401383b6004a068c49702cd033e110825504c6091c6db82df03c103163de8041808200a47a240418136031406780411e9a3d1c00981290e6e39c47a486391e860d7406b40cf818a004c42b8737070e026a020c0291e8a0314020809a818b3d04061c015007a00ba05fc35300b502ee11f8449089a1a7c0574093861a0c440f2407d90b6113c0959073090606647cd406b843e1ca4114801f03ca024c181827f03f900e631b82631972379a01bc06b037600dc1248d63007101ae0358037046201f201bc2850c5e034c1338037048d023606f853b0f3900e617d837101a608c40998757011900d681a80390f9e428a018c035006102e600a80508157010c033409f85ba0c8c444409d842e004a048c0d90a0d023604e855505f5020631586c280d308f40fd824b089e0372018c307029a00ec0184043808601a4326812d012101a6014800da0aa4134034904f0102023475c800d02ad023682a904d00d2413c040808d002e3e42046c0fb2289020682a904d00d2413c8258081028e3ae2040d04b003601a48279055209a010c040814f20a21dac1fe844f08b2244c78485771e8102060219055209a01a4827849720a6115c3b590510c7e415c2508a691e123e4428b890880d301a40a6841c80d34134021904b00d20234784814f035a4142034d04d008601a431f9057135a1bfc82d4069a096414c82a90510dc241341fe80691e12006c0e380d5013e3d040ad80810de63ae421682370bf62e32040c9b7018e00741ab84910e62113c0404043838e010c1d140a798e60b5c07880a9023102365f380cf08ee02345e985c102aa0434063855c814b20ac22f825111e61a5204cc5390d69025e22b8584811f00f424a40898112162c05c408585aa1fb4061810480f3005404c406da2ee00ec03c4053807a005405280668073056401c403784f222ba016c38d055d0056014802d002a3e64011837306a5005601680151f3100c6643859b0c5a113487e81430f0a0214281877f0d9a1ccc2ee4015806e014c00a802d03d23e7c1ac8031060e053c23a4053802a014c01681e90d0a1bfc7d380ab01a1014e01680531f45018e23380db0249014e01686ff004e065c7d34015802a00de0168fa2802b014c394802d1f3200b401b8f9b005a3bc400a8f9708b200b437e8fa522ee212c7d04037805a3e6c0168063006e3e7a031c02d00a6018c7ce8ef108ba023c8bb8fa100da125c370824b0cce025c335408f805a178a029c0530c721e5c31b803b005a023c7d88fa90caa3eca047c02d00a63e6c01686330c723bc47cb89831f39014e0168053011e3e6401680a6811f00b47cc8053005a3e6c016808f1de1014e02988db004e378c161802d0dfe34dc7d340a79f363bc47d08ea502ba3e5a029c053014e00b44fd85e2814f098c125802d1f3e01b67cd8f991de23e8409f8f9c80a700b48bb85e2805b00d4014806d017618cc01680e304c60d640298245048e0c1c137836d014e0ca41a481e1040e07bc43288fb1e4102ee01681e9017e00c61318247048a0d6431b83070062029c06289451c8a2242053c0a7029500c61ac830704c618dc03b80bb0062185c52c88c509aa391435540bf80da02fc8448f21214e427c0808330817f00b483d8f2104ae07ec11e844f017e092c06e900280db01b4074802d06b227fc08840a78b3a30a40538a5881d301b4071c02d13fe1e3c055c9ff0c6604542cd81971716321c87e8143010a255c281406d80da00b405580e306b20c1c18940e3a1060ecc0f4831301a3166c64389ad089a43f40a180850efe1b3406840ab805a41d401381970dfe428a036c0ab00da038c28b8f1702c642141318463048a007c137896d1d85038e28b80190d6600b40f486cf07fa11842488a590892113428e858b01c60316226863704c6091412380cd0bae09dc6e9406d805a0314055802d03d201b408e8359060e1252036c6b300da04542cd8197190e43f404280d080db01b43b981fb047a113c12580dd032902ae05580e90696421a080ca5f113903a607485171e2e04043889084820318dc23180fd003e0f1c76140e98a2e006401681e90d9e0ff4230849114b21124226851d0b16038c018c63704c6118c1228945003e09e41ce83490061038e28b83b3091e16d42778acb104605a40d240dd80222e72068c59b135a140c0a1877f0e66194203bc59300ed02ae01680ab018b41c4013819701d502ae01680ab20f2009c0cb833a817f03842ce80dd0a0902ae01680ab003e01b405f80c51e861f2c37f916520fe1c2418383731fee169441084c4818b00b400f8639032e040205fc5590b7502ae141806d01563b040628f4281570a0c01381970dfe3b440628f5280db3c5401381971045))) (q (ReplayFast.packedGroup 6 0x6401d802900120054008803f22ee27ec0338003017a010c00580ff004200343e687ff10063e640798ec2801b0044004803b007e27ec00a802922ee019c0018043001603fc01080bd21061b5c763400380060b2c00480290076004401f9177002a019c4fd80b90032038407a800d001603fc19e8021005a420c7fe909d07f603141ab8491097e19e4019889f115244848aa8385222500ce1f183df0a4e0fdc39f817b047100b6008800d001603fc01d803f00120054014917700ce0cf43e7402180120054014803b007e45dc033802d1f2d002e0048015005200ec008803f22ee019c4fd81b100163c5c7788f1b0ffe00b2005c009002a00a401d803f22ee019c3e780090016092c6f688b2801b000c0048015005200ec008803f22ee019c4fd80b9003203841078f9d1ffa428c00b800d1e361f2c0b4800b0fde042c0e480ec801b002400a80290076004401f917700ce083c4fd80e100323ff47ce8017210642741fd8f490042081c07a800c8017002400a80290076004401f917700ce27ec7ce802d002e02e485180e1000600647fe90830f9605a406e88170fde042c1da80f701dd000e00480290076004401f9177002a019c4fd80e10006002c0d8804d008a081c1078f9d21063ff478d802d11f605a440b87e310ca0fdc3ef8032809b002400a8029007600fc8bb806713f6010c022c04d04960112026c009002a00a401d803f22ee019c00581b110a90116004803b007e0054014917700ce002c0d8824504de2c12021c20d0b45002e00480290076004401f9177002a019c4fd80b9003207a407080f501fe0cf40228043001601341258245048e31ac4a28867073a0d242ae80a123460b9422685010b02218c07c404d90aa2434037404580120054014803b002200fc8bb806701fe0cf44fd80b9003207a407080cd049624348418ffd213a0fec7a4400b802203fc01d803f13f600a400c80f50006056c0638043026e015c00587b0808700ec008803f13f6002400a802922ee019c19e80b9003207a407080f5040e0a7c42a823504960e744a2403f801201e4008403383e6015c13780b302820912008c009002a0384014801901ea00ec0198067005e409c7be8287222a45dc8198085017a00441b78f028067002400a80e1036a00f40198193001200f401f8475001200f401d80170f9e2e2c0be403f801200a401e8475002e0a940d380190f4a22a4068831b216d00ce004803d006600b40a94033801200f400a80e1036a00cc1b48009002a0adc014803b22ee00f419d803f211a025c842403f8012005415b884b01a20322019c009002a0adc01d91770052053c2138009002a0adc01980e1036a006401d80431f36423c10787cd07fa01f44018199007e0254134847d1d89010e0048015056e00f40688601214500ce00487cf213900360ad81370f62248c005c13108510026006804301c200247c88ff5203600cc75c803b06b2414c00583531e11002e00580190076000c02281690f4a0acc071889d03ce1434397824b20962ad406e40339f2200cc7848011009a412c82b803b0dfa1bfc82c905b22ee036c06f9054809b014444e804c80a3297c7c8404d9f2200ec00190571052061c82883f7045e0c3c02c8dbd01260b0a004c05b009a0144004803b017d013602d8069009a0d9a034c05b00a201fc047805b01c20afc0268083200a42bc07d909701fe036c03482bc8107016c02680190a62020c304408f8006016c1be909f009a067203fc00300b60df400c80290f4a22a403f808f20ea3b1c1ff804d02364282047c0190f4a22a403f805b0b52046c1ac804d21523b3c83e876101d20f6a03fc05100b5010e014904d204e00a40268380801b003415f8042801b3e4400b802d001a4164380905b0052413400c853100761e945278875115212441fe90511716415418d807f209d0036014803b22ee0032026c0030076095402681e70cb6017e12a864d129501363268112805b071c010805b011e412a010c017038e008404f805b005a1acc026803d0152017c07d8368809b414c02680df81f6413a016c1c700b600ec01640a9807a114204fc0290076422404f908722ee0f0a04fc02901524222010c029038e00840ba9089013e02a63598043007a03aa04fc02921121a140e382c5003203d401d9087057e413401e908d01fa1e2c38c82d5099e0bac5f54021838e00ec02d8021005b00b482a905722ee0cca016c03b007a05ba010c09f00521acc054820f0dc2218400c802d007a005c07d80c5016a1e3c1b48021037a148427f89ae813f00a435980a9007a027c18940a9838e016c006409f807a01ae699878e8033037c00c406384aa027a028c03b021e01aa00cc0a900a200ec7e7850f049a044400c81151f8e016c7e4803d0f663f7c8bb8062822b02a47e7824d003201447e98111000600542318fc91fae0afc1be84571fb23f544368bb0815304441ec803b103e1bf437f8fdd1fbe39c40298fc880e3097c038405f807602a2028c0510076017c7ef86ff103d044e12f894a8153017c00180a90cdd0146028811180523f42087c21f183d014602880031f923f3c126805b00320df434586cf0789014601d801500a23f1c7e7833d0ffe3f544fd87b2805b00b4391410d85e6415a085c7e3108205243bb81508063036c01840e987fe205a018c0e90216) (q (ReplayFast.packedGroup 6 0x400a800d08ae40b2006c001002a001c1ff82b7012e15f400183b9113222dc21f4009800200540248002800f000400a81728007000400a800d001e000c01780190115000e0078003001e004c06a80010172003400c806d092a006c36b80b5000e00b42ad8c7c800f000400780b9001a004c036849500361b5c05a8005062600dc22881950d6601f42be80d50fda1e9440b872110b22194479889d07ee0fe43fe81b70012001c42e832b1ac6094422f8711014a312413786930e16082410581f30c060b447ed40098c8a45dc036807d0b26000405c81e9071201dc04c807f00b61d54022833f0be238cc22782e5089208c429980088027004c007c001001e000400a9028801b00a400690808033000405c80150e0a4454143804709820a0c1a180bb21fe049a00bc499115222f443480a30881003e01e8368800b000412c80548007000400a817f000201e4002802100060014007814f002e000405c807d0b2619e4044861f0a72011403f862d0ae2013439f824b05962434189401380f20002007c00101721e3c00081e9022e001405c814b00fa164c0a780cd018219e412e800f072a38ac6cb80130c3e14e403f85710e7d004e03e8593120e01bc22484eb0d51003e00081e9022e02e40274005800a0036014800101720582003c001017200540938944800b001c00080150116000c00680d5000e000c00080150116005c05c81e9092a1e3c36b807d0c7e27ec05a858b0b2619e409c804500fe31f40028117019a049c00e830100e5003600b8001017212543ff831280131d642974007800200540458003000e002400b8001017201ac025909e8013017400080b9002a1bfc0358034800f000405c809310b9001609a80608007000400a818b007a054a000c005000600ac12a8031004e007c00c800100c6001c0128029001d001e00383930056000c0008063057e088400681f703ea0024020878e801b006401580270006001c1c9800100c600a400f8023006201c43c781030306003a003c0070002000c0158255027609f412240078002000c01582550085000600c802b004e000c00082bf001a0e7402f821d072a00a400f8023000e00c401981fd05b2004c01c826b19a202b40d0884c8073184430f809e8067006401580270006000415f800d00520e7402f801f000e00c413f80138f4a22a4009401980060afc01580270002095400c8263007209141238171068e087402f81e10bae023c015826300060064000825501cd0036321800d01a5004e72683810ba20f7a007c369092a02d43de87a1002612640074013810a4212000c029000600ac00281d90c56080c16581dd048e0c6401180070f22004c31c80310002018c193803b05b60f6c04d897f007e1e547e84001800600ac0028023000e1e4400986370c7200c43f186e3000222dc876910306d2125405a87bd00b212bc019404184ea184c86d403380663c9a01fc03f00821e5c24c8082807f1ef424a80b509321e8404a402b800600a404e80aa804b09fc1498d6302750036319803f1c92242c0e840038052413403280690056029c018904f00061074006805300a2009425a84c9010d00960298523050e1c1488a8343004a1de400280ad10fe009c1e68b21010218b2012c77f0db61a74450400d87ba01ec1438705222a15f43be800d0a4e443c24880a9004a01d40564025850e1c1436d80a90552009413480ca801b1df402b8091138e003425a80a98db60634056406580ca412a001c003083901a675c806500d2412a033c4910189019605380a91e82019c05790570e0a092c018904f1e162e2c032863301861fc480d40af80ce029c82b83ff171618cc0c780c280cf02a47a080a1014e1c141258031017a124405880af1d7a019c05940af814e02a47a0870504960a1c88a8031209e0ffc04b80c51e1a09a483484570e721b7c05740b181523d0405080a70e0a092c1438031209e0ff406280b100aa4504460901b04c23c22058c031209e02a47a080a7050e1c1412580a107fa031405b883b113a450405f826100163a8c0588eb0817f1c141258e9700ce02fa062cd05125d02fe777810d1e0102de3828031209e11640328269037202da05ec0a10062020c82740b7a2ee1fa2059c00b209e3c347ca902108b202c63f89056815300c482784990142020a053c0a720ad019622b806500163afa053c02901b24154053805d0062413c24b806702da020a053c0a71e12061482540a7866600c4827803320aa029c829829b1e11029e018904f08ae035c4ff90508147149c2be80508143001c002407780ee0c042ec400380060402009c0030025024600180908133000c04c409f800604ba04bc003020d003e001800e80ab000c02a409580061002049c0032259023e0018108811b000c302408580061952041c0030d4101fe001816480fb000c1bf406f80061ad2034c0032289019e00181da80b7000c129405980062e8a02bc0030a0d014e001850880a3000c285400580060012026c003048e09141bf804d0bae11a409e86aa809b112412280a3048d0116001858b0c56187c0824031806210740018306806300c402d404383a6097c149813a807f087432180f080770e7416c81448067000c05b402d8c1e0232010c029014d006631b80ce802300a4029400d804a02c2005c00314d1002607286208007) (ReplayFast.packedGroup 3 0x4003803d000a000c22840058052002c8448001000e00f43c78009092a02840a780050625002e0008007007a1e3c0048495014200a437f908d001642ac0a780052145002e0008007007a000e004849501420214001400980121bfc0508001000e00f400180292112023419d83dd0f9e0c4a004c0090002001c01e8029211a42d40508001000e00f4001808d0f4a1f0c19d801704961c143de40099f461bfc0008007007a3e9a003c0070002005481282f500221852003c001002a00bc003808b050e00247858be7056e1c1412580031e0640ac22c8bd107fa019a004c001002a00240058eb30006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40258 : (runProg 6 (evenMask 217) (s40258,get4 s40258 0) p40258).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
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
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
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
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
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
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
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
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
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
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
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
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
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
  have Z1307 := (m.sepC 25 (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1379 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1635 := (m.upC 31 0 [29, 63] (by decide))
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
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1654 := (m.upC 31 1 [27, 63] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1656 := (m.upC 31 1 [23, 63] (by decide))
  have Z1657 := (m.upC 31 1 [15, 63] (by decide))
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
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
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
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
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
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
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
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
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
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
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
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2468 := (m.upC 47 0 [39, 63] (by decide))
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
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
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
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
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
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2904 := (m.upC 56 0 [58, 60, 48] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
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
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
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
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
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
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [15, 63] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5891 := (m.poolC false [10] [15, 63] 1 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [15] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 24] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [15] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6127 := (m.poolC false [6, 24] [63] 0 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6191 := (m.poolC false [9, 24] [63] 0 0 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [15] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 24] [63] 0 0 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [15] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [15] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6407 := (m.poolC false [18, 24] [63] 0 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [15] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6493 := (m.poolC false [24, 33] [15] 0 0 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6495 := (m.poolC false [24, 33] [63] 0 0 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6501 := (m.poolC false [24, 36] [15] 0 0 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6503 := (m.poolC false [24, 36] [63] 0 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6509 := (m.poolC false [24, 51] [15] 0 0 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6511 := (m.poolC false [24, 51] [63] 0 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6514 := (m.poolC false [24, 53] [15] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 54] [15] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6521 := (m.poolC false [24, 57] [15] 0 0 (by decide))
  have Z6522 := (m.poolC false [24, 57] [15] 1 0 (by decide))
  have Z6523 := (m.poolC false [24, 57] [63] 0 0 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6525 := (m.poolC false [24, 58] [15] 0 0 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6527 := (m.poolC false [24, 58] [63] 0 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [15] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [15] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [15] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [15] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [15] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [15] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6690 := (m.poolC false [54, 57] [15] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 60] [15] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  intro h3 h5 h9 h25 h50 h57 h67 h69 h74 h85 h89 h105 h117 h122
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u25 := negOk (f:=f) (i:=25) (fun eq => h25 ((cell (p:=z) (x:=24) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
  have u32 := Z1625
  have u96 := Z1626
  have u41 := (R u105 Z2083 105)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u51 := (R u57 (R u49 Z2496 49) 57)
  have u53 := (R u57 (R u49 Z2499 49) 57)
  have u33 := (R u57 (R u49 Z2502 49) 57)
  have u17 := (R u57 (R u49 Z2503 49) 57)
  have u121 := (R u57 Z2893 57)
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have u97 := (R u113 (R u105 (R u65 Z1705 65) 105) 113)
  have good : Claims4 f s40258 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33),Z3352,(R (R Z7440 u25 25) u89 89),(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33)⟩,⟨(R (R Z985 u67 67) u81 81),Z4971,(R (R Z985 u67 67) u81 81),(R (R Z985 u67 67) u81 81)⟩,⟨Z1824,Z5658,Z1824,Z1824⟩,⟨(R u48 Z2462 48),(R (R Z6509 u25 25) u89 89),(R u48 Z2462 48),(R u48 Z2462 48)⟩⟩,⟨⟨Z293,Z3572,(R (R Z7697 u25 25) u89 89),Z293⟩,⟨(R u85 Z1187 85),Z5068,(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨Z1968,Z5869,Z1968,Z1968⟩,⟨Z2679,Z6684,Z2679,Z2679⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z3826,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨(R u32 Z1432 32),Z5227,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u105 Z2122 105),Z6110,(R u105 Z2122 105),(R u105 Z2122 105)⟩,⟨(R u57 (R u49 Z2904 49) 57),Z6946,(R u57 (R u49 Z2904 49) 57),(R u57 (R u49 Z2904 49) 57)⟩⟩,⟨⟨(R Z719 u74 74),Z4846,(R Z719 u74 74),(R Z719 u74 74)⟩,⟨(R u32 Z1628 32),Z5369,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨Z2305,Z6288,Z2305,Z2305⟩,⟨(R (R Z3153 u117 117) u121 121),(R Z7206 u74 74),(R (R Z3153 u117 117) u121 121),(R (R Z3153 u117 117) u121 121)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3397,Z7495,(R u65 Z65 65)⟩,⟨Z1019,Z4991,Z1019,Z1019⟩,⟨Z1858,Z5697,Z1858,Z1858⟩,⟨(R u112 Z2482 112),(R (R Z6530 u25 25) u89 89),(R u112 Z2482 112),(R u112 Z2482 112)⟩⟩,⟨⟨Z334,Z3644,(R (R Z7721 u25 25) u89 89),Z334⟩,⟨(R u96 Z1235 96),Z5110,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z1995,(R Z5962 u74 74),Z1995,Z1995⟩,⟨Z2777,(R Z6750 u74 74),Z2777,Z2777⟩⟩,⟨⟨Z567,Z3863,Z567,Z567⟩,⟨(R u85 Z1500 85),Z5257,(R u85 Z1500 85),(R u85 Z1500 85)⟩,⟨(R u105 Z2164 105),Z6156,(R u105 Z2164 105),(R u105 Z2164 105)⟩,⟨Z3006,(R (R (R Z6989 u25 25) u89 89) u122 122),Z3006,Z3006⟩⟩,⟨⟨Z761,Z4907,Z761,Z761⟩,⟨(R u96 Z1650 96),Z5407,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨Z2341,Z6346,Z2341,Z2341⟩,⟨(R Z3205 u122 122),(R (R (R Z7244 u25 25) u74 74) u89 89),(R Z3205 u122 122),(R Z3205 u122 122)⟩⟩⟩,⟨⟨⟨Z178,Z3445,(R Z7536 u122 122),Z178⟩,⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),Z5011,(R u85 (R (R Z1089 u69 69) u81 81) 85),(R u85 (R (R Z1089 u69 69) u81 81) 85)⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),Z5744,(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨(R u113 Z2604 113),Z6578,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z377,Z3675,(R Z7766 u122 122),Z377⟩,⟨(R (R Z1355 u89 89) u122 122),Z5143,(R (R Z1355 u89 89) u122 122),(R (R Z1355 u89 89) u122 122)⟩,⟨Z2019,Z6016,Z2019,Z2019⟩,⟨(R (R Z2813 u51 51) u53 53),(R (R Z6829 u25 25) u89 89),(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩⟩,⟨⟨Z622,Z3886,Z622,Z622⟩,⟨(R u96 Z1546 96),Z5286,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u105 Z2226 105),(R (R (R Z6192 u25 25) u74 74) u89 89),(R u105 Z2226 105),(R u105 Z2226 105)⟩,⟨(R Z3049 u121 121),(R (R Z7096 u25 25) u89 89),(R Z3049 u121 121),(R Z3049 u121 121)⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4929,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1750,Z5513,Z1750,Z1750⟩,⟨(R u112 Z2377 112),(R Z6392 u122 122),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3252,Z7294,Z3252,Z3252⟩⟩⟩,⟨⟨⟨Z262,Z3501,Z7595,Z262⟩,⟨(R u85 Z1127 85),Z5042,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨Z1946,Z5810,Z1946,Z1946⟩,⟨(R (R Z2651 u50 50) u51 51),(R Z6618 u122 122),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩⟩,⟨⟨(R u105 (R u65 Z450 65) 105),Z3762,(R u105 (R u65 Z450 65) 105),(R u105 (R u65 Z450 65) 105)⟩,⟨Z1404,Z5192,Z1404,Z1404⟩,⟨(R u48 Z2047 48),Z6062,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2841,Z6876,Z2841,Z2841⟩⟩,⟨⟨(R Z668 u69 69),Z4774,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u32 Z1578 32),Z5332,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2259 48),Z6238,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3103,(R Z7149 u122 122),Z3103,Z3103⟩⟩,⟨⟨(R Z931 u81 81),Z4945,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z5576,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u48 Z2410 48),Z6434,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3320,(R Z7359 u122 122),Z3320,Z3320⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3375,(R Z7450 u122 122),(R u1 Z36 1)⟩,⟨Z990,Z4975,Z990,Z990⟩,⟨Z1844,Z5669,Z1844,Z1844⟩,⟨(R u48 Z2468 48),(R (R Z6514 u25 25) u89 89),(R u48 Z2468 48),(R u48 Z2468 48)⟩⟩,⟨⟨(R Z297 u69 69),Z3615,(R (R (R Z7702 u25 25) u89 89) u122 122),(R Z297 u69 69)⟩,⟨Z1191,Z5072,Z1191,Z1191⟩,⟨Z1973,Z5875,Z1973,Z1973⟩,⟨Z2749,Z6696,Z2749,Z2749⟩⟩,⟨⟨Z541,Z3830,Z541,Z541⟩,⟨(R u96 Z1446 96),Z5236,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R (R u105 (R Z2134 u97 97) 105) u121 121),(R (R Z6126 u25 25) u89 89),(R (R u105 (R Z2134 u97 97) 105) u121 121),(R (R u105 (R Z2134 u97 97) 105) u121 121)⟩,⟨(R u57 Z2950 57),(R (R Z6960 u25 25) u89 89),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z724,Z4861,Z724,Z724⟩,⟨(R u32 Z1633 32),Z5376,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R Z2318 u41 41),Z6300,(R Z2318 u41 41),(R Z2318 u41 41)⟩,⟨Z3158,(R Z7211 u74 74),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R Z87 u74 74),Z3420,(R (R Z7514 u25 25) u89 89),(R Z87 u74 74)⟩,⟨Z1024,Z4995,Z1024,Z1024⟩,⟨Z1865,Z5705,Z1865,Z1865⟩,⟨(R u112 Z2487 112),Z6546,(R u112 Z2487 112),(R u112 Z2487 112)⟩⟩,⟨⟨(R (R Z347 u67 67) u69 69),Z3651,(R (R Z7725 u25 25) u89 89),(R (R Z347 u67 67) u69 69)⟩,⟨(R u96 Z1242 96),Z5127,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2002,Z5974,Z2002,Z2002⟩,⟨(R Z2781 u117 117),(R Z6758 u74 74),(R Z2781 u117 117),(R Z2781 u117 117)⟩⟩,⟨⟨Z588,Z3873,Z588,Z588⟩,⟨(R Z1515 u89 89),Z5261,(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨Z2198,Z6164,Z2198,Z2198⟩,⟨Z3030,(R Z7013 u122 122),Z3030,Z3030⟩⟩,⟨⟨Z768,Z4911,Z768,Z768⟩,⟨(R u96 Z1654 96),Z5413,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2350 48),(R (R Z6359 u25 25) u89 89),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨(R Z3210 u122 122),(R Z7248 u74 74),(R Z3210 u122 122),(R Z3210 u122 122)⟩⟩⟩,⟨⟨⟨Z183,Z3454,Z7544,Z183⟩,⟨(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),Z5018,(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117)⟩,⟨(R (R (R Z1920 u69 69) u97 97) u117 117),Z5748,(R (R (R Z1920 u69 69) u97 97) u117 117),(R (R (R Z1920 u69 69) u97 97) u117 117)⟩,⟨(R u113 Z2614 113),Z6588,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z382,Z3708,(R Z7788 u122 122),Z382⟩,⟨(R (R Z1359 u74 74) u122 122),Z5147,(R (R Z1359 u74 74) u122 122),(R (R Z1359 u74 74) u122 122)⟩,⟨Z2023,Z6026,Z2023,Z2023⟩,⟨Z2822,(R (R Z6834 u25 25) u89 89),Z2822,Z2822⟩⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z4741,(R (R Z640 u5 5) u9 9),(R (R Z640 u5 5) u9 9)⟩,⟨(R u96 Z1556 96),Z5291,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u105 Z2230 105),(R Z6200 u74 74),(R u105 Z2230 105),(R u105 Z2230 105)⟩,⟨Z3055,(R (R Z7122 u25 25) u89 89),Z3055,Z3055⟩⟩,⟨⟨Z894,Z4933,Z894,Z894⟩,⟨Z1755,Z5537,Z1755,Z1755⟩,⟨(R u112 Z2387 112),(R (R Z6406 u25 25) u89 89),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3264,(R (R Z7321 u25 25) u89 89),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3510,Z7618,(R Z269 u5 5)⟩,⟨(R u85 Z1131 85),Z5056,(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨Z1953,Z5825,Z1953,Z1953⟩,⟨Z2665,Z6656,Z2665,Z2665⟩⟩,⟨⟨Z475,Z3794,Z475,Z475⟩,⟨(R Z1409 u89 89),Z5198,(R Z1409 u89 89),(R Z1409 u89 89)⟩,⟨(R u112 Z2061 112),Z6080,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2865,Z6896,Z2865,Z2865⟩⟩,⟨⟨Z676,Z4779,Z676,Z676⟩,⟨(R u32 Z1582 32),Z5342,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2273 112),(R (R Z6250 u25 25) u89 89),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3108,Z7165,Z3108,Z3108⟩⟩,⟨⟨Z936,Z4949,Z936,Z936⟩,⟨Z1799,Z5592,Z1799,Z1799⟩,⟨(R u112 Z2430 112),Z6444,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3324,Z7394,Z3324,Z3324⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3384,Z7474,(R u1 Z40 1)⟩,⟨Z999,Z4979,Z999,Z999⟩,⟨Z1848,Z5679,Z1848,Z1848⟩,⟨(R u112 Z2474 112),(R (R (R Z6521 u25 25) u89 89) u122 122),(R u112 Z2474 112),(R u112 Z2474 112)⟩⟩,⟨⟨Z308,Z3619,(R (R Z7707 u25 25) u89 89),Z308⟩,⟨(R u32 Z1209 32),Z5083,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z1977,Z5891,Z1977,Z1977⟩,⟨(R (R Z2756 u50 50) u53 53),(R Z6708 u122 122),(R (R Z2756 u50 50) u53 53),(R (R Z2756 u50 50) u53 53)⟩⟩,⟨⟨Z551,Z3835,Z551,Z551⟩,⟨(R u96 Z1456 96),Z5242,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2153,Z6134,Z2153,Z2153⟩,⟨Z2958,(R Z6968 u122 122),Z2958,Z2958⟩⟩,⟨⟨Z738,Z4878,Z738,Z738⟩,⟨(R u32 Z1642 32),Z5381,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨Z2329,Z6314,Z2329,Z2329⟩,⟨Z3166,(R (R (R Z7216 u25 25) u74 74) u89 89),Z3166,Z3166⟩⟩⟩,⟨⟨⟨Z154,Z3427,(R (R (R Z7519 u25 25) u89 89) u122 122),Z154⟩,⟨Z1035,Z5000,Z1035,Z1035⟩,⟨Z1869,Z5713,Z1869,Z1869⟩,⟨(R u113 Z2551 113),Z6554,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R (R Z352 u67 67) u69 69),Z3660,(R (R Z7729 u25 25) u89 89),(R (R Z352 u67 67) u69 69)⟩,⟨Z1250,Z5133,Z1250,Z1250⟩,⟨Z2009,Z5994,Z2009,Z2009⟩,⟨(R Z2785 u117 117),Z6793,(R Z2785 u117 117),(R Z2785 u117 117)⟩⟩,⟨⟨Z611,Z3877,Z611,Z611⟩,⟨(R u32 Z1522 32),Z5265,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2209,(R Z6172 u74 74),Z2209,Z2209⟩,⟨Z3035,(R (R Z7050 u74 74) u122 122),Z3035,Z3035⟩⟩,⟨⟨Z774,Z4921,Z774,Z774⟩,⟨(R u96 Z1658 96),Z5417,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2360 48),Z6366,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3232,(R Z7257 u74 74),Z3232,Z3232⟩⟩⟩,⟨⟨⟨Z187,Z3465,(R (R Z7582 u25 25) u89 89),Z187⟩,⟨Z1114,Z5029,Z1114,Z1114⟩,⟨Z1925,Z5767,Z1925,Z1925⟩,⟨Z2626,Z6596,Z2626,Z2626⟩⟩,⟨⟨Z392,Z3724,(R Z7815 u122 122),Z392⟩,⟨Z1377,Z5161,Z1377,Z1377⟩,⟨Z2027,(R Z6036 u74 74),Z2027,Z2027⟩,⟨Z2832,(R (R Z6838 u25 25) u89 89),Z2832,Z2832⟩⟩,⟨⟨Z650,Z4757,Z650,Z650⟩,⟨(R u96 Z1560 96),Z5303,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2240,(R Z6214 u74 74),Z2240,Z2240⟩,⟨Z3077,(R (R Z7126 u25 25) u89 89),Z3077,Z3077⟩⟩,⟨⟨Z920,Z4937,Z920,Z920⟩,⟨(R Z1760 u97 97),Z5554,(R Z1760 u97 97),(R Z1760 u97 97)⟩,⟨Z2401,Z6414,Z2401,Z2401⟩,⟨(R u48 (R u32 Z3284 32) 48),(R (R Z7344 u25 25) u89 89),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩⟩,⟨⟨⟨Z285,Z3528,(R (R Z7688 u25 25) u89 89),Z285⟩,⟨Z1167,Z5060,Z1167,Z1167⟩,⟨Z1957,Z5836,Z1957,Z1957⟩,⟨Z2671,(R Z6664 u122 122),Z2671,Z2671⟩⟩,⟨⟨(R Z483 u9 9),Z3813,(R Z483 u9 9),(R Z483 u9 9)⟩,⟨Z1413,Z5204,Z1413,Z1413⟩,⟨(R u112 Z2070 112),Z6088,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2872,(R (R (R Z6906 u25 25) u74 74) u89 89),Z2872,Z2872⟩⟩,⟨⟨Z680,Z4791,Z680,Z680⟩,⟨(R u96 Z1602 96),Z5353,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2280 112),Z6272,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨(R u57 Z3117 57),(R (R (R Z7177 u25 25) u74 74) u89 89),(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z4956,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨(R (R Z1814 u67 67) u97 97),Z5628,(R (R Z1814 u67 67) u97 97),(R (R Z1814 u67 67) u97 97)⟩,⟨(R u112 Z2434 112),(R (R Z6494 u25 25) u89 89),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3328,(R Z7408 u122 122),Z3328,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3392,Z7488,(R u1 Z44 1)⟩,⟨Z1015,Z4985,Z1015,Z1015⟩,⟨Z1853,Z5686,Z1853,Z1853⟩,⟨(R u112 Z2478 112),(R (R Z6525 u25 25) u89 89),(R u112 Z2478 112),(R u112 Z2478 112)⟩⟩,⟨⟨(R (R Z321 u3 3) u5 5),Z3635,(R (R Z7711 u25 25) u89 89),(R (R Z321 u3 3) u5 5)⟩,⟨(R u32 Z1219 32),Z5100,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z1990,Z5954,Z1990,Z1990⟩,⟨Z2773,(R (R Z6720 u25 25) u89 89),Z2773,Z2773⟩⟩,⟨⟨(R Z562 u67 67),Z3859,(R Z562 u67 67),(R Z562 u67 67)⟩,⟨Z1466,Z5248,Z1466,Z1466⟩,⟨(R Z2158 u41 41),Z6148,(R Z2158 u41 41),(R Z2158 u41 41)⟩,⟨Z2999,(R (R Z6984 u25 25) u89 89),Z2999,Z2999⟩⟩,⟨⟨Z742,Z4891,Z742,Z742⟩,⟨(R u96 Z1646 96),Z5394,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2335,(R Z6338 u122 122),Z2335,Z2335⟩,⟨Z3181,(R (R (R Z7239 u25 25) u74 74) u89 89),Z3181,Z3181⟩⟩⟩,⟨⟨⟨Z161,Z3436,Z7525,Z161⟩,⟨Z1039,Z5006,Z1039,Z1039⟩,⟨(R (R Z1892 u33 33) u53 53),Z5727,(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,⟨(R u113 Z2558 113),Z6566,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z360,Z3666,Z7736,Z360⟩,⟨Z1327,Z5139,Z1327,Z1327⟩,⟨Z2015,Z6008,Z2015,Z2015⟩,⟨Z2797,(R (R Z6807 u25 25) u89 89),Z2797,Z2797⟩⟩,⟨⟨Z616,Z3881,Z616,Z616⟩,⟨(R u32 Z1532 32),Z5271,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u105 Z2218 105),(R Z6182 u74 74),(R u105 Z2218 105),(R u105 Z2218 105)⟩,⟨Z3045,Z7077,Z3045,Z3045⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4925,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R (R Z1735 u33 33) u50 50),Z5459,(R (R Z1735 u33 33) u50 50),(R (R Z1735 u33 33) u50 50)⟩,⟨(R u48 Z2364 48),Z6382,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3236,(R (R Z7280 u74 74) u122 122),Z3236,Z3236⟩⟩⟩,⟨⟨⟨(R Z191 u67 67),Z3495,(R (R Z7586 u25 25) u89 89),(R Z191 u67 67)⟩,⟨(R u85 Z1122 85),Z5033,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨Z1931,Z5785,Z1931,Z1931⟩,⟨Z2647,Z6608,Z2647,Z2647⟩⟩,⟨⟨Z404,Z3758,Z404,Z404⟩,⟨Z1394,Z5183,Z1394,Z1394⟩,⟨(R u48 Z2039 48),Z6048,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R Z2836 u117 117),Z6848,(R Z2836 u117 117),(R Z2836 u117 117)⟩⟩,⟨⟨Z657,Z4768,Z657,Z657⟩,⟨(R u32 Z1574 32),Z5311,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2248 48),(R (R Z6224 u74 74) u122 122),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3098,Z7137,Z3098,Z3098⟩⟩,⟨⟨Z925,Z4941,Z925,Z925⟩,⟨Z1765,Z5563,Z1765,Z1765⟩,⟨(R u48 Z2405 48),Z6426,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R (R Z7349 u25 25) u89 89),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩⟩,⟨⟨⟨Z289,Z3534,(R (R Z7693 u25 25) u89 89),Z289⟩,⟨(R u85 Z1178 85),Z5064,(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨Z1962,Z5861,Z1962,Z1962⟩,⟨Z2675,Z6672,Z2675,Z2675⟩⟩,⟨⟨Z519,Z3821,Z519,Z519⟩,⟨(R u32 Z1425 32),Z5222,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u112 Z2076 112),Z6098,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2891,Z6919,Z2891,Z2891⟩⟩,⟨⟨Z695,Z4822,Z695,Z695⟩,⟨(R u96 Z1606 96),Z5360,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2287 112),Z6280,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3135,(R (R Z7199 u74 74) u122 122),Z3135,Z3135⟩⟩,⟨⟨Z971,Z4967,Z971,Z971⟩,⟨Z1819,Z5647,Z1819,Z1819⟩,⟨(R u48 Z2456 48),(R (R Z6501 u25 25) u89 89),(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3337,(R (R Z7435 u25 25) u89 89),Z3337,Z3337⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3357,(R (R (R Z7441 u25 25) u89 89) u122 122),(R u65 Z21 65)⟩,⟨(R (R Z986 u67 67) u81 81),Z4972,(R (R Z986 u67 67) u81 81),(R (R Z986 u67 67) u81 81)⟩,⟨Z1828,Z5661,Z1828,Z1828⟩,⟨(R u48 Z2463 48),(R (R Z6510 u25 25) u89 89),(R u48 Z2463 48),(R u48 Z2463 48)⟩⟩,⟨⟨(R Z294 u69 69),Z3589,(R (R Z7699 u25 25) u89 89),(R Z294 u69 69)⟩,⟨(R u85 Z1188 85),Z5069,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨Z1969,Z5870,Z1969,Z1969⟩,⟨Z2680,Z6686,Z2680,Z2680⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z3827,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u96 Z1440 96),Z5230,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R (R u105 (R Z2130 u97 97) 105) u121 121),Z6114,(R (R u105 (R Z2130 u97 97) 105) u121 121),(R (R u105 (R Z2130 u97 97) 105) u121 121)⟩,⟨(R u57 (R (R Z2916 u25 25) u41 41) 57),(R (R Z6948 u25 25) u89 89),(R u57 (R (R Z2916 u25 25) u41 41) 57),(R u57 (R (R Z2916 u25 25) u41 41) 57)⟩⟩,⟨⟨(R Z720 u74 74),Z4848,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R u32 Z1629 32),Z5370,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨Z2310,Z6290,Z2310,Z2310⟩,⟨(R Z3154 u121 121),(R Z7207 u74 74),(R Z3154 u121 121),(R Z3154 u121 121)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3399,Z7499,(R u65 Z67 65)⟩,⟨Z1021,Z4992,Z1021,Z1021⟩,⟨Z1859,Z5700,Z1859,Z1859⟩,⟨(R u112 Z2483 112),(R (R Z6532 u25 25) u89 89),(R u112 Z2483 112),(R u112 Z2483 112)⟩⟩,⟨⟨Z335,Z3645,(R (R Z7722 u25 25) u89 89),Z335⟩,⟨(R u96 Z1236 96),Z5116,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z1996,(R Z5964 u74 74),Z1996,Z1996⟩,⟨Z2778,(R Z6751 u74 74),Z2778,Z2778⟩⟩,⟨⟨Z573,Z3864,Z573,Z573⟩,⟨(R u85 Z1501 85),Z5258,(R u85 Z1501 85),(R u85 Z1501 85)⟩,⟨(R u105 Z2167 105),(R Z6158 u122 122),(R u105 Z2167 105),(R u105 Z2167 105)⟩,⟨Z3009,(R (R Z6990 u25 25) u89 89),Z3009,Z3009⟩⟩,⟨⟨Z765,Z4908,Z765,Z765⟩,⟨(R u96 Z1651 96),Z5408,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨Z2345,Z6350,Z2345,Z2345⟩,⟨(R Z3206 u122 122),(R (R (R (R Z7245 u25 25) u74 74) u89 89) u122 122),(R Z3206 u122 122),(R Z3206 u122 122)⟩⟩⟩,⟨⟨⟨Z179,Z3446,Z7540,Z179⟩,⟨(R (R u85 (R Z1090 u81 81) 85) u117 117),Z5013,(R (R u85 (R Z1090 u81 81) 85) u117 117),(R (R u85 (R Z1090 u81 81) 85) u117 117)⟩,⟨Z1899,Z5745,Z1899,Z1899⟩,⟨(R u113 Z2605 113),Z6580,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z378,Z3677,Z7768,Z378⟩,⟨(R (R (R Z1356 u74 74) u89 89) u122 122),Z5144,(R (R (R Z1356 u74 74) u89 89) u122 122),(R (R (R Z1356 u74 74) u89 89) u122 122)⟩,⟨Z2020,(R Z6018 u122 122),Z2020,Z2020⟩,⟨Z2818,(R (R Z6830 u25 25) u89 89),Z2818,Z2818⟩⟩,⟨⟨Z628,Z4733,Z628,Z628⟩,⟨(R u96 Z1547 96),Z5287,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u105 Z2227 105),(R Z6194 u74 74),(R u105 Z2227 105),(R u105 Z2227 105)⟩,⟨(R Z3051 u121 121),(R (R Z7118 u25 25) u89 89),(R Z3051 u121 121),(R Z3051 u121 121)⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4930,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1752,Z5524,Z1752,Z1752⟩,⟨(R u112 Z2378 112),Z6394,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3260,(R (R Z7296 u25 25) u89 89),Z3260,Z3260⟩⟩⟩,⟨⟨⟨Z263,Z3503,Z7596,Z263⟩,⟨(R u85 Z1128 85),Z5044,(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨Z1948,Z5815,Z1948,Z1948⟩,⟨(R (R Z2652 u50 50) u51 51),Z6622,(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩⟩,⟨⟨Z470,Z3763,Z470,Z470⟩,⟨Z1406,Z5195,Z1406,Z1406⟩,⟨(R u48 Z2048 48),Z6066,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2861,(R Z6884 u74 74),Z2861,Z2861⟩⟩,⟨⟨(R Z669 u69 69),Z4775,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u32 Z1579 32),Z5336,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2260 48),Z6240,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R Z3104 u122 122),Z7150,(R Z3104 u122 122),(R Z3104 u122 122)⟩⟩,⟨⟨(R Z932 u81 81),Z4946,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z5581,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u48 Z2411 48),Z6436,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3321,Z7360,Z3321,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3378,Z7451,(R u1 Z37 1)⟩,⟨Z991,Z4976,Z991,Z991⟩,⟨Z1845,Z5671,Z1845,Z1845⟩,⟨(R u48 Z2471 48),(R (R Z6516 u25 25) u89 89),(R u48 Z2471 48),(R u48 Z2471 48)⟩⟩,⟨⟨(R Z298 u69 69),Z3616,(R (R Z7703 u25 25) u89 89),(R Z298 u69 69)⟩,⟨Z1192,Z5075,Z1192,Z1192⟩,⟨Z1974,Z5879,Z1974,Z1974⟩,⟨Z2750,Z6698,Z2750,Z2750⟩⟩,⟨⟨Z542,Z3831,Z542,Z542⟩,⟨(R u96 Z1450 96),Z5237,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R (R u105 (R Z2135 u97 97) 105) u121 121),(R (R Z6127 u25 25) u89 89),(R (R u105 (R Z2135 u97 97) 105) u121 121),(R (R u105 (R Z2135 u97 97) 105) u121 121)⟩,⟨(R u57 Z2952 57),Z6961,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z735,Z4862,Z735,Z735⟩,⟨(R u32 Z1635 32),Z5377,(R u32 Z1635 32),(R u32 Z1635 32)⟩,⟨(R u105 Z2326 105),(R (R Z6306 u25 25) u89 89),(R u105 Z2326 105),(R u105 Z2326 105)⟩,⟨Z3163,(R (R Z7212 u74 74) u122 122),Z3163,Z3163⟩⟩⟩,⟨⟨⟨Z141,Z3422,(R (R Z7516 u25 25) u89 89),Z141⟩,⟨Z1025,Z4996,Z1025,Z1025⟩,⟨Z1866,Z5706,Z1866,Z1866⟩,⟨(R u113 Z2506 113),Z6548,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R (R Z348 u67 67) u69 69),Z3654,(R (R Z7726 u25 25) u89 89),(R (R Z348 u67 67) u69 69)⟩,⟨(R u96 Z1244 96),Z5128,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2004,Z5978,Z2004,Z2004⟩,⟨(R Z2782 u117 117),(R (R Z6768 u25 25) u89 89),(R Z2782 u117 117),(R Z2782 u117 117)⟩⟩,⟨⟨Z590,Z3874,Z590,Z590⟩,⟨Z1519,Z5262,Z1519,Z1519⟩,⟨Z2206,Z6166,Z2206,Z2206⟩,⟨Z3031,(R Z7039 u74 74),Z3031,Z3031⟩⟩,⟨⟨Z771,Z4913,Z771,Z771⟩,⟨(R u96 Z1655 96),Z5414,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2351 48),(R (R Z6360 u25 25) u89 89),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3211,(R Z7249 u74 74),Z3211,Z3211⟩⟩⟩,⟨⟨⟨Z184,Z3455,(R (R Z7578 u25 25) u89 89),Z184⟩,⟨Z1095,Z5019,Z1095,Z1095⟩,⟨(R (R (R Z1922 u69 69) u97 97) u117 117),Z5752,(R (R (R Z1922 u69 69) u97 97) u117 117),(R (R (R Z1922 u69 69) u97 97) u117 117)⟩,⟨(R u113 Z2615 113),(R Z6590 u122 122),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z383,Z3710,Z7803,Z383⟩,⟨Z1360,Z5150,Z1360,Z1360⟩,⟨Z2024,Z6030,Z2024,Z2024⟩,⟨Z2823,(R (R Z6835 u25 25) u89 89),Z2823,Z2823⟩⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z4744,(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨(R u96 Z1557 96),Z5293,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u105 Z2231 105),(R Z6202 u74 74),(R u105 Z2231 105),(R u105 Z2231 105)⟩,⟨Z3056,(R (R Z7123 u25 25) u89 89),Z3056,Z3056⟩⟩,⟨⟨(R (R Z906 u17 17) u50 50),Z4934,(R (R Z906 u17 17) u50 50),(R (R Z906 u17 17) u50 50)⟩,⟨Z1756,Z5543,Z1756,Z1756⟩,⟨(R u112 Z2388 112),(R (R Z6407 u25 25) u89 89),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨(R u48 (R u32 Z3274 32) 48),Z7326,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3512,Z7626,(R Z270 u5 5)⟩,⟨Z1140,Z5057,Z1140,Z1140⟩,⟨Z1954,Z5827,Z1954,Z1954⟩,⟨Z2668,Z6658,Z2668,Z2668⟩⟩,⟨⟨Z478,Z3799,Z478,Z478⟩,⟨(R Z1410 u89 89),Z5200,(R Z1410 u89 89),(R Z1410 u89 89)⟩,⟨(R u112 Z2064 112),Z6082,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2866,(R Z6902 u74 74),Z2866,Z2866⟩⟩,⟨⟨Z677,Z4780,Z677,Z677⟩,⟨(R u96 Z1599 96),Z5343,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2274 112),Z6254,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3109,(R Z7167 u122 122),Z3109,Z3109⟩⟩,⟨⟨Z941,Z4950,Z941,Z941⟩,⟨Z1808,Z5596,Z1808,Z1808⟩,⟨(R u112 Z2431 112),Z6446,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3325,(R (R Z7400 u25 25) u89 89),Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3385,(R Z7476 u122 122),(R u1 Z41 1)⟩,⟨Z1001,Z4981,Z1001,Z1001⟩,⟨Z1850,Z5681,Z1850,Z1850⟩,⟨(R u112 Z2475 112),(R (R (R Z6522 u25 25) u89 89) u122 122),(R u112 Z2475 112),(R u112 Z2475 112)⟩⟩,⟨⟨Z309,Z3620,(R (R Z7708 u25 25) u89 89),Z309⟩,⟨(R u32 Z1215 32),Z5084,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z1987,Z5930,Z1987,Z1987⟩,⟨(R (R Z2757 u50 50) u53 53),Z6712,(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩⟩,⟨⟨Z557,Z3841,Z557,Z557⟩,⟨(R u96 Z1457 96),Z5243,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2154,Z6138,Z2154,Z2154⟩,⟨Z2959,Z6969,Z2959,Z2959⟩⟩,⟨⟨Z739,Z4879,Z739,Z739⟩,⟨(R u96 Z1643 96),Z5388,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u105 Z2332 105),Z6318,(R u105 Z2332 105),(R u105 Z2332 105)⟩,⟨Z3167,(R Z7217 u74 74),Z3167,Z3167⟩⟩⟩,⟨⟨⟨Z158,Z3428,(R (R Z7520 u25 25) u89 89),Z158⟩,⟨Z1036,Z5001,Z1036,Z1036⟩,⟨Z1870,Z5714,Z1870,Z1870⟩,⟨(R u113 Z2552 113),Z6556,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z353,Z3661,(R (R (R Z7730 u25 25) u89 89) u122 122),Z353⟩,⟨Z1307,Z5134,Z1307,Z1307⟩,⟨Z2010,Z5996,Z2010,Z2010⟩,⟨Z2787,(R (R Z6795 u25 25) u89 89),Z2787,Z2787⟩⟩,⟨⟨(R Z612 u74 74),Z3878,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨(R u32 Z1523 32),Z5266,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R Z2210 u41 41),(R Z6174 u74 74),(R Z2210 u41 41),(R Z2210 u41 41)⟩,⟨Z3042,(R Z7051 u74 74),Z3042,Z3042⟩⟩,⟨⟨Z775,Z4922,Z775,Z775⟩,⟨Z1712,Z5436,Z1712,Z1712⟩,⟨(R u48 Z2361 48),Z6370,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3233,(R Z7260 u74 74),Z3233,Z3233⟩⟩⟩,⟨⟨⟨(R Z188 u67 67),Z3488,(R (R Z7583 u25 25) u89 89),(R Z188 u67 67)⟩,⟨(R Z1116 u21 21),Z5030,(R Z1116 u21 21),(R Z1116 u21 21)⟩,⟨Z1927,Z5775,Z1927,Z1927⟩,⟨Z2628,Z6598,Z2628,Z2628⟩⟩,⟨⟨Z398,Z3733,Z7817,Z398⟩,⟨Z1379,Z5167,Z1379,Z1379⟩,⟨Z2028,Z6038,Z2028,Z2028⟩,⟨Z2833,Z6840,Z2833,Z2833⟩⟩,⟨⟨Z651,Z4758,Z651,Z651⟩,⟨(R u96 Z1561 96),Z5304,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2242,(R Z6216 u74 74),Z2242,Z2242⟩,⟨Z3078,(R (R Z7127 u25 25) u89 89),Z3078,Z3078⟩⟩,⟨⟨Z921,Z4938,Z921,Z921⟩,⟨(R Z1761 u97 97),Z5558,(R Z1761 u97 97),(R Z1761 u97 97)⟩,⟨(R u48 Z2402 48),Z6416,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R (R Z7345 u25 25) u89 89),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩⟩,⟨⟨⟨Z286,Z3530,(R (R Z7689 u25 25) u89 89),Z286⟩,⟨Z1173,Z5061,Z1173,Z1173⟩,⟨Z1958,Z5837,Z1958,Z1958⟩,⟨Z2672,Z6666,Z2672,Z2672⟩⟩,⟨⟨(R Z484 u9 9),Z3816,(R Z484 u9 9),(R Z484 u9 9)⟩,⟨(R u32 Z1414 32),Z5211,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u112 Z2071 112),(R Z6090 u122 122),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2887,(R Z6907 u74 74),Z2887,Z2887⟩⟩,⟨⟨Z690,Z4814,Z690,Z690⟩,⟨(R u96 Z1603 96),Z5354,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2281 112),Z6274,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨(R u57 Z3118 57),(R Z7180 u74 74),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z4958,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨(R (R Z1815 u67 67) u97 97),Z5632,(R (R Z1815 u67 67) u97 97),(R (R Z1815 u67 67) u97 97)⟩,⟨(R u112 Z2435 112),(R (R Z6495 u25 25) u89 89),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3331,Z7409,Z3331,Z3331⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3393,(R (R Z7490 u25 25) u89 89),(R u1 Z45 1)⟩,⟨Z1016,Z4986,Z1016,Z1016⟩,⟨Z1854,Z5692,Z1854,Z1854⟩,⟨(R u112 Z2479 112),(R (R Z6526 u25 25) u89 89),(R u112 Z2479 112),(R u112 Z2479 112)⟩⟩,⟨⟨(R (R Z322 u3 3) u5 5),Z3639,(R (R Z7718 u25 25) u89 89),(R (R Z322 u3 3) u5 5)⟩,⟨(R u32 Z1221 32),Z5103,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z1991,Z5956,Z1991,Z1991⟩,⟨Z2774,Z6721,Z2774,Z2774⟩⟩,⟨⟨(R Z563 u67 67),Z3860,(R Z563 u67 67),(R Z563 u67 67)⟩,⟨Z1476,Z5250,Z1476,Z1476⟩,⟨(R Z2159 u41 41),Z6150,(R Z2159 u41 41),(R Z2159 u41 41)⟩,⟨(R u57 Z3000 57),(R (R Z6986 u25 25) u89 89),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨Z743,Z4903,Z743,Z743⟩,⟨(R u96 Z1647 96),Z5396,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u105 Z2338 105),(R Z6340 u122 122),(R u105 Z2338 105),(R u105 Z2338 105)⟩,⟨Z3182,(R (R (R Z7240 u25 25) u74 74) u89 89),Z3182,Z3182⟩⟩⟩,⟨⟨⟨(R Z163 u3 3),Z3437,(R Z7528 u122 122),(R Z163 u3 3)⟩,⟨Z1040,Z5007,Z1040,Z1040⟩,⟨(R (R Z1893 u5 5) u33 33),Z5733,(R (R Z1893 u5 5) u33 33),(R (R Z1893 u5 5) u33 33)⟩,⟨(R Z2574 u122 122),Z6568,(R Z2574 u122 122),(R Z2574 u122 122)⟩⟩,⟨⟨Z365,Z3668,(R Z7745 u122 122),Z365⟩,⟨(R Z1328 u25 25),Z5140,(R Z1328 u25 25),(R Z1328 u25 25)⟩,⟨Z2016,Z6010,Z2016,Z2016⟩,⟨Z2807,Z6808,Z2807,Z2807⟩⟩,⟨⟨(R Z617 u74 74),Z3883,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R u32 Z1533 32),Z5272,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u105 Z2219 105),(R Z6184 u74 74),(R u105 Z2219 105),(R u105 Z2219 105)⟩,⟨(R Z3046 u121 121),(R (R Z7084 u25 25) u89 89),(R Z3046 u121 121),(R Z3046 u121 121)⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4926,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R (R Z1736 u33 33) u50 50),Z5505,(R (R Z1736 u33 33) u50 50),(R (R Z1736 u33 33) u50 50)⟩,⟨Z2373,Z6386,Z2373,Z2373⟩,⟨Z3248,(R (R Z7284 u74 74) u122 122),Z3248,Z3248⟩⟩⟩,⟨⟨⟨(R Z192 u67 67),Z3496,(R (R Z7587 u25 25) u89 89),(R Z192 u67 67)⟩,⟨(R u85 Z1124 85),Z5034,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨Z1932,Z5787,Z1932,Z1932⟩,⟨Z2648,Z6612,Z2648,Z2648⟩⟩,⟨⟨Z405,Z3759,Z405,Z405⟩,⟨Z1395,Z5184,Z1395,Z1395⟩,⟨(R u48 Z2041 48),Z6050,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R Z2837 u117 117),Z6850,(R Z2837 u117 117),(R Z2837 u117 117)⟩⟩,⟨⟨Z660,Z4769,Z660,Z660⟩,⟨(R u32 Z1575 32),Z5312,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2249 48),(R Z6226 u74 74),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R Z3099 u122 122),Z7140,(R Z3099 u122 122),(R Z3099 u122 122)⟩⟩,⟨⟨Z927,Z4942,Z927,Z927⟩,⟨Z1770,Z5564,Z1770,Z1770⟩,⟨(R u48 Z2407 48),Z6428,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3317,(R (R (R Z7350 u25 25) u89 89) u122 122),Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z290,Z3542,(R (R (R Z7694 u25 25) u89 89) u122 122),Z290⟩,⟨Z1180,Z5065,Z1180,Z1180⟩,⟨Z1963,Z5862,Z1963,Z1963⟩,⟨Z2676,Z6676,Z2676,Z2676⟩⟩,⟨⟨Z522,Z3823,Z522,Z522⟩,⟨(R u32 Z1426 32),Z5223,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u105 Z2110 105),(R Z6102 u74 74),(R u105 Z2110 105),(R u105 Z2110 105)⟩,⟨Z2892,(R (R Z6921 u25 25) u89 89),Z2892,Z2892⟩⟩,⟨⟨Z697,Z4836,Z697,Z697⟩,⟨(R u96 Z1607 96),Z5362,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨Z2292,(R Z6282 u122 122),Z2292,Z2292⟩,⟨Z3141,(R Z7202 u74 74),Z3141,Z3141⟩⟩,⟨⟨Z980,Z4968,Z980,Z980⟩,⟨Z1820,Z5648,Z1820,Z1820⟩,⟨(R u48 Z2457 48),(R (R Z6502 u25 25) u89 89),(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3339,(R (R Z7436 u25 25) u89 89),Z3339,Z3339⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u67 67) u69 69) u81 81) u97 97),Z3359,(R (R Z7442 u25 25) u89 89),(R (R (R (R (R u65 Z34 65) u67 67) u69 69) u81 81) u97 97)⟩,⟨(R (R Z988 u67 67) u81 81),Z4973,(R (R Z988 u67 67) u81 81),(R (R Z988 u67 67) u81 81)⟩,⟨Z1834,Z5666,Z1834,Z1834⟩,⟨(R u48 Z2465 48),(R (R Z6511 u25 25) u89 89),(R u48 Z2465 48),(R u48 Z2465 48)⟩⟩,⟨⟨(R Z295 u69 69),Z3613,(R (R Z7700 u25 25) u89 89),(R Z295 u69 69)⟩,⟨(R u85 Z1189 85),Z5070,(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨Z1971,Z5871,Z1971,Z1971⟩,⟨Z2734,(R Z6690 u122 122),Z2734,Z2734⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z3828,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u96 Z1444 96),Z5231,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u105 (R Z2131 u97 97) 105),Z6116,(R u105 (R Z2131 u97 97) 105),(R u105 (R Z2131 u97 97) 105)⟩,⟨(R u57 Z2947 57),Z6949,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z721,Z4854,Z721,Z721⟩,⟨(R u32 Z1631 32),Z5373,(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨Z2311,Z6294,Z2311,Z2311⟩,⟨(R (R Z3156 u117 117) u121 121),(R Z7209 u74 74),(R (R Z3156 u117 117) u121 121),(R (R Z3156 u117 117) u121 121)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3412,(R (R Z7512 u25 25) u89 89),(R u65 Z68 65)⟩,⟨Z1022,Z4993,Z1022,Z1022⟩,⟨Z1860,Z5702,Z1860,Z1860⟩,⟨(R u112 Z2484 112),Z6536,(R u112 Z2484 112),(R u112 Z2484 112)⟩⟩,⟨⟨Z336,Z3647,(R (R Z7723 u25 25) u89 89),Z336⟩,⟨(R u96 Z1238 96),Z5119,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z1997,Z5966,Z1997,Z1997⟩,⟨Z2779,(R (R (R Z6753 u25 25) u74 74) u89 89),Z2779,Z2779⟩⟩,⟨⟨Z574,Z3866,Z574,Z574⟩,⟨(R u85 Z1507 85),Z5259,(R u85 Z1507 85),(R u85 Z1507 85)⟩,⟨(R (R Z2188 u74 74) u122 122),(R Z6160 u122 122),(R (R Z2188 u74 74) u122 122),(R (R Z2188 u74 74) u122 122)⟩,⟨(R u57 Z3012 57),(R (R Z6991 u25 25) u89 89),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨Z766,Z4909,Z766,Z766⟩,⟨(R u96 Z1652 96),Z5409,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨Z2348,(R (R Z6357 u25 25) u89 89),Z2348,Z2348⟩,⟨(R Z3207 u122 122),(R (R (R Z7246 u25 25) u74 74) u89 89),(R Z3207 u122 122),(R Z3207 u122 122)⟩⟩⟩,⟨⟨⟨Z180,Z3451,Z7541,Z180⟩,⟨(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),Z5014,(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117)⟩,⟨(R (R Z1918 u97 97) u117 117),Z5746,(R (R Z1918 u97 97) u117 117),(R (R Z1918 u97 97) u117 117)⟩,⟨(R u113 Z2612 113),Z6584,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z379,Z3680,Z7771,Z379⟩,⟨(R (R (R Z1357 u74 74) u89 89) u122 122),Z5145,(R (R (R Z1357 u74 74) u89 89) u122 122),(R (R (R Z1357 u74 74) u89 89) u122 122)⟩,⟨Z2021,(R Z6020 u122 122),Z2021,Z2021⟩,⟨Z2820,(R (R Z6831 u25 25) u89 89),Z2820,Z2820⟩⟩,⟨⟨Z634,Z4734,Z634,Z634⟩,⟨(R u96 Z1548 96),Z5288,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u105 Z2228 105),(R Z6196 u74 74),(R u105 Z2228 105),(R u105 Z2228 105)⟩,⟨Z3052,(R (R Z7119 u25 25) u89 89),Z3052,Z3052⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4931,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1753,Z5526,Z1753,Z1753⟩,⟨(R u112 Z2385 112),Z6398,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3261,Z7307,Z3261,Z3261⟩⟩⟩,⟨⟨⟨Z267,Z3505,Z7600,Z267⟩,⟨(R u85 Z1129 85),Z5046,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨Z1950,Z5816,Z1950,Z1950⟩,⟨Z2661,Z6624,Z2661,Z2661⟩⟩,⟨⟨Z471,Z3764,Z471,Z471⟩,⟨(R Z1407 u89 89),Z5196,(R Z1407 u89 89),(R Z1407 u89 89)⟩,⟨(R u48 Z2050 48),Z6070,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2862,(R (R Z6890 u25 25) u89 89),Z2862,Z2862⟩⟩,⟨⟨(R Z670 u69 69),Z4776,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u32 Z1580 32),Z5337,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2261 48),Z6242,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3105,Z7163,Z3105,Z3105⟩⟩,⟨⟨(R Z933 u81 81),Z4947,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨Z1796,Z5585,Z1796,Z1796⟩,⟨(R u112 Z2428 112),(R Z6438 u122 122),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3322,(R Z7374 u122 122),Z3322,Z3322⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3380,Z7456,(R u1 Z38 1)⟩,⟨Z992,Z4977,Z992,Z992⟩,⟨Z1846,Z5676,Z1846,Z1846⟩,⟨(R u112 Z2472 112),(R (R Z6518 u25 25) u89 89),(R u112 Z2472 112),(R u112 Z2472 112)⟩⟩,⟨⟨Z299,Z3617,(R (R Z7704 u25 25) u89 89),Z299⟩,⟨Z1193,Z5077,Z1193,Z1193⟩,⟨Z1975,Z5883,Z1975,Z1975⟩,⟨Z2754,Z6700,Z2754,Z2754⟩⟩,⟨⟨Z544,Z3832,Z544,Z544⟩,⟨(R u96 Z1451 96),Z5240,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2136,(R (R Z6128 u25 25) u89 89),Z2136,Z2136⟩,⟨(R u57 Z2953 57),Z6965,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z736,Z4863,Z736,Z736⟩,⟨(R u32 Z1636 32),Z5378,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u105 Z2327 105),(R (R Z6308 u25 25) u89 89),(R u105 Z2327 105),(R u105 Z2327 105)⟩,⟨Z3164,(R Z7213 u74 74),Z3164,Z3164⟩⟩⟩,⟨⟨⟨Z152,Z3424,(R (R Z7517 u25 25) u89 89),Z152⟩,⟨Z1027,Z4997,Z1027,Z1027⟩,⟨Z1867,Z5707,Z1867,Z1867⟩,⟨(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u117 117) u121 121),Z6550,(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u117 117) u121 121),(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u117 117) u121 121)⟩⟩,⟨⟨(R (R Z349 u67 67) u69 69),Z3656,(R (R (R Z7727 u25 25) u89 89) u122 122),(R (R Z349 u67 67) u69 69)⟩,⟨(R u96 Z1245 96),Z5129,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2006,(R (R Z5986 u25 25) u89 89),Z2006,Z2006⟩,⟨(R Z2783 u117 117),Z6771,(R Z2783 u117 117),(R Z2783 u117 117)⟩⟩,⟨⟨Z591,Z3875,Z591,Z591⟩,⟨(R u32 Z1520 32),Z5263,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2207,Z6168,Z2207,Z2207⟩,⟨Z3032,(R (R (R Z7042 u25 25) u74 74) u89 89),Z3032,Z3032⟩⟩,⟨⟨Z772,Z4915,Z772,Z772⟩,⟨(R u96 Z1656 96),Z5415,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2352 48),Z6362,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3222,(R (R Z7254 u74 74) u122 122),Z3222,Z3222⟩⟩⟩,⟨⟨⟨Z185,Z3456,(R (R Z7579 u25 25) u89 89),Z185⟩,⟨Z1108,Z5020,Z1108,Z1108⟩,⟨(R (R (R Z1923 u69 69) u97 97) u117 117),Z5764,(R (R (R Z1923 u69 69) u97 97) u117 117),(R (R (R Z1923 u69 69) u97 97) u117 117)⟩,⟨(R u113 Z2616 113),(R Z6592 u122 122),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z385,Z3716,(R Z7805 u122 122),Z385⟩,⟨Z1368,Z5152,Z1368,Z1368⟩,⟨Z2025,Z6032,Z2025,Z2025⟩,⟨Z2830,(R (R (R Z6836 u25 25) u89 89) u122 122),Z2830,Z2830⟩⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z4745,(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨(R u96 Z1558 96),Z5298,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2232,(R Z6210 u74 74),Z2232,Z2232⟩,⟨Z3067,(R (R Z7124 u25 25) u89 89),Z3067,Z3067⟩⟩,⟨⟨(R (R Z907 u17 17) u50 50),Z4935,(R (R Z907 u17 17) u50 50),(R (R Z907 u17 17) u50 50)⟩,⟨Z1758,Z5547,Z1758,Z1758⟩,⟨(R u112 Z2389 112),(R (R Z6408 u25 25) u89 89),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z7329 u122 122),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩⟩,⟨⟨⟨(R Z272 u5 5),Z3514,Z7629,(R Z272 u5 5)⟩,⟨Z1147,Z5058,Z1147,Z1147⟩,⟨Z1955,Z5832,Z1955,Z1955⟩,⟨Z2669,Z6660,Z2669,Z2669⟩⟩,⟨⟨(R Z480 u9 9),Z3800,(R Z480 u9 9),(R Z480 u9 9)⟩,⟨Z1411,Z5202,Z1411,Z1411⟩,⟨(R u112 Z2065 112),Z6084,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2867,(R Z6903 u74 74),Z2867,Z2867⟩⟩,⟨⟨Z678,Z4787,Z678,Z678⟩,⟨(R u96 Z1600 96),Z5345,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2275 112),Z6262,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R u57 Z3112 57),Z7168,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R (R Z957 u3 3) u17 17),Z4951,(R (R Z957 u3 3) u17 17),(R (R Z957 u3 3) u17 17)⟩,⟨(R Z1812 u97 97),Z5597,(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨(R u112 Z2432 112),Z6448,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3326,Z7401,Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3386,(R Z7480 u122 122),(R u1 Z42 1)⟩,⟨Z1005,Z4983,Z1005,Z1005⟩,⟨Z1851,Z5683,Z1851,Z1851⟩,⟨(R u112 Z2476 112),(R (R (R Z6523 u25 25) u89 89) u122 122),(R u112 Z2476 112),(R u112 Z2476 112)⟩⟩,⟨⟨Z310,Z3632,(R (R (R Z7709 u25 25) u89 89) u122 122),Z310⟩,⟨(R u32 Z1216 32),Z5091,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z1988,Z5934,Z1988,Z1988⟩,⟨(R (R Z2759 u50 50) u53 53),(R Z6714 u74 74),(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩⟩,⟨⟨(R Z559 u67 67),Z3854,(R Z559 u67 67),(R Z559 u67 67)⟩,⟨(R u96 Z1458 96),Z5245,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2155,Z6140,Z2155,Z2155⟩,⟨Z2962,(R (R Z6982 u25 25) u89 89),Z2962,Z2962⟩⟩,⟨⟨Z740,Z4880,Z740,Z740⟩,⟨(R u96 Z1644 96),Z5391,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u105 Z2333 105),Z6328,(R u105 Z2333 105),(R u105 Z2333 105)⟩,⟨Z3175,(R Z7221 u74 74),Z3175,Z3175⟩⟩⟩,⟨⟨⟨Z159,Z3433,(R (R Z7521 u25 25) u89 89),Z159⟩,⟨Z1037,Z5002,Z1037,Z1037⟩,⟨Z1871,Z5720,Z1871,Z1871⟩,⟨(R u113 Z2554 113),(R Z6560 u122 122),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z354,Z3663,(R (R (R Z7731 u25 25) u89 89) u122 122),Z354⟩,⟨Z1324,Z5137,Z1324,Z1324⟩,⟨Z2013,Z5998,Z2013,Z2013⟩,⟨Z2795,Z6796,Z2795,Z2795⟩⟩,⟨⟨(R Z613 u74 74),Z3879,(R Z613 u74 74),(R Z613 u74 74)⟩,⟨(R u32 Z1530 32),Z5267,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R Z2212 u41 41),(R Z6178 u74 74),(R Z2212 u41 41),(R Z2212 u41 41)⟩,⟨Z3043,(R (R Z7057 u25 25) u89 89),Z3043,Z3043⟩⟩,⟨⟨Z777,Z4923,Z777,Z777⟩,⟨Z1723,Z5441,Z1723,Z1723⟩,⟨(R u48 Z2362 48),Z6378,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3234,(R (R Z7269 u74 74) u122 122),Z3234,Z3234⟩⟩⟩,⟨⟨⟨(R Z189 u67 67),Z3489,(R (R Z7584 u25 25) u89 89),(R Z189 u67 67)⟩,⟨(R Z1119 u21 21),Z5031,(R Z1119 u21 21),(R Z1119 u21 21)⟩,⟨Z1929,Z5776,Z1929,Z1929⟩,⟨Z2645,Z6600,Z2645,Z2645⟩⟩,⟨⟨Z400,Z3742,Z7844,Z400⟩,⟨Z1380,Z5173,Z1380,Z1380⟩,⟨Z2029,Z6042,Z2029,Z2029⟩,⟨(R Z2834 u117 117),Z6842,(R Z2834 u117 117),(R Z2834 u117 117)⟩⟩,⟨⟨Z654,Z4760,Z654,Z654⟩,⟨Z1572,Z5305,Z1572,Z1572⟩,⟨(R u48 Z2243 48),(R Z6220 u74 74),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3086,Z7132,Z3086,Z3086⟩⟩,⟨⟨Z922,Z4939,Z922,Z922⟩,⟨(R Z1762 u97 97),Z5560,(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨(R u48 Z2403 48),Z6418,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R (R Z7347 u25 25) u89 89),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩⟩,⟨⟨⟨Z287,Z3531,(R (R Z7691 u25 25) u89 89),Z287⟩,⟨(R u85 Z1175 85),Z5062,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨Z1959,Z5852,Z1959,Z1959⟩,⟨Z2673,Z6668,Z2673,Z2673⟩⟩,⟨⟨Z512,Z3817,Z512,Z512⟩,⟨(R u32 Z1419 32),Z5213,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u112 Z2073 112),(R Z6092 u122 122),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2888,(R Z6915 u74 74),Z2888,Z2888⟩⟩,⟨⟨Z692,Z4816,Z692,Z692⟩,⟨(R u96 Z1604 96),Z5357,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2285 112),Z6276,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3121,(R Z7188 u74 74),Z3121,Z3121⟩⟩,⟨⟨Z967,Z4960,Z967,Z967⟩,⟨(R (R Z1817 u67 67) u97 97),Z5634,(R (R Z1817 u67 67) u97 97),(R (R Z1817 u67 67) u97 97)⟩,⟨(R u112 Z2436 112),(R (R Z6498 u25 25) u89 89),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3333,(R (R Z7412 u25 25) u89 89),Z3333,Z3333⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3394,Z7491,(R u65 Z62 65)⟩,⟨Z1017,Z4988,Z1017,Z1017⟩,⟨Z1856,Z5694,Z1856,Z1856⟩,⟨(R u112 Z2480 112),(R (R Z6527 u25 25) u89 89),(R u112 Z2480 112),(R u112 Z2480 112)⟩⟩,⟨⟨(R (R Z323 u3 3) u5 5),Z3641,(R (R Z7719 u25 25) u89 89),(R (R Z323 u3 3) u5 5)⟩,⟨(R u96 Z1229 96),Z5104,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z1992,Z5958,Z1992,Z1992⟩,⟨Z2775,(R Z6731 u74 74),Z2775,Z2775⟩⟩,⟨⟨(R Z564 u67 67),Z3861,(R Z564 u67 67),(R Z564 u67 67)⟩,⟨Z1482,Z5253,Z1482,Z1482⟩,⟨(R Z2161 u41 41),Z6152,(R Z2161 u41 41),(R Z2161 u41 41)⟩,⟨(R u57 Z3003 57),(R (R Z6987 u25 25) u89 89),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨Z748,Z4904,Z748,Z748⟩,⟨(R u96 Z1648 96),Z5404,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u105 Z2339 105),Z6342,(R u105 Z2339 105),(R u105 Z2339 105)⟩,⟨Z3184,(R (R (R Z7242 u25 25) u74 74) u89 89),Z3184,Z3184⟩⟩⟩,⟨⟨⟨(R Z164 u3 3),Z3439,Z7529,(R Z164 u3 3)⟩,⟨Z1041,Z5009,Z1041,Z1041⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),Z5738,(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨(R u113 Z2602 113),Z6570,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z372,Z3670,(R Z7763 u122 122),Z372⟩,⟨Z1333,Z5141,Z1333,Z1333⟩,⟨Z2017,Z6012,Z2017,Z2017⟩,⟨(R (R Z2808 u51 51) u53 53),Z6812,(R (R Z2808 u51 51) u53 53),(R (R Z2808 u51 51) u53 53)⟩⟩,⟨⟨Z618,Z3884,Z618,Z618⟩,⟨(R u32 Z1534 32),Z5274,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2223,(R (R (R Z6190 u25 25) u74 74) u89 89),Z2223,Z2223⟩,⟨(R Z3047 u121 121),Z7086,(R Z3047 u121 121),(R Z3047 u121 121)⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4927,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R (R Z1737 u33 33) u50 50),Z5508,(R (R Z1737 u33 33) u50 50),(R (R Z1737 u33 33) u50 50)⟩,⟨(R u112 Z2375 112),Z6388,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3249,(R Z7285 u74 74),Z3249,Z3249⟩⟩⟩,⟨⟨⟨Z247,Z3498,Z7591,Z247⟩,⟨(R u85 Z1125 85),Z5035,(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨Z1934,Z5788,Z1934,Z1934⟩,⟨(R (R Z2649 u50 50) u51 51),Z6614,(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩⟩,⟨⟨(R u65 Z443 65),Z3760,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1396,Z5185,Z1396,Z1396⟩,⟨(R u48 Z2044 48),(R (R Z6058 u25 25) u89 89),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R Z2839 u117 117),Z6858,(R Z2839 u117 117),(R Z2839 u117 117)⟩⟩,⟨⟨(R Z665 u69 69),Z4772,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u32 Z1576 32),Z5317,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2254 48),(R Z6228 u74 74),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R Z3100 u122 122),(R Z7142 u122 122),(R Z3100 u122 122),(R Z3100 u122 122)⟩⟩,⟨⟨Z928,Z4943,Z928,Z928⟩,⟨(R (R Z1786 u33 33) u51 51),Z5565,(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u48 Z2408 48),Z6430,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3318,(R (R Z7351 u25 25) u89 89),Z3318,Z3318⟩⟩⟩,⟨⟨⟨Z291,Z3564,(R (R Z7695 u25 25) u89 89),Z291⟩,⟨(R u85 Z1185 85),Z5066,(R u85 Z1185 85),(R u85 Z1185 85)⟩,⟨Z1966,Z5864,Z1966,Z1966⟩,⟨Z2677,(R Z6678 u122 122),Z2677,Z2677⟩⟩,⟨⟨Z531,Z3824,Z531,Z531⟩,⟨(R u32 Z1430 32),Z5224,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u105 Z2113 105),(R Z6104 u74 74),(R u105 Z2113 105),(R u105 Z2113 105)⟩,⟨(R u57 (R u49 Z2895 49) 57),Z6927,(R u57 (R u49 Z2895 49) 57),(R u57 (R u49 Z2895 49) 57)⟩⟩,⟨⟨Z706,Z4839,Z706,Z706⟩,⟨(R u96 Z1608 96),Z5363,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨Z2295,(R Z6284 u122 122),Z2295,Z2295⟩,⟨Z3147,(R (R (R Z7204 u25 25) u74 74) u89 89),Z3147,Z3147⟩⟩,⟨⟨(R (R Z983 u67 67) u81 81),Z4969,(R (R Z983 u67 67) u81 81),(R (R Z983 u67 67) u81 81)⟩,⟨Z1821,Z5649,Z1821,Z1821⟩,⟨(R u48 Z2458 48),(R (R Z6503 u25 25) u89 89),(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3341,(R (R Z7438 u25 25) u89 89),Z3341,Z3341⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z35,Z3372,(R (R Z7443 u25 25) u89 89),Z35⟩,⟨Z989,Z4974,Z989,Z989⟩,⟨Z1843,Z5668,Z1843,Z1843⟩,⟨(R u48 Z2466 48),(R (R Z6512 u25 25) u89 89),(R u48 Z2466 48),(R u48 Z2466 48)⟩⟩,⟨⟨(R Z296 u69 69),Z3614,(R (R Z7701 u25 25) u89 89),(R Z296 u69 69)⟩,⟨(R u85 Z1190 85),Z5071,(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨Z1972,Z5872,Z1972,Z1972⟩,⟨Z2748,(R Z6692 u122 122),Z2748,Z2748⟩⟩,⟨⟨Z539,Z3829,Z539,Z539⟩,⟨(R u96 Z1445 96),Z5235,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R (R u105 (R Z2133 u97 97) 105) u121 121),Z6118,(R (R u105 (R Z2133 u97 97) 105) u121 121),(R (R u105 (R Z2133 u97 97) 105) u121 121)⟩,⟨(R u57 Z2949 57),Z6958,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R Z723 u74 74),Z4860,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u32 Z1632 32),Z5374,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨Z2315,Z6298,Z2315,Z2315⟩,⟨(R (R Z3157 u117 117) u121 121),(R Z7210 u74 74),(R (R Z3157 u117 117) u121 121),(R (R Z3157 u117 117) u121 121)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3417,(R (R Z7513 u25 25) u89 89),(R u65 Z71 65)⟩,⟨Z1023,Z4994,Z1023,Z1023⟩,⟨Z1864,Z5704,Z1864,Z1864⟩,⟨(R u112 Z2485 112),Z6538,(R u112 Z2485 112),(R u112 Z2485 112)⟩⟩,⟨⟨Z346,Z3649,(R (R (R Z7724 u25 25) u89 89) u122 122),Z346⟩,⟨(R u96 Z1241 96),Z5122,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z1999,Z5970,Z1999,Z1999⟩,⟨Z2780,(R Z6754 u74 74),Z2780,Z2780⟩⟩,⟨⟨Z586,Z3868,Z586,Z586⟩,⟨(R u85 Z1512 85),Z5260,(R u85 Z1512 85),(R u85 Z1512 85)⟩,⟨Z2189,Z6162,Z2189,Z2189⟩,⟨Z3018,Z7004,Z3018,Z3018⟩⟩,⟨⟨Z767,Z4910,Z767,Z767⟩,⟨(R u96 Z1653 96),Z5412,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2349 48),(R (R Z6358 u25 25) u89 89),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3208,(R (R (R Z7247 u25 25) u74 74) u89 89),Z3208,Z3208⟩⟩⟩,⟨⟨⟨Z181,Z3452,(R Z7543 u122 122),Z181⟩,⟨(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),Z5015,(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117)⟩,⟨(R (R Z1919 u69 69) u97 97),Z5747,(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,⟨(R u113 Z2613 113),Z6586,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z380,Z3684,(R Z7773 u122 122),Z380⟩,⟨(R (R (R Z1358 u74 74) u89 89) u122 122),Z5146,(R (R (R Z1358 u74 74) u89 89) u122 122),(R (R (R Z1358 u74 74) u89 89) u122 122)⟩,⟨Z2022,Z6022,Z2022,Z2022⟩,⟨Z2821,(R (R Z6833 u25 25) u89 89),Z2821,Z2821⟩⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z4735,(R (R Z639 u5 5) u9 9),(R (R Z639 u5 5) u9 9)⟩,⟨(R u96 Z1549 96),Z5289,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u105 Z2229 105),(R Z6198 u74 74),(R u105 Z2229 105),(R u105 Z2229 105)⟩,⟨Z3054,(R (R Z7120 u25 25) u89 89),Z3054,Z3054⟩⟩,⟨⟨Z883,Z4932,Z883,Z883⟩,⟨Z1754,Z5529,Z1754,Z1754⟩,⟨(R u112 Z2386 112),Z6400,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3262,(R (R Z7309 u25 25) u89 89),Z3262,Z3262⟩⟩⟩,⟨⟨⟨(R Z268 u5 5),Z3506,Z7607,(R Z268 u5 5)⟩,⟨(R u85 Z1130 85),Z5055,(R u85 Z1130 85),(R u85 Z1130 85)⟩,⟨Z1951,Z5824,Z1951,Z1951⟩,⟨Z2664,Z6654,Z2664,Z2664⟩⟩,⟨⟨Z472,Z3793,Z472,Z472⟩,⟨(R Z1408 u89 89),Z5197,(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨(R u112 Z2058 112),Z6078,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2864,Z6892,Z2864,Z2864⟩⟩,⟨⟨Z671,Z4778,Z671,Z671⟩,⟨(R u32 Z1581 32),Z5339,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2269 112),Z6244,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R u57 Z3106 57),(R Z7164 u122 122),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R Z934 u81 81),Z4948,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1797,Z5586,Z1797,Z1797⟩,⟨(R u112 Z2429 112),(R Z6440 u122 122),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3323,Z7393,Z3323,Z3323⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3382,Z7463,(R u1 Z39 1)⟩,⟨Z993,Z4978,Z993,Z993⟩,⟨Z1847,Z5677,Z1847,Z1847⟩,⟨(R u112 Z2473 112),(R (R Z6520 u25 25) u89 89),(R u112 Z2473 112),(R u112 Z2473 112)⟩⟩,⟨⟨Z300,Z3618,(R (R Z7706 u25 25) u89 89),Z300⟩,⟨Z1199,Z5078,Z1199,Z1199⟩,⟨Z1976,(R Z5887 u74 74),Z1976,Z1976⟩,⟨(R (R Z2755 u50 50) u53 53),(R Z6706 u122 122),(R (R Z2755 u50 50) u53 53),(R (R Z2755 u50 50) u53 53)⟩⟩,⟨⟨Z550,Z3833,Z550,Z550⟩,⟨(R u96 Z1452 96),Z5241,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2150,Z6130,Z2150,Z2150⟩,⟨(R u57 Z2956 57),Z6966,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z737,Z4865,Z737,Z737⟩,⟨(R u32 Z1640 32),Z5380,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u105 Z2328 105),Z6310,(R u105 Z2328 105),(R u105 Z2328 105)⟩,⟨Z3165,(R Z7214 u74 74),Z3165,Z3165⟩⟩⟩,⟨⟨⟨Z153,Z3425,(R (R Z7518 u25 25) u89 89),Z153⟩,⟨Z1031,Z4999,Z1031,Z1031⟩,⟨Z1868,Z5712,Z1868,Z1868⟩,⟨(R u113 Z2549 113),Z6552,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R Z351 u67 67),Z3658,(R (R Z7728 u25 25) u89 89),(R Z351 u67 67)⟩,⟨(R u96 Z1247 96),Z5132,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2007,Z5990,Z2007,Z2007⟩,⟨(R Z2784 u117 117),(R (R Z6782 u25 25) u89 89),(R Z2784 u117 117),(R Z2784 u117 117)⟩⟩,⟨⟨Z600,Z3876,Z600,Z600⟩,⟨(R u32 Z1521 32),Z5264,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2208,(R Z6170 u74 74),Z2208,Z2208⟩,⟨Z3034,(R Z7044 u74 74),Z3034,Z3034⟩⟩,⟨⟨Z773,Z4916,Z773,Z773⟩,⟨(R u96 Z1657 96),Z5416,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2359 48),Z6364,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3226,(R Z7255 u74 74),Z3226,Z3226⟩⟩⟩,⟨⟨⟨Z186,Z3460,(R (R Z7580 u25 25) u89 89),Z186⟩,⟨Z1113,Z5021,Z1113,Z1113⟩,⟨Z1924,Z5765,Z1924,Z1924⟩,⟨(R u113 Z2617 113),Z6594,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z386,Z3719,(R Z7809 u122 122),Z386⟩,⟨Z1370,Z5160,Z1370,Z1370⟩,⟨Z2026,(R Z6034 u74 74),Z2026,Z2026⟩,⟨Z2831,(R (R Z6837 u25 25) u89 89),Z2831,Z2831⟩⟩,⟨⟨Z645,Z4751,Z645,Z645⟩,⟨(R u96 Z1559 96),Z5300,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2235,(R Z6212 u74 74),Z2235,Z2235⟩,⟨Z3075,(R (R (R Z7125 u25 25) u89 89) u122 122),Z3075,Z3075⟩⟩,⟨⟨(R (R Z908 u17 17) u50 50),Z4936,(R (R Z908 u17 17) u50 50),(R (R Z908 u17 17) u50 50)⟩,⟨(R Z1759 u97 97),Z5548,(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨(R u112 Z2390 112),Z6410,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R (R Z7343 u25 25) u89 89),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩⟩,⟨⟨⟨Z284,Z3515,(R Z7631 u122 122),Z284⟩,⟨Z1148,Z5059,Z1148,Z1148⟩,⟨Z1956,Z5833,Z1956,Z1956⟩,⟨Z2670,(R Z6662 u122 122),Z2670,Z2670⟩⟩,⟨⟨(R Z481 u9 9),Z3810,(R Z481 u9 9),(R Z481 u9 9)⟩,⟨(R Z1412 u89 89),Z5203,(R Z1412 u89 89),(R Z1412 u89 89)⟩,⟨(R u112 Z2067 112),Z6086,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2869,(R Z6904 u74 74),Z2869,Z2869⟩⟩,⟨⟨Z679,Z4789,Z679,Z679⟩,⟨(R u96 Z1601 96),Z5348,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2279 112),Z6270,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3115,(R Z7175 u74 74),Z3115,Z3115⟩⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z4952,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨(R (R Z1813 u67 67) u97 97),Z5603,(R (R Z1813 u67 67) u97 97),(R (R Z1813 u67 67) u97 97)⟩,⟨(R u112 Z2433 112),(R (R Z6493 u25 25) u89 89),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3327,Z7402,Z3327,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3388,(R Z7486 u122 122),(R u1 Z43 1)⟩,⟨Z1014,Z4984,Z1014,Z1014⟩,⟨Z1852,Z5684,Z1852,Z1852⟩,⟨(R u112 Z2477 112),(R (R (R Z6524 u25 25) u89 89) u122 122),(R u112 Z2477 112),(R u112 Z2477 112)⟩⟩,⟨⟨Z320,Z3633,(R (R Z7710 u25 25) u89 89),Z320⟩,⟨(R u32 Z1218 32),Z5097,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z1989,(R Z5943 u122 122),Z1989,Z1989⟩,⟨Z2771,Z6718,Z2771,Z2771⟩⟩,⟨⟨(R Z560 u67 67),Z3858,(R Z560 u67 67),(R Z560 u67 67)⟩,⟨Z1463,Z5247,Z1463,Z1463⟩,⟨Z2156,Z6146,Z2156,Z2156⟩,⟨Z2965,(R (R Z6983 u25 25) u89 89),Z2965,Z2965⟩⟩,⟨⟨Z741,Z4882,Z741,Z741⟩,⟨(R u96 Z1645 96),Z5393,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u105 Z2334 105),Z6336,(R u105 Z2334 105),(R u105 Z2334 105)⟩,⟨Z3176,(R (R (R Z7238 u25 25) u74 74) u89 89),Z3176,Z3176⟩⟩⟩,⟨⟨⟨Z160,Z3434,Z7522,Z160⟩,⟨Z1038,Z5004,Z1038,Z1038⟩,⟨Z1873,Z5724,Z1873,Z1873⟩,⟨(R u113 Z2555 113),Z6564,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z359,Z3665,(R (R Z7732 u25 25) u89 89),Z359⟩,⟨Z1325,Z5138,Z1325,Z1325⟩,⟨Z2014,Z6006,Z2014,Z2014⟩,⟨Z2796,(R Z6803 u122 122),Z2796,Z2796⟩⟩,⟨⟨(R Z614 u74 74),Z3880,(R Z614 u74 74),(R Z614 u74 74)⟩,⟨(R u32 Z1531 32),Z5269,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u105 Z2217 105),(R Z6180 u74 74),(R u105 Z2217 105),(R u105 Z2217 105)⟩,⟨Z3044,(R (R Z7071 u25 25) u89 89),Z3044,Z3044⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4924,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R (R Z1733 u33 33) u50 50),Z5453,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u48 Z2363 48),Z6380,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3235,(R Z7270 u74 74),Z3235,Z3235⟩⟩⟩,⟨⟨⟨(R Z190 u67 67),Z3491,(R (R (R Z7585 u25 25) u89 89) u122 122),(R Z190 u67 67)⟩,⟨Z1121,Z5032,Z1121,Z1121⟩,⟨Z1930,Z5784,Z1930,Z1930⟩,⟨Z2646,Z6606,Z2646,Z2646⟩⟩,⟨⟨Z403,Z3756,Z403,Z403⟩,⟨(R Z1383 u25 25),Z5178,(R Z1383 u25 25),(R Z1383 u25 25)⟩,⟨(R u48 Z2038 48),Z6046,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R Z2835 u117 117),Z6846,(R Z2835 u117 117),(R Z2835 u117 117)⟩⟩,⟨⟨Z656,Z4763,Z656,Z656⟩,⟨(R u32 Z1573 32),Z5306,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2247 48),(R (R Z6222 u74 74) u122 122),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3087,Z7133,Z3087,Z3087⟩⟩,⟨⟨Z924,Z4940,Z924,Z924⟩,⟨(R Z1763 u97 97),Z5562,(R Z1763 u97 97),(R Z1763 u97 97)⟩,⟨(R u48 Z2404 48),Z6420,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R (R Z7348 u25 25) u89 89),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩⟩,⟨⟨⟨Z288,Z3533,(R (R Z7692 u25 25) u89 89),Z288⟩,⟨(R u85 Z1177 85),Z5063,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨Z1960,Z5857,Z1960,Z1960⟩,⟨Z2674,Z6670,Z2674,Z2674⟩⟩,⟨⟨Z518,Z3820,Z518,Z518⟩,⟨(R u32 Z1420 32),Z5217,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u112 Z2074 112),Z6094,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z2890,(R Z6916 u74 74),Z2890,Z2890⟩⟩,⟨⟨Z693,Z4818,Z693,Z693⟩,⟨(R u96 Z1605 96),Z5359,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2286 112),Z6278,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨(R u57 Z3124 57),(R (R (R Z7191 u25 25) u74 74) u89 89),(R u57 Z3124 57),(R u57 Z3124 57)⟩⟩,⟨⟨Z969,Z4966,Z969,Z969⟩,⟨Z1818,Z5636,Z1818,Z1818⟩,⟨(R u112 Z2437 112),(R (R Z6500 u25 25) u89 89),(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3335,(R (R Z7434 u25 25) u89 89),Z3335,Z3335⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3395,Z7492,(R u65 Z64 65)⟩,⟨Z1018,Z4990,Z1018,Z1018⟩,⟨Z1857,Z5695,Z1857,Z1857⟩,⟨(R u112 Z2481 112),(R (R Z6528 u25 25) u89 89),(R u112 Z2481 112),(R u112 Z2481 112)⟩⟩,⟨⟨(R (R Z326 u3 3) u5 5),Z3642,(R (R (R Z7720 u25 25) u89 89) u122 122),(R (R Z326 u3 3) u5 5)⟩,⟨(R u96 Z1232 96),Z5105,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z1993,Z5960,Z1993,Z1993⟩,⟨Z2776,(R (R Z6737 u25 25) u89 89),Z2776,Z2776⟩⟩,⟨⟨Z565,Z3862,Z565,Z565⟩,⟨(R Z1489 u25 25),Z5255,(R Z1489 u25 25),(R Z1489 u25 25)⟩,⟨Z2162,Z6154,Z2162,Z2162⟩,⟨Z3005,(R (R Z6988 u25 25) u89 89),Z3005,Z3005⟩⟩,⟨⟨Z749,Z4905,Z749,Z749⟩,⟨(R u96 Z1649 96),Z5405,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u105 Z2340 105),Z6344,(R u105 Z2340 105),(R u105 Z2340 105)⟩,⟨Z3192,(R (R (R Z7243 u25 25) u74 74) u89 89),Z3192,Z3192⟩⟩⟩,⟨⟨⟨(R Z165 u3 3),Z3443,Z7531,(R Z165 u3 3)⟩,⟨(R u85 Z1070 85),Z5010,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),Z5743,(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨(R u113 Z2603 113),Z6572,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z374,Z3672,Z7764,Z374⟩,⟨(R (R Z1354 u74 74) u89 89),Z5142,(R (R Z1354 u74 74) u89 89),(R (R Z1354 u74 74) u89 89)⟩,⟨Z2018,Z6014,Z2018,Z2018⟩,⟨(R (R Z2810 u51 51) u53 53),Z6813,(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩⟩,⟨⟨Z621,Z3885,Z621,Z621⟩,⟨(R u32 Z1535 32),Z5280,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2224,(R (R (R Z6191 u25 25) u74 74) u89 89),Z2224,Z2224⟩,⟨(R Z3048 u121 121),(R Z7092 u122 122),(R Z3048 u121 121),(R Z3048 u121 121)⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4928,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1749,Z5511,Z1749,Z1749⟩,⟨(R u112 Z2376 112),(R Z6390 u122 122),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3250,(R (R Z7287 u74 74) u122 122),Z3250,Z3250⟩⟩⟩,⟨⟨⟨Z261,Z3500,(R Z7594 u122 122),Z261⟩,⟨(R u85 Z1126 85),Z5036,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨Z1943,Z5792,Z1943,Z1943⟩,⟨(R (R Z2650 u50 50) u51 51),Z6616,(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩⟩,⟨⟨(R u105 (R u65 Z447 65) 105),Z3761,(R u105 (R u65 Z447 65) 105),(R u105 (R u65 Z447 65) 105)⟩,⟨Z1403,Z5186,Z1403,Z1403⟩,⟨(R u48 Z2045 48),(R (R Z6060 u25 25) u89 89),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2840,Z6861,Z2840,Z2840⟩⟩,⟨⟨(R Z666 u69 69),Z4773,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u32 Z1577 32),Z5330,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2255 48),Z6234,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R Z3101 u122 122),Z7147,(R Z3101 u122 122),(R Z3101 u122 122)⟩⟩,⟨⟨(R Z930 u81 81),Z4944,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z5574,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u48 Z2409 48),Z6432,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3319,(R (R Z7352 u25 25) u89 89),Z3319,Z3319⟩⟩⟩,⟨⟨⟨Z292,Z3566,(R (R Z7696 u25 25) u89 89),Z292⟩,⟨(R u85 Z1186 85),Z5067,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨Z1967,Z5868,Z1967,Z1967⟩,⟨Z2678,(R Z6680 u122 122),Z2678,Z2678⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z3825,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨(R u32 Z1431 32),Z5225,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u105 Z2116 105),Z6106,(R u105 Z2116 105),(R u105 Z2116 105)⟩,⟨(R u57 (R u49 Z2898 49) 57),(R (R Z6935 u25 25) u89 89),(R u57 (R u49 Z2898 49) 57),(R u57 (R u49 Z2898 49) 57)⟩⟩,⟨⟨(R Z718 u74 74),Z4843,(R Z718 u74 74),(R Z718 u74 74)⟩,⟨(R u32 Z1627 32),Z5368,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨Z2304,Z6286,Z2304,Z2304⟩,⟨(R (R Z3152 u117 117) u121 121),(R Z7205 u74 74),(R (R Z3152 u117 117) u121 121),(R (R Z3152 u117 117) u121 121)⟩⟩,⟨⟨(R Z984 u81 81),Z4970,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z1822,Z5652,Z1822,Z1822⟩,⟨(R u48 Z2461 48),(R (R Z6504 u25 25) u89 89),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3351,(R (R Z7439 u25 25) u89 89),Z3351,Z3351⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40258 ok40258)
