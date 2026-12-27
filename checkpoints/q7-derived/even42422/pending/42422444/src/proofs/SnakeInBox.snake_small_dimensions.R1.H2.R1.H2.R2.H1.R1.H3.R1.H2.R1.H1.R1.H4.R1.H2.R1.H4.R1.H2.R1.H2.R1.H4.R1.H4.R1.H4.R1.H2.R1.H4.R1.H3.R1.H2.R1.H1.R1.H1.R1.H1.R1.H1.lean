import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s33831 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3539287) (lf 57349) (lf 57349)) (node (lf 7315234853) (lf 963886881576763476) (lf 7315234853) (lf 7315234853)) (node (lf 114912858300615) (lf 630578716367486984) (lf 114912858300615) (lf 114912858300615)) (node (lf 69826572574767) (lf 1126030756914511898) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 95118293049483) (lf 954852740864573456) (lf 95118293049483) (lf 95118293049483)) (node (lf 134702859460773) (lf 6198817663272125448220) (lf 134702859460773) (lf 134702859460773)) (node (lf 134705007206611) (lf 1125976880844062732) (lf 134705007206611) (lf 134705007206611)) (node (lf 2039929) (lf 115462277578826) (lf 2039929) (lf 2039929))) (node (node (lf 1728659) (lf 954852741804097566) (lf 1728659) (lf 1728659)) (node (lf 8389107741) (lf 8043564129339985739806) (lf 8389107741) (lf 8389107741)) (node (lf 67626206978131) (lf 9530015758) (lf 67626206978131) (lf 67626206978131)) (lf 140204578824383)) (node (node (lf 10478164998020239958028) (lf 1116991674574110772) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 1630279) (lf 891801246301208588) (lf 1630279) (lf 1630279)) (node (lf 14967038159) (lf 82470620250134) (lf 14967038159) (lf 14967038159)) (lf 3408159))) (node (node (node (lf 4630618117) (lf 3408241) (lf 4630618117) (lf 4630618117)) (node (lf 11142328850567662002190) (lf 1117012565295038554) (lf 11142328850567662002190) (lf 11142328850567662002190)) (node (lf 8781650092566125297862) (lf 90169080578056) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 111225898279995991998988336) (lf 1125990074983792676) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 25840603750407) (lf 810737553325326360) (lf 25840603750407) (lf 25840603750407)) (node (lf 135252279746710) (lf 6862945485923151052828) (lf 135252279746710) (lf 135252279746710)) (node (lf 65427317907479) (lf 137448349712396) (lf 65427317907479) (lf 65427317907479)) (node (lf 69827377979451) (lf 135255903092846) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 30238650343447) (lf 927833893154439208) (lf 30238650343447) (lf 30238650343447)) (node (lf 4228309039) (lf 7896107270340352737310) (lf 4228309039) (lf 4228309039)) (node (lf 138003542139091) (lf 78072573886478) (lf 138003542139091) (lf 138003542139091)) (lf 2105597)) (node (node (lf 122608365592719) (lf 1144014371850010678) (lf 122608365592719) (lf 122608365592719)) (node (lf 114912455614601) (lf 88520752922646) (lf 114912455614601) (lf 114912455614601)) (node (lf 1827037) (lf 9076870023447705403414) (lf 1827037) (lf 1827037)) (lf 3506477))) (node (node (node (lf 40134926082057) (lf 3244411) (lf 40134926082057) (lf 40134926082057)) (node (lf 3288670225) (lf 6346391609265000529936) (lf 3288670225) (lf 3288670225)) (node (lf 7583965201) (lf 137448081276936) (lf 7583965201) (lf 7583965201)) (node (lf 68727597867061) (lf 9002956954059747770404) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1187857) (lf 734173611149213724) (lf 1187857) (lf 1187857)) (node (lf 12416639129) (lf 8043618171436002656284) (lf 12416639129) (lf 12416639129)) (node (lf 135804653068487) (lf 1098955282677858316) (lf 135804653068487) (lf 135804653068487)) (node (lf 9372081034555501134010) (lf 1071967769371164722) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 963857191877664914) (lf 981879287706239020) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 9371806279240076607646) (lf 6863008546213539004462) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 6241820749) (lf 738672804676976662) (lf 6241820749) (lf 6241820749)) (lf 3547567)) (node (node (lf 1351717) (lf 927851485340483656) (lf 1351717) (lf 1351717)) (node (lf 8043708269824413548682) (lf 141298250580004) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1990819) (lf 13556596762) (lf 1990819) (lf 1990819)) (lf 3473729))) (node (node (node (lf 5033287691) (lf 3506559) (lf 5033287691) (lf 5033287691)) (node (lf 1378131176279400466) (lf 7600770210677578252312) (lf 1378131176279400466) (lf 1378131176279400466)) (node (lf 1522266157846519826) (lf 7305550241306580729868) (lf 1522266157846519826) (lf 1522266157846519826)) (node (lf 2023543) (lf 16778215474) (lf 2023543) (lf 2023543))) (node (node (lf 97316510998665) (lf 1080953531236483100) (lf 97316510998665) (lf 97316510998665)) (node (lf 12752224443) (lf 6641584558137745408030) (lf 12752224443) (lf 12752224443)) (node (lf 8120901717) (lf 9529671694) (lf 8120901717) (lf 8120901717)) (node (lf 139105067245757) (lf 1126035154961088580) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 7969822190145161576584) (lf 981880387217866798) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 1548449) (lf 8043744288718243676218) (lf 1548449) (lf 1548449)) (node (lf 9298154428528259072156) (lf 8781388851895389683734) (lf 9298154428528259072156) (lf 9298154428528259072156)) (lf 3408153)) (node (node (lf 10920724719606218129416) (lf 1080976071694614604) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 121509793849485) (lf 108862456250418) (lf 121509793849485) (lf 121509793849485)) (node (lf 16644636840) (lf 7248314394) (lf 16644636840) (lf 16644636840)) (lf 3457357)))) (node (node (node (node (lf 155659) (lf 3375457) (lf 155659) (lf 155659)) (node (lf 97318390243469) (lf 1117009266760155220) (lf 97318390243469) (lf 97318390243469)) (node (lf 114912858267791) (lf 9224002615577585745928) (lf 114912858267791) (lf 114912858267791)) (node (lf 1648386740299874350) (lf 108862657576996) (lf 1648386740299874350) (lf 1648386740299874350))) (node (node (lf 112710479126669) (lf 981891930814890000) (lf 112710479126669) (lf 112710479126669)) (node (lf 1499191) (lf 6715326497336932417564) (lf 1499191) (lf 1499191)) (node (lf 16443482325) (lf 7305649320498383061004) (lf 16443482325) (lf 16443482325)) (node (lf 13872528070710259286072) (lf 135253487173706) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 12147990675) (lf 981891931754414110) (lf 12147990675) (lf 12147990675)) (node (lf 16980091067) (lf 8043600158137004769310) (lf 16980091067) (lf 16980091067)) (node (lf 67626206978075) (lf 9530343438) (lf 67626206978075) (lf 67626206978075)) (lf 140204310257855)) (node (node (lf 121508719730829) (lf 900819991971561526) (lf 121508719730829) (lf 121508719730829)) (node (lf 1468220762355195910) (lf 1125988426924900364) (lf 1468220762355195910) (lf 1468220762355195910)) (node (lf 14966972575) (lf 945838390623371286) (lf 14966972575) (lf 14966972575)) (lf 3522847))) (node (node (node (lf 4764803079) (lf 3506545) (lf 4764803079) (lf 4764803079)) (node (lf 130854635831471) (lf 1117024659922944112) (lf 130854635831471) (lf 130854635831471)) (node (lf 8781650092566125265038) (lf 738665112927502344) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16175194289) (lf 1071946878650187812) (lf 16175194289) (lf 16175194289))) (node (node (lf 81605370723245044522893318) (lf 900809545872900120) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 3825655861) (lf 8043555121041219354652) (lf 3825655861) (lf 3825655861)) (node (lf 119311441748167) (lf 1125976880844259340) (lf 119311441748167) (lf 119311441748167)) (node (lf 1702428837122097210) (lf 137455463252086) (lf 1702428837122097210) (lf 1702428837122097210))) (node (node (lf 30238650327047) (lf 981891932425502760) (lf 30238650327047) (lf 30238650327047)) (node (lf 8523341871) (lf 8043708244528061857822) (lf 8523341871) (lf 8523341871)) (node (lf 138003676356811) (lf 891790798793261070) (lf 138003676356811) (lf 138003676356811)) (lf 3219847)) (node (node (lf 999903581619609742) (lf 927848738104918074) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 14564270217) (lf 1318938) (lf 14564270217) (lf 14564270217)) (node (lf 1810649) (lf 11006148634) (lf 1810649) (lf 1810649)) (lf 3195187))) (node (node (node (lf 110512261243017) (lf 3375485) (lf 110512261243017) (lf 110512261243017)) (node (lf 11879702697) (lf 8043618164838932889616) (lf 11879702697) (lf 11879702697)) (node (lf 14027448465) (lf 945830694041976840) (lf 14027448465) (lf 14027448465)) (node (lf 68727329169461) (lf 1125990074984267812) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 44533509398537) (lf 783715955829489692) (lf 44533509398537) (lf 44533509398537)) (node (lf 16711622837) (lf 9371783744745506291740) (lf 16711622837) (lf 16711622837)) (node (lf 9076798002144061571270) (lf 9076897039547911536652) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 9372076526007534436538) (lf 1071965570347876420) (lf 9372076526007534436538) (lf 9372076526007534436538))) (node (node (lf 1253401) (lf 1135001675037114412) (lf 1253401) (lf 1253401)) (node (lf 1056829) (lf 9297996778346138517550) (lf 1056829) (lf 1056829)) (node (lf 6241755165) (lf 891795194289274902) (lf 6241755165) (lf 6241755165)) (lf 3211535)) (node (node (lf 3557105701) (lf 981894680869027912) (lf 3557105701) (lf 3557105701)) (node (lf 1679437) (lf 1318980) (lf 1679437) (lf 1679437)) (node (lf 892997) (lf 16375513114) (lf 892997) (lf 892997)) (lf 3211591))) (node (node (node (lf 9597722763) (lf 734173610343907344) (lf 9597722763) (lf 9597722763)) (node (lf 31339638579237) (lf 8855148807692109463576) (lf 31339638579237) (lf 31339638579237)) (node (lf 8929188018558074372242) (lf 9224011624975863758860) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 69826975031351) (lf 884804) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 7674566190327676371080) (lf 756694358199435294) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 16778756283) (lf 7527028273677414498334) (lf 16778756283) (lf 16778756283)) (node (lf 8120901657) (lf 78072573542414) (lf 8120901657) (lf 8120901657)) (node (lf 1153060609204125884) (lf 9224281872839343685702) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 50029859659787) (lf 1135002774548742190) (lf 50029859659787) (lf 50029859659787)) (node (lf 1450145) (lf 9371927876426256826426) (lf 1450145) (lf 1450145)) (node (lf 8523604059) (lf 10066739222) (lf 8523604059) (lf 8523604059)) (lf 3522841)) (node (node (lf 12416524453) (lf 954876381639639118) (lf 12416524453) (lf 12416524453)) (node (lf 990906280989769868) (lf 10805411908) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 8389533805) (lf 909835981346619418) (lf 8389533805) (lf 8389533805)) (lf 3195219)))) (node (node (node (node (lf 1597579) (lf 3490145) (lf 1597579) (lf 1597579)) (node (lf 96768634421388) (lf 981902379597906006) (lf 96768634421388) (lf 96768634421388)) (node (lf 113813078204559) (lf 6051207670890045292552) (lf 113813078204559) (lf 113813078204559)) (node (lf 140203907735727) (lf 130852890460196) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 918820095555379338) (lf 1144003925214478352) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 65425170161687) (lf 7600770212876601507868) (lf 65425170161687) (lf 65425170161687)) (node (lf 48934106587159) (lf 9002749775282748817420) (lf 48934106587159) (lf 48934106587159)) (node (lf 16712130777) (lf 134154512400466) (lf 16712130777) (lf 16712130777))) (node (node (lf 14295670937) (lf 1144003926154002462) (lf 14295670937) (lf 14295670937)) (node (lf 12684992669) (lf 7896044219945569435678) (lf 12684992669) (lf 12684992669)) (node (lf 67626341195803) (lf 137448483930126) (lf 67626341195803) (lf 67626341195803)) (lf 9445881521099197104318)) (node (node (lf 34636696870935) (lf 954863187500105782) (lf 34636696870935) (lf 34636696870935)) (node (lf 113263121064130) (lf 88520215904270) (lf 113263121064130) (lf 113263121064130)) (node (lf 778321) (lf 1125982378402545686) (lf 778321) (lf 778321)) (lf 3522857))) (node (node (node (lf 1122313) (lf 3375481) (lf 1122313) (lf 1122313)) (node (lf 1450033) (lf 1144050655733727352) (lf 1450033) (lf 1450033)) (node (lf 5436465225) (lf 9127362568) (lf 5436465225) (lf 5436465225)) (node (lf 16846332147) (lf 891802893421166628) (lf 16846332147) (lf 16846332147))) (node (node (lf 113810124972175) (lf 954852741401444376) (lf 113810124972175) (lf 113810124972175)) (node (lf 3825639465) (lf 8043591149838238384156) (lf 3825639465) (lf 3825639465)) (node (lf 119311441649815) (lf 1098955282677530636) (lf 119311441649815) (lf 119311441649815)) (node (lf 140204713140411) (lf 134148203774002) (lf 140204713140411) (lf 140204713140411))) (node (node (lf 84023517438318590189256710) (lf 810742501865848876) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12819325087) (lf 9150566932148176764958) (lf 12819325087) (lf 12819325087)) (node (lf 1126021967399051466) (lf 909805197302775822) (lf 1126021967399051466) (lf 1126021967399051466)) (lf 3293443)) (node (node (lf 270365) (lf 981891933633462330) (lf 270365) (lf 270365)) (node (lf 1486230763086635018) (lf 108860308766746) (lf 1486230763086635018) (lf 1486230763086635018)) (node (lf 2105561) (lf 945846087204503578) (lf 2105561) (lf 2105561)) (lf 3326259))) (node (node (node (lf 109962438312073) (lf 3473789) (lf 109962438312073) (lf 109962438312073)) (node (lf 11879686289) (lf 6198817661073102192664) (lf 11879686289) (lf 11879686289)) (node (lf 16174948553) (lf 9224263824355973709832) (lf 16174948553) (lf 16174948553)) (node (lf 139104933028053) (lf 557106) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 82209907429036952849072136) (lf 878304192388087836) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 9150418326558640242840) (lf 8043708243428550230044) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 9076798002144061472918) (lf 82472901722126) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 68727329366109) (lf 115455969345604) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 10268893321) (lf 837765199141748782) (lf 10268893321) (lf 10268893321)) (node (lf 96718788214909369626001440) (lf 7896044233139708969014) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 16980353243) (lf 1107967979624284182) (lf 16980353243) (lf 16980353243)) (lf 3408145)) (node (node (lf 99517413531813) (lf 1135017068199903304) (lf 99517413531813) (lf 99517413531813)) (node (lf 59928551710733) (lf 14094180434) (lf 59928551710733) (lf 59928551710733)) (node (lf 565285) (lf 108856349179930) (lf 565285) (lf 565285)) (lf 3457353))) (node (node (node (lf 24740957921293) (lf 810737552788455440) (lf 24740957921293) (lf 24740957921293)) (node (lf 11363464596172608782372) (lf 6862945483724127797272) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 64327135158341) (lf 738667307118837772) (lf 64327135158341) (lf 64327135158341)) (node (lf 140204444672183) (lf 16778215492) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 1204243) (lf 819744752982736926) (lf 1204243) (lf 1204243)) (node (lf 4094124077) (lf 6862963501421172195358) (lf 4094124077) (lf 4094124077)) (node (lf 14564384921) (lf 738668407570071566) (lf 14564384921) (lf 14564384921)) (node (lf 115457138711704186634747966) (lf 1071967769371443274) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 85232590957988797898440714) (lf 900818892459933748) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 1728707) (lf 725156514947497992) (lf 1728707) (lf 1728707)) (node (lf 6376054815) (lf 115458787917846) (lf 6376054815) (lf 6376054815)) (lf 3293467)) (node (node (lf 828759099802157192) (lf 981897981551394894) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 61028331806735) (lf 945866983227408458) (lf 61028331806735) (lf 61028331806735)) (node (lf 68727060930605) (lf 111057922768922) (lf 68727060930605) (lf 68727060930605)) (lf 3342675)))) (node (node (node (node (lf 872488965) (lf 3285391) (lf 872488965) (lf 872488965)) (node (lf 1433647) (lf 1135024764781297750) (lf 1433647) (lf 1433647)) (node (lf 131406606491847) (lf 9002686722688942260232) (lf 131406606491847) (lf 131406606491847)) (node (lf 1144046262788374702) (lf 90164517290020) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 1171471) (lf 774708756306296856) (lf 1171471) (lf 1171471)) (node (lf 135802505322647) (lf 8855148809891132719132) (lf 135802505322647) (lf 135802505322647)) (node (lf 65426781003847) (lf 9395798028) (lf 65426781003847) (lf 65426781003847)) (node (lf 16711884985) (lf 16375513196) (lf 16711884985) (lf 16711884985))) (node (node (lf 116560313385106) (lf 819747502097350696) (lf 116560313385106) (lf 116560313385106)) (node (lf 4228341815) (lf 9297996769550045495326) (lf 4228341815) (lf 4228341815)) (node (lf 67626072629275) (lf 78072573739022) (lf 67626072629275) (lf 67626072629275)) (lf 1056893)) (node (node (lf 86441664369572614550798350) (lf 981891933365026870) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 40136939708425) (lf 1107974028549603342) (lf 40136939708425) (lf 40136939708425)) (node (lf 1056857) (lf 9076707893861119770646) (lf 1056857) (lf 1056857)) (lf 3309867))) (node (node (node (lf 40133315338245) (lf 3473785) (lf 40133315338245) (lf 40133315338245)) (node (lf 7583703087) (lf 7600743184681767469072) (lf 7583703087) (lf 7583703087)) (node (lf 7583965261) (lf 9127690248) (lf 7583965261) (lf 7583965261)) (node (lf 16846315731) (lf 909817291930681380) (lf 16846315731) (lf 16846315731))) (node (node (lf 927828394321764490) (lf 981891931351760920) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 8120639529) (lf 7527109337371195686940) (lf 8120639529) (lf 8120639529)) (node (lf 122609976631447) (lf 9002902897670079692812) (lf 122609976631447) (lf 122609976631447)) (node (lf 140204578857179) (lf 1071965570347876402) (lf 140204578857179) (lf 140204578857179))) (node (node (lf 118209782161559) (lf 918828892922937388) (lf 118209782161559) (lf 118209782161559)) (node (lf 17114325175) (lf 8043618178033072422952) (lf 17114325175) (lf 17114325175)) (node (lf 6241869909) (lf 1125977980356362254) (lf 6241869909) (lf 6241869909)) (lf 3416479)) (node (node (lf 1319069) (lf 1135009371618508858) (lf 1319069) (lf 1319069)) (node (lf 129206509478091) (lf 137449758998554) (lf 129206509478091) (lf 129206509478091)) (node (lf 1990891) (lf 1125990074983677978) (lf 1990891) (lf 1990891)) (lf 3350935))) (node (node (node (lf 1812045835) (lf 3383707) (lf 1812045835) (lf 1812045835)) (node (lf 16174686353) (lf 6715326495137909162008) (lf 16174686353) (lf 16174686353)) (node (lf 1728595) (lf 9003083039456151584776) (lf 1728595) (lf 1728595)) (node (lf 1135043461982863572) (lf 884786) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 114908697059469) (lf 954852741669879836) (lf 114908697059469) (lf 114908697059469)) (node (lf 3959840795) (lf 9150566931048665137180) (lf 3959840795) (lf 3959840795)) (node (lf 5973401673) (lf 675618016679084046) (lf 5973401673) (lf 5973401673)) (node (lf 114852675792889672658288700) (lf 137447141638212) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 119307280507017) (lf 927848737299611694) (lf 119307280507017) (lf 119307280507017)) (node (lf 1564833) (lf 7527172402059630149686) (lf 1564833) (lf 1564833)) (node (lf 14832803997) (lf 738672806824542230) (lf 14832803997) (lf 14832803997)) (lf 3522833)) (node (node (lf 1384489) (lf 963882481382768716) (lf 1384489) (lf 1384489)) (node (lf 100344237589254090412032012) (lf 16509747233) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16711753897) (lf 137447141163034) (lf 16711753897) (lf 16711753897)) (lf 3260747))) (node (node (node (lf 42334217805837) (lf 900809545336029200) (lf 42334217805837) (lf 42334217805837)) (node (lf 12416622757) (lf 7600896311467144855576) (lf 12416622757) (lf 12416622757)) (node (lf 12544308438262509879364) (lf 891789696731136012) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 1144050661371822294) (lf 130855172161606) (lf 1144050661371822294) (lf 1144050661371822294))) (node (node (lf 3422773267) (lf 900827138461597726) (lf 3422773267) (lf 3422773267)) (node (lf 4094074909) (lf 6715398556030482104350) (lf 4094074909) (lf 4094074909)) (node (lf 16711885001) (lf 738668411462385678) (lf 16711885001) (lf 16711885001)) (lf 140204578889967)) (node (node (lf 51129237069837) (lf 963869287243235380) (lf 51129237069837) (lf 51129237069837)) (node (lf 4899512325) (lf 725162012774154252) (lf 4899512325) (lf 4899512325)) (node (lf 14967070935) (lf 135249997512726) (lf 14967070935) (lf 14967070935)) (lf 3473693)) (node (node (lf 163831125229578) (lf 1135020366734786638) (lf 163831125229578) (lf 163831125229578)) (node (lf 61028197523471) (lf 134151224066156) (lf 61028197523471) (lf 61028197523471)) (node (lf 7315497005) (lf 1098993765584617498) (lf 7315497005) (lf 7315497005)) (lf 3359063))))) (node (node (node (node (node (lf 90117) (lf 3359067) (lf 90117) (lf 90117)) (node (lf 7315234829) (lf 981901277938794580) (lf 7315234829) (lf 7315234829)) (node (lf 131405666967755) (lf 6051162634893771505672) (lf 131405666967755) (lf 131405666967755)) (node (lf 62129856700463) (lf 1126034055449444378) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 112710479093899) (lf 963859940119330832) (lf 112710479093899) (lf 112710479093899)) (node (lf 16443220149) (lf 6346391615862070296604) (lf 16443220149) (lf 16443220149)) (node (lf 14832804051) (lf 90169349013516) (lf 14832804051) (lf 14832804051)) (node (lf 66528440393817) (lf 13556875338) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 14161207443) (lf 963859941058854942) (lf 14161207443) (lf 14161207443)) (node (lf 12685107381) (lf 7379508364282998194206) (lf 12685107381) (lf 12685107381)) (node (lf 51133398278171) (lf 108861181181966) (lf 51133398278171) (lf 51133398278171)) (lf 140204578693311)) (node (node (lf 12684861581) (lf 1135006073083625524) (lf 12684861581) (lf 12684861581)) (node (lf 47834058006599) (lf 945844441829752844) (lf 47834058006599) (lf 47834058006599)) (node (lf 17114587351) (lf 1098960780235522070) (lf 17114587351) (lf 17114587351)) (lf 3440927))) (node (node (node (lf 4630814725) (lf 3441009) (lf 4630814725) (lf 4630814725)) (node (lf 131403519221903) (lf 1117012567442522202) (lf 131403519221903) (lf 131403519221903)) (node (lf 8191291231262545068174) (lf 738665109035188232) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 13577380161132323012656) (lf 909817289648930852) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 43433863667727) (lf 819744752580083736) (lf 43433863667727) (lf 43433863667727)) (node (lf 1107989974287310998) (lf 8043537106642709839900) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 65426780905495) (lf 891789696731332620) (lf 65426780905495) (lf 65426780905495)) (node (lf 68727731871803) (lf 137454926381166) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 47830836387863) (lf 927848736896958504) (lf 47830836387863) (lf 47830836387863)) (node (lf 4228309023) (lf 8043681222930297585694) (lf 4228309023) (lf 4228309023)) (node (lf 138003542139083) (lf 1071934784022282254) (lf 138003542139083) (lf 138003542139083)) (lf 2105593)) (node (node (lf 855771900802154638) (lf 900822190994817082) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 14564270279) (lf 88520753250326) (lf 14564270279) (lf 14564270279)) (node (lf 1827033) (lf 9076897045045469675542) (lf 1827033) (lf 1827033)) (lf 3359023))) (node (node (node (lf 92919001391241) (lf 3277179) (lf 92919001391241) (lf 92919001391241)) (node (lf 7583703081) (lf 6862900443329807499280) (lf 7583703081) (lf 7583703081)) (node (lf 14027448525) (lf 74771354501128) (lf 14027448525) (lf 14027448525)) (node (lf 66528305913909) (lf 9224317882944665042980) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 9346855575561) (lf 878288799225069596) (lf 9346855575561) (lf 9346855575561)) (node (lf 16711622839) (lf 8855274910680699322396) (lf 16711622839) (lf 16711622839)) (node (lf 122609976533143) (lf 1107962482066817036) (lf 122609976533143) (lf 122609976533143)) (node (lf 9372081034555501002938) (lf 1108000964973576242) (lf 9372081034555501002938) (lf 9372081034555501002938))) (node (node (lf 963870386017198226) (lf 981891932693938220) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 516153) (lf 7600878309163263246382) (lf 516153) (lf 516153)) (node (lf 8389369941) (lf 10066542614) (lf 8389369941) (lf 8389369941)) (lf 3383707)) (node (node (lf 29140078370853) (lf 954873083104755784) (lf 29140078370853) (lf 29140078370853)) (node (lf 8634004080183119200394) (lf 945846092506480676) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1597603) (lf 14093533210) (lf 1597603) (lf 1597603)) (lf 3506497))) (node (node (node (lf 221195) (lf 3539327) (lf 221195) (lf 221195)) (node (lf 1378133375302656018) (lf 7822131139562495524888) (lf 1378133375302656018) (lf 1378133375302656018)) (node (lf 120410953392339) (lf 639588120148426764) (lf 120410953392339) (lf 120410953392339)) (node (lf 69827109511255) (lf 13288128580) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 114908697043081) (lf 1116982328255512604) (lf 114908697043081) (lf 114908697043081)) (node (lf 137451705696443) (lf 6715371534432717832222) (lf 137451705696443) (lf 137451705696443)) (node (lf 5973385241) (lf 78069889187854) (lf 5973385241) (lf 5973385241)) (node (lf 1153060609606975676) (lf 7748542346939895201862) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 32437673631771) (lf 981891932828155950) (lf 32437673631771) (lf 32437673631771)) (node (lf 1515697) (lf 8855419042361449857082) (lf 1515697) (lf 1515697)) (node (lf 1826911) (lf 9002749780780306956310) (lf 1826911) (lf 1826911)) (lf 3424537)) (node (node (lf 97318121808009) (lf 1117004868713644108) (lf 97318121808009) (lf 97318121808009)) (node (lf 120960239378634) (lf 115459526115378) (lf 120960239378634) (lf 120960239378634)) (node (lf 16846282987) (lf 134148203773978) (lf 16846282987) (lf 16846282987)) (lf 3490125)))) (node (node (node (node (lf 1161938600137375748) (lf 3408225) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 103915460010125) (lf 1135023665269669972) (lf 103915460010125) (lf 103915460010125)) (node (lf 131405666967695) (lf 5534662808028219293704) (lf 131405666967695) (lf 131405666967695)) (node (lf 140203907735787) (lf 111061680865316) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 112711552868493) (lf 1080953530431176720) (lf 112711552868493) (lf 112711552868493)) (node (lf 31339772796951) (lf 6862900449926877265948) (lf 31339772796951) (lf 31339772796951)) (node (lf 1098999269854716114) (lf 7453223273088327909388) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 13872528070710125068344) (lf 137452510462026) (lf 13872528070710125068344) (lf 13872528070710125068344))) (node (node (lf 14295474323) (lf 1080953531370700830) (lf 14295474323) (lf 14295474323)) (node (lf 12685058221) (lf 7379535385880762466334) (lf 12685058221) (lf 12685058221)) (node (lf 67626341195859) (lf 130851414065166) (lf 67626341195859) (lf 67626341195859)) (lf 9445881521099734106334)) (node (node (lf 990895282853224588) (lf 918834390481076278) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 1468220762757849094) (lf 88520215707662) (lf 1468220762757849094) (lf 1468220762757849094)) (node (lf 17114587295) (lf 82470620397590) (lf 17114587295) (lf 17114587295)) (lf 3375401))) (node (node (node (lf 1543626759) (lf 3539313) (lf 1543626759) (lf 1543626759)) (node (lf 130853696299150) (lf 1135039058432458864) (lf 130853696299150) (lf 130853696299150)) (node (lf 8781650092016033906830) (lf 8781388844198808289288) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16174948529) (lf 1107975676206022692) (lf 16174948529) (lf 16174948529))) (node (node (lf 87420906365067) (lf 918823944382414872) (lf 87420906365067) (lf 87420906365067)) (node (lf 3825655849) (lf 9297933718055750565916) (lf 3825655849) (lf 3825655849)) (node (lf 135804250415315) (lf 909804095509397516) (lf 135804250415315) (lf 135804250415315)) (node (lf 1702429936633724986) (lf 111055641018418) (lf 1702429936633724986) (lf 1702429936633724986))) (node (node (lf 47830836371463) (lf 1080956280485314600) (lf 47830836371463) (lf 47830836371463)) (node (lf 8523341855) (lf 8043735266125826129950) (lf 8523341855) (lf 8523341855)) (node (lf 138003407855819) (lf 8781541969884674048014) (lf 138003407855819) (lf 138003407855819)) (lf 3227907)) (node (node (lf 8191210140627843072142) (lf 954865386523361338) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 972891882211819656) (lf 10804936730) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 1810641) (lf 90163309215770) (lf 1810641) (lf 1810641)) (lf 3227955))) (node (node (node (lf 92369178460297) (lf 3391869) (lf 92369178460297) (lf 92369178460297)) (node (lf 11879702673) (lf 5829873772398985314328) (lf 11879702673) (lf 11879702673)) (node (lf 14027432137) (lf 74774039003144) (lf 14027432137) (lf 14027432137)) (node (lf 139104664576213) (lf 9076870031144286797860) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 82208726765350394861289480) (lf 810737553593761820) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 12416524441) (lf 8043681221830785957916) (lf 12416524441) (lf 12416524441)) (node (lf 8191327264458147414166) (lf 9224470992137856385036) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2072701) (lf 945866977925742660) (lf 2072701) (lf 2072701))) (node (node (lf 10330573028833030774806) (lf 1144008874291871788) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 466993) (lf 9371783754641110941742) (lf 466993) (lf 466993)) (node (lf 8389369885) (lf 909809593067192342) (lf 8389369885) (lf 8389369885)) (lf 3244303)) (node (node (lf 3557138469) (lf 981894683016511560) (lf 3557138469) (lf 3557138469)) (node (lf 59928551710789) (lf 2105412) (lf 59928551710789) (lf 59928551710789)) (node (lf 892965) (lf 16509747226) (lf 892965) (lf 892965)) (lf 3293511))) (node (node (node (lf 13624254603) (lf 756694357259911184) (lf 13624254603) (lf 13624254603)) (node (lf 33538661834789) (lf 9150296712871999160344) (lf 33538661834789) (lf 33538661834789)) (node (lf 8929206032956583854226) (lf 6051207673089068548108) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 1684412239320891446) (lf 15972810820) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 7674638256168252850316) (lf 774708756708950046) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 16778772667) (lf 7822176178857304195102) (lf 16778772667) (lf 16778772667)) (node (lf 14564384981) (lf 1071934784021938190) (lf 14564384981) (lf 14564384981)) (node (lf 2089087) (lf 9224317901636362715206) (lf 2089087) (lf 2089087))) (node (node (lf 50031738740763) (lf 1144009973803499566) (lf 50031738740763) (lf 50031738740763)) (node (lf 9445588753034933305504) (lf 9298113888429124780108) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 6376087583) (lf 10066886678) (lf 6376087583) (lf 6376087583)) (lf 3195163)) (node (node (lf 11342749833) (lf 963883580894396494) (lf 11342749833) (lf 11342749833)) (node (lf 120960038027404) (lf 134151224066116) (lf 120960038027404) (lf 120960038027404)) (node (lf 7584194637) (lf 945864778902454298) (lf 7584194637) (lf 7584194637)) (lf 3227987)))) (node (node (node (node (lf 1335443) (lf 3514795) (lf 1335443) (lf 1335443)) (node (lf 103365905588364) (lf 1080981569252753494) (lf 103365905588364) (lf 103365905588364)) (node (lf 131406606491851) (lf 82472499068936) (lf 131406606491851) (lf 131406606491851)) (node (lf 132507191861423) (lf 134151425392676) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 918828891648401546) (lf 734173610880778264) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 93696104730989123407855638) (lf 7822131141761518780444) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 65426915254343) (lf 9076536751577721241612) (lf 65426915254343) (lf 65426915254343)) (node (lf 16712130745) (lf 135254024044626) (lf 16712130745) (lf 16712130745))) (node (node (lf 14295670941) (lf 774711505823563816) (lf 14295670941) (lf 14295670941)) (node (lf 16980091053) (lf 8043618172535514284062) (lf 16980091053) (lf 16980091053)) (node (lf 67626072694859) (lf 78069889384462) (lf 67626072694859) (lf 67626072694859)) (lf 9445881518900173848766)) (node (node (lf 52228882915351) (lf 963870386754863158) (lf 52228882915351) (lf 52228882915351)) (node (lf 117661167575234) (lf 945844441963970574) (lf 117661167575234) (lf 117661167575234)) (node (lf 778273) (lf 7748524306153106620438) (lf 778273) (lf 778273)) (lf 3195179))) (node (node (node (lf 22541666164743) (lf 3408249) (lf 22541666164743) (lf 22541666164743)) (node (lf 3288719405) (lf 1144052854756982908) (lf 3288719405) (lf 3288719405)) (node (lf 7583965263) (lf 108860778528776) (lf 7583965263) (lf 7583965263)) (node (lf 16443662547) (lf 8781541981979301953572) (lf 16443662547) (lf 16443662547))) (node (node (lf 113811198713999) (lf 963859940656201752) (lf 113811198713999) (lf 113811198713999)) (node (lf 3825639449) (lf 6863008536317934354460) (lf 3825639449) (lf 3825639449)) (node (lf 135804250415255) (lf 1125976880844406796) (lf 135804250415255) (lf 135804250415255)) (node (lf 139105067229371) (lf 135247849619506) (lf 139105067229371) (lf 139105067229371))) (node (node (lf 84023517546408279781031942) (lf 819749701120606252) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 17114325179) (lf 9298140884738121613342) (lf 17114325179) (lf 17114325179)) (node (lf 1126020867820241098) (lf 8781559984283183562766) (lf 1126020867820241098) (lf 1126020867820241098)) (lf 3318163)) (node (node (lf 270361) (lf 1080966176089964602) (lf 270361) (lf 270361)) (node (lf 1486237360156401674) (lf 115459526115354) (lf 1486237360156401674) (lf 1486237360156401674)) (node (lf 1777825) (lf 90167201529882) (lf 1777825) (lf 1777825)) (lf 3391797))) (node (node (node (lf 900812294652559497) (lf 3506557) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 16174686381) (lf 6346391613663047041048) (lf 16174686381) (lf 16174686381)) (node (lf 14027399313) (lf 9224281838754483224584) (lf 14027399313) (lf 14027399313)) (node (lf 139104933028021) (lf 13288128562) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 82209907429036952849055752) (lf 900809546141335580) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 1531963) (lf 8043735265026314502172) (lf 1531963) (lf 1531963)) (node (lf 9076798001593970114710) (lf 675618012786769934) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 68727329366077) (lf 1126015363751493700) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 12416393367) (lf 900815593925050414) (lf 12416393367) (lf 12416393367)) (node (lf 1564861) (lf 8043618185729653817398) (lf 1564861) (lf 1564861)) (node (lf 14832853149) (lf 1125982378402201622) (lf 14832853149) (lf 14832853149)) (lf 3440913)) (node (node (lf 94569275629730) (lf 1144024267454660680) (lf 94569275629730) (lf 94569275629730)) (node (lf 44535388872717) (lf 2105452) (lf 44535388872717) (lf 44535388872717)) (node (lf 16712081609) (lf 115454224252954) (lf 16712081609) (lf 16712081609)) (lf 3539273))) (node (node (node (lf 42333143965709) (lf 819744752043212816) (lf 42333143965709) (lf 42333143965709)) (node (lf 93091568025198314593337380) (lf 6862972505321892069400) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 12544200349672429731908) (lf 9395453964) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 136905775308983) (lf 111063962566726) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 1812127763) (lf 837759151492251678) (lf 1812127763) (lf 1812127763)) (node (lf 4094124061) (lf 7379472335485979164702) (lf 4094124061) (lf 4094124061)) (node (lf 14564368585) (lf 738668408778031118) (lf 14564368585) (lf 14564368585)) (node (lf 115457138711704186634616894) (lf 1098989367538319434) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 85232590957989897410068490) (lf 918833290969448500) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 46734412161093) (lf 88519813251080) (lf 46734412161093) (lf 46734412161093)) (node (lf 8523604047) (lf 10067214358) (lf 8523604047) (lf 8523604047)) (lf 3375389)) (node (node (lf 3959808045) (lf 1080977171206242382) (lf 3959808045) (lf 3959808045)) (node (lf 61028197556295) (lf 1071967769371164705) (lf 61028197556295) (lf 61028197556295)) (node (lf 62129722466349) (lf 1071967769371164698) (lf 62129722466349) (lf 62129722466349)) (lf 3375445)))) (node (node (node (node (lf 2483101701) (lf 3309935) (lf 2483101701) (lf 2483101701)) (node (lf 3288719375) (lf 1144031964036055126) (lf 3288719375) (lf 3288719375)) (node (lf 122609439662223) (lf 9224047651573859532808) (lf 122609439662223) (lf 122609439662223)) (node (lf 1080995317913600174) (lf 909817289648783396) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 25840603766799) (lf 878296495538143256) (lf 25840603766799) (lf 25840603766799)) (node (lf 104465954168982) (lf 9150296715071022415900) (lf 104465954168982) (lf 104465954168982)) (node (lf 47834326425623) (lf 9396125708) (lf 47834326425623) (lf 47834326425623)) (node (lf 9445854497302812229816) (lf 16509747308) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 116560313417874) (lf 837761900606865448) (lf 116560313417874) (lf 116560313417874)) (node (lf 4228341807) (lf 9371783745845017919518) (lf 4228341807) (lf 4228341807)) (node (lf 104576584825608357357961290) (lf 1071934784022134798) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 1056889)) (node (node (lf 86441664369572614550765582) (lf 1080963977066709046) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 99135164195684672269221896) (lf 1125988427059118094) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 729121) (lf 945838392368316438) (lf 729121) (lf 729121)) (lf 3326251))) (node (node (node (lf 22541666230281) (lf 3506553) (lf 22541666230281) (lf 22541666230281)) (node (lf 3288703017) (lf 5829873768000938803216) (lf 3288703017) (lf 3288703017)) (node (lf 5436448785) (lf 130851011411976) (lf 5436448785) (lf 5436448785)) (node (lf 2007157) (lf 9002920925262728740900) (lf 2007157) (lf 2007157))) (node (node (lf 927837190414786698) (lf 1080953530968047640) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 8120639513) (lf 7600896313666168111132) (lf 8120639513) (lf 8120639513)) (node (lf 135804116164807) (lf 909804097791148044) (lf 135804116164807) (lf 135804116164807)) (node (lf 140204578791643) (lf 1107994367903711282) (lf 140204578791643) (lf 140204578791643))) (node (node (lf 118208171532435) (lf 927836092177694764) (lf 118208171532435) (lf 118208171532435)) (node (lf 12819226783) (lf 7527109346167288709164) (lf 12819226783) (lf 12819226783)) (node (lf 6241869901) (lf 9003083042754686468110) (lf 6241869901) (lf 6241869901)) (lf 3449251)) (node (node (lf 1319065) (lf 1144016570873266234) (lf 1319065) (lf 1319065)) (node (lf 113813212455051) (lf 11007172644) (lf 113813212455051) (lf 113813212455051)) (node (lf 1925315) (lf 409626) (lf 1925315) (lf 1925315)) (lf 3375425))) (node (node (node (lf 106507) (lf 3408255) (lf 106507) (lf 106507)) (node (lf 32439284441139) (lf 6862900447727854010392) (lf 32439284441139) (lf 32439284441139)) (node (lf 50033618231379) (lf 6051171644292049518604) (lf 50033618231379) (lf 50033618231379)) (node (lf 1135043461982863540) (lf 15972810802) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 97316511015049) (lf 963859940924637212) (lf 97316511015049) (lf 97316511015049)) (node (lf 8254873651) (lf 9298140883638609985564) (lf 8254873651) (lf 8254873651)) (node (lf 8120901719) (lf 8781325797102559870990) (lf 8120901719) (lf 8120901719)) (node (lf 114852675792889672121417788) (lf 1099009158747635780) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 119309428007063) (lf 954858789453594670) (lf 119309428007063) (lf 119309428007063)) (node (lf 2105535) (lf 8043681238323460374586) (lf 2105535) (lf 2105535)) (node (lf 16980353229) (lf 7305649325995941199894) (lf 16980353229) (lf 16980353229)) (lf 3211543)) (node (node (lf 1333096279248805924) (lf 963882483530252364) (lf 1333096279248805924) (lf 1333096279248805924)) (node (lf 100344827939109294114947084) (lf 16510099574) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16644964552) (lf 108856349327386) (lf 16644964552) (lf 16644964552)) (lf 3293515))) (node (node (node (lf 81000834017446539126980612) (lf 918823943845543952) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 134702591025317) (lf 8043618169236979400728) (lf 134702591025317) (lf 134702591025317)) (node (lf 12544308438262711230532) (lf 945832893064888332) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 1144050661371822262) (lf 134153707094086) (lf 1144050661371822262) (lf 1144050661371822262))) (node (node (lf 5570256915) (lf 918823944785068062) (lf 5570256915) (lf 5570256915)) (node (lf 8389107765) (lf 6862972508620426952734) (lf 8389107765) (lf 8389107765)) (node (lf 14564270233) (lf 8781388847497343172622) (lf 14564270233) (lf 14564270233)) (lf 140204578889951)) (node (node (lf 10478020867438799962124) (lf 981883685752750132) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 5704884293) (lf 88520081489932) (lf 5704884293) (lf 5704884293)) (node (lf 14967070927) (lf 137449020801046) (lf 14967070927) (lf 14967070927)) (lf 3490077)) (node (node (lf 1417261) (lf 1144027565989544014) (lf 1417261) (lf 1417261)) (node (lf 100948774286038799349235726) (lf 137449758998636) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 68726792233005) (lf 1126015363751493658) (lf 68726792233005) (lf 68726792233005)) (lf 3408215))))) (node (node (node (node (node (lf 155653) (lf 3391835) (lf 155653) (lf 155653)) (node (lf 59926403915789) (lf 981901280086278228) (lf 59926403915789) (lf 59926403915789)) (node (lf 114912858300559) (lf 76974940848136) (lf 114912858300559) (lf 114912858300559)) (node (lf 69826438094895) (lf 11006263332) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 112711552835723) (lf 963877532305375248) (lf 112711552835723) (lf 112711552835723)) (node (lf 16443154597) (lf 6420178592157042720796) (lf 16443154597) (lf 16443154597)) (node (lf 16443416787) (lf 738667308058443788) (lf 16443416787) (lf 16443416787)) (node (lf 66528440393785) (lf 130855440597066) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 12147957907) (lf 963877533244899358) (lf 12147957907) (lf 12147957907)) (node (lf 12685107373) (lf 8043591150937750011934) (lf 12685107373) (lf 12685107373)) (node (lf 67626206978123) (lf 111060204470286) (lf 67626206978123) (lf 67626206978123)) (lf 140204310388959)) (node (node (lf 14832345229) (lf 1144013272338382900) (lf 14832345229) (lf 14832345229)) (node (lf 47834057990151) (lf 1157540562351046668) (lf 47834057990151) (lf 47834057990151)) (node (lf 14967038111) (lf 1107967979624480790) (lf 14967038111) (lf 14967038111)) (lf 3473695))) (node (node (node (lf 1006706695) (lf 3457393) (lf 1006706695) (lf 1006706695)) (node (lf 131404458745999) (lf 1135026963804553306) (lf 131404458745999) (lf 131404458745999)) (node (lf 8781587041621250719886) (lf 738665110243147784) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 13577380161132188794928) (lf 945846087204765732) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 81605370651179753903570950) (lf 837759151089598488) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 135252682399894) (lf 6862963500321660567580) (lf 135252682399894) (lf 135252682399894)) (node (lf 103367511432038939215151126) (lf 76973062111244) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 69827243499579) (lf 135256305746036) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 47832447000599) (lf 963862690173468712) (lf 47832447000599) (lf 47832447000599)) (node (lf 8523341879) (lf 9150485867354883948574) (lf 8523341879) (lf 8523341879)) (node (lf 122610245066955) (lf 1098956382189158414) (lf 122610245066955) (lf 122610245066955)) (lf 2105585)) (node (node (lf 999887088878010510) (lf 918836589504331834) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 13490512009) (lf 1098966829831716886) (lf 13490512009) (lf 13490512009)) (node (lf 1827025) (lf 9224470997635414523926) (lf 1827025) (lf 1827025)) (lf 3457327))) (node (node (node (lf 110511187435657) (lf 3309947) (lf 110511187435657) (lf 110511187435657)) (node (lf 7583703057) (lf 7526983229984559317008) (lf 7583703057) (lf 7583703057)) (node (lf 14027448521) (lf 1071931485487251464) (lf 14027448521) (lf 14027448521)) (node (lf 8389566549) (lf 1071946878650515492) (lf 8389566549) (lf 8389566549))) (node (node (lf 26939175854089) (lf 756694358065217564) (lf 26939175854089) (lf 26939175854089)) (node (lf 12416622761) (lf 9150422815860589019164) (lf 12416622761) (lf 12416622761)) (node (lf 135804653068439) (lf 1125976880844734476) (lf 135804653068439) (lf 135804653068439)) (node (lf 9372081034554964132026) (lf 137447141638194) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 963870386419859607) (lf 1080958479508570156) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 516145) (lf 7896044228741662457902) (lf 516145) (lf 516145)) (node (lf 6241820701) (lf 82466727739414) (lf 6241820701) (lf 6241820701)) (lf 3244301)) (node (node (lf 24741763391493) (lf 963880282359513160) (lf 24741763391493) (lf 24741763391493)) (node (lf 8634058123378647646346) (lf 90170758889508) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 133056612024482) (lf 884762) (lf 133056612024482) (lf 133056612024482)) (lf 3522881))) (node (node (node (lf 5033385995) (lf 734170311808974864) (lf 5033385995) (lf 5033385995)) (node (lf 1378133375436873746) (lf 7895918115857467949080) (lf 1378133375436873746) (lf 1378133375436873746)) (node (lf 133605092925651) (lf 8781289767206029213708) (lf 133605092925651) (lf 133605092925651)) (node (lf 69827109511223) (lf 13556596804) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 114910844559497) (lf 1134996726765027356) (lf 114910844559497) (lf 114910844559497)) (node (lf 137451705696443) (lf 6862945487022662680606) (lf 137451705696443) (lf 137451705696443)) (node (lf 8120901705) (lf 891790796242763790) (lf 8120901705) (lf 8120901705)) (node (lf 9445872513900345000124) (lf 909835983628353606) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 50029859676187) (lf 1080959579020197934) (lf 50029859676187) (lf 50029859676187)) (node (lf 1515681) (lf 9150566947541339553850) (lf 1515681) (lf 1515681)) (node (lf 6376087639) (lf 9076536757075279380502) (lf 6376087639) (lf 6376087639)) (lf 3473689)) (node (node (lf 11879653541) (lf 1135019267223158860) (lf 11879653541) (lf 11879653541)) (node (lf 990906280989769868) (lf 134151224066098) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 16040943819) (lf 135247849619482) (lf 16040943819) (lf 16040943819)) (lf 3359055)))) (node (node (node (node (lf 1204363) (lf 3440993) (lf 1204363) (lf 1204363)) (node (lf 846773498580074636) (lf 1144030864524427348) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 122609439695047) (lf 6051171642093026263048) (lf 122609439695047) (lf 122609439695047)) (node (lf 132507192090799) (lf 115459727441956) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 112711552966797) (lf 1116982327450206224) (lf 112711552966797) (lf 112711552966797)) (node (lf 34638307680279) (lf 7379409283991684235292) (lf 34638307680279) (lf 34638307680279)) (node (lf 1761367) (lf 738667311950757900) (lf 1761367) (lf 1761367)) (node (lf 16712130805) (lf 14093746258) (lf 16712130805) (lf 16712130805))) (node (node (lf 12147990681) (lf 1116982328389730334) (lf 12147990681) (lf 12147990681)) (node (lf 12685058205) (lf 7527109338470707314718) (lf 12685058205) (lf 12685058205)) (node (lf 52232909905947) (lf 134149948997646) (lf 52232909905947) (lf 52232909905947)) (lf 9445881521099734106302)) (node (node (lf 1302559) (lf 927841589735833654) (lf 1302559) (lf 1302559)) (node (lf 118211393167559) (lf 738668412871671822) (lf 118211393167559) (lf 118211393167559)) (node (lf 778333) (lf 1098960780235669526) (lf 778333) (lf 778333)) (lf 3424553))) (node (node (node (lf 4764852231) (lf 3252619) (lf 4764852231) (lf 4764852231)) (node (lf 1071961176731410574) (lf 1144046257687216240) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 1712209) (lf 9076536749378697986056) (lf 1712209) (lf 1712209)) (node (lf 1153054011731607728) (lf 1125990074983940132) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 113809185431691) (lf 927831143637172248) (lf 113809185431691) (lf 113809185431691)) (node (lf 3825655833) (lf 6862972507520915324956) (lf 3825655833) (lf 3825655833)) (node (lf 119311441748119) (lf 945832893065232396) (lf 119311441748119) (lf 119311441748119)) (node (lf 140204713140459) (lf 115454224400434) (lf 140204713140459) (lf 140204713140459))) (node (node (lf 47832447049751) (lf 1144006675268616232) (lf 47832447049751) (lf 47832447049751)) (node (lf 12819325111) (lf 8043744273325080887326) (lf 12819325111) (lf 12819325111)) (node (lf 999920078253867210) (lf 9076689875064563744782) (lf 999920078253867210) (lf 999920078253867210)) (lf 3260675)) (node (node (lf 1318945) (lf 963872585778118714) (lf 1318945) (lf 1318945)) (node (lf 1663051) (lf 10805084186) (lf 1663051) (lf 1663051)) (node (lf 1810593) (lf 90164517175322) (lf 1810593) (lf 1810593)) (lf 3277107))) (node (node (node (lf 109961364504713) (lf 3416479) (lf 109961364504713) (lf 109961364504713)) (node (lf 16174686383) (lf 6862891440528599253016) (lf 16174686383) (lf 16174686383)) (node (lf 16174948557) (lf 1125974681821151240) (lf 16174948557) (lf 16174948557)) (node (lf 139104664576181) (lf 9076897052742051069988) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 82209907356971112272592904) (lf 819744752848519196) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 16711622825) (lf 7822338307344378200092) (lf 16711622825) (lf 16711622825)) (node (lf 9076798002144061571222) (lf 675618011176157198) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 68727732084845) (lf 111057922768964) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 84628054252200188107210760) (lf 810743601377476654) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 1056825) (lf 9372026949020989390894) (lf 1056825) (lf 1056825)) (node (lf 14832853205) (lf 82470620053526) (lf 14832853205) (lf 14832853205)) (lf 3293455)) (node (node (lf 3020201989) (lf 1080973872671359048) (lf 3020201989) (lf 3020201989)) (node (lf 42336231399437) (lf 13288874054) (lf 42336231399437) (lf 42336231399437)) (node (lf 958533) (lf 16778215450) (lf 958533) (lf 958533)) (lf 3342663))) (node (node (node (lf 13624270987) (lf 774708755769425936) (lf 13624270987) (lf 13624270987)) (node (lf 64325524299827) (lf 9297870665461944008728) (lf 64325524299827) (lf 64325524299827)) (node (lf 8929206034056095482002) (lf 9002686724887965515788) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 136905775538391) (lf 16375513156) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 7674638256168252850312) (lf 783715955963707422) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 1548349) (lf 8043537107742221467678) (lf 1548349) (lf 1548349)) (node (lf 14564384969) (lf 1098956382188814350) (lf 14564384969) (lf 14564384969)) (node (lf 69827243729007) (lf 1071965570348187718) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 85231410240267290920763402) (lf 819754099167117364) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1630403) (lf 88520216551438) (lf 1630403) (lf 1630403)) (node (lf 6376054863) (lf 108861718052886) (lf 6376054863) (lf 6376054863)) (lf 3244315)) (node (node (lf 11879653513) (lf 963883583041880142) (lf 11879653513) (lf 11879653513)) (node (lf 120960239378572) (lf 137449758998596) (lf 120960239378572) (lf 120960239378572)) (node (lf 7584194605) (lf 108858899480602) (lf 7584194605) (lf 7584194605)) (lf 3277139)))) (node (node (node (node (lf 1597587) (lf 3539297) (lf 1597587) (lf 1597587)) (node (lf 103365704188044) (lf 1080981571400237142) (lf 103365704188044) (lf 103365704188044)) (node (lf 122609439694991) (lf 675614714251886600) (lf 122609439694991) (lf 122609439694991)) (node (lf 140203773255855) (lf 135250937036836) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 918828892453707914) (lf 878288798956634136) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 11437512784544570728470) (lf 7895918118056491204636) (lf 11437512784544570728470) (lf 11437512784544570728470)) (node (lf 65426915254295) (lf 9224110704167666089996) (lf 65426915254295) (lf 65426915254295)) (node (lf 16712114361) (lf 137453047332946) (lf 16712114361) (lf 16712114361))) (node (node (lf 98966516727954) (lf 783718705078321192) (lf 98966516727954) (lf 98966516727954)) (node (lf 16980091037) (lf 8855274911780210950174) (lf 16980091037) (lf 16980091037)) (node (lf 50033349713947) (lf 891790796242960398) (lf 50033349713947) (lf 50033349713947)) (lf 2105473)) (node (node (lf 52231030431771) (lf 963877534855512118) (lf 52231030431771) (lf 52231030431771)) (node (lf 117661570228418) (lf 88520216379406) (lf 117661570228418) (lf 117661570228418)) (node (lf 761945) (lf 9076689879462610255894) (lf 761945) (lf 761945)) (lf 3244331))) (node (node (node (lf 13745036271621) (lf 3424633) (lf 13745036271621) (lf 13745036271621)) (node (lf 3288719401) (lf 5829855753602429288464) (lf 3288719401) (lf 3288719401)) (node (lf 5436465169) (lf 111059801817096) (lf 5436465169) (lf 5436465169)) (node (lf 16846348531) (lf 9224263839749136498724) (lf 16846348531) (lf 16846348531))) (node (node (lf 113811198828687) (lf 963877532842246168) (lf 113811198828687) (lf 113811198828687)) (node (lf 8120639541) (lf 8043600157037493141532) (lf 8120639541) (lf 8120639541)) (node (lf 122609976631495) (lf 891789699281633292) (lf 122609976631495) (lf 122609976631495)) (node (lf 139105067163867) (lf 137447141310514) (lf 139105067163867) (lf 139105067163867))) (node (node (lf 100615985504407) (lf 837764099630121004) (lf 100615985504407) (lf 100615985504407)) (node (lf 12819292335) (lf 9371927861033094037534) (lf 12819292335) (lf 12819292335)) (node (lf 1126021967331868874) (lf 1071934784022609934) (lf 1126021967331868874) (lf 1126021967331868874)) (lf 3326211)) (node (node (lf 270353) (lf 1080971125435793466) (lf 270353) (lf 270353)) (node (lf 1486237360290619402) (lf 141301337702426) (lf 1486237360290619402) (lf 1486237360290619402)) (node (lf 1712289) (lf 1098968476816801818) (lf 1712289) (lf 1712289)) (lf 3424565))) (node (node (node (lf 1138699) (lf 3539325) (lf 1138699) (lf 1138699)) (node (lf 11879653521) (lf 6420178589958019465240) (lf 11879653521) (lf 11879653521)) (node (lf 16174948497) (lf 1098953083654602760) (lf 16174948497) (lf 16174948497)) (node (lf 136905641074869) (lf 13556596786) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 79724190736521) (lf 918823944650850332) (lf 79724190736521) (lf 79724190736521)) (node (lf 4094124083) (lf 9298113862040845713436) (lf 4094124083) (lf 4094124083)) (node (lf 1777753) (lf 675618013994729486) (lf 1777753) (lf 1777753)) (node (lf 114852675792889672658419804) (lf 134148204101700) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 14563877015) (lf 918829992434565166) (lf 14563877015) (lf 14563877015)) (node (lf 1564857) (lf 9150422830154240180278) (lf 1564857) (lf 1564857)) (node (lf 14832804045) (lf 90170020102166) (lf 14832804045) (lf 14832804045)) (lf 3457297)) (node (node (lf 98967322140834) (lf 927853684363739212) (lf 98967322140834) (lf 98967322140834)) (node (lf 59929625468997) (lf 15972810785) (lf 59929625468997) (lf 59929625468997)) (node (lf 16712081577) (lf 7248166938) (lf 16712081577) (lf 16712081577)) (lf 3195211))) (node (node (node (lf 42334217707533) (lf 837759150552727568) (lf 42334217707533) (lf 42334217707533)) (node (lf 11363716799950966136882) (lf 7600842268271616311320) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 12544308438262711230546) (lf 76969169600524) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 140204310421719) (lf 115462009143366) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 3422740499) (lf 878304192522305566) (lf 3422740499) (lf 3422740499)) (node (lf 8389107771) (lf 7527046288075924013086) (lf 8389107771) (lf 8389107771)) (node (lf 16711885013) (lf 7305649321597894688782) (lf 16711885013) (lf 16711885013)) (node (lf 115457138711704186097745982) (lf 1098993765584830546) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 1286173) (lf 927840490224205876) (lf 1286173) (lf 1286173)) (node (lf 5167980613) (lf 1125988426656464904) (lf 5167980613) (lf 5167980613)) (node (lf 6375989279) (lf 130851950936086) (lf 6375989279) (lf 6375989279)) (lf 3391773)) (node (node (lf 163830319906826) (lf 1117005968225271886) (lf 163830319906826) (lf 163830319906826)) (node (lf 43435743043599) (lf 115459526328402) (lf 43435743043599) (lf 43435743043599)) (node (lf 8389501005) (lf 1098989367538040858) (lf 8389501005) (lf 8389501005)) (lf 3391829)))) (node (node (node (node (lf 4630585349) (lf 3342703) (lf 4630585349) (lf 4630585349)) (node (lf 4228243471) (lf 1144031966183538774) (lf 4228243471) (lf 4228243471)) (node (lf 131405532684431) (lf 9127018504) (lf 131405532684431) (lf 131405532684431)) (node (lf 1144045712696787118) (lf 945846087204618276) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 43432789811215) (lf 783715955561054232) (lf 43432789811215) (lf 43432789811215)) (node (lf 135252682408119) (lf 9297870667660967264284) (lf 135252682408119) (lf 135252682408119)) (node (lf 65426781003799) (lf 130851279847436) (lf 65426781003799) (lf 65426781003799)) (node (lf 2056315) (lf 16778215532) (lf 2056315) (lf 2056315))) (node (node (lf 116560313417880) (lf 900812295390167080) (lf 116560313417880) (lf 116560313417880)) (node (lf 4228341791) (lf 7527172388865490616350) (lf 4228341791) (lf 4228341791)) (node (lf 104576584825608357357895706) (lf 909805195021025294) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 1056881)) (node (node (lf 105014031999119) (lf 1116992774085738550) (lf 105014031999119) (lf 105014031999119)) (node (lf 12101460473106039095304) (lf 10805755926) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 663585) (lf 9076743922658138800150) (lf 663585) (lf 663585)) (lf 3440941))) (node (node (node (lf 40133852274697) (lf 3539321) (lf 40133852274697) (lf 40133852274697)) (node (lf 3288702993) (lf 6862891436130552741904) (lf 3288702993) (lf 3288702993)) (node (lf 7583965257) (lf 134149546344456) (lf 7583965257) (lf 7583965257)) (node (lf 8389599349) (lf 9224281854147646013476) (lf 8389599349) (lf 8389599349))) (node (node (lf 927837191354318991) (lf 1134996726496591896) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 12416639157) (lf 7822257242551085383708) (lf 12416639157) (lf 12416639157)) (node (lf 118211661586583) (lf 945832894810177548) (lf 118211661586583) (lf 118211661586583)) (node (lf 140204578660539) (lf 1126008766681628722) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 118209782210711) (lf 954857689941966892) (lf 118209782210711) (lf 118209782210711)) (node (lf 17114325167) (lf 8043618180232095678508) (lf 17114325167) (lf 17114325167)) (node (lf 8389369947) (lf 9224443971639603740686) (lf 8389369947) (lf 8389369947)) (lf 3482023)) (node (node (lf 1319057) (lf 918844286085726280) (lf 1319057) (lf 1319057)) (node (lf 120410416439435) (lf 90170758414372) (lf 120410416439435) (lf 120410416439435)) (node (lf 1925283) (lf 557082) (lf 1925283) (lf 1925283)) (lf 3408193))) (node (node (node (lf 1812062219) (lf 3441023) (lf 1812062219) (lf 1812062219)) (node (lf 30240126951443) (lf 7379409281792660979736) (lf 30240126951443) (lf 30240126951443)) (node (lf 1522263958689046546) (lf 78074720927756) (lf 1522263958689046546) (lf 1522263958689046546)) (node (lf 1117027414004367540) (lf 16375513138) (lf 1117027414004367540) (lf 1117027414004367540))) (node (node (lf 114908697059465) (lf 981874339434151964) (lf 114908697059465) (lf 114908697059465)) (node (lf 67623924949019) (lf 9371927859933582409756) (lf 67623924949019) (lf 67623924949019)) (node (lf 5973401625) (lf 9076473702282449567758) (lf 5973401625) (lf 5973401625)) (node (lf 114852675792886373586534460) (lf 1108016358136594500) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 12416393353) (lf 963865988708352046) (lf 12416393353) (lf 12416393353)) (node (lf 1548473) (lf 8043708259921224646714) (lf 1548473) (lf 1548473)) (node (lf 14832738461) (lf 7453223278585886048278) (lf 14832738461) (lf 14832738461)) (lf 3277079)) (node (node (lf 1333091880732491784) (lf 981896879892283468) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 100344827939109294114897932) (lf 16778535034) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16644964520) (lf 111055641018394) (lf 16644964520) (lf 16644964520)) (lf 3342667))) (node (node (node (lf 86321394720907) (lf 927831143100301328) (lf 86321394720907) (lf 86321394720907)) (node (lf 16443187381) (lf 8043708241229526974488) (lf 16443187381) (lf 16443187381)) (node (lf 134704738771155) (lf 76973061914636) (lf 134704738771155) (lf 134704738771155)) (node (lf 1117028513516011702) (lf 135253218738246) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 5570453523) (lf 927831144039825438) (lf 5570453523) (lf 5570453523)) (node (lf 4094009373) (lf 7379481342685233922078) (lf 4094009373) (lf 4094009373)) (node (lf 16711884953) (lf 9224110705267177717774) (lf 16711884953) (lf 16711884953)) (lf 140204578889919)) (node (node (lf 10478164998020239958042) (lf 981891933230809140) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 5167947781) (lf 738678858970333196) (lf 5167947781) (lf 5167947781)) (node (lf 17114587355) (lf 82467935895574) (lf 17114587355) (lf 17114587355)) (lf 3522845)) (node (node (lf 3288703013) (lf 1144027568137027662) (lf 3288703013) (lf 3288703013)) (node (lf 100949364644900102929465358) (lf 1126030759531855982) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1957999) (lf 134148204101658) (lf 1957999) (lf 1957999)) (lf 3424599))))) (node (node (node (node (node (lf 155655) (lf 3318163) (lf 155655) (lf 155655)) (node (lf 90673421238059478307602444) (lf 1080980469741125716) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 131405666967751) (lf 630578719186059272) (lf 131405666967751) (lf 131405666967751)) (node (lf 1648379043718479918) (lf 11006410788) (lf 1648379043718479918) (lf 1648379043718479918))) (node (node (lf 95118293082253) (lf 981874338628845584) (lf 95118293082253) (lf 95118293082253)) (node (lf 1098981675520925860) (lf 6641539521041959993372) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 16443449557) (lf 738667309266403340) (lf 16443449557) (lf 16443449557)) (node (lf 113643749955258445950812216) (lf 134153975529546) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 14295441555) (lf 981874339568369694) (lf 14295441555) (lf 14295441555)) (node (lf 12685107357) (lf 6863008537417445982238) (lf 12685107357) (lf 12685107357)) (node (lf 51133398212635) (lf 115458251046926) (lf 51133398212635) (lf 51133398212635)) (lf 140204310388927)) (node (node (lf 14832607389) (lf 837769597188259894) (lf 14832607389) (lf 14832607389)) (node (lf 1468216364308684806) (lf 1098966829160628236) (lf 1468216364308684806) (lf 1468216364308684806)) (node (lf 17114587343) (lf 891795194289618966) (lf 17114587343) (lf 17114587343)) (lf 3490079))) (node (node (node (lf 1543577607) (lf 3482023) (lf 1543577607) (lf 1543577607)) (node (lf 104465417232526) (lf 1144034163059310682) (lf 104465417232526) (lf 104465417232526)) (node (lf 8781650092566125297806) (lf 7453223270889304653832) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16175194321) (lf 90167201792036) (lf 16175194321) (lf 16175194321))) (node (node (lf 81605370723237347941498886) (lf 878304192119652376) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 1515577) (lf 7527046286976412385308) (lf 1515577) (lf 1515577)) (node (lf 103367511432038939215052822) (lf 1098955282677383180) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 13946306041455445753914) (lf 137455329034356) (lf 13946306041455445753914) (lf 13946306041455445753914))) (node (node (lf 30238650327059) (lf 981877088682983464) (lf 30238650327059) (lf 30238650327059)) (node (lf 4228243487) (lf 9298059819944828796958) (lf 4228243487) (lf 4228243487)) (node (lf 138003676356819) (lf 1125977980356034574) (lf 138003676356819) (lf 138003676356819)) (lf 3195139)) (node (node (lf 999903581619609750) (lf 927843788759089210) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 14027399305) (lf 1125988427595989014) (lf 14027399305) (lf 14027399305)) (node (lf 1826977) (lf 9224480004834669281302) (lf 1826977) (lf 1826977)) (lf 3522863))) (node (node (node (lf 110512261177481) (lf 3342715) (lf 110512261177481) (lf 110512261177481)) (node (lf 11879702701) (lf 8043492064049366286352) (lf 11879702701) (lf 11879702701)) (node (lf 16174948559) (lf 1098953083654127624) (lf 16174948559) (lf 16174948559)) (node (lf 8389566517) (lf 1098968476817391652) (lf 8389566517) (lf 8389566517))) (node (node (lf 44531361898505) (lf 774708756574732316) (lf 44531361898505) (lf 44531361898505)) (node (lf 12416622745) (lf 9297996768450533867548) (lf 12416622745) (lf 12416622745)) (node (lf 135804116066455) (lf 9076870017950147264524) (lf 135804116066455) (lf 135804116066455)) (node (lf 9298289549712696230074) (lf 1126034055449444402) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 963870386419851410) (lf 1116987276527599660) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 516129) (lf 8043618181331607306286) (lf 516129) (lf 516129)) (node (lf 8389369933) (lf 82467935698966) (lf 8389369933) (lf 8389369933)) (lf 3293453)) (node (node (lf 29139809902597) (lf 963880284506996808) (lf 29139809902597) (lf 29139809902597)) (node (lf 8634058124478159274122) (lf 1318962) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 958573) (lf 15972810778) (lf 958573) (lf 958573)) (lf 3547567))) (node (node (node (lf 614411) (lf 734172510832263184) (lf 614411) (lf 614411)) (node (lf 1482805) (lf 8043492068447412797464) (lf 1482805) (lf 1482805)) (node (lf 8043744303020015894674) (lf 9002650696090946486284) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 66528440148023) (lf 14093533252) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 6493974569610265067656) (lf 1144003926019784732) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 137451705696443) (lf 7379454321087469649950) (lf 137451705696443) (lf 137451705696443)) (node (lf 5973286937) (lf 909805195020681230) (lf 5973286937) (lf 5973286937)) (node (lf 1153060609606779068) (lf 9002920943954426413126) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 50031738724379) (lf 1116988376039227438) (lf 50031738724379) (lf 50031738724379)) (node (lf 2105529) (lf 9298140900131284402234) (lf 2105529) (lf 2105529)) (node (lf 6376087631) (lf 9224110709665224228886) (lf 6376087631) (lf 6376087631)) (lf 3490073)) (node (node (lf 101716168319113) (lf 1144026466477916236) (lf 101716168319113) (lf 101716168319113)) (node (lf 114362968260748) (lf 115459526115396) (lf 114362968260748) (lf 114362968260748)) (node (lf 16846250187) (lf 137447141310490) (lf 16846250187) (lf 16846250187)) (lf 3457359)))) (node (node (node (node (lf 1335435) (lf 3473761) (lf 1335435) (lf 1335435)) (node (lf 103365905588388) (lf 981902377450422358) (lf 103365905588388) (lf 103365905588388)) (node (lf 131405532717255) (lf 78074452492296) (lf 131405532717255) (lf 131405532717255)) (node (lf 140203907735759) (lf 11006738468) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 774704907479523466) (lf 1134996725959720976) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 65424633258007) (lf 7526983236581629083676) (lf 65424633258007) (lf 65424633258007)) (node (lf 48934106587207) (lf 8781388846397831544844) (lf 48934106587207) (lf 48934106587207)) (node (lf 136905775554777) (lf 130855977467986) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 14295474329) (lf 1134996726899245086) (lf 14295474329) (lf 14295474329)) (node (lf 16980091061) (lf 7600896314765679738910) (lf 16980091061) (lf 16980091061)) (node (lf 52232909840411) (lf 135249460641806) (lf 52232909840411) (lf 52232909840411)) (lf 9445881521099733975230)) (node (node (lf 17044242358287) (lf 927848737836482614) (lf 17044242358287) (lf 17044242358287)) (node (lf 963883583378350274) (lf 10805690382) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 778329) (lf 1107967979624628246) (lf 778329) (lf 778329)) (lf 3457321))) (node (node (node (lf 4764917767) (lf 3309943) (lf 4764917767) (lf 4764917767)) (node (lf 130854635823246) (lf 1135043456478969976) (lf 130854635823246) (lf 130854635823246)) (node (lf 5436465229) (lf 9127215112) (lf 5436465229) (lf 5436465229)) (node (lf 16577896691) (lf 7748524313849688014884) (lf 16577896691) (lf 16577896691))) (node (node (lf 96217938927759) (lf 927848735823216664) (lf 96217938927759) (lf 96217938927759)) (node (lf 8120639543) (lf 8043564128240474112028) (lf 8120639543) (lf 8120639543)) (node (lf 135804250415303) (lf 76973062258700) (lf 135804250415303) (lf 135804250415303)) (node (lf 140204713140443) (lf 7248314418) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 84022336846697872777953286) (lf 783720904101576748) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12819325103) (lf 8855419026968287068190) (lf 12819325103) (lf 12819325103)) (node (lf 1126021967399051474) (lf 7748542316153569624078) (lf 1126021967399051474) (lf 1126021967399051474)) (lf 3285391)) (node (node (lf 270367) (lf 981886984287633466) (lf 270367) (lf 270367)) (node (lf 50033081294923) (lf 108862456250394) (lf 50033081294923) (lf 50033081294923)) (node (lf 1777873) (lf 909817289648668698) (lf 1777873) (lf 1777873)) (lf 3309875))) (node (node (node (lf 109962438246537) (lf 3441021) (lf 109962438246537) (lf 109962438246537)) (node (lf 11879686313) (lf 8043483061248158040088) (lf 11879686313) (lf 11879686313)) (node (lf 14027432081) (lf 891787500258377736) (lf 14027432081) (lf 14027432081)) (node (lf 134706483601589) (lf 9224471005331995918372) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 82209907429036952849072140) (lf 837759151358033948) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 16711622809) (lf 9298077833243826683932) (lf 16711622809) (lf 16711622809)) (node (lf 9076770979996205891734) (lf 6051207674188580175886) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 68727732019261) (lf 1126010965704917060) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 10330573028833030774792) (lf 819750800632234030) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 401441) (lf 8043618184630142189620) (lf 401441) (lf 401441)) (node (lf 14832853197) (lf 1098960780235325462) (lf 14832853197) (lf 14832853197)) (lf 3375377)) (node (node (lf 3557072901) (lf 1117002669690388552) (lf 3557072901) (lf 3557072901)) (node (lf 51132458688525) (lf 13557309514) (lf 51132458688525) (lf 51132458688525)) (node (lf 958501) (lf 4563812378) (lf 958501) (lf 958501)) (lf 3424585))) (node (node (node (lf 1155085) (lf 783715955024183312) (lf 1155085) (lf 1155085)) (node (lf 64324987412517) (lf 9371657641756916432920) (lf 64324987412517) (lf 64324987412517)) (node (lf 1744981) (lf 9224047653772882788364) (lf 1744981) (lf 1744981)) (node (lf 140204444672215) (lf 16509747268) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 7674638256168252833928) (lf 810737553727979550) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 4094124085) (lf 9150341752166807830558) (lf 4094124085) (lf 4094124085)) (node (lf 16711885015) (lf 90169483231246) (lf 16711885015) (lf 16711885015)) (node (lf 69826975227999) (lf 9224471024023693590598) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 85232590831888008332066826) (lf 837768497676632116) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1663171) (lf 137449759055994) (lf 1663171) (lf 1663171)) (node (lf 8523604055) (lf 111060741341206) (lf 8523604055) (lf 8523604055)) (lf 3277083)) (node (node (lf 12416524425) (lf 981897979403911246) (lf 12416524425) (lf 12416524425)) (node (lf 1695823) (lf 945864784204152902) (lf 1695823) (lf 1695823)) (node (lf 68727060930637) (lf 1126008766681628698) (lf 68727060930637) (lf 68727060930637)) (lf 3293523)))) (node (node (node (node (lf 106663500726410) (lf 3211631) (lf 106663500726410) (lf 106663500726410)) (node (lf 846773498580074636) (lf 1117010366271782998) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 131405532717199) (lf 675614715459846152) (lf 131405532717199) (lf 131405532717199)) (node (lf 1144046262788374734) (lf 137449960325156) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 918828892453732493) (lf 756694357796782104) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 135802102669463) (lf 8043492070646436053020) (lf 135802102669463) (lf 135802102669463)) (node (lf 52232641470487) (lf 9395650572) (lf 52232641470487) (lf 52232641470487)) (node (lf 136905641107641) (lf 15972810860) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 116558702772370) (lf 810740302842593320) (lf 116558702772370) (lf 116558702772370)) (node (lf 1564735) (lf 9150422816960100646942) (lf 1564735) (lf 1564735)) (node (lf 67626072694811) (lf 909805195020877838) (lf 67626072694811) (lf 67626072694811)) (lf 1056895)) (node (node (lf 86441664369572614550798358) (lf 981884785264377910) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 1646665) (lf 1098966829294845966) (lf 1646665) (lf 1646665)) (node (lf 1056861) (lf 9002920917566147346454) (lf 1056861) (lf 1056861)) (lf 3260715))) (node (node (node (lf 22541129293829) (lf 3449251) (lf 22541129293829) (lf 22541129293829)) (node (lf 3288719377) (lf 6420151563962208682000) (lf 3288719377) (lf 3288719377)) (node (lf 5436448841) (lf 115457848393736) (lf 5436448841) (lf 5436448841)) (node (lf 16577880275) (lf 7748542328248197529636) (lf 16577880275) (lf 16577880275))) (node (node (lf 783713206245908618) (lf 981874339165716504) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 3825541145) (lf 7379535384781250838556) (lf 3825541145) (lf 3825541145)) (node (lf 135804653068499) (lf 8781541968785162420236) (lf 135804653068499) (lf 135804653068499)) (node (lf 139105067032763) (lf 909835981346619442) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 118208171548823) (lf 900814494413422636) (lf 118208171548823) (lf 118208171548823)) (node (lf 12819292319) (lf 7379535391378320605224) (lf 12819292319) (lf 12819292319)) (node (lf 1810525) (lf 1098956382189486094) (lf 1810525) (lf 1810525)) (lf 3350935)) (node (node (lf 1319071) (lf 1116994973108994106) (lf 1319071) (lf 1319071)) (node (lf 120410416455883) (lf 10805411866) (lf 120410416455883) (lf 120410416455883)) (node (lf 9445732885817342951584) (lf 1107975676205760538) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3359031))) (node (node (node (lf 1006739467) (lf 3359103) (lf 1006739467) (lf 1006739467)) (node (lf 16174686377) (lf 6641539518842936737816) (lf 16174686377) (lf 16174686377)) (node (lf 8855378520966094717072) (lf 1125974681821478920) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 139104664330421) (lf 14093533234) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 97316511015053) (lf 927831143905607708) (lf 97316511015053) (lf 97316511015053)) (node (lf 4228341811) (lf 8855419025868775440412) (lf 4228341811) (lf 4228341811)) (node (lf 5973401685) (lf 7453160223793056235534) (lf 5973401685) (lf 5973401685)) (node (lf 114852675792889672658419772) (lf 135247849947204) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 101715094462601) (lf 927837191689322542) (lf 101715094462601) (lf 101715094462601)) (node (lf 1564849) (lf 9371783759039157452854) (lf 1564849) (lf 1564849)) (node (lf 16980353237) (lf 738672805616582678) (lf 16980353237) (lf 16980353237)) (lf 3490065)) (node (node (lf 98967590576290) (lf 954875282128011340) (lf 98967590576290) (lf 98967590576290)) (node (lf 59928551661581) (lf 15973228654) (lf 59928551661581) (lf 59928551661581)) (node (lf 16174882985) (lf 134148203626522) (lf 16174882985) (lf 16174882985)) (lf 3244363))) (node (node (node (lf 24740957888517) (lf 878304191582781456) (lf 24740957888517) (lf 24740957888517)) (node (lf 11363716799950966136868) (lf 8043564126041450856472) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 12544308436063486623812) (lf 76970377560076) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 140204310192311) (lf 13288439878) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 5570224147) (lf 900809546275553310) (lf 5570224147) (lf 5570224147)) (node (lf 4094074925) (lf 8043555122140730982430) (lf 4094074925) (lf 4094074925)) (node (lf 14564368537) (lf 7453223274187839537166) (lf 14564368537) (lf 14564368537)) (node (lf 115457138711701987074490430) (lf 1126034055449444460) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 33537051025421) (lf 954862087988478004) (lf 33537051025421) (lf 33537051025421)) (node (lf 5704851525) (lf 725157614727577612) (lf 5704851525) (lf 5704851525)) (node (lf 8523603999) (lf 134150485868566) (lf 8523603999) (lf 8523603999)) (lf 3440925)) (node (node (lf 163831125213194) (lf 1117005970372755534) (lf 163831125213194) (lf 163831125213194)) (node (lf 61028197556239) (lf 1098993768604794962) (lf 61028197556239) (lf 61028197556239)) (node (lf 8389500973) (lf 115455969345562) (lf 8389500973) (lf 8389500973)) (lf 3424597)))) (node (node (node (node (lf 2483134469) (lf 3375473) (lf 2483134469) (lf 2483134469)) (node (lf 7449468943) (lf 1080983768276009050) (lf 7449468943) (lf 7449468943)) (node (lf 131406606491791) (lf 1098953083653931016) (lf 131406606491791) (lf 131406606491791)) (node (lf 1974385) (lf 1098968476816916516) (lf 1974385) (lf 1974385))) (node (node (lf 43433863553039) (lf 878297595049787416) (lf 43433863553039) (lf 43433863553039)) (node (lf 1107989974287310998) (lf 9371657643955939688476) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 65427317907527) (lf 135249326424076) (lf 65427317907527) (lf 65427317907527)) (node (lf 69827377979483) (lf 134156391448686) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 1237015) (lf 918826693899681832) (lf 1237015) (lf 1237015)) (node (lf 8523341883) (lf 7822320294045380313118) (lf 8523341883) (lf 8523341883)) (node (lf 121510733439179) (lf 945833992576860174) (lf 121510733439179) (lf 121510733439179)) (lf 2105599)) (node (node (lf 122606218043535) (lf 1135007172595253302) (lf 122606218043535) (lf 122606218043535)) (node (lf 14027399367) (lf 10067386390) (lf 14027399367) (lf 14027399367)) (node (lf 106390194915959185433296928) (lf 1125982378402873366) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3457325))) (node (node (node (lf 40134926016521) (lf 3219847) (lf 40134926016521) (lf 40134926016521)) (node (lf 7583703085) (lf 8043483056850111528976) (lf 7583703085) (lf 7583703085)) (node (lf 5436416017) (lf 135249057988616) (lf 5436416017) (lf 5436416017)) (node (lf 68727597867093) (lf 945846088949710884) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 927837191354310794) (lf 1144003925751349272) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 12416639145) (lf 7896044218846057807900) (lf 12416639145) (lf 12416639145)) (node (lf 135804116164759) (lf 1071933684510982156) (lf 135804116164759) (lf 135804116164759)) (node (lf 9372081034555501134042) (lf 111057922768946) (lf 9372081034555501134042) (lf 9372081034555501134042))) (node (node (lf 819742003801809042) (lf 963864889196724268) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 17114325151) (lf 9298140892434703007788) (lf 17114325151) (lf 17114325151)) (node (lf 6241869853) (lf 9224470993237368012814) (lf 6241869853) (lf 6241869853)) (lf 3514795)) (node (node (lf 1351843) (lf 918844288233209928) (lf 1351843) (lf 1351843)) (node (lf 8634058124478226456770) (lf 90170758561828) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 1990851) (lf 13288128538) (lf 1990851) (lf 1990851)) (lf 3440961))) (node (node (node (lf 122891) (lf 3473791) (lf 122891) (lf 122891)) (node (lf 1378133375436881971) (lf 7526983234382605828120) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 1522266157712302098) (lf 639588117464072204) (lf 1522266157712302098) (lf 1522266157712302098)) (node (lf 1135041812513849524) (lf 16509747250) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 114910844559503) (lf 981891931620196380) (lf 114910844559503) (lf 114910844559503)) (node (lf 8254873627) (lf 6346436652957855711262) (lf 8254873627) (lf 8254873627)) (node (lf 5973385289) (lf 738668406630465550) (lf 5973385289) (lf 5973385289)) (node (lf 139105067245789) (lf 1108019656671526980) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 14563877001) (lf 963877534318641198) (lf 14563877001) (lf 14563877001)) (node (lf 1548465) (lf 8043735281518988918842) (lf 1548465) (lf 1548465)) (node (lf 16980353181) (lf 738672809508896790) (lf 16980353181) (lf 16980353181)) (lf 3375385)) (node (node (lf 1333096279248805896) (lf 981896882039767116) (lf 1333096279248805896) (lf 1333096279248805896)) (node (lf 114912724082829) (lf 10805084210) (lf 114912724082829) (lf 114912724082829)) (node (lf 16107765928) (lf 115454224400410) (lf 16107765928) (lf 16107765928)) (lf 3391821))) (node (node (node (lf 95117487743115) (lf 927848735286345744) (lf 95117487743115) (lf 95117487743115)) (node (lf 12685058213) (lf 9372062965723380514840) (lf 12685058213) (lf 12685058213)) (node (lf 14564368595) (lf 1098955282677186572) (lf 14564368595) (lf 14564368595)) (node (lf 1144050111280234678) (lf 137452242026566) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 1237139) (lf 927848736225869854) (lf 1237139) (lf 1237139)) (node (lf 8389107757) (lf 7600842271570151194654) (lf 8389107757) (lf 8389107757)) (node (lf 1794139) (lf 9529868302) (lf 1794139) (lf 1794139)) (lf 140204578824415)) (node (node (lf 85837127663781805736280076) (lf 1080962877555081268) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 5704818693) (lf 88520081686540) (lf 5704818693) (lf 5704818693)) (node (lf 14967070879) (lf 909809593067388950) (lf 14967070879) (lf 14967070879)) (lf 3359007)) (node (node (lf 3020201997) (lf 963886879429279828) (lf 3020201997) (lf 3020201997)) (node (lf 100949364644900102929432590) (lf 1126035157578367094) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 69826572574799) (lf 137447141638170) (lf 69826572574799) (lf 69826572574799)) (lf 3473751))))))
set_option maxRecDepth 524288 in
private def p33831 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x190415a82770f661ce43de8351063e0c940b6812f0ed629ce41f875a834700c401a811f013206dc0d18f5b14e5165e72185151c7909c617782a904b60d442cb82708b6321343d9421d823e02640dd8f5309aa168c2d485b109ee13ec27e84f1034a2b9c5908b1f164a2a3438d810d1606190c15a821d053e15042a18b1d164e0c541b5818b062e023457982f704ee0d442cbc7b3109a1ef214fc71b08f61fd439c880b1066167c2508686843b093c1248af315fa0bdc13b87b30e721ef410e8350820f063c08f8035006e03140da80990032006c14f869d020e0a9c1aa835d1eaa29f452882c5057e295c52c859705ce3d8a53ec35d06aa0b2c53e82e715c9041e083801d14f3006464c476d88be193e0b987eb08cb20b43b64107806200d408f864f031e00e400d8019003a06d40638037053e041c53c83530d3a0ba42324a79806200d432781751eca29e4181846494f31a7453c4bbf97822efc1b54f65806a00dc52880c1003a006c7b28115001a023c1278bc1177e38641b582dd060a296a7b2c8930d3a075c1058a7985ce119616f8a5a820f047c7a9810709f611941a9869d05d20b7c58546b38b8a18c424544918bae29a214fc019003a0a7c64c446582ea047c7a98f6509aa13dc27d84fd09e22bcc5908b1f164a0bf42a2871b03021dd43bb87390e76202c3fb849108e50a7e0c7811f007200d401b80c5036a026400e8019003600c414f84650d65165e17c85968d6703040ba800d0122023c0da80990c9e29e40838a5114ba0d6c1ab8353002a004c0ba81011ed63d0c52b86b314e2296a7b5cf430896047427985550916176432d85c50dce179c1f141079ea6041c08284fb05f22c0a53cca7114f13d0e0e8820e820f3d4c082810709f613f45818b1f164a0ad42a28643030209dc3bb8a77906e1ed23eac6350b89193e04c81b714ee068a14fc18f023e00d401b80c5036a026400c801b053e1196153835506ba3d541708f6305e629f452882c5057e295c2cb8a58853f1f540ba818f023e00e401a80370182026400e801b00620a7c1ac846514ee29443278a5c8d670be41a9831705d20cb43598a5914da0aa47a1464f822e045432784f31ee6025c2aa848b0c7239c253bca7302ce29da232c1751ea6168c2d485af09ee13ec0d2811b15ce3dac0e88f730c6238b214fc175023e3d547b78a5114ba045c08a864f09e63dcc04b8555091618dc31c84650bb20a7c7708a6514d6199c52c4f7383a23dc618582869edf05d47a98f650b5216bc7b5c097011e01ac1f147d582ea063c08f8035006e03140da80990032006c3ea835506ba3d541708f6314fa29447b3c2c5022929f617982a7058e0b2c1608ae115c6165e12d83190b2e09c23eac7d502ea063c08f8039006a00dc0608099003a006c0188f6b012e023c008806b14fa0d4c7b38117022a0a1c2428e191c46389416c851514e6296c397832f013e2bf27b3c35906ae047c7a985a309f606940f88ae694fb05d47aa8f671eaa05d47a984f709f6046c53e81671ec20c0c5854f6b81323dac7b6c35306ae083a7b5cf551eca0454528830b1ed3093c1074f6583763d4c2d884f709f6046c5738f5f8616093c1b54a799eaa3d841828f648fab05d401c8035003a00c43ea8f5f02ea0304047806b0022025c0ba8a7114f129f60888f5309e211a42d185a909f614b45914a7786b202640d2833b0b4615fc2c48f5314ee027c53e4f55836e068a53cc11f1eaa09fc0c780991ec229cc08f8f5514f23d9e08b8a5d0aaa112c1f14a7982223d4c27884690b4616a427d852d16422c7c591845b1ccd29ce1ac8099034a0cc419d85a30b123d4c53c809f14e53d861708f6103463d9652d816116153d8e57282cb14b53d860db81bb14b53d7e0df8279022a0b2c0ea4f5d8ab61ba23eac1750062026401b80350072047c0c7820b0faa3d6e00e8a709d633abc2e38eb094e30b6472847d58faa29c41aa836504f2068c08a82cb15c91f5617087d506aa3d540e88ae702c2294259bc32d05c129c67aa81d114e2058459b4f55822a3d5408d4f598bc6171257ecafd02c229527abc8190f2d3d5627b8f529e230ec478881f682c306ec27d81609ea706ec0b047d5836e0cc40d147498e9220fc3ea4f5187661f5e3eb87ea9e9f201c4224f4d8fd211827a5c3011e851bde416874a892f1c5c2b786f68923125c248859e9e931be433f438f86da0e3a7a3c7170ae61bda7a2c7170ded3d0e38c854b06a206043de8f41909a1dd279fc71d0c460d4441288270f811cbe002800302e61dbc39787d907693cf63f58841905a21023fcc8590ff13cee40f87e590b21f9279ccf111e253cde14281d68b2f1ecc3da87390e761ef43bb83510b2e06023aec8190eb91f2e40387ca9e6b0ed4799cf1103f13cc60a884d08e6f1cdc3cd47338f321cc600587330e613cbe1da8f111e013cb641f87489e5711841c587e98f9220fc3f447d7905a1f5a794c2631e3a117a793c8070fdd3c9640c87ec9e4703fc00b4f2185c21b0278fc46104ca3c763f788070f5d3c6e13782629e3320643d64f1780161f5c78ac82d0e553c4e03383b29e231e64787c8070fb53c3603283b49e170fcc784c3b51e0f0e2c77e87d49e0b01a406a80ba9e0701a400b4f0180c607e277fc79903f13bf641f87c88f2b20b43ca4efb897a11b277cc0fb08c1) (ReplayFast.packedGroup 6 0x752536c07f002d29ae5e585c917a507560df81d494d3044c32c4a658b3e1a2c040880c8eb31d043ac48258e7a20923e8c839104e1f42531c7cf106e208a3c8c7410f212986035801694bf0914220862494bb20cc425c84d1095296631f84e10a861a2c23a87f510651ed63da8837109d295e3a0876894ab07442ee4a5385b6294607e8f1e912b11843f6c00b0fda206439648578f2a1faa41ac4bd0f412046289845e8fc71c7c2c385b68fbf154c0c547bd8f7a0bd41788aaa8f7b2a9417f8ac68f6702043df47a186da0e523cec44b0755020e2cf808310191dd62cf885708f51d6e2cf875b0de51dae2cf8f450eb72bcc404429183720a423a1c37109950a462a982908e770cd4394473986a2020c3df47298492089a38ac1b9060e0cb41b5449182de14b223cc36308e70d5411343dd813e027452a43d98c6217121b3c24704250d6e2aa83e286930c0c170429f8f920e22148c57b0b6d09c61478c96843b298404d8a74834b1ef41a84035806a068e00e8dbc82df119c23486390a6105b65818350826306fc0f8412f836e0692085c36d002d042631a8678820f1c5c38d8a7e818f0b6c13240c58e822052041c68901031cec41a40378b3e1dd4426880a806b06d406380c5006e00d40c781070106026408f83551eaa04bc52882cd14d60004002800300360b1452b82bf14b21c6c085816d0ed61ca43ad813109b6292c1b3835d054e0204084863b0c8619045318a6d0ab21ba2085c31904e102060da80c7018a00dc01a818f020e020c04c811f06aa3d540978a51059a29ac1628a5714960d941ae82a7003a0014001800105ee0bec1778a5314da05b4046855f0ed6297c0c5872901021d6c09884db0216298c3218541053d042e44988950216005a097c35d054e007400d80050006000416382cb05820b3c5408ae315c22bbc0878aeb0c86138408482f705de2b7c0b6808d0ed62ba439485410eb60a7c09841098e3609dc3d987390f7a20cc1a882910d0d020e097871506a6063c01a80310036006400e81b5018e031401b8039020e08740d18a4b03722974528811314c605bc529808314be0d2417f810914da157c0c5434987ba1242084c0c1010600c400d8019003a00d401c81b5018e031401b818f020e08740d18a4b14a21c54097816f012601ac0c2811314c6297c2a08a53023e0014001800106920bc417f8a5b02da29b4199832f0ed629bc57e8729013e1d6c53081310ade11cc533857b0d6e14c2041c18f006a00c400d801d036a031c06280370072041c10e81a314961c541a9812f021206e44498895010505be084818f112622540e887a1190d02360dc855d011a062a097c0310036006400e81b5018e031401b80350072063c083821d0346297408f871514ae1e7457e809f14c20d6c1a98a4b03722944060812f14a60bdc2eb8a69163e2b9c0c585590aba298c1ee8a5e825f1c541a9818f006a00c400d8019003a06d406380c5006e00e4083821d0346292c0dc87e314c604bc0c585370aa615742af8a6714be29b43a187190c921f7c35186d9109e214439d873d0fee1f8423c851507b104be0c78035034600c400d801d036a031c06280370072041c10e87e314c6297408f87150f3a2bf404f8a61088a0d6c52581b9000a000c0008185011a297c2a087430fbe0b4c4088a6f06821c5c144812f0eb61ca43b5816f0ad211cc53284ed0b0216da239c4d708b6167c239885790161fd642687f4902311141ad83170672161c52c85b704e213e438d8a6a8fbf0c5c00280030002296c0b6832d06661dac52c8a6f0e520aa438b875b06a204c43e184d70ade1cfe39f88110b3d1e76197879d14b51d0e2a08715062e068c018801b003200740da80c7018a00dc01a8039031e041c10e811f000a000c000834905de296c0b6832d06660cbc3b58a5914de2bf4394809f0eb604c426b856f0cd2167c404880b0e861ce442b87df0de60f6428c872e8fc71c541a9818f006a00c400d801d036a031c06280370072041c10e81a3149606e444988950ab2042c0c587a18102005a3cec317066a0cf452c8a6f0e2e09c238ac18f006a00c400d8019003a06d406380c5006e00e4083821d0346292c38a830d037229444498895013204240898a630f42294c3ce836b04ae29a43f183dd14be020e2ae808303150f762a085f307b9020e04180169643168c21147e3806200d401c811f006e2944525830d003600743d08a5305e23d823cec7210e461c945368a6b14d2150c17f863f09c217c423d82070fee20dc3ce47a1861a093c0e88bbe8e2b063c01a80310036006400e81b5018e031401b8039020e08740d1889314961c54188818303ae321a1eec20707ba1e8440987e28e2b06d40628035031e041c018801b003200740638037007208740d18a570e2a292c0dc8a5d14a2047c060836b049e095c1248a5314d22bf417b871d013e298458f8ae7031614dc2ac855d0abe298c52f8a6d0c9217ec10386dd0f3e209c4284ae7837206145734b1f8e3a0bdc00280030002158c2c3858114de29941948601163a04bc3ad87290ed607cc0b64b1d855219a41a88f4516071eec579c85910ad2b9e2228a570b6e135427684f909e62994535811914c60ad400681010c860a7c049853914ce29f61db852c8e2b006c002800300021c5438f87210e4629bc5368a6b05f6)) (q (ReplayFast.packedGroup 6 0x1e540fb4fdd83ee0a96215826285430a941aa82a09fb70c441074fd98202120c2354fd78bbe176c166869a9fab083c4754fd38a42149c2db4fd194e236f27e7c63908d93f3606b808e9f9709f432e4fc98b9636b27e3c26704c13f16226862c9f8703f46d54fc1888e18b23ebc7d708bd3efe18a86c69ecb14547b2474d8e9a1e627c2c7ed08b917b603385ec8d8b172471445ed87623e143ee85ed0e6e07d2361c6c50b721b0a7dec78706a13eee3f3880a9f7313bc34d4fb7804a30c27dac5cb1f6717247034fb18a2a36f27d7c023003630c27d6c29d058205027d5c0d5009d3c1e01683f51e0e0ec27d4c0250e613e9e41286229f4b18c42f186c90d8e1c04370836a9f4713f408c4f879066212c36c40c3818601ea7bec02f0711356e24c849d1ab53de61da8f6f891a0fbc3d04f6b8a2a0e441c983ef091a3d961da87d714b13c4e28a8a590fae3c4a7afc0270e613d2e31886df0d8d3c7e01280c300321cac3a2807a94bb03f40338a5c966b0b6458ec26303ee099c0fd81d695d3178c1b68ae28e4f1cfc430429f853e1c9a42cc02d10b12b8e0df83d894bb145416c83b504ca1ec43ee4a598a2a3be242cc3f50715213602280ec906f153c297482d864a2c72413c71914b91d560d98754903306c457140378a7e00da0b7c37102dd0f7638c8a58843b0f7410e481583623d2a409c4e31e3d203e38d8b34873710dc1cd480d83663daa403c7191ef11f1e38e8ae88f730b147af468b8e361a2a344c71b0d1105fe0d8817e82fb06c40be417b836205ea379c7170de51bd638b86f48de31c5c37840cb836a032a066c1b501991a1e38d86868daf1c6436b40d3836a034a067c1b5019d189638e8624829f06cc0a7414b8366052a0a6c1b302991b6638c86d88dbb1c6436e46d58e321b5236dc7190db5188638e86208f4f1f1c3d3477d8f8e1df23c3c8130f0d002e3dc800a8f631ee43d84771900e1dc23a3c8070e8d1f9e41387e68fc3209c3f047a5904e1e923cfc8270f3d1ff641b87fc8fef20dc3fb47cf906e1f3a402c84d1009200e42c88028edf20643b74745905a1d122cfc8150b3d202e407859e901320342cf47c39016167a3e0c8090b3d0d463e183508e6b1f041a8400b8e6a002a393c7270015065e0d78196833306bc0cc40d1836a03420cdc1af03353d760de8f869c8706f47be4ae185f63d9252fc1b51c851f7e29f8f6e8f3b1c7452f472586e22b82391c4f30f391c860dc87de8e3f1c847ae40ef837a03ba074c1bd01d1039e0de80e681db06f407640eb837a03aa0c5c1b903150f0e1b783c2835706dc0d541a7836e069a316c7250c5911a61b8846888cf0dc4233439386da0e4a1c8c36d072111ae1b8846a88db0dc423643bf86de0efa1e3c36f078d0f061b783c0878b0dbc1e246e98e421ba2389c71f0e251a6e391869a83a706fc0e941d7837e075a0d4c1b703511c4638f87108e1f1c7c387470d8e3e1c32385c71f0e151b9e39086e68dcb1c8437246e38e421b8a7c0c1bd1f010236188808c8f1b20dc3c647c584ca10ac0fb40c586a2167c06287c48f771eec1a84f5786a21f1c3e247ad84ca07e4215cf570f590e561b6841d072910961da87d708c108be21585a5084908ae1158357045d1d2e02e874a8f4721643d14fa181fa11727a7c6390b893c260168f088fb71aac7a787da8e5b1cb40054f9f8186029a7cec51708bd3e6e28b84608e9b201c3a64f998a2e3be2395c72b00151ffe3f388270ffd210e40c88429f2f0e2c77e87929f2b3c5c1da4f938dda1aaa7c8c0651f1f14641da4f2f80ce3cba7c6c49b005e20fa79ec6ab1e7a11823f7c8070fde11823cdc79b0d561ee4423483f87161f2600587c9107e1c9a14fc83f053d18263768608902f20fc40b4f8b87de0ed2788c0671e213ce61e882031e712cfe59e86a1167d3ce679c81f69f13027404f8b009e2b03ec22f474b81e6063c01580a900163c543a54f1f83620adc0a747699e3e1da2325c64b0b893e1e12880ea9f0b181c1d88f0f10353e0e2c184c89f03115412c80ec9eff112c2a785b68c471c743114f7d88a603aa7bdc7210592194c34d4f7986021b6a7bbc5a10b4a0fa27bac4ed0b0211142db4f738ba617540274aab8b3e2aac0cd439b89be0dcc1cd4f6f83620bcc0b3817c9ed71374091814a830306c417e807103013d9638c85430c921b727b1c63306e20404242846a8eab0aec274859f0eaa052a7b0c2b903c13d6e0f5804e9e3f1f1c3e94efb90521d5e40987569c87091422080ce95c7152c5718add0db92da625e8140966b06cc15d84e902962bac3454add90a61dee409877a959318bc2e24a9f966a2b74564816b153d2cd659a8b1b02ca2da23c4c36d020618cc77d47418e821e2259ac16702c62cd264bc2df03ed2976180854b0db229743434bd386022f062a58bbf83620602593c2b5036213a40a54b258366152c571478f904e1e3a3dfc351029a1efc3b1c8370ec52c7e3df83508f671ecc1a84b038366053c0698afd8ec620dc3a947b790b21eda01bc1b102ca15ac01b817e95df01bc1f64aeb90761d9e409876695d308e43124ae780da005a571c30103012b86080846895bf167c067873d101d2aae3bf88088eab1d8c41b880c8e7b1cf43aa4aa5903e1dfe42c877e8f6b117478e826084eb1ed413a4a7f82a203fc0a14a6f83d6) (ReplayFast.packedGroup 6 0x12745284bf98b9a17245fc4be597ca17345ef50f9837a06dc05c4bf797ee17345f350f7837a06dc87ac41101712f162e885c9178943ce03190f1975a2ede2e48bb696d306dc0dd810316d143be346865a97eb17245fa4bc38ba22f0a876c17d032e1dfc3b950eb8ec62c7a874c57706560662873c3010db141a62a6857920d143961d28390842b012c02884531eb90846108835f0429438e01683f5107d4386028804b09da114c1b550df848a110431150dd86da0dbc307844708412bf619d858b0c221c4a269c2bb09d2053457e80d0899f134c2d184cea1b70dc41b6836f0b02108c2d784c8a1b30dc41b690d789da132286ac09b064e066a869c36d06de111421150d18876150440450cf86de43362ad83e2a1970aec34350c98b1606aa7cec0fb1f39082e27984eb07250826104820b05d5431e19c85830cee1c4a862c06d08220f0a861c5e5082e0f0a760c49b08b93ae622985de9d6f114c0764d159a2a3ae41fb83f91d6d3ae676083f51d71430619f858b0351360e2a886e69a2f19046c14d159a3634541f98d16a0630cf481850bf8d861b2431886e8a17b161c85dc3390e1d42e61c887a1215315e485450b78b0a3ec285ad03d0db1079e0f381d4a167074c18581d487d7110c21343e787d616ac1f350b18b0e1c42818c587206142be2bd858108d942b62958fcea157096431650a989da3dd2853c3f70769429619b813d0b0a06aa851c5890b161872850c24f060a0baa84fc38d084542763f8845ca137017c0054bbd8ba22ef284cc585025d425e27590958b020daa849c6f90cf1424629583c4a11f19cc7f350818be24202846c4eb08c61332812c5e307b1166e2ca85990b361a8418f9024a117040c25f863708d142263c881daa10f0c6415481a4a10b152c03c85fb02fe2b7436d5083856a19043435081847e188283fc583067219dc387507d837e005a83dc25901dd41e627684fb02851836306862ca0ef18b483ac6e70bc641ce1ec86e89fe7060c08a464d8c9a0c3c2e285e30dcd344e2a7855508d529ae5358d129fa729ac7f94fa594d63e927bfca6b1fa53dd65358f7e8f7329ac7ba429194d60a4238aca6b0f7116de535871486d729ac2db42eb94d60daa174c2e906a60baa838c4ff07de0f1a837d051166541b60b28ac695cf0dbc5734b4996922d2c34f8b4694ab2954107506ba072188a3adc57706561d6a788c32b0de92cee57986f4954f2cec553816315e92bde1018f1095e32a0c57b816715e141a6231852ca0cf16f42e08f20a0cb035402650638ef605f2830c17f14be417e39e8778a0bb0aec274868920b7188c4128838a0b321043ca81f70bf61aa282bc2df03f141563118efb01a1414e263829ca0a32d9c0b18adaa09f12f42364f2f8a320b7c797504d8a2a117a3a6c2b90d15029e02f80a681531d34054504b96222c1c0928a5aa09300f458150478da603127b5c0651ed541160348212a08718d42665041832e1d042cf4f3380ce3ccc1d84f3580ce3cd2794c0fd1e511e6e3cd81f8a07f25ac2ff8964a07b212c3e1503b8f3a3bec52f43b180ce0ec27efcfdf0fd5030e02b80c29e3f015c78f43bb8776005a81cc82510bd40de3f3885ea06b016c0fa503380b60b6c3e250318c2a1c4a1a5c1b51016202439e876301a20d2c0a7502f83160c3408c501d8ab20c1c0c550078a9a14c27fcc31104253f46126862c9f630cec0d445f989e613ac1c745eb8f920e1a09dc5c91cce29c42e4813b0bd60fcc2fc8e629e270cd45e5c2c1053917e6538813b0bd60fbc3d0848d0bf11fbe12580ee8bf30db453885eb204e17247da8f1300ce17e41d78ff903ea03c43f78798827729c42e480670276398c24c83f3200d04ee53890270b9208647da80670cc20db45e58fb107de1e841c8848d074604ec789cf131b7904ee68083d11ff2407409d4bcb94e217248138d010b8e39b43188bc91796019c3ec8f191e4a36f428a80fb14b23dac22f848d073e0e8c23787a1083616dc36f865f04ce3f441318e5080f7030403d4fb18b923ec41da502d87e60ec2815c1d303aa07ec1338fdca053161c210502787ee087c2f550258db2212c0d24fc785123f1a800c1eb074a2cd40e9839104a63f02538ca712001408e19882e094e329c431c83711f6a06fc7ac5021837e171280fc28f01ea099280ecc9900d2340280dc3ef106940660d380be970b0a140ea4b83970a2e0c1b54bb5976a2ecc1b5501787fe3cec31150158c5a1772689cd1317be08941b550138c62404632b86c69e6f06fc79b500f8e6607d2806c5ad0b6a06e40de83e30121402e1e883cb193129c65388ffea013094c3164fff8b92399a538cfff093217240338dbd14b23c4c3f585f90f2a29c40fb50079eca36f27ffc5c91ffe398a802c6d30a7a03127ffcfff200104ee05f858502761332801c1eb074a3eaa800c5c91cd53ffe7da8ae91ffb17247fdc5c71cd909ee0b686f483d307a413d81d49ff306fc1e883cb19323c0c6804b3583d60e942ef481d81f22cd2303c3b10be6181a2f6c01d184117ae03385ed0bd617e430381f50e6e20727fbcc1d05b230ba7f9c4bd106a0e4c2228ff29feb0074013872a9fe70e4c7e783a31fa53fc678c872c9fdf03cc0054fed8d7e3fae18486e89fd30c3c3744fe785861a6a7f2c0931fb73f6c0484fe3880e3f861cf83909fbf))) (q (q (ReplayFast.packedGroup 6 0x2c2452d8b3116060adc120803b036e06e41b0836900de01c4578814f042e1d940e0878f1ec11b4615b86d08c7b06f40db8a47035a16d41b4862d0c1e237c59480bd160210d47c4831b16da447a306ca4f056e06f40db8163148e0bcc0d68717063e1b421a1c1b70526058c48381bd148e242452780c9035a06e41b085ad0c7a18341a182ad05760acc5848b31160a1754597844114b62a7c37786610ce62cb42b786f310c21cfc5338aa38ca61ba2377c1b70372058c484890714b62a7c0de8a4708820bcc2d981ad1ef63f9c5338b330d8618ec5ff86d910a2214c412873f0dde437a52dc5b30b4e0d6433891171fcd18361498163036e241c48480c90372183418d8319063e2c045848a9f11be2cbc52d8b3322422a8c554c36506b20a72551c6f9152f17a45fd4a5b86c216b43738a558a221ba246fc5b506d21844316460d8526058c31e81bd036e291c06481ad03720d842da85ad06d2237c11b824516022cbc306862d0bae17f4309861116462ca454f90bf087e15cc37386f514ce1c9a46fc29302c618f40de81b7148e0bcc52781ad163e1d8c4008b2311be17645984a3f8db22cca46fc29302c606dc52781bd148e06b431e82f3163e1d8c4008b230bae2cbc7ab8855107a0d842d688df0dd218ec34548df85260bcc0b180c9036e06e41b0836914ce2ccc40386d90c8217c45828f4315e1200601e814e8c7b06dc38e871b165e1754598429383720d842d681bb05262b6c374863d023b194c328811c8da300ec12090eb029d18f60dc829315b6293c56c82bb09d206e456c871b0b5a0d8437386e90c7606dc54b831d037a28fc46f88dd035a16d41b490250d1618b441e8ad7048a3d5c17882ef1552295455845118b4e0d643568ac9222d0a4e0db81b9152e0c740de8a3f149e16d436582f505262b6415d84e90a221b0c31e823d046e09145548aaf15ae1844804463d8d961b0c27482bb0e3206e42d985a7035a16b41ac8f57107a1a2434586610c7618fc3898ad30bc61b1c31c848a8a2306e40db80c90b4e0d645fd85110e1e2a7c0db81b9152e15dc38c81bd147e06b431e8ad7048a11047ab80c5107a1b44345463d836e06e454b85770e3206f451f81ad0b6a0da431685fd0dea2174430886301023d5c34582370da22abc39f8613086a2b42288c719037206f451f80c9036e06b42da86610d1220c441e8af31eae08f411b824515522abc56b90090c2217f43788a9e85271b2c52782930d8603240dc81bd147e14245ba803d00762b2c2ec8aa28a1306f40dd85090bb2012a284c1bd037601321a5c05300762dd2149c6cb0b66169c1b2835905261c4c387869b0bc618c4363429385ea1c640db81b9152e0c740de8a3f149e03240d685b506d206ec33086710cde2ad40a28121055a2e9c37c862d15ae091416c87bb0f6e0a4a064c5a706b21a741a5870f0c7a19c433780c905be06dc0dd81450b5a0d8434e86e716262d9c5b08b53025a2e8c366868d1749032634e85a706b21c3c33087110b5a0d8437381b7035a06ec28485170a222d24526906d0e3203240b28a5b20962c4426e86cf90121ff425240c98e3206dc0dd8145037a06b40dc8a8b147a2acc55f8121055a0c8c26e84a5174620043fc86cf14ae1eec3e080c902992d260db81b9223918f61a585ad06c21a7437381b7037218f45a4911d82d6059c3518a9c96931a742d383590e1e198438881bd03722b145a48a5b02ca28f422084351586183c55d4b4996922932837c1bd036e290c1228b14958b06dc0dc8b1702ca2b12836c1b7037241b252dc1bd036e290c2208435162a183c5874a4d836e06e40dd8a4d02ca296a5a4c5110a122cfe0d680828c7b1a742d3835906961c3c33087110b5a0d8437382df0c79299e0b1854b1665293e0db81b90376299c0b18a4e81071c6c15d84e9010518f62fe81bd036e06b40dc81bb162629245b38ac114f62d9438c854b057613a434488391076209486f8b630c1e2d742ba84350e7d0d2e2d683610d3a1b9c0de81b7037216d40dd8a9f0e2e41bc88e8b1314922d9c5608a7b0aee152c891863d047a09141208237167e2d8c59c8b49201217542eb861316ca2d6c5ae84e9007a10fc04e834a8c7b06e456085ad06c21a743738b670a960c040db8b130aee0cac0dd8a7b037a292438b81ad224a3d5c41e912716c618f45b285d316b610fc27380c48c7b16b41b0869d0dce2d9c0dd8a7b09d218f43455127835a3d5c41581bd21be2922892c1b7162615dc0dd8a7b037a292438b81ad056e0aec59c8b650baa2d8c22085d90c462d6c41484e70e7d448e2d683610d3a1b9c0db81b9153e41bc88e85b506d217f43168b630c022d24890c36906b208a288fc0d10e7a1cd27dec121055a3ef40cd506f836e06e435286a120dd44760db81b90d3e41b68368b189f1f019416e85191f1e1bb43ed511b84160daa7a5c54f1e9544662bc84caa22f1c3c8128712a22b04f42c281a6a22713642b6859ea2230144076510f81fa2252886c06300153d960328f649f370e4c22287a0815302a40fc464f9f36145c327510b878a110c1e34f3980b63ce2884c7dd0769441e1088938a20b162c38751038b7211b284bc4430c72344c31c8fcf212e11aa880c5e5078d43fe0de81b90121414e1b281b706b206ec09f9053028143f637c861697432e842e48ba2a1f7) (ReplayFast.packedGroup 6 0x2a2c29f81ad032a1cfc41481a50a132c5483786228697295c0a743438cea171215bc7130e2219d415b85e70b890ade2d385b5084212ec5f84195817a06dc0bb8567161e06942b28b11149a047456284e9057623cc0de8a4311ea169c1b085b50b5a0d640ca87130e22198433a868910761664585838d2052179c56486e90d8d065605e81b7162a05dc0dc8a8b0a7e23cc0de8a4311ea03242fe817921be41b441488210ef6212c40385ef032a2c320d2c5b506d2183c316411d85f206dc05e88f311ea05dc0dc81a5056e04742b2856916221b4454f42f9836e02f447988f5019206e41b085ad0e2e1c645b78a9f14aa2c6215bc1b7017a23cc0dc88f502ee293426e84e716222c2c3688a9f0526174c83781b7162a06940de8a4306d20d642ec8ae50076034c3ab88290c4617f4300822915f50a4e0db81bd148606e454585b50b5a01bc03983ed161906960db81bd1486110421f8b150ba62c2a08ec177036e06e405e8a8b0a7e06f45218a4d035a1cfc3e1859f10a63d0452b811d162a17542e98ae516160adc400411d82ee06dc0dc80bd151614fc52680c906c216d42d6811d0c761ba483688070bde2c345778b24832b06dc0dc8a8b060206540378bc0832b16d42d683ec823b06dc0dc8a8b06c216b40dd90e71632047437440bd82ee06e41b085ad0376065437480bd023a2b1205ec1b902ee05940d2856b036e02f454f87170b5a0d840ca86e90c761b9c85f85e7149a0aec27481bd037228f45618441035a16d42d6868b10761cfc29d83e3157106560de81b902ee059451e81a51586110412281b7017a2a7c38b81950ad6293406481ad20da1b0c29e8bfb05262b1415d84e9018a1cfc369883b0d150a4e0de81b9147a14245ba803d00762adc2ec8aa083c341ac37a41a5836e06e405e8a9f0e2e06540de817702ca28f446888cf0ad6293406485b506d206ec31685fd02f21bd483686c310ba2184431853d17f602040d28ac50baa174c1a58aa0834b06f40dc8a3d035a0aec274868b0e7e1b4c21a8f57157608dc3098aac817b06540de81b902ee059451e88d1119e15ac06485b306ca06dc0d685b506d20694561862d11be183c3058179155a2aec05e81e120da08dc04d8435172a2e6c38c86f9204a2e6434d8b97158a1a0c3429046834b06e40bb816511a2233c52680c90b66169c1b281b706b206ec14981a5158a296c3688ab3028a04845d386f90c7906962fe81bd0372059451e8441048a1c742b58a4d035a13a40d281b911a2233c29e8179158d0a4e0bb8165037206542d383590e261c443308293158a0be429e8ac70d5a078217cc177149a06f40dc8165147a11042b58b3e8527169c1ac8713037a06e40b28a3d0882091438e88d1119e15ac52681b7035a0d842d681bb14b61b445598145157e04841568ba309ba1a343748ba5200a41b20f0c1b911a2233c1b085ad0a7a14e45638abd0c961ba20d2c73f1052188a0cac1b902ee059406481b706560c9c1918a9f155a2acc8908bdd0df22aa20bbc1b703720a4c589817716c606541958327153e237c5a3419583720a4c56081b7162626c44d785b506d205dc5b1862d02f24144180854b0bfa06ec53d81a516ca13a415d81e1037a292406481ad032a2a7c2bb86f510c2218c39f8f57086a08dc5ae8613168d06562da83690c5a06f452481b7162606b446f860f168e2d7411b8575086a03120c9c5771e2106467c3868a82f30d842d6907482ef06ec1498a7b034a2d9427482bb03c206e456081bd149206dc58981ad06c216b41b482450882064482886e70dd2064c0bc82f905fa05dc5a78b3d160600ec7a18b38832726bc4d881b7162606e41958511153d05e60c98441048a03141a881790eae1d9c52f818f0295064e12281928323091427482bb060206440c9c1950326085e1a8876702950646180854b0882091427482bb018a06443aa41a583c20a4c4d789b1037629ec0dc8ac1037a29240db8b13019216cc1b281ad06c216b437781a5056e0ab41598b3916a62d3c2ea8a5b16c62a7c2208577042e1ba434d85d920a219845ad854b09ce1d6a10bc1bb14f606e456081b7162606b431d86550ca62d7c828854509c642d20f0c293135e26c40db8b13019206e41b085ad0e2e1c645b78a9f20a21ab483941a585261e3c3778343037629ec0dc8ac1037a29240db8b13019206b41b085ad06d20d440d28b1f0eae1d9c2cc884b0f1a2d6c3068b390076204c5af858f0dd241442e9854b100e07845b181c1088217c40698b3d00de085a306c2930f1e1bbc1a1860c8f1f26bc4d881b7162606e41958323153e296c5a946ef83720a4c56081b716260d842d682f906022d3c55190508c1b06ec53d81bd149206b41a885990bb22d6a2ccc76709ce20022c7c63b0ca241442a586d8868706f45248241048a2ce42ea8b62852703240de81b7035a06e4527829302c60bcc4848a47120e0d0c2c785990b2a138c26e84e709d22cac5968b23166218343688a9f0dde1e3c7ab8241048a2bb42eb8b2e8f1f06dc15b85d915d91bbe2d98365036e218c42a86f30cc21a6c31d8651147d1b462d985a706ca0d64337863da22e1a6a306c1b7120e24240dc8319063e2c2452d8a9e868706dc1498163120e06f4523890905e6293c0d681b906862bb401d8241056e183454f863d165e1c7422086d10632)) (q (ReplayFast.packedGroup 6 0x12b4234438b871641c42304a8b8a561bbc84b83c695130e941c94a8780c60b647f88f1a950b0b7428b8a5095030f841b54a7b8a5e014a533c2dd0a2e3ca2532cf5302c2296e278838e94af09341134a55881e4392527c0f7005e126c886909c8fdb1fb422f4a4d8556422240ec0631039292e0d98fbc905b1c5c41643b989c60ee21a5c1b3069503160d980c49493018487140a980be02a23adc1af0eb5144618c8510948f10c48894a3f836a4342327c0fb0c9d28f6177908691bf018478348d180a63e9240cc301103114d612285348a1f08e428748c3837e441a061c0190185204e2f187d4900f0bfc84243e989d20fa2116c441045920062a590e68f7f178c87e479d89d2432a3c7c06d21e91d56081904e8e7315e484646ef8bce4242369c6351e911b4631a90928d5b152c4034685866e4452341c06d21ed19d62c390dc8cdb0cfc882464d867e4322325c4ef211d18f622a907a8c1b13fc246846c8b370d5c1b1829a8a6b11040678efb045914ce29a85a10a65166627286888b1f091c11345678472188a288c2ef05521cd2287c6030c4514360a682950f6e1d7a284c57d0e210fa615d86888773053c23d87f50ec10d2e27482bb0f7d0be60328515221d0ade31b84bb08d90a4e20b9100845b091431041ad8b6a16b41b783e2834b03d43984195837a06ec0f5804a82f3417c069417783d6074a029c05321e1047634685da81931a342ee40c5857613a439c40bd8ef61f7a041d06306a1014e0de81b7037203240bb808302d6059c51d80531532091422080bd018a17f408e8a9f063e078208ec0c50bfa02f40dc8177010605ac0de81b702ce28ec0298a9908821c7446188c1035a0d842d6819521be20a439f853d0a722a7454986e70dd21ab432540c5817a06e40bb808302d606f40db81671476014c54c8441048a1c7446181bb1496230406485b306ca0d842da85ad023a1ba454e853d05ea05e454f86c3063e2fec5fe85ef0bfe2a3c54880c509ba13a454a8a9b0d3619b41f183b90b8903160db81bb0372292c2d981ad0f82031457982ad05761bcc5448a9b0cc23f9a0bcc1b902ee020c0b581b702ce05e454385ad06c21ba454e82f50a7a02f40de8a3b00a62a6422082450e3a06ec52580c90b4e06b42da836906b21c4c38881950c6a1b1c3e1880b0bce212c39e86db0bde17c45478af107d2083c03781d101a600ec5404179810606dc0bb816b02ce06e42d683610dd22a7417a853d017a06f451d805315321104122871d118606ec52588c10b4e06b41ac82b302f21c4c330819510120314040831921062a2452d8a9a832b06e40db88c30376292c46084dd09d22a543688a9a82f305dc041816b036e06e40b385ad06c21ba454e8053153203243618a96823b02f40dc8177010605ac0de81b702ce28ec0298a990882091438e88c30376292c46080c9035a18ec08e8a9d0a7a0bd436c88530e7e138c26e84e915262a5454d86550da22a1c54f82b30b35047631d80bd037205dc041816b037a06dc0b38a3b00a62a64220871d0376292c0d6811d0ca6195c54d8a93057613a429c8a64823b16b41b086e7017a06e40bb808302d606f40db81671476014c54c82450e3a06ec52580c9035a16d41b48359150e0bbc159811d153e42fc18f85e706a23d5c3ab88630dea1804542822d0132297c03783e904262a3c03a8af0823b06e40db85ad06c21b9c31888c311821ab42e240bd82ee020c0b581b9036e059c46188c10b4e0d642b285690a1e14342b38a95153e2a4415b81b902ee020c0b3816b036e230c46083610b5a02f417a82ef153a2a1c32686e8817b020c0bb816b02ce06dc0dc8569153e159c5488615150a0c6c2fe81bb1496230c4608565152a1b4454d82bb037a28ec0298a99088209140d68f3e80a705dc041816702d606dc0dc85b506d218b402985690ace2a7c3078a9080a705dc041816b02ce047405e81b70372230c46085b506d218b40bc8a9d05ea14f438c81bd147606ec52580c90b660d940d6873f0b3e214c52b86d90c760654546803d034a2a6c2ea869b00a62dd437c86c2834b06dc0dd81b914960aec0a74195823a06dc0dc81bd147606ec52585d30bae2a6c54082bb0076053a08ec1b7037606e452584e709d22a342e98a9a817b020c0db817702d6059c0dc88c3118216d41b4862d02f22a7417a87190bfa06f451d81bb149603240d68591086a10fc5488a8d034a184c2e98a9f150a2a6c18f8237057609ea041c177019206f40db81ad03720d842da85ad06d2293405e88f51516290c47982f9023a2b1415d80830b22110421a8b15161e18b40d2861320ee17f454f8afb20da0ca411b830104f5020e0bb8a4d023a2b1427482bb05f206dc0dc80bd151614fc0de8a43035a020c54f85690b3e295c0ca880106962c2c01d85d715c906560bb8a4d023a2b1427481ad036e06e405e8a8b0a7e0be40418a9f0ad21cfc414883b057606f45218b150d16171c3ce408382ee293408e8ac5036e06e405e8a8b0a7e169c0d68359032a0a4c389866101050a4e17c8177149a047456284e9036e06e405e8a8b0a7e06b40ca859f0eb206f45218511161e142446f8afb046e027c14980ce8a1306dc05e85fd05f205dc526811d158a13a40dc8a8b0a7e06b40ca873f10521422288c5fd05f205dc526811d158a13a40db81b9017a) (q (ReplayFast.packedGroup 6 0xa3631790ee8517018c16e851701e2126c0178ef914a6443c3f5828b051a00842328795108205c47808c970d5208cc40a4ba380422e8a74cc5c91d3144be0cf80b8a25b173473d484388de210a895d1211cef172473b506d8c5e1a3432c48439e32210c131906d0d5143ee14790faa25312748494c9780c6325a893c5e50c593ba628b8ee8a243116489051258ba233c270fc5cd0ba2387a891c5151e194486095911f8b92396288ec5830e15445e317868d1e913b062e48dd4986f087c3cdc6ed0f352ffe10c9056968f17245a346ab967e1aaa095c5d1025638345ff812b1d8204148398c3697ff04ac2e48bfea22b0afc14e5113867e1c4a3aec49d051e1cb4887875d1e3204cc0b5901e825717440955109843e415a095c12b220f172470751058ba217246d950fd8d7e1b1c87ac33305c13e8684c812f081a1e82095cb490256437424e828f0b9203c403182d9203e1f143d781fb1e4e3cdc7d084711d3104ae5a4812b1b9641cc0828c3ea087179c57150078b923a0a7b7c3cd19353d7e28a82d914ba3dbc5284d3f8a5a014a3ebc5c90fad2ff63c681de954300747af481d831e05ca095c12b0b923a323ebc5d11c7d07e62e48bfc825704ac00e81f8871b14543eb8aa083f317442e48c39020a383a095c5cd0ba22d2408f90dd002a004c00681f90b8a18d4317881d200e410c09541f98b920054009881d211a179487a838d020a391a095c0f105b2018c095879903f2343410f8e9e8257018c3b88f270e6204ac0158d3ea1ef00ac684481d8b92207474150f581e23fd603182d918723a7428b8fa5804e3fd4396910f08ca3c647d250f184ca04a40b9481d8b92403c39b87b1103a383a873c5c90b9a37f2871c21f03f143762e48dc4a1a31fe42534d378b9a34da1dac0670769432e3ec87dd1e321cdc40e4a7b8b9235ca172c3590b5a0d841728a7aa19314547454b498b922d2285fc251162542d63d98686871b0054009838d21c9415e0319056a13b160c388509b851e372a84bc28f1d250e361c68ac8a09f3c9c827412b80c6145c16f8f99025605ca849c05d0056063c849872c9f13145c16e85b980ba00ac0c78f890e590e362dc90950d1a0e347a6cf4d0cf14256346811d0bc2095c7e04b9780422e5a849c75d026541ce00e802701e241ca842c79921092bb624e8aed203d42463179088a11f3d140cd87418e82218a846c5e70fa94226346865ca087103c2f28a9d0f42171441b85a70b66410a838c7eb20e21fc2843c68d0cf141ce0319072a10b1ebc40e4b158a320eca082c1eb03aa041458a441d883a439283dc2db1b9941de20890e4a0eb009c61a4f498cfa19e47a487a0a0e73fd439687951e322072397c18f0e5d2c8e2f38b22953b179454e50718f2a41be3d8881ca0db1b2c8364f4f8bce3d3a836c2670cbd417e1fb9028a0a30cf430a90b0a09f12347cc504d891a04ca3e8c6890fa20e72825c18f05b202a20fac20103e9411e0338df0a053087c3a5441b883610241b54b7596ea0992807c5150fe21f7452c848d0f420fbc786500995ba1ab2803c00d1e51401622c813a9fdf08047f34b2b81aa0242591cb230a52148c5954fe780563ef610f900e9f4b05cc09682649f131dbc0b94f6b874a3daa591c3c716460f127bec335044d3dee0c7876c9e53431420886831e513d861008b529ea300ac84d4f4d8cfa3d2619c90b09e87081478f4f29a1720f1a550c06515413c7629686c89e2b096412b804e96b701941fa8b5b22113c4619881a69e130fd47844d8981fe04046c44f0789362962760c1011b8510ae100842a9d6b1ba4360442b85b22d4c2158f1a9b370fd43a547a38f460882672c2db03f12d4e0318b5296cb018c5b24bff820203fc6cd4bfd820237da5fdc08107d11f2601787c916612fc603285151ea211c48264bdd804600846454bc1840607da5d3c589034d2e9637c86c8974701640054b9b96621fa454f4b65834a0b645b24b998096390c0284b9780b21cc25cac1011d592dd60b987710f5d2dbe0178d5496db00bc1fc821f031e02a25b2c79903ed2d8e0168d0096c3379c16c8eb496bf03540254b5b805a2d6a5aec0d5011d2d6e02e800a96a70b640fb4b4f89363d345984b4981fe35ca5a3c0ff1b010e2624c8388967f1ec442347ed8a2a01943f64b3d8b4216ac2104b3984960baa599c33b034d2cc624d8f7c965f16842d484ca965b15ec8034b2b80d62a041b5840107852ca622183e2964b094c12c8092906f0f1c1e18579106d2c8e2068a80962b0e940284b138616083a588c287061a045a586c4f109da045c03e804c96170b1c2788f52961306e40de808e960b05d40b841a5805e0692581c303050d2c06163811695e31b343544aef830a045a576cf1d08b92b960c2809495b70e9c0274ad9867a19ea56bc32d05d52a061ef8a8095a7103425a87a095a30e840264acb878e442c84a4ac586761872561c57f025d2b066738ceb07e6339255fccd305b2333255ec0910622024a55dc3f31a612ae60c2811a956f06ec0dc8114956b092c0764ab3867a1c42558c6e9166e1b02557c6eb0cf52ab628a8f149553145416c8f2895471be433d4aa18a2a0eca54fc0f71d812a7620783c721720f0a54dc3a309620e4a54cc54d0aaa0f1254bc15d00a12a560328fee952713c408c4a9180d6100c1ef83c2951b) (ReplayFast.packedGroup 6 0x227c00b479183be1e4441e489f913207cc44e489b913607cc44f48a7914a229c00b48f9866a2ce2427c8f711f2005a13bc84f14ee09da47ac8f311ea005a7fac30705c13d760438f5c9dcf02247734fc786e636ba73dc4551cf53e960e185969f430cdc88a4f9f849e3fe2765c06b1e4512062408e4c95cb01ac584836b15022b9256bc2bd15ad0a9616c82a516a5072e16c87990f5e2d4c0e58262842b054410a4de7822a04642ac818a9b6315342be836a903b0174079881c9b5f36bc6d885150a2e3b3a6d8ced30a323b2a6d7cde71bbe144c6ee45978b2e36e46d885131b5d165e2cb85190a2e38da7c4d11b08513dee7518dc70a323a127afcf5f1d2a370c28c8e809ebf3d7c28b85131b813d7e8648dcc99432a646504e338a9e0edc2984d619b8e063c6ba48179ac2392c2518e328c13205c3044f4f9b661b346da4f29899e13342768390974f02dc5d380ba9e130bbc7544f078abe062a773c55d03153aa615887ba9cff1624058812e8f4f1e9c4314e7b84b203aa726c63308d538f619a824d05d532862758aca98af1534275857906d53156224839098a7111422385da989f004c08c4c33830a1582600c44d0896176a5f8c15902b62f6e2f08bbb8bb6095c0984ba3866e0a725cdd10b0fc60f1a59fc5830d912c3616282c90bc12bb6187828695c7087c7474aaf92ca24bc2f889689523145c2dc46f78dee3e7a545ca5518012a1e0358c708f9303dc3e4476d81f61db2542c0f9150d292e1918a4a905b15bc416438d81f60e32533c0fb17e1296e0308f08949f13ac586475b8e2e1d6a419c36f1e9d10ae07c842a905f179c54548198e322062287c4330a1d1fb62f28a908ebb13ec52d46a7858e0a1a1ddc06b15390be61b7908c851706fc5644265860a0b82085c40f0f41032607e8a4f0b921734064810b01fa0dfc1be838d1de60994576875c84cb17442e485cd0192042c00e80fd06fe0df41c68ef305162e8c13286a68517313c773410b821603242e880fd051639dc5ed828f00c60b643e281fb1e6e2a12145c10b0192172473b8e83051618bc2e485d105f22e6a145c2650d1a18bc06485d11d160be470b8c4103d60e942f0426581fa1fb2085c0c90b9a44b46298e86819303f452780c90b9a17242e8811f040e0994150828b004200741bf8c55189e1d74419828f02150a2e13280c906de17342e88ca1105e2f6c14585e707b22b8c1dd482f81fa39f471e8c3284cb03241b785cd0b921744417801d06fe31541328c29037e423462b482f81920dbc2e485d101fa383c0df908d1fe91fb628b882e8777047c2de800f155e3e845dd8cef153a063c1158b3f1c21032610385d10192173453381bf03d60754726802106f20df4142811f054239ec3f6828f077539361428ca19d4a393473d4a678192047c15082070ba217347098a6706fe0de41be8ca1074a1d7414789890775328607e8aed1cf9299e07e85d10b9a384c0648e0921ca2f6c208828f225233ba064c5d10b920dbc2e68ca106fe33240df81eb03aa42340e9826714ce03247534cc98ba2441a650c03106de383c0df81eb211a074c65080c98d1a2b2406485e108a2094c8934ca19cf63a9c6508cc89bdb41c47834ca181fa3e225acc5e707b12a167af8e0a82170db408f810b0c62179c57185c5155e3e845ac8cee8217385c0858ca08ebb00740118ded050a3852145c0fd093a0a3c8498a850516018c872875d004e31025edc0fd00c60b645ed8e890a2a3e947b58c3e97b70b640318bdb06da39fc27f85171d52179c1ec800f155e0f1c54e8d0f07de40a47504e7f81fa16e47d28d0f20ee30fa5acc18f11e10eee1b690e5074a0eec5ac4e4d81fa12741479093199238f601380630eb9332661e90771a1920ce28b82dd106643ec6878e15193e400c61f47ed9c9a3324085c1bf00d6042a17cc68d00ca03f40138aa105f21fb43d7848d08de19f47e39088973730e47078ae91735313e7188eef189d314e28a806501fa314c17c848d151230f416c8fa498a7009c7b58c3c905f099423782dd105d2e8e1b68e0b186a06fc4099000973743941d2909496931a343684b3f843e23b2557c00f1e5121062c0867e8d4f008c00e8e3d1dde314a132c68d0c5e0b7428b80fd1f3a299c3f587f104ce21043d8828d04ca1b2c1448aaf0d4d2cc60c78908953f01b4794483385ba145c07e805d1ef520be317908920da099c3658263167e1aa2335c4110f410a2e68884111cfd081e5a4820717463b02103c0f10516126c2e682071746174454f8dcb0f5e20bc147901f0cd6098415a82ef04ee16c4419868b09ca13845cd420781e20a2c2e68ba3040e17243e48b310bce411a145c28b174703c4527912a8f932e8c017849b0f923e12576c2d915d93bbe0f58b849c6b13ac33e4ded9c2a29bc61f42078b92081c6e24b31802a004c5648dc8953f1f2c7938b3106ee2a7a628c1d90bbd2d1e12b862c851744842e48dec840f17245a3820705152d1e5a380f1149f293c5d1c37f06f22e6a527c063149e1f261bb87c8968f081c8908ebd0ba2173471a8eef20e60a145378c5094a7172474e428b81fe367a103d12b0516081c5a3479f8bca2b22103c2df00c6145c078849b005e3e643f587f108ca1e54420910d174605c47808c970d52008c11982fd17a61de43cf85c9040d0a2e895828b1691))))) (q (q (q (ReplayFast.packedGroup 6 0xd4c1aa8357066e0cc407680eb14fe054424683a100aa01fc03e806b149e045c8348423037211bc4178489097a1b0c0bb876d107a37f42e78db2907b17247e4476d907a1f5c3b682df1da526fe2e48e3e907b3d9470585d10eda0b7c767480f9bf60b6c6e9476d9b5e1db473343a1889203b407580ff101e0db483e83a0901f112407580ff01da054408f8429084617941b789bd1e4641f4365811702323d74148828709de18ec41e88a7101e26da41ec9bf107a07cc40789468743054407f83a1030a045408b8489050d26fe44e880f12cd26f63dc83c50112045a1d0c151096206e41d08c5515a123e622284510f7d211e4de89bf0b89014e02988f8905f014c77147e380a638f23dcc05319411ed60298b9a8e2b014c56546ef80a636c2365c05318ad1a0e0298ad68b6b014c7c4441b80a6106a2d9c053164516b6029882e8777014c54043b380a60eea1b5c05315390da602990b88413014c104436580a643821b0c05321510d6602990a085d7014c7e942e780a63dfa172c0531ee90a8e02987b88527014c3f141bd80a61c520dcc05306d506de02982ea832b01b4149412b8e2e0c9458f40978e6202163d7901e80ef144c1d9405380ee014c5e485b50b5a02141f6407797ea014e5e480530046008400e8077012e2df45b882a302ed025e0de81b9012d01de03b8a5100a600840118ab716fa014c010836506c20da41ac8ab705ca41ca029ca7506c20da41ac8af1025601bc0db805700562edc079818f0e56211c232820d05ce0b8402984ff103a41cc2d9819485cf294403b41b7825601dc5788a7506ca0d841b48359036e2e2c03686831482016c3778baf07de1ed47c68bb4836f01dc5788a75036e01b45288b9301922e420dbc07715e206f40db836906b21bbc1738b93150608a405b42e795e229d406482e70d062e42173ca7501920b9c24d8be085cf2bc403b85e7078a13fc095805914ea03cc1738894825701dc5788a3b16f61b2c53a836506c20da41ac806302562ddc036868314821bbc5c083ef1f1a2e0a095c6cb025640e427f8b78947702145784847908e06f40db81b914762a3c0388a44947706f40db81b900f201d451d4af185462fe479b8bc4950701b48614a4180da43e2423c1bd036e06e457a8a8300e6290237bc7311dfd1b2e55b8a7501e62dea173ca75005e2f32172c207170506ee37b872a80ef2d6c36582e506e206ec1b0835905c60b9c03b8ab7170e2e245bd82db14ea03d402988471e0208645a187af1e3642145be407794ea2d6c1b081bb06b20b8c02990f309fe2fe45f58bad17da2bfc03b8af117d12d6e0dd8be48d97040417241bb83760b920cac19517bd06ee0dc81bb0202121408b428d8d960a325a1c4ff14ea06f40db8771103a2ddc03680b6908f29d407a805321e613fc0dd87990f2e1dc478c881d02e6031c5bb812100da229400b408580d6021203bc0f5108a211c3b887370f6205c40fb90f100ee1cc2584c2d916d92bfe16c82db177129d60958ba08f6b03dc0798bb2832b081c5f1412ba07204ac3da8a75032a01ac5ef8085837a06e45848085012106560958bab0f6a2f8c07d90f3036e06ec5bf8bdf040e008457f8be1032a2dcc0148399053e12340a04195825606545de4aff82562f7c3da8be3040e414a55bc06b21fd29461b083590a5640a2095d03902561ed608181b7037206ec83b40978546025a397cf1b00363fc22d9c5b3040e0b645d645b385b22eca095c1bb036e0b940958141091a04fc144836106b20b8402984ff17a21cbc52845a7809a04c42f0412b82560e043da85b30b4e0d940db83590376132414e81448f6b004c57f41ad85b2080c3e2412b825606e40dd80ff022e2adc237826701fa06dc0dd813f02820a2424687b482572fbc5f3812b17ee06b45e142e58b4e0b9257fc2f916851cbe16c8ba885472bfc5ce8bc701ea2f3c1518bcd16d22e3c1fa9039175213fc5ad82d90e5d2bfe57f800d06ca06dc1ac81bb027e050414e84bf14e92da657f836106d241125a1c10314e90a8e173836d14ea18e415185e316850a8e1518bd685cf169c1b085ad06b20b9a151c2a306d20d642fe8229037a06dc1b08213171e01a405b42e785ce14c402942a38b4e16d42fe8099084e0a8c3d084bb14e92d0e810904695ff0d841b4900d04250a8e1518b6914eb169c1b085ad06b234fa151c3590b4e17f410f85b50132109c1b4822906ca06dc0dd82a3211a29d457f8b4302422e72846c3f7179d42260f885dea0ef050423181169a7f0b8469f45b981e616e25fac5b50b5a0f8a548c0f715212de65bf8b7916f60b642dc41ad850a2ada042c085208e06b45fa81bf0202005a5facbf520e716cc0dc85ad03762adc08b828509152fd61038bf4a08f0d841b4820ea0730d841ac902985c2014a801cf271e1e03c47bccf7908c13e8e27a8fa2a00313fc7b146e380da02fa240c6e31b0612043734ff989e213dc2344eeb9a0a342c1f98d0283a3074432f4ee985be0b6c6d54ee389d6155c1b54deb866e050c0974de9861e1b9259cc143034d201633e870e8f231ac4336459d8b3a37a47748ee28b3b167477585191bd5167628a85131bdd14761d7853b0f86201428e45938f221a221cec38307390d3e1c183fe868f16741a783470b2617fc0f04a77a0721bd244fc2490095226e453883d9136) (ReplayFast.packedGroup 6 0x3d3c36f84710d9a37821d5c5ab0b52168429b81a7035202c40a881370f4227bc50783ab148e2722041c7190b4214dc0df8083110e01c411e81810ef6214c3bb874d02c6241c0d38151026a07c44cb892706320aac40a474d98ee11c463d4083836216ac2d0853701de0544021829b034e249c4cb890704760c64155816301051cd60df85f50026045c1638287060609f4554800f012a1cd43a687e104061f7e3ef878e8fc326e42fd89a48fbf06fc10082db19091e3e0df820119291dde36c82db194d1d3639a8aa904fa003c04a83db037e17d40098117058e0a1c176835f0b5614dc49c8949127a17bc4a2862d0ef22efc3bb80810f1e0dcc49b8aef0ba6244c4a384e10c7e1d323c7ccb10d9a32ca3bcc939037e01cc1eb83d110da03ac5418af48e6b2aa4007809507b606fc2fa8013022e0b1c143830306be16ac39a8939127a24d4344807310da03bc022893706e63b6416d8eae8e6b2aa400780950bea0f6c0df8013022e0b1c143830306be0d4c39a89a500f2326a39ac5ab0b421a24038807910f603bc2a8815102c6069c47d4689998a0b6c65243db87ba06fc2fa8013022e0b1c143830305da0d7c1a9827d1552003c46388dd11ca2364467854f0e32025446a8a810c8a0f6c2a846458a42148c5788cc1195e11c465e4551837e1f1c6d943db91aa004c08b86450aa2234c1ed8af1198a0b7465246459db20b7475743db875a235429b85bd15de231411d8645118206bc18e868902a2011414d8867119a10ec03a82ab07b61f8439a4689918216ac2d480ef0756219c3c78075044e318c04d88c88c8b16ac2d485a1034e06a40a890c507550f7600981bf0bea045c1638287060613fc2de85c104fa1b1c1a98aa90b420f743448645127a282c4d581670d462c02322c5a9058e1a6c2de81bf050e0c0c2e0827d09fe1b1c2fa801308d62aa432289491372059c4078b0108b61a9450c866f146519162d482c70d3616f40df82870606170413e84ff0d8e17d4009846b06a62aa42d0800f0c8a24d43bc816511ea069c0d48137026a19fc38881951ebd1de60df8b010d3e3d3c4dd86df0cde1b344d6845b1bed191632287f68d13004c27f85bd0b821b1c2358117118e239446c88cf0d462c040b588c1034e04dc46d845b1d290f7600981bf0bea045c163828704fa0f7434488e311ca18fc46c46898bea09f418185130b7a170427f86c7002611ac1a98aa90b42059c3ef877701021de44a48a2f1416138458086a514661c3c330880f08b6286483f899f055e1a22580c1bf1bfe08046dc4779837e1a8c6ff8db9040224f431f89468a2726e44db863f13550f7600981bf0bea045c1638287060613fc2de85c104fa1b1c2b082ed06be0d4c55485a90b420f741dd87790fee24d44dc89b713561c642708b0113761a7c2894b01801e16f427f83c70b56168438884170c1e03ac0d489b310ea23cc2208071006d1fde0b38e0305b6375a3bcc5bd0b8213fc36381bf118e239446786a30a273bdc727820519950f7600984ff0b7a1704363846b022e06fc2cb851307ba231c47288cf0d46080477b43dd8026003c0b2816711ea069c09b813507b9144e6fa8df90a26380a1eec9b9136e26ac4d6898708b60abc1ee46df840237f213ec5f5002606fc187855f04fa2c04143455191b20dcc46a427d8b8217d4009855108d6156c36f853715520c3c2af863b0ca609f40df81170ef216f400783c515391f1e0ff820118f91de64a08a211406277446e82fd09c201e40d88bbf0eee1de43bd80810fee209423d837313922c7c17187c7135d2c7e38d831706ae2bbc493823b05720d42577c04902611f1e0db823115de0ae4493825504ae09244438a1f12c210ec2f987c695df1c6c1a886870632198414e899695a301c40398938955306fc5688aa90ab6157c5964ad1861617d400981bf1ee20d8c1638aef04192aa62fa8ad109fe2aa46198b42955306fc1858ad104222c4c1f0835715512b465688b1f0aba153c46e4b1f9686061458f4ad182ea2b44512854f163e2d0e0df821095a305d456885a1037e2f4c3bc821116261cf458f835704a2091c129854f110e258450f8a5f0132026c0d4890695a306fc0378210955317040098d130b7a0b847a58f5e8beb06fc2fa806f04222aa22facad10ab215540df85f5165b2c7c1084b2385c6229a568c5590aaa2b4458fc00f037e024485f809495a3153458f85bd001e2a642378ad0963f17047ec4aa99552155449c85f5163e0f347344b1f837e16f40078a990aaa17d4554893915ae2bfe2e88ecc8beb2aa42ab8555127217d44a44af58b96388a554c00f0ab2155404a854d0aae16f454c846f0a6e12242418aa9040606fc1008acb8b92321a554c00f012a099c56588d515522bc60df81ff15af389c1e68e38959706fc007809505fa2b2c568807913ba07fc71f8e390a2a144c804817c95a3099c554ccbb197a32945548c7c959706fc4f28079191a173c6604ab783fe165a54ec5970ba236ba547ccaf0ba23232540c8e50bf6235253ac331069129b615c868894a3091406842158af606e203fc151042a01fc0254a4f906a12f41758a3a948b03fc0a8814094833bcc1378e388c6b18d42f18ba4947711a4596846c907b0db40df817703d60414536876d874a013a1d0c18d07de162405884491cfe43040d48fb101fe)) (q (ReplayFast.packedGroup 6 0x84449881ff0755142e65281ff0fbe230a271c313085f06fc129820e87c30d7c1704305801e06fc1828b430122094410743dd885e0ebc1fe43db848e08a217ec5d11ca109f6009811a8323173c0418013023612242e88e6c817b3ecc70740838b8209f404183db0b7a02f47a583030a9e43d435f40bd89c6064416f82fd017a01bc2a8419183220f6c2a780bd05d20bf41ee850b07c201bc2e0827d0bea020c32c85a1119e01c443a85370aa3080c2a84537935e01bc009800f0b7a059447a90c10cda0cfc05780b10cde19c40d387110c362ce40a8863c87c3239c51389bb02ce1a8c1f0450b87ba0f6c2a782e909c61a8434f89ae89c702f417e81bf0406138a1f0c1bf07c10f7617e819107b6153c17480bd04fa06fc47289b9144a059c1ee8a330d4a0f860ff8db887bb09f42fa8a0b07b6153c512801303220ba42e08d13137223940b3880f08b6286405e82fd00e2223c03780830cb216ac2d485a10cde41fc387866d099a0d5c09f815101dd0bf6009819107b6153c17480bd0b82344c13e85f5010619642d485a10a6e0f744728a0b1372289417e816702fe203c3bb87730a16116c352877f143228cc33784cd0e1e19b408f8317032e243a1eec3dd002606441ed854f05d202f42e08d13037e233c46e86a30eee17dc1f0859705b208047624777960202f21eec3dd0eee004c0c883db0a9e0ba405e85c11a2609f42fa80830cb20b2431d8aa90b5616a42d081bf050620642f88779135e23cc0b2868915ca08042cb4779801e1a8c3508a1f120e289c0b18689011e09640db833d03e625823bbc3dd07b6153c13e85f501061de435186a10eee289a3bcc3db0a9e0ba413e85f5010626bc34f89bb0eef41b433643dd817a0bfc041863b0a6e1dda05ec3db0a9e0644041863b04fa2aa44a483dd0179158656e880087bb09f41ed854f0b82020c2de8f4b0d7e0c0c87a40bd817a0ba449a40bd9282231c3518801017a214a1edc19104fa2aa42fa85ab001e158404a83db07ba24e44a488c7126a1dec039886d0f1e17bc4a282590ef218b23c7c78f0fc31f8476282df1ba91f8616d82d91bfd1e3e291878f0fbe0b646f083cd1be11f7e75783cd1d7d1e3e1eb83d11d560b646ee477b955209f41ee89490322231c18083db126a003c04a80830c7614dc2fb869d0eef2004429877b177d1d361c1839a8bef17dc65482d9190117de16f82db18e90f761ed8aa904fa003c0c880950bea15841ee88e513ca26e403c85f70e6a148c3ef4735837e080436fcc870796322a344c1bf0f8e31c22fbc6dd0aa10f761ed83dd134a064446a853704fa020c31d800f1552025434485f70aa2058c47d90c10dba2b4443d80af03e6255236ec2d919490f76554827d001e064404a85f50ac217ec1ee85230c8b2bc41d543dd8a6e020c31d82ff0bf61b74429877b0322003c554809507b619141ee82df0aa11a2617f85c10b7a1b0436f85fb0dba214c3bd86450e6a239c4dd80790d111cd617f86a107bb0f7446746458c8a331403c88ce8dbf26944f386a10c8a080c3c74645837e1a24271c1ff1c910f7603c8bbe87b70ba41818aa904fa17d40c88561010618ec2d5869d0d7a0b841ab8331065e0f6c4a488c7129623ac497880110922bcc0c985fd0c0218b44a243db860609f42fa81910ac20b841978357062e2cdc291869d0026045c554800f012a16ac1ed820315e223544f2898b12aa06c417e86ad15a21c64119885510f63d5c07782ab0086247a1edc30304fa17d40c8856105c20cc41ab83170d7a1a740418aa9001e025431d85ab0a6e0eac54082fd177e1dcc3bd8af310a60f6c40089e487b717cc2fd8a2b1466243c31685770bfa1bd21d5c1bf151d06462e0827d0bea2aa42de830d0aba154c0c2819105c20ba419986be832316f400783c50b821b1c0c889af126a26943f0855115e232ec28c8cc483231704009846b0322252432283da832316f400783c50b82004c23581bf03220f6c1d58af1156e27720c8c5bd001e0f142e0801308d606fc54e8940810709f455485f50a6e06fc041830d0aba154c0c2810d050e0d5415382c905c20f744a48941113224f449a89470d46138c17a863f03210f762de85c10d8e003c1e2801308d60f741ed864507562bc47af89dc8c8b16f400783c5037e27945128af1040a165a1edc5bd001e0f140df86890f1e0f6c51285cb0b2d0f6e2fd83da87bb26943f0851315e233021edc6a313b90eae2de800f078a06fc10285fb0b2e2772041c1bf04fa2aa42fa85ab0b82004c00785bd022e0b1c143835f0606020c36386c10a9e02541d58949141627944dc86450be628ac316861103e625a21d5c00f155216f40df85f50026045c16382870606170413e80830d8e153c04a83db05da0d7c1a985ab0b4214dc1d588530ef62f4c0be8ad10dbe01e44d2887b02c603bc1ee88fa8dbf16ac2d0893510da058c07788eb07bb05440d343ab8b7a2aa413e81bf0bea004c08b82c7050e0c0c2e080830d8e153c360869d07b60d7c2d585a90d5a20041ee8939127a17bc31f8945128e0eac31643dd8b5616a42fd85f113ae278431f862d13c60eae37c869a81070f6c0d883dd037e17d40098117058e0a1c18182ed06be0d4c13e8aa90a6e170400787351a26153c5128941140626bc38c808300de023c5df877d0756241c0b1880f1602) (ReplayFast.packedGroup 6 0xcc68a8eeb0c0a096c12e805f1d3e1cbc7084b89807622b45bf889c9703003c2de85df072211542268ae501760f0c456889d10ca2dfe04f8eea956f228c565803b08a621ca48bc695037e207a420c5bd0c4e186a40fcc2f187a09bc61045058b7a189c30b43cf8d2a020c0df82cd05920b0c167836306aa245c2828693171221044908ab70b4a0f3c40f836504521c4c48a892d0c0a2bc66158b7f18892ade166884112421a4c34a8b890a0a0b3c44b81b30592245c16189190106004c00785bd037e0a9c1b181b90ac62bc42e9892b0e3a10cc5c78143124a2adc26e8b77029a19a43af8763125a1dfc404857d0b160f1c49388e91702141c1918196971f24ac49088971232004c2de85830b0a24b430b813f11d22e2e2ff81211ae92bc62b188971232014448e8af109ce160c2c2814f125a23a45b9875f064a0484888877f0132066a420cb8905920b3448b869505860b3c5c388409713141416482cd122e1a5416182cf09de13e40288af0970f11145c1c4470bbd2e066cb8d5d04de35fa5bfc26f18b12dce435804b1242225c48c8013001e04fc47480b9024202746054af1912e004c0df8143156e304460a826f1831141634982cd059e225c2828b731242169434c82c9122e0b0c34a836306aa207c1148713122a24b43028b7f0bbe247422a8af096ff2454490800f08a621ac05d8b7d813e342a40fc897036624641ae83550bfa189c4958fd70e3a114c43582e1048a437c48d88250a210f3e49085a5085a225c0d98919002616f40df83550286249455b856d09ba2ddc334892d0e2617f4313861b12563f5c23c871d08a6112c04c886b123e091486f881f10521f943ab873f07fa0f3c06745058d320b241668917059e225c16189190d2a020c2e08013037e06e442086930a0a1e840a18925156e2ddc334892d16f715f45bcc46d14cd141634c8695059a0b3c16182c9122e210449080830372158c44b8919002616f41b183550b0a160c2bc813f11d224b449381210646141448e85d31256185c2ff8d748a0b1c5c4748921006206cc007839709ce00f421885df10d63e0404c80bf033608a43c2877f0f0e17f43f387c110c2064c28283fc9083020c0dc85c10526210444b89190106004c0df81b9052616242c0892d027e2a74492866916ef36146b2826f1b452dce224844516e321ac5b4c03d12392d6e1478c3e965b2704229887c963f00fc4544b018792003c0df81fb038601d42fd809319192bd64cb897b04b626ba578c03d10d52b9601d804110f12b762c186be95af058c6a24acb923201044c44ab98b0a132255bc919024a2492554c93b070624fa54eca9d132604844814a9d824604944784a8f91a6236c1c188d6948306fc48c8a411f4a265a4c1c94d130617042de85810af2160c30e89750d7e25ec4c286050d3e3a8a533cd6d1af212646b84a419266021c46642d785ae15dc520478f857e1e3a523c6270371290616c82db0e83065c3a086f2927b1c7412187ba926315c42bb8a1a91b3190c15a8686903305041968bca901f295c30b477b8b82004c3bd47f78b82004c23f84688fbf0b043c7c33905391dee27984ed08d11de60418393072216043bbc40703711d4600981411e26051a36fc1bf1aca17446c746a583fe007c39990348d4700f401d89710bb2245a21dc43b0a8e033c36d884b0ea11a8604185c30026003c0488647821e124231ec443012517d6009800f135e059447a45518026057c08b453789f60b2c5dd450b849e04c2244c9f50706273a0c2cdeb0351020e00785bd037e061404185550aae156454c85370aa20254285848913ca252403c86df1919142e2de80830aae155429b8551001e156404a8a99030a06fc46a88c715022b5c6464489891217d42858185037e18f43238e4689131224041463d8a6e15442de800f01062a642aa8185037e080c49c83d707a2388a2fac0830aaa14dc2a8800f0ab202540c281bf159632322afc9bb0c0a254229bc083090614da2a8c0830ab2155418245378b7a003c0418a990aae15340c285c10d8e15442d589ae8107020c009855f0106004c29b811a8b5706fc2d545378b820614009800f0b7a06fc2ae8553078a11ac2fa8e251c32388c29b8c871b5a0b6428a89dd1e722b5a2fac5f50c7a1704009855308d616f4007855d078a020c32f8185037e14dc71f8e47191a36cc56b8a668c7b16f400785530aba0f140c281bf1c7117d62e080130aa611ac2de800f0aba0f14041865f030a06fc2fa8e3b1c6e11c44eb853707ae1b7a2fac5c10026154c235855d0106197c2858185037e0f2c4f289dd13ae192472085151b69142e28580830026155c2afc55f0235142e0c280830b82004c00785bd037e142c2fa855d0aa60f144bd846b030e43f42cb45f58106142c13e45ab9dd206fc71082d91b71142e0c280830b8216f40df854d0ab216ac4b7850b0d8e0b6416d8db88b57020c4c180830ab2232c2aa8973030a003c0df8305126202542fd8079191915462e085bd037e1b1c2cb45378106004c55c450b92de232c4c185c10b7a25ec36381670d463762102c20507a2230a1d5c51905be26ba0c2c5cb030906463cc877102e106160c8855d0b7a003c2a983c50b821564009846b0106157c32f81bf07560614108850b04de290477a8cc11bfa07fc28a89408757064404181bf030a))) (q (q (ReplayFast.packedGroup 6 0x185a5dac35f06c60a1a5d9d02f022d2ebe3dc846a975b037405c4bab8f423e6c1494ba98a5611aa5d2c633090a11a25d0c24b1d6d289e19f8a2696b715bc5ad482d8ade20b25cec1350355060612b82bf036d05e60c0807102f1109e37c85e30c310ef60c58093077a01a4213429585560a5258fc43f163d05860228160869f10c41a74b9b8aee028c302908e8f4f3d143d3822097270b2c0f84aa58a1e028c1938aa4972310cc80b43ff8866180c2878f3b07fd05fe2a5830102fd1c3e19e870e971f437c77d881e971700542c4858102810d363a9873d0ec6202c1a6814c9713177c2ed8249059a06da1d8c3b100ce3c5a392c633090a1c925c3c1b10a9640f4356477589be0dcc3ba4b7d862a3b9a5bdc69103712de61af862c96ef0c740cc4b5b8cc61bca591c6510d351f1e3e38c71040636ca311c35d0c452c7e04d8af5846e0342565c121055a053246cc4e111b129460d78435013a294255bc45b0aca1b3a528c575155528fe16784fd1ea50e6e51f87cf0735290609a8a278b16069a4c1c555122f112c0dc489b89fa0b3c34d482d8cd21bca310c4390c410d3e2b6834e904719bc7dc481f8882294240ac8151c62080c6444815840207fc65a478d887e0acc82446998bf60dcc657462386be0c3c18981d703e10f3e5718d06874b0c0c19781b683bf00740108c028067077c2d18695006617042c080130af611b416782c910290c6627c844503710b8e5c181b883bf00cc04182cd0d322e1c0dc412b95ca2c7c4324037848608ec4a24033806e0f3c34a81bf059a0b2416182cf054e0d8c1aa803312da263440f80510ba6266c121843303be1e3441186230a1e17f4114894e806704ac01980830d3206e434980370d2a170400785bd059a0b2416182cf06ba0d8c1aa831900a20e942e982e30b0615e448b8617078e11e417086c90dd2260c4168f7b113622f64ab89f30c0227ea44dcd1504b6157a416c5bd001e0f1c4f78af51a290b8e04181b90b82004c2de82e30452185c2be882c85c7020c0dc88bd0d46004c00785bd017e186c0758a27102a0b9c29282e3022a021c44d8a9d19a235d46b790271ae5226e009800f1135205604180131029289e04185c1002620b245ec0830b82004c2c2857f105b11b440ac48b02311a8e009813f0b0a050a18cc01301da30bc5ad8c13033e04fa095c03301061a640dc8693006e1a5400781bf059a0b2416182cf009630bc40f896d171e2d6c23c912f182500de01983cf01060b3c34c81b9006e04ac4568865007e22a42e988bb0632003c2de836306aa02ec05c82290b16185a18cc5bd08f2186c397860316f904ae01980830d3206e401b86a3079e1a5400985bd05860b3c01d8ae510e621f434985d3111604ac2c185850c2e224409f8b8b10d104ae01d88730b82004c0df87a10286220c0928b770cd22dec448403786c600cc01880ed0d460f3c009800f0b7a0b0c16782a706ba0d54095861f006e228c4568433102a02fc4498229035e17f430b83190dfe2c8a18cc24306320bbc79f48158b162b2a01bc363006600c4076812b0c3e245c1e7824301de1a8c34a80830b82004c00785bd059a0b0c153835d06aa06cc01b858b0afe02bc17083c708da1b24372884f102a3d7c4f78a0f12c2289c301882c902b01bc4d0894f133e29041948814806f187c48b83cf04861c742b1809900de1a5404185c10026003c2de82cd05860a9c1ae836306aa02fc11485fd0c2e1bfc2be86e505c60f1c236884f117a26344c988f1132e290421984dd006d22f60d9871d0026003c52588fd11ea10cc18c8f3e909f0bbc17d89b883b721843c390e882570d8c019803101da1a8c1e78695010606fc16182cf054e0d741aa884f114622ec55b88bf1596224c0d786e9041e22f444c82fb038608ec095878d03b52b2e2e08013001e16f42c2857f05c20f1c23688b711431b247af484f8d260d8c019803101da1a8c1e78695059a0b0c16781b3008222842e98acb109e049409089c50b0a23da427cab713a60c9438b83910ac61704009800f109e02fc2c2819f0afe2de44e2484f8132020c009800f037e0a9c1ae8363015e213c374820f0336274449b877f05f608ec3dd4ab7801e0d8c1aa858b017e25c630882289143170400981bf1336245c3d08143142604945bb866916f628b2351c03100660f3c04182c905860b3c1b188a10d460104438897101da13e40dc8ab70ba625fa55bc56312ea22844b680130b7a0d8c1aa861f048610cc48b814312f2049455b894d0c36180c6ba4ab7813208a405785fd11de188c1918aa5954a066a48bc00f0b7a0d8c1aa85830b0a185c11480be80670f3c16482cf122e00cc45086a3008221c42298970922f0b345c4891708aa177a48bc2cf05920b3455b891717120d8c1aa8b8f170208a25c4c2cf05920b3455b8917085a0f3c229845110e225fc1208b89171f21c44ba800f129a02ec04f8c0e97130d8c1aa8479045202642fe9054956f012c229805080670f3c16682c3059e0d741aa8ab70066114c0df8b8904b607247024b89971e00ec5c44b8f801e004c17088a697130b8443a403380660b345c0c6270bbd1cbe44e803b10dd097667785cf1a1900ce16782cd079e0d8c1aa822905862adc2d28695001e16f40df86930e262e041cb845308960e7c05d83c317122194596889110de) (ReplayFast.packedGroup 6 0xcc360832d0536050427e83d515c2047c3308a1b122228cc4fd8571035e1c64170826506be0bb4181830712962614473854b07c2274c2258aef05ce24b415881c30e8209dc506908709151d062f885d314590f8626c8383086243443e043d58b8219fc2de86c1065a0f841ea45b792620cac3a043d58b7a042401985c10d8219fc19680130536050427e80830b6e1a0c1ea868d1bfd10de2f985fb14550f562e0867f0b7a1b0419683d50bfa08a43418109006616dc35f826500260a6c0a084fd0d3a14ac21b82e68eb722f481f86050c0628b22fac9eb11fa1d6c4fd4437801e025408f80330cc229140988437089202fc07344379f3610b400780950bfa02dc1178b9b0bea1dac581843713ae18144f588fd0eb713643ad49d7925a252c5198b01112117d647d89e712aa2dcc4ea44378bfa003c05b822f16062b34684900b1a090f562de81090066170436086bf0cfe0cb413280130536050427e811f0cc2003c34e83d5086e17d429582e705c23e6c1af8303060e0254522813118f208a44eb800f016e2c0c1178acd15e131e63138df8960724544a6892f10de2c044b44acd959a026c04f88fc95e334d463283d71a452b36434889116e62cb24ebc0c10892114c59688f713a62dcc4a94847837e2c0a2fac5c1210e04242de85c10d8219fc19680330536004c0a084fd0106122c1708303060e046a21bc0330b8216f40df884711f624e44f282ff13ae18ec2ec8b030be90f562e090871b660e5c1c985bd021200cc2e086c10d7e19fc196826500260a6c0a084fd023e1984041800f037e1a741ea848b05ce2914087811105c202541af82ed045204c42fa85df088e2e6c5788e03037e0e6477683d718f10f5608480130b8219fc01985bd0d820cb414d81411b660e5c35f86610d3a11a46fa85df1aba0f842db8131159a010c71483d513c210f421b4e29837e380e71485cf1db50f561b983d5141a0ca44ad4df587c2020c00785bd0c5a3f042d283c30a5936ce1cb8109006616f42e086c10d7e19fc19680130536050427e8db31bea1a0c6fc862705ce16dc27e80831bff122c13e4dfb89be13644ff4df98106109c3df82270af637de20581b89beb18a42ef8249084d36ce2e0908693af279c4f2819310b6212c4008ff511a91dae2a3854911c917d647d89e7123e25cc49c81af12620cac158823b04f510de4eb88fb1b66279a0b3c5f502ce058c48343d5886e0dcc4ff88811202281c50684d9036a15c42b0876b10be0f54412822c9bd71c7438d8a289a0f0cf419786c0946b28d46834dd98afe0cc40d44b4d86420c945a643ff87060ffa6eac32d0539374e19f80be854b03e41524db389be1d6a6ccc18d091a2a7409688a29473239c4648b7311ad1ede2bb8774852b1edc1908294946f153c2bc81b8946b338467f8cd10192340210ec21d147228d40518a369b0f17446c34cdd894639d253ec54f0af629f265ccd951b320fd466e4bc38cd22f0c24b4625847e10f43124cb587d213a4575caeb0295030e10180c2871f12ec1c746ab8d56407a651c5e70a560efa644cc5b040633e263ccc791972328c65a842b191136c625d840d06320e4a6d7c06d06d518265e8821f0c121e4a672c05f043e33926d1c63708d9366e014839907e617aa6cbca7b1ad535fe2e88d6a9ae30a1408d4ba780d203545d34d5d84920cd41144d3f805200643984d2d82a20132599c0b9166602ea689c01b1f512dae42e87fd094d05160d48144892f19a424b4ad5870602746964acf8a5e0efa3b5c56f0ed52b3656a8acd0a8615145674acd95aa2b342a58b6a95ab15042a3854915a9332e1b6836f0162108a662c0af216d155e3288557091533060118d9a8ed71c5c3b54653861e194a5cdc98512ea23bc4a68b73864e2e6a5b8c14916e22dca658c3730a820ee23bac4370a821dd213dc71704f5125e192849697872f0c2524c8b997608046454b3b8e2e0c7c59d8f08995f1c5c2b786690ed5194e1648653050d158619586f282ff15840bf4ca9878614a418c4ca785ca14a47bb4ca58b4a16bc26547778af615fc05f44c7898e18dc3bb908a994301b42d64179847a05e2646c44508a602e2640c40507851dde7cd88350206293c3aa810b0cd62b4c28f85b48e93054409f40a58e92029220cc4190eed31f62ae81b898f7020c1c98f9b20f206e255ac4491569117624c845c8ab315642454c778bc61efc30e824d1ef931d6263810a98b312a40dc4c5789fe296a62ac5790a61311614284850c66197451f8118987b001400182db1fb930ce0348fcc985707940e94c158c720dc47ac4b218b5e2c82608c57f17ea14bc299806d016a153c1e14bf980c2429a5fbc247041d2fd62bf8fb097df0634246814697db12ec5f5c46d041711a43d08f9b0af6153410581b897d308ec17b835097cf0ab4092814a97cb05940be4be3847a152c0bc4ba1808a2e822d9c06b0b651a0e181868295c315ec22181b884ef192413b8ae097c313e434d4bdf80d616b25ebc4f51c692f4e1a9835f044d2f4602f90e2979f18d47af469786de3b2a318c6310d2e121c7e54bcd8c6e11ac234851f095606e2546c47f1519193e02e818f0936193a55ac0b3156911ce124847303e12f2615e829d178f0d4c1434bc584aa039a5e1c7fd10b92ef62ae811697730e9c0264b11962204625dbc61b0e1e)) (q (ReplayFast.packedGroup 6 0x9a4135827a87a705ec0df831f9c2a17447374261865e2f4c17041fd82f61a74481891104c20a844788325105a21743b181fd112613745f341fd82f6244418f890104c20f4c1ff89030d3a0a844788325105a218c33487170b8216f40df84f7022223bc1548d7907aa38545ec8e7d04d608547ab86bf046207f41848fd487ab240c15088f10cd206fc24d8e1507aa09bc2428ea487ff240c15088f10cd2397a1e9c903122205ec13082a111e219a418f89010026003c47a83d3153a224c08888ef04b6397a10ac0831f3608543d043d38026003c47a8d8505b23542130c31f12022444481856f02f6170400985bd0d3a047c3a88147028223b414482c109ee0ca46ea86c10d922c8c27f890d0cc6136c5ad885d01021ff42528e5f037e03f422f87f10f62098415a868704de385218fc911120605ec2e080130b7a11bc23483d3063e1b24483845b07aa206415043d5920623c43348e9287a72444481817b0b8216f434e86c1121e0f4c0198dd511e20c94334882d10b62174425876307aa18ec324884711dd0f566ea88f1121e135c23785c11d4a197c40088c1021a2f9c44943d3921e11bc48185c10cb2243431f86631d490c7e009890309ae244438b856f02f6003c34e86b711ea0c7c1ea890d0cc62d6c42d885d10c23d043fa80810ec6236447783d30282224c1508a9d0576052a1e9c30f010606fc163810d050e230431d81b105e6151439f8bbf08f610b403783d307da23ea1eac9110026003c35b88f5120605ec0df803307fe19a41ea88f087ff06fc32988ef0026003c35b88f50b8211bc234890302f60ffc0a388f104b636147618a9d0936224c75d8561951228fa1ffc013001e1adc47a81bf006605ec1eac2a1053a1d441a9835711da083c0f988ea84ef043c0a0425988061014115417b82f6042413b80330b8219fc04180130b7a09641a9830905361b240a0857b09fa0c640dc84470bbe05443114259821209dc0e4c083068d05ee13b85c10cfe16f40bd86c906122cda0bdc1bf021209dc32985c10cfe1984009800f0b7a1a7435b817b062e0d4c1ab8299066a187405f81c911ea240c48888fd11de23b42b786f30c0a217c412825911d208d45ea8b3a84b31754287890a839316f430e80331262072409880310bb217543ad82590ac2217442f88610f9e20943c383d512ae27044f9843d0acd0f561ea895d12a61364218839c87ab0f5428789b284b324c450d89fb12d6274c51680a307fd072649881af0b7a18740df865304b2286c4dd89fb130a24b44b582ef056208d405181c91e123d5c1a8877f0fa61d5c5bb819b02c6048c47388bf0e4228fc087806f006228340658891008a2df44e9874d13cd07260df81c9171909660d787170ac22bcc12c85d30146181468545d3929a24542fa824304762594271892e87ab028c3028b7705b2346a12cc9a712ea24844ab82351e1105ee13b86b7037e042432980330b8219fc330869d0536047c0bd8259035e24c41ea85d30e2e0cac2b0886115e61e1c0cd809918ee08ac51c8b9b062a06dc11885f516e6269c78489208beb254478489148ba726ec4c288e7125a0c7417783150562174c27187e30b6d174e4fd81af0f7e28b449e877f03360264051822b12d50f5612c8277021200cc34e83d51376239c18a81b7049e09242dbc94b0b2b07cc4b543d59262170433f80330536047c33080830656158443087870336026439d8a39062a0d1e34686e884b306fc08482770ca600cc3308013001e1a7447a89031222230447e88ef063e15bc18a86f3036e2bcc12c88e9049e092447581f311d909661188717063e3c240da834710d20964485417b8026170433f810900660a6c0a0811f04ee1adc0df86530cc2003c34e817503620f540bd87170bea15bc2ca85d311ea0c7c3798af30b6e046a2e9c6610d3a0cac2b0816310c2269c3c38b730336254404c8c77045516de08885d90ba623bc474890b04863c222cac69d0cc2047c2fa856f07aa004c3d0800f0b6e23d4179831f0de6216c7a08a4502fa15242a288fb0e4624020bdc66104ee1adc2e0867f021200cc14d811f0d3a0f54009814109fa05ec48845918b2a43b20bdc6b71376058c18e82f30b8219fc08480330536047c50d8571032e1e047a0817b13ce1524876458d81061ba20bdc6b713760bcc653806f02f50f561ea8a1b122226ec4fd89d30ae20c740b1838309b2065c25387fd0f050f562c685f507aa268c2c888f68beb240c4d6859182c616da1eac013001e13641ea88f511fa0c7c1c18b6b0de50f5626c85b70ac2058c42e89a70ffa0e0c2534277821200cc2e0867f0cc2020c00985bd0d3a1b0435f832d0536047c0a084fd07aa2b8413b8ff50e8216342c885f513a2286448789f909b20e0c5b585608b23230446d858d151e234c2b084d916d516362c685908beb09dc04185bd0b821afc08480130cfe00cc360832d0536050427e83d515c2198434e854b0e82275c2c8c5910ade15cc2fa89c493af04242de85c10d821afc33f832d002600cc14d814109fa0f540418ae10e82152c18081b104ee1c5c08f86610d3a22f4195856110b6218442587870db6066c04c8c7705c209941af8099037e3df47e28aaf0bbe2dcc04d81f1008621f245ec90311fa0f8447b474185ca14a4225808307c509de04185bd0b821afc08480130cfe) (q (ReplayFast.packedGroup 6 0x49c09088b309fa28fc5d581b9085a039412d83ff12f20b543298111021a1b1c50c846913fe236c27f87190a86370c6df817d1e562d3c7a085751bf61f0a072c00f1cb60394114895d043e33fc10dc0dd016d039672d800f01ca085c05b895d043e33fa10bc0e5001e08ac1248c8d009d08566b4813b047626b20bdc13b135a011434e8215142e05ec3578217043608ee16c8d4284371a7409d8215142e01140bd86af1ad2085e4d68a1905ea0a844c989030b820484459889b0c76085c13a89ff0cbe150c08686d911b6214c0b19062842f240c1508993051e0ffc6e5417b8542264c4d68903141e05ec10d8216842b0a844c980c5027626b44818045047608543578a0f02f6086e0b5909a842b1a041508993135a170450c821b12f2196c12d82148437286448182a1132604844598681135a1704088821b13fe196446d863f02c6426c6eb423b8d02031409d89ad1206011410b86af04be08ec10d8ad711b508ee50c86810b8208ec4bc425f8542264c4d6890304b625e410d88db02c6350a10dc5c1037e0c345348286842f26b44818a0f02d6350a062c903027626b418e81af008a0d541b182a70066285c10d88b3018a25e415e82c5153a249412f821705e20bd449f8a1909c6177212fc235048625744b88a12842f13a438d8216818b086c4598033142e1c6c1b18355120604ec4d6831d008a0bbc12f82a1057e198437c89250452257411a80c484bf099c10d88b30066285c09d89ad008a17044c98a9d04b605ec3578a190477196c68b421b8066285c09d89ad008a170416082c7132625e412d817b0d5e286432d82158c8239720bdc9ad1206283c0b58dba827701143588a1903fa04ec12f8a9d116605ec01982c7042905ee02286b1143204ec31d86bd002617042368083108e25e4324864113fe285c27a848a8277240c02283330d7a283c0bd856b0d62286429e869d0436285c019829b13260c8c1a4897905f60aa409d421b83fa240c02283330d7a283c0bd856b0d62286429e869d04d2264c54e8323055e22cc11d813b05f60c044bc810d11b504ee38c81af0db2212442a877f1eae06641188099043604ea11dc719035e0b1c1658979124a0bec36c884910aa1dfc7ab8199046a08ec04c895d0b1e24fa134c6b114321c6419981af0542166c14d82bf0cc21be43418229054e0b04492897912ba22cc17d8327046a1ecc3ce425f8542166c3388683042b285c320897882f70594170830711b504ee0db8bd312b901160bd83d30ace011409d82a113260a3c0fec1bf1afe355209dc1fd008a286c1958567126205ec2e080130b7a1a7408f8751028e05044ae82c11baa1b044d682d903e6065c49f878709c6218450986010de9034e4dd8663136d01162b383d303fa24c40bd85c10026034c150873b0e460114134866904be099c13d863b042a1adc328846d132e264426b845b0a7204ec3f9847482771a74401851b02763a3210ac2a10e761c8c134866904be099c13d863b065624c42e085bd0d3a1afc32f899f042a13d417d83f10c76004c5d282f687e31e043c3884b10c2200436b86d90dea23342f485470bfa3fd44cd898b06ae3f1217bc669054206fc34e83f110960bdc6ad8499093a361a17bc2f7092a124c6c943f185422004466810f1b32299a17bc66906561c5c0d7869d10b61d8437a82f70f86152c466810f11460acc40642f7810610b40dc857b131a33741f8819a84bf19a419582d30e761c8c01989310b82004c2de81bf0d3a25b412f88470ca619543d5863b0d7e267c23489910f2a085417b885b0f021bd45e8819b08ef127466e42f789ae150c42587f50daa11d42e58d5a84d30a8439d87230066170400985bd037e26841478269130a211c32986550d7e11a410a8a6684d306fc6aa85c1002616f4133826f1aee2e947d18a670ac2085408c85570d7d01161e9817b01a60a8439d87230ace17042de81bf0d82194c02289a11376096c4c2404587a605ec06982a10e761c8c2de85c10d9208540df86c10ca6159c0fe8931035e004c34e8717065619a44c3896d05b209a413d863b0ca211a44c882f7189e28fc08d84770dea17f41158045013208c4124819912321dfc784447789ae216c43087f50f0e065c24e84a308ee17447174045801e08ac2ca8c8d008a0a4405c45958106003c4c4877513162b847e280b90086177a17bc0131f4509ee01980131f461a6a134c2a10b7a06fc4a781f31266138c30c899b04721804134881681a7159c1e981fd126205ec2e080130b7a06fc34e811f0ea2051c0a082c11baa0a74360831706a60d5c10785950b6e09ec32980d312dd09ee2db81af04ce034c4a8893504660bdc2e9819304f62184158878712364354098804310e9174e4a885fd0abe18044d38fc11365034e38b81af05b2065c3c2877f0f0e1cf441288610dea18142e9892f02622bbc02185d50062254c43789650c4a08f421f820301a518162fe81f30c0a180449d8fc1128916de2db89ba8b2b1d043d886630b2a26ea3d8c9b703e6259a3a6ce050b9e39723a0c94b0cc6251a39dc6630cce2682391ca310cd2267210ac39309f2085213ac63b0ca219540878a1912f2236c15482fb04ea2002311c01302aa05022fac4ff1e15159e0df85459f6a396223dc2c5108d117e22a861687ff04b416c89ac87ab0e4c27d821484d3) (ReplayFast.packedGroup 6 0x3234222822b055235d410e8c1300761cbc43e86031115087610e8cd0855308ac474886b1256248448a8603013a336a09dc44708aa11440728a3f0baa04ec0958c1282772dc444b40e588aa3dca024c04504ee19c437c86fd032e049c7cd803f042a28fc01880e502760aa402480430baa0ad615a88ed11ee21a448582d511fa180c1c1809f1a550b5611b842d0026003c2de869d088608bc47d910b0d5e1af448788f50a8e17bc17a86db10a21cf441280d1043e188215ac42d001e16f40d78571025a253c4cd898910e61c7426c809b163e1d3c39e87e510160ad44c68443045e262c88585470d5e267a15ac603069d0aa609d8031085a0aa415a812d129e266c16a804f1312112426c898d073a298c28742d588a61114439898d0136180c5c742b5801e16f447685df08a61114225886911fa0f0c5bf42a988aa11440274277832e049c02285c104ee0aa415a81970436049c7cd85af007e0a8410a818105963d4c018804900860b54096898910e6176c2238ad513190b5617788f1121a23dc15785db085a111c47e83830fa10aa60cb81270b4a01140078c8d04f60cf415486110bb50ad60cb821b1af2065c09380450b8209de37e82768553170438982290b3619f213dc00f016e112405f42778cfa0a6c15f8180832f086c0938f9b085a00fc02285c1002616f434e811f028e050419c82c1053a1be4338819708da09ec363827706921c641548907144225ec0d7857109b6420c15a86411076209c39f88dd0a86043c50142a9885a003c2b2853d05520bcc26d84d705de0b5464684530ee608ac446877f21aa259a179c1af0a7a159438c859f10122adc3be808105aa420c4bb810f11960c045f242d58a7a28244c082fb021e2f9447142a9921a23bc26d82fb210619047c3427b86721a743588c531802003c2de910b085a08ec05f82a908aa1144271809304f6241c4f789c9110e27744a08383013a01d4630427b801e02fc13d82d5121a23ec47b88fd10d21c6c29d81b507c10b5617782d50e3626dc244816b17610aa613d800f0b7a442c21682f308a60aa426d8a21121a26dc4b389f513c628a40b583af0c0637ca154cdeb0552003c05f82d511f623f4485886911da0ebc301809f1a650bce6f5800f017e09ec17782a905aa23ec47b88fd121623b429d83af0c062fcc1f042d5835e0b544d389d502d60c7429d904085ab06bc16a895112aa05ac28e42ef89b613644e742d5835e0c9c0518aab1582141c2818d2e8553241c4f78a1f154a258213bc5af085a17042de86c7144a28bc1a485650e36136c32d82770886113411d82ee84ef243c0d7808313ca14ec55b848b1415065e0228013028e0ce40a082c1053a19c437c811f0436049c01f86af032e09dc16a82a90b5e169421682e508861134227823b04f637ac17782f3120221a42a181b511790bce0d783d305e6281c17b89f287a7270c4a989c110f2150c1938a5085e706bc179895b12ae0bde2a183e085e706bc1938aa513d221f42a1809b15550bbe48789f914562a944b442d58b4a020c00785bd0a5a314c1e142b9888a176a154c4db09ae282213dc5710ada23f213bc5af01061704088865b0915065e02286bd0d5e004c0a3833902820b0414e86710df2047c10d8127007e1164856908b032e09ec13b88c111ca06bc2b888e30e3610b425287f90f82151c60088d484ef004c13b427b89b6043c4714197823e3e6c216827b05e60aa42b88163063a065c3c187fd0b221292154c1b1085a2434487871b09b6152c367856d11fa110c2238449045e23ec4858869013217bc039903a84f706c447989b7137215c438d84db0a961b3a10dc0450026198410d81470fbe050210dc661024e3e6c216803f008a170400982a1043642b47e7846909fe1abc35e827b042a128c2508495021e394c0df869d051e267c38c88cd1f6a2e1a13dc42d037e1a746b68d6f1a862e7c6b48d550926127c0338fb501f2072c16c877113722e1c0b8427581362afa10dc661024e3e6c12f803e842f092c11341278436085c09380c589fa057c0624127842e0e4c0098127028e00fc02280830b8206e437d857d04d311b412fca6708ee097c74942178436004c0938147007e0114041800f0b7a13ec10b8bab03720a4c37d857d0e061bfc3da823b017e09a4478898d129e028c775426994ce04b447e8d15051e425c12fc49b1cf9086e022808304360e4c1d18baa8437004c10d8fcf0fee0b9a10dc127007e011410d82150026051c533423b801e08a4115824b0171086e04185c10df62dec33e421780263f3c3bd82e6842b366454e8892824f01140418013024e00cc15f82bd0582050415086fb0372004c2f084f3023105f647681231139049e02283390106004c14d829d02821bec33881b909f62fc2062c5370bc100fe0228083002603140a3814106720b0414e86fb007e188c0dc403f808a004c062814706720504160829d0ce2285c37c8661024e00fc0c0817d026106062f084510bb905f61af895d1206003c0c08255049e284c44180b7127e300404d89d9012617cc03a8c62807f003c1158d5d0452092c64689250462220c4e282b909ca00fc2c9417b99fe087c72d413b801e086a093ca450189039610b8228818b240c0d780450106170400985bd037e04ec4d680c502f61bec37e86f90536264c33e82150252)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x21ac17783e0869306fc1088349118e235c40a843700ea11da1a4c1bf04222b441a48495929227e440a843708ed0d261a480992181124e0df800f0122084443d89e113aa279446a88c30be22b4440a847799160fcc65f41b1843a00fc007869d0362110c22480912182026405a8477134a25540f988c288ef06fc007809104220f8423b88c70f7a239403a83f088ef06fc1088ad1069225244dc84370dba1f1a1a4c1bf04222b443b5830107e2251449a83490bde1b721f8c23d086e10ea1f0c1bf042221bc43a81f310d90d264a288c715a241820d8c5c1008a19f4019821d0cc200fc19f85a50692113c1ce864d028a047c1ee892b124a247c490891d118a1c742b6876b03620f821eec1bf04aa010c0f8439d9f3606fc06f80dd01b204c4108807286933e6c01f833f008a1be413a800f05e90bde0df88c7151e205213ac22904560f6c1248c3300e5087602286f9007e0cfc007844708aa012417a4073837e2494489892104e62472024c24d0451011601f85a52226189c01f833f0b4a444c022803306c616f4024809907e10126022803300920d741b181bf00e6083c4a34073808a00cc0248a2905ee00fc2d291130bfa01cc60089e280e701d42f9853480930bdc0da8045006637ac01f833f0b4a444c13a835d06c610b40418013001e06fc1ce8829104a1d5c1ee83c908ee026420584930092136c7e786af041e024c0c5876b0929012602282f7073a20a43ab83dd08ee026424985a5007e444c20583c9104a00cc6f5833f04ea01241ae83631f3610b40078073043a01bc0498a5f03f60d2210ec3c9036a020c0df820d0dd208742a38495901615b449d89f300ea297a249c35d06c606fc5098a5f00de01d4106893e80e706fc26d84e909c2284c45989ff14be01bc0398075021e08344634477807e0cfc2d29113008a00cc1b185bd07e3089c15c861a82a7004c0a98143057a04621eec39d008a0d741b181bf07ba0fc4107893887e300cc60043dd9042212c01f833f0b4a444c13a8049008a00cc1ae869d180207ec041800f13c2024c37489e50be20bfc35686db11aa14f439089dc873b0bdc01f85a5222601141ce85fd21be00cc60089e0873b0bdc022803f067e1694889827500920d742fe8083001e0f241ce81fb00ea024c37483d3886e326a1cec35d06c6020c0df8349045a17bc10786e912910d261ae8363037e083c4a2431d928a17bc4a442f7808a00fc19f85a5222609d4024835d06c606fc34e82f7041e21b217dc2cb03010bde019888d11160d742fe842d01060bdc374888e85ef17c417f90811042212c36b86ad0c8218fc43388710226220213ac45504e9012601f800f0092111c57e82f581764302179c73518c50b560df888310da21f443c827387062052024c63b008a00cc153835d06c6169401f91130bfa10b40df820f0092220c445888d10da136c11f905b0d1501260df804506ba0d8c024820f007e1e440198deb0c760a9c2d291130bfa177415f82cb058a0b541798a13135a24fc4c9827312f10bce26d868b107220ec412876721be266c5f388ba85ab37ac4ce8a29136e251c4c0827385e209140da825b0a2228f441285b1045a08041394049808a00cc2e0865b058a0602022c5a5007e444c2fe833f1f36020c2e08013001e06fc34e829d0c4e09d413b863b144e430459c840b01ca06dc02282ed0dc20b5454184570bb20a0c5d2865f0a5a043c46880910092099410e82f310f6219c43e888710da0ebc03c8c8a85e70bcc86f882110961b5c40085ef11a90bce4f0892b128a2c044bf42d5837e112c2ef815103e10ad6123824f108211145c042778c4e16bc2de869b1fae177402284450492186a0bfc17f10022b444288fa7111509d62de8449043602bc30d421d837e28ac44789e5129201d42f988151986126465e421b8b7a112410b861a832f0f7429d8fba827700c45c741278816003c2de80bb08aa186a072c40b001e088c06f80ba8093284c4418a1921be236c410884b1001011631381bf0bba176c1d381f0807f011401f81270b5e3e6c10d819704ee00cc02482a10d361b7c10a8a3f006203941d385df008607b409d833d2062030209dc42d0b82003c0df869d04f60ad43808841036e110c17686e10506197c0878091042204ec434890f11822f8c475413b835e15c4096899b1312262c4cf84d905a9030600781bf049207c45d68226809309dc0198197024e3e6c01f80450dfa1be4338804902760874060827505df0924114427588921114221842d0026003c2de869d04f608bc88586af0d7a09d448588fb121e23d42f78d8105b2353213ac2f304ea0bd4177895085eb15c40d78abf0136254c4aa896909b20bd416a4275936609d44b242f38ae206bc43d8879111e21d426c82f511160b562a3871d0bde40f436d40c1847609ec16a88fd12ae27cc38e8239018221f4177c09b19a103064c68957064206bc0df80c104aa2cb40f881b709b200c402182ed115a2b2c15690ea85ab08ec13d842d037e3344154845304aa07c40db803100860bb416a80a3129e254c44e84d9073a1da456542d591e223b44858893064208e430181b3055a3cfa154c2d511da027c434421d824e065c13b80450df219c4024813b043a0aa456d42d58146027443742a9832e09dc09380450ce2012409d8eb8843b28fc75c800f0bbe) (ReplayFast.packedGroup 6 0xcc418482e082a7054c1ae8355008a00fc041902300e606e40ad81a6825704ac4358b69112d054e1aa803f00260d242c58153057e2ce21a4c35d008a00fc04184770dd2408c31880730371054e02280330bc200fc041858b037213cc0a98a2685f702c488840738b8216f42bf858b0d9101c601985e0808b020c009800f008a01c4226845505f601cc1ae803308ee10bc374809308763d9c0c0407380e2115422882fb009a18ac226800f088e01147cd81310692123c271809304e610ec0398ae500f23012247c0710c56115422882fb009a04c422685bd001e111c0228f9b007e17040df86c106623fd4132809100f209cc0398ae51936172c601434985f616f4022803f0b82004c1a486c10662211c7fa81148693020c00986e91fd20c5408a42fb80e218ac22a84470b4a00fc041800f05f6123c37483530c4e08a41a4448f80e211542238045091e00fa17dc071088e1154022803f05f6123e282814485f70bec038862b08aa1134022803f001e138c370848f012610ea247c44d08aa10bc03c800f012617040db83370cfe123c2ea81ab193d123e00981bf0302194c328811a85f700cc17d447786ba0d5483342f5837e1a9a0a2c5c10b7a1b0419882f480e3169401f8013037e0514019807108a6177c1ee825503e203740c2427384e622b221bc6c51c890bd62e0800f0b7a1b0435f8dd9204602ec0e4c35f045101c60e4844b008a0514019800f00e20f7c17a808f05ee0d662ef85c10b7a0d6412786c1062606da17bc1bf1ed90bd62258443008a169401f80830b861704009800f0b7a0bd405d81a9030a0cc432386c885eb00fc02282b905e901c60e4844b007e011415c807105eb02342ef4071807e3e6c02282b90392110c22582f5037e084416a85a50106003c05d843700e20bdc0c58353035110de3ad894b127e251449d8937125e15bc1228aa9013e2e4217ac1bf0422177c046875b196e0bd4177c1bf091d072601f8045028a0ae401985af0b8206fc34e82ef0cfe1a6c21b8211087601e40e48477091f323c1008cbe88ef06fc7cd821100f2072440a842d08ee1d6c2228c9b091e28b4509888b139a27844cd8b4d11c21c5c2b781b509b220b42a48726891f17cc4f3860112a911de00785bd037e08ac1f080990786322c1f9887d13e627542f9903a8393170433f894b127e25144998669198e0f6c2ff83e1127501e60e48079127110ee04185c10b7a062c37083070d8110de2d2800f037e024c0488311041e0d5c12782470352177c22280ba87e3142c2ef4349817606a2177c145007e0cdc02282b90b4a020c2e185c10026003c2de82ef07860d2405d822906be2cdc36086c90dd219442484349807e0cdc2d281a885df00fc0a28033066e0a6c09a8445009a16f414e8045010617040df90870bbe07c41af8ab0857316f430c861708160cec22282270492177a0a2c0450b7a051415c8616828b011401f85c10cf2051410e81ab06920ae4177875a87c302d411543db92962514300892e869306fc18ece4b0ba23b72177c08d0bb9087619b8bca835708743918a16828b05142e080450cf200fc00985dd1f42050c5dc85a50b7a06fc2ed84450c2e023418e81ab06aa0d5c0f8421d8e76286c3328992811b0cec1774045807e011437c821d011a19c486083490bb90f4e15d8cb4869335740a2831d801e0ae405d4273837e22cc454827311310bd6554893684eb00ec2694079839201e446341d99a6234841e68c62828b114c2ed408d808a16bc2e08013037e19f404686af0ca611b40a28557023507260e4807106390726433807511a90516022808d0b8219f418a81c8811b1704022867d00661be401f833f0b4a004c2de814521822ce404681d91fea1b1a0ecc5a50106170c009800f0b7a076422784490786191a0ecc5a50106170c009800f03b2024c0c5835f021e08a42488405017507662d280830b86004c0078443017608a41af818b07be191a046c03f2182011437c833f0b4a170400785bd07b60c440db825104ca02ec20286c7011a1a845a14145843a003c0df814503b209d417a82111d72024217ac21d028a076417a84450bbd0c7603c887a85ff10dc18e42f58d3a00fc02286f9043a051413a800f012a3e6c2de81bf07860bd422984930692219c46388d711ca205403a82ff19160fd41f843498b7a003c1e18493012a06fc03c84950b7a003c1e1849300f202541a485fb19350d262de800f0786124c04a869d10da251449d83490bde1af465d839d875e250203ccad100f221b217ac21d18a2051213ac1d90363112c2ef4145801e06c435e85c1008a19f410e86f9007e0cfc7cd869d028a110c225844f04ea0bd2180c24f0bbd051600985c108da00cc7cd842d001e06fc1828095028a0c0443d89e113b2279446a89dd11861c742f88ad10aca205465e848f170d0c06019800f012a05142de910b002617042368f9b07c20e7411780990602231c472823d086e01d417f843a86032b441e98945129209142f7830108750e76019800f012a05142de910b037e115c2ec8921118a244c49383af15a2322a0a2c33f1f3616942298449073a01cc326814500862f121f0c1bf1116223c433888710da17bc03c8c8b100e145465e41b18b82011433e821d0df200fc19f8f9b0106003c2de869d0d8e06c42298445089632a404884930692)) (q (ReplayFast.packedGroup 6 0x16142e085bd0352430419886c881af00fc06b80db09e213b4832813c81b700fc06b84eb0b8213bc06d865909e2004c0df847506ba2c4223ac03f01ae13ac2788013022e0d1e041818a81b70d1c039803f01ae13b406d833f09de11d418781b704aa178223ac03f01ae13c42758c4e868f01cc01f80d70b0a16bc04184f109d6004c1b180ef06ca0b1408c40db807e035c27684ef0bb601cc1a380db01ae02c42de80af0c3a16bc3164347807e035c09ec4ed09e213bc275801301bf102408c40d780e600fc2c280830372114c22a80df01ba0fea062c2b30bb501ce06b803f0b0a020c03984f1037204dc062800f0bb606042238627011a02ec09e40d7807e1614041807309e206e409b80c501ae42640d3804506a60d1c26840e58cde134206bc03f0b0a17042de8a271e221b02039c03f0b0a020c2e085bd037e035c039830d08ea00cc2778653037229d4360833f0566430407281b688eb0314026807308132c345ed43f18b9a311a039c0d707e20c5401f85850b82004c00785bd08123c1c08c882f00e60cfc364906907be0bdc049407387e2035c18a80830dd200fc2c283f10026046441780c50352011427580730b82003c2428651099219ec37c85e1011a425405d43f1818a013401f8585010617042de81bf189e13ac0dc83f10cb600cc20486c1067e430415980e503e22e02204c33102250fc601f80830b8216f418086bf0d8e0cfc089430189d6122206bc0c5009a00fc2c28083001e06fc06b8091011e0c04129844d041e06e41ae84ef09250c06180840884a300cc1f840d7807e020c2e080130b7a094453a8475176613ac06b86c70913118c24540d7837e0944062804d01ae122223ac251018a013406b81bf08ea122632985e088eb00fc2c2825114ea031402680d70b82003c2de86c10d8e0cfc86085df08ea19643659069090f111c22683c288eb020c27782b3037218440934431837e0f4a204c04d07f706fc2ed83d3806642221dec44703720d2627785e0828b01345ed40d78106004c0df82c5177607c45da86551765031606b80c5007e04dc009811506920514062803f01ae04dc04185c10b7a313c0c5901d1f7d0d260a280c5007e035c09b85bd001e020c151858509da06e422583c300260944834902e84a3004c08a4145801e00fc2c2808309da06e4225809301220c4415181bf05ee051410740c5807e161404184ed0372112c151800f037e031404982f71626051612881a8818b00fc06b81370b7a003c04182a30b0a13b40dc844b078611440628617067e00fc04185c1002616f45d9811320d2404c7f486c6818b00fc06b81370b7a003c04182a30b0a13b40dc844b0786170400981bf028a02ec0ce80c5176a2ecc08990692021051601f80d7026e020c1518585002606fc0d490c106a60d540a282870316195c08b40d7807e161406b8357034d0ace337871282a701d439a8c9a81af00fc2c2808309da06e406b839f09a104f684c803e81af00fc2c2808309da06e4151800f11f2031405d812e818b0cec1144073807e1614041800f027a429419b859b054201cc15184ed037223e42298229017501ce01f813d05420cdc14d82bf0ce61782022c409072100fe041803f008a054c03981b9018a13f415983370d220a72062c0d7008a020c03981b902a600fc3688ba3077a0314159c2b301ae01cc01f80830b82004c2de818502860d221dec2b301ae01140418073037200fc2e080130b7a13ec83c81850693289c7888349082e3c721a4c5bd144e2b140d342b3808a020c03981098fee06e206bc045010601cc0dc87f7007e054c0398045010606e41de83490cc2047c26a85c10026042419f90c1092a19f4520849d08ea13cc24382b307a6035c4e742b3807e042419f85c102a601cc022808303720ef41a48013092a19f45208113093a11d424384f32182198408f84d50b7a1b1c29683ad07a6026450b89cf0566052c3af87650fca1cf41fd83e10162259c446843f007a2bd21fdc9cf13ea1224218856d07f50ace0df82b313022ed4251c62d0bb5044e00982e1060e0c0c08a40d7802606fc06b8aed0229035e0418315022606dc0c589810462035c037878d111911d601f833f0b82054c0398045010606e41de83490026125433e8a410cc2047c26a81bf162218ec32c86af094228845048539142e159422d847489430aec575879c893b00fc19f85c102a601cc022808303720ef41a48013092a19f45208661023e13540df88b3093a13cc58888b10c76196435788b70aca116c29c8475894a11d43fa87fa893b0cfc2f08bbb03da176c5bc81b6892b0cfc27e86711671042601f815300e6011404181b9077a04241a4c01317460d221dec03f008a020c03981b91e2216f42e08a270d82069c1a98357066e1b240098495215a127473f8a7d094219fc25182f70779128e00781bf0122083403c8c9e8943289c00981bf02b606ac27a849f8ca6046224eca270b82069c19b867f06760d5c09780830372003c2de8b3307862df4316875b1d42004c0ad81ab09ea045a24ac03f144e170403985bd1e221b24022808303721fdc29644938a161782248c1b503662192128c00f04a2091c05d448f89f6176a23bc539156d042634881088877004c08b4349828641e427e8bf082b7198427e821d035501ce01f85c10b7a15fc2c580730d7e) (ReplayFast.packedGroup 6 0xd7c1b18bbb10461ba479041ed810600fc06282a3060607b412d8bbb0262208c1ab835f0dd2127a12dc08306ba062a0f9c1bf049207c41aa822883db0c0c04185c10b7a07b40f982b3045107ce01f83030106031415181bf0026024417a81f30892013416584470bb6208c2d7825b006201cc00780b702a2043c182838105e60e6a182c03f0b02004c007822f0b5a132a179c449001e02dc0df82f3193a0c14189833183fe3842189c8eb013621b2182cc9d01b62bc40ff893885e7112400780b702f6111c1ed821f0946340c06d840104de21c44b9807505e507ce2c081b909d613c40f94303807e03142c0808305460c0c27782e28607020c01f80c505461782180c581037212bc21042f5807e03142c080830546004c0df8443037213ac2788b11161a0462062c073010617042de80c504760ace1a986e91a0d09f62788b1084b70c3417a40db837e33ba06cc4751fd6039a062c00f00e602fc01f8083002606fc06c80e7018a036c15484551f02044c0dc84eb09de13c42f081f383de2c4206dc00f00e602fc0df825c818b031406d800f00e602fc04881bf19e205ec49782011a31036e06c80c501b6003c03980bf012209f4159825b127607cc4ab425b9bd6096c4a281f312c9096e301892f11da259c4a782f1047e06bc2ba8323055e096c1a88a4b129a1e1c44e8199021a058c46442b39366254430189a684fb06fc6758cfb1a7610ac69a40db801e01cc05f803f037e00cc411875b01b5031606c80e700e600fc04182a90226031413e803310460d042ef8255036d09f6041803f01b2039c03982a90226176a062c083007e036407380730552044c2e085bd06a609f418780c50d8109f61ae8083007e036407380730552044c2e085bd0bb6208c36086c906020c5413e411389da114c0dc40e7807e17042de8579167d03660078073017e024401f80d901ce044c181875b06660acc170835f060e02541828e430bb50c160078095017e06fc1824303801e02fc0df8303012a39ec182c2a900f2319c2e78c5a8607020c009800f060e0b840c583550126211c22a82b5837213ac54941138106044a073c08301ce044e7f5847481cf0364073803f0106004c0df8113037213ac27883e5056a0b841aa8b10856b004c1818ff2822711343ad833305663002073c073007e1704009800f0b7a16b41e183c70a521af4075875b089a28da06cc00f00e602fc01f85c1002616f40df80d901ce16b41e385290d7a03ac51b844f0552036a075c4ef09e219ec09f8f2881cf03640078073017e00fc04183130552113c073847503720f9427584f1011210ea073c0831fd503660078073017e020c07386e9001e01cc05f80d90b7a0f0c07382e106aa211c1998357012200fc04185c1002611d435f906904fa062c08c809309e206e422a80e307f5039e048800f06a60d7c1ae830906060c1c04a8c9d00f203ac073827d0b7a00fc04185c106021afc08988230086060206cc09100e60ad41af8309060e0d8406c42b585c20d541ab8333108e0c1415a803f001e020c2e085bd078641a437486be862706fc06d4305801e01cc05f80910106004c08d811903160ad4049845310990ad638f836081b3003c05f80951c860aa403c8c64812300fc04185c10b7a2d0c048808b010e03642768453037215e42c183050d9103665a1809101b2038c043803f0106004c0df82b50bbe176c02184ef037211d43298114856b2d0c04880d901c6021c01f808309c611d4128c1b909d6154206cc0d90a160c4c1ae842e81b32d0c0488251156a0ad406c803f0106177c2f084e309de11d40dc42b5856a08aa128c09104a22d0c0488073007e020c007827b017e16040dc84eb09e20cc2269c013027b13c409e4331810e10ea128cf8104a10c4e198850a85ef0e4460782f71a060e6468042f7939a180c4e040df8ba2348a048c03f0026024427584ef09e213b402680de856b17042de858f1a0e1c042718616812306fc04884e306260bdc5fb80830b7a06fc30d861905260ad410744a3801e086410f80b71a190e6e476896510de25ac4a9895512b615dc38e84df07350bde01f809109c6020c17b82a3037e0c4c7b485de85ef02442718073001e02e411582a905ee1d6c68542f78122138c01f858309460bdc2ed44a3810600fc048858303720c4c27183a7094600fc2c1850b0bba0bde17b82b2894706fc1b1820e893b02e420f8df686b3064c378890d0cca23c2048cb430106003c0df8475037202442268b251fb502460418475037201cc01f800f0b7a0bdc0488361088602e42c7861b180200cc159835881232d0c23a82f7007e003c0df80910622083c127849d093e0acc2ee449f8b8216f47fa86c0893b003c0df8b4308ea0244188820f01060ad40dc4361807e13b41b04493888610a425781b888eb00fc2e085bd0af22b72128c2510bb50d8601f80830b8216f4225836115ba06e2154c2a911fa21f404d895686cb23cc43a809b12a1036e69d85cf19f5035e69185d119f501ce1b280d701b63764039803f0b0a020c2e08013001e16f40df84750372114c2278455078642648609069026e1b0424f85da88eb00fc27684ef0b5e0d9406b80730b0a16f466281a9218218741ab84a286cb0e8403940e9837213c407443318066176a074c0eb01d209541b2413d89d6045a06dc0d7007e))) (q (q (ReplayFast.packedGroup 6 0x23ac49d80a30c06037e06f80da823b01cc0228219010606e413d8091028a003c08e823f04b6175c223845507220aa404980db02a63bac49d415383da27540a9887c84b7086413d800f121625144f0825b0892024c0a9888a84b727cc05180db1fc207b211fc21904f60fac226844b089e27cc4a28391055207860f680da823b01c40488083037201140a28073007e004c00785bd0b5a1c5408e844d15c208fa08ec21904f6003c2de83c30892111c049890b128a222c4f0809b00ea0acc578404580e200fc0418013001e16f402281e10b5a1c5429481b9023a121c4b2411d810606e430f825b12ae0a8c200811c84b7187c04181b9001e16f41f783c3047f112c1c8811d823a13220f0c073008a23b4048892f028a00fc34e825b0b4a158c2c0858312ae25ac1958b4712ca1d6c11f843303c1096e0488045125e05140398083037209ec12d8453089e1154224895512ca255c1c885f304ef09dc13e8eed07ee3b9213ec3f907ea3bc213bc1bf03da33e212dc27b125e06fc0bc83eb0896255c154839103da33ec67b83f319e907b60f682011a5107b61008abb1a6905e6437892f001e024c0a98954808b05140388073007e020c007822b049207cc114832f01ce06e4646804501ba013405c90951e610516039803f0106003c2de81bf028a05e42c081b905a21124223861908e60a8c038803f0ef2013408e8f3082ff03e416c86f682f3051404185050372058e12d80e6828b01cc01f80830026003c2c187010df21e3c0dc8145049240c411380c1191a0114165813f09a10516041803f0b0606e44208073010600fc2c181b90df21e3c38085fd002606fc151860f0892110c2038f8309a204fc0a2815117250516048800f0126020c1af818b06be08c40398091001e024c041803f0b0606e421680710c761a7403c82e1090a3d8c357814511d6231c49a894902c605fa0a2c68902f21b740a282ff11f505e64d189ab13721a644d2414582c62a0436e40c5835e06cc449407182f2051413b8071018a01cc04181ed060a0bcc15a427786a60bd20f6c0830dd200fc27884eb028a01c42e080130b7a1b0423d8118828b01c40628073007e020c00985830e021be40f6836305960b140a241ed807e031437c8583002606fc0f684eb04f907b60418277037105160a281ed03710ad6041800f0b7a06e416882b506810b46205845f09390ad6197872884b700fc2de85810606096c15a417985a200fc009813d061201c40628073007e020c2c187010df205e40dc43098106004c01f813d0612122404185c10b7a3fb2184c013022e046c163884685a300fc00982d1027a0c162de85c10d92039c03880c500e600fc04181b906120d4c1af8c7902890b4601f80e7010601cc06280710e021be40bc84d3037105e60a2836304ed05162d791150106004c00785bd04ee0b2c09f82d10ef21342038c03f037e004c039807102f20d842e085bd050e0c3c42386c7018a1b0437c839b09e20d4c0a28bb50106003c1688304873704fc39c8b1086c301c40a281bf176a0314039803f0106003c2de8355161a0b4615184ed022606e405c81db88a2089c30d414581063fa423a40d991f6279c0ed819280e3020c06c8083007e01c427681b90b7a003c1518451018a23e40398c8d0c3611e413b4071810601c41af81450dd211d416881b886a316042c1861685a30d2401f414597020312038c03f028a13c40388303060901c601f814509e2031404185bd00e206dc3808351037216041684351818a1c042de8309065e0d0630c8333888e1872184c0830b8216f475a42d181ce096e197861c828b096c0a282d1036e00fc1818349060b03140418b8103710c0e23a830901cd0bd618a849e85a300cc168425b84b6014421885dc84b703143808353028a00fc04185c104b619ec277862703720bce374847484b70d5401f8fb90bc1051601f864b0bc1031601f8083018a192c0a282bf04b60bcc23a81b909da1782179c14506ba163215ac2e101cd096e0a280c5057e00fc3258180828b00fc06290c702f2020c009814506ae0d7c2cd81390dd2127c08a4145818a020c2e085bd028a06dc1968eb484a315dc0cd4145818a00fc32580830b82003c2de835305360a742628139096612fc0dc825b06121b24296814504a1096e0628353053a00fc14d84c5010612cc0dc84bf0272192c2e085bd0d7e14b412d8145889e112c0a2425b818a0a7401f829b098a020c25981b90272192c00785bd04a30f0c1518449028905e601f85c10b7a06fc5da82bd17921a0c1438677061e1b02062c091007e020c009800f037e0314151858105ea05e40498449037213ac278825102322c445da82c5222109460bc8083007e031415185810122003c17a8093089206e4278906509de10240628091001e0bd40bc8093002600fc2c0808308920ad20f6c4eb02310726059822a82f3020c01f80c5054606fc0bc81c9176a08a45868bc6839300fc0f681790106170400985bd022a046c278848b08c6094436386c90dd20cf40e44251865e0724170417983da020c01f80c505ea1604048807304b600c4128842d089209ec03c8c9d056624bc464886f12aa15240bc42b3843e317212dc03f018a096c2c0808305460ef404182a30bbd096e0f68013037e096c5c98f6703e1096e0628083007e0a8c2e085bd06ae) (ReplayFast.packedGroup 6 0x3f6a06cce69018b172c7034091851e39ba044c06300ce3702039c67f0cf62cbc652858500e313bc0dc4047840e394201fc33b066a04fa01bc073008e01c42e0803f006e13bc275865d09da13c42048079809a072430985da808300c401e8041156a2eec4354073808e00fc01b84ef012213b42d784f109aa020c009800f0b7a01cc4978967113a254c15d807912aa0f8c1f683b700de26f4437843f047a412203cc03f006e13ac039895b0a8213b44a9837309e222742778967057601c431d8631077200c40208bbb122901ce02380710b8200fc01b84ef09d61964370807309e2031432e809109da16bc26a863b0106004c34e8079058a2eec09e8031009a09542ed8fc1036e17f430783170112036c06c832d01ce24e447d89e313ce269411981930e3603b2073c0e713a628c40748a0c81cf1c5c07388f7126e273c4d18193046603b615d82f102d9039e073890d120203a615d8cb081cf1c5c2bb81930eea2174504808105761a2a06dc0c5112622a44588107117e1edc455408981120fb206cc0d9029e1d7c3b38af310760d643458a3081b30ab415d899c80f300fc01b84ed0691011e01f803709de13b42f08079007e00dc03884ef0b8213ac32e86590dc2011c27685af0b7a0b1412a81b70bb62d1c380861c80f300fc01b8073012201c42d184ef0b8213ac32e86590dc2011c06c809909da0e442788013001e16f410c822b08f2092c10b8053074a1c04075813f0d9204f42d684ff02ea06fc06d80791b8a36a410085d11276376c1fa8ddc81b706fc06d8dcf0ba236aa06dc1bf1ca635a472a8e511982381206cc03f00e600dc03885a309de1704275865d0cb21b8402384ed0b5e020c009800f0b7a06fc34e85db0bc22c3412b8b47036e17f409e870102ea18743f183a5044a03ac36480e90b5a13fc0448d0901b206dc112821900f2449453540d999c6339c1e580d880f3018c07c82d903223c02023c4ed09e213bc022c04d081100de0488073001e16f406d8153006e01141e1804708aa1144049839101ce01e432289d511f6027443d4079840601e2073c8eb1276027443640798b7a003c1e181bf102a1cd464583f513a9011e01b815301b60264039803f010616f40dc80e7023a033c85582a8808b00dc01f8083001e16f42268a3703721c548668474806f054c06d8099008e01140488073007e020c2de869d00f206e42c1835104562454476895712ca1d6c4b58037086641ac0c940798122003c0a985a502f2036c04c85bd0c2e1c0410d81450896024c1e187bf00e603b45e98071007e06fc7f190d7068e01e464d8f630d5e0bfc49c89d5102a0fd46454145808a177a06dc045007e020c0a28047012201cc01f800f01b6058c0bc858301ce05ec05f832f047505ee0df822b125e1d6c67d82011a6905e60238045012201cc01f8083037206c40078179191a177a0bcc5bd001e0f0c041822b125e255c4aa89650be609dc1c8811302f1058e06d8047012201cc041800f0b7a058c0dc8455089a02e41e1822b02f1058e06d85a501ce0c0c0bd862c81b700fc04180db03c211340dc858302c5078606d8045007e020c2de8351036206e206dc04500e600fc041800f0b7a036c24e81e106a2044c2ef41e1801e01cc06d80bf044a020c24e84550372039c18182e081b700fc04185bd01b606e40738351019e04761978a5681b702442de800f0106189c30b861b0e022f4c10b809318ba062c03c40d7991207fc1008c62808f00fc04185bd0432054c02380cf148e186a023c00f00e608640a980bf008e024401f80830b7a036c06b81b90af2160c07383030e2a078408e875b1a6634d4100893b073a24e208ec091001e18b4592811c83c3003c0398219017e037c3ad8fc502f70d5c17040d7801e01cc10c8153017e011c022809101ae11340d840d7801e16f40df83c3023a024c071845308aa0bdc06b4153808a00fc041814585461604171404784320114039803f010616f402380cf037203b41518b8081db16f430d84550551033e2c085830c39011e10f8091007e020c00785bd008e16042bc87151d0a05ec74b84c1096a3a848028ae2808f054c10f809100e6020c0dc8e97040223ac18980a3089224ea022c09100e600fc041800f0b7a05140228219019e16942c085790b0602fc38a8b470eb6037c154825501da011c1c8817b82a63a5c7428e7904020fd449d40cf808a08640a28073007e020c00785bd037209ec067871509fe05ec06d81d98b9634220bdc013001e16b40bd803f091a087c0a98ae31b8e3a5c07e846110ae3d820a9c21f037e3842067c073008a086404181b904f602440a2800f037e033c224844301260474189821f06620bba08ec0db02a60acc0ff893903b20f441eb8d1c819f047403980450432020c0dc827b0122051401f800f019e0e5c089844b0552024c06d81530566180c49d8b2d00ea27520a9cd351a66081464e40cf823a01cc0228219010606e413d8091028a0e440a980cf04ee17cc0f082190552028c22788fa819f01cc0488145008a020c0dc811d02a6086406782a9043e113c4ea85f31d2d033e0398091028a011404181b9023a054c10c827b019e113c4ea85f31a11033e0a28073008a086404181b904f6036c048811d02a608e430f842d08ae21f41f3806f019e1d5c41489c10b9618920a9c21904f6)) (q (ReplayFast.packedGroup 6 0xb1c1a18de30b8e3782163ccb31a4e3b641018f1f21ca31320c5cd910686351a006c40f21ca061c0618459021615e4297854d0aa60034207811b0316045a145c307030e179420780c308b2042c41b8055058e12346d7836f07ae17341d1889506d20efc2bc8f2907b20a2c1788d4e87b30f642e88cde87b300ac2e88d4087af0b1c20785e5018613fc1df8369074703f407b8d4486d3103c0c385e50186116408588370722112c1e482c7001e36bc1b785cd06d243941f685a11e522b2463f8c1f1b6a33b47a18dfc86d30b1c20785e501861164085839108960dbc1f685a11e520a2c8734307858e008400e8a8a858f103c0c385e50186042c24682c7060e0d0e28b8342860f007401090e518110b1e0618187058e0da428b85cd0746103c2f280c308b2042c1c884ff077e112c276836f051613342d0830686d30b1c20785e50186042c2468343018611640c3840f0bca0dbc1b483bf0722042c22585cd07da1684794828b0747172477b4369818611640c383690a5e15e40854369818611640c3840f0bca0dbc2d0810b1e5217341458da501923b1a163c0c308b2061c20785e51b5e0b1c1df8ac3021615e429785e5077e13fc24683430aa603ec77c82110fe244341b482d3074634e463480d707ae2a9a1d1c02b0ba2359a1b4c7f1221a1fac3ca846500c605cc0318f0103ee028406b434381f60b7c7cc8f3d0fd61bac3ca8bff0c390b1e03180c308b2061c20785e51b5e0dbc1e483430b42020c085848d1e52439456483690b9a0b7c7cc8407058e3f7a1b4c0fb06d20e8c6b38c1b1b3e3d0c63743a38192387a1b4c5c91a710d0e2078343072213b40854343881e17941c8810b08960c1a061c0c306d6103c1c8806b0bca0d0c2eb821383a642cc109434386d6042c207800f0bca0dbc30b834304a5030e06183690fad094e0c3840f0bca186c30b82530e1d0da61b4840f0f420e4425483a305690da600683691c9a0c562e68e9882cb080c5a940c3862a030c1b4840f02ca0e441d1c5a5030e103c2f284510c36185c3d084bb0e1d05961ec816507460ad20b2c40f106a17946a381871b2200346d78467077e393425a84a921320ba41b38d8d0372362c366855d0ab62c64563816516cd0ad629282b487b3103c1c840c3881e179406183bf030e0f0c0858579159e15342a9806b001a3b446568ddf0406046c13382a51d59030e1e48187081e36bc1b583b300aa3b4468f8ed3195a377c10182df03ee1e643a380c321ca31221b4c40f0bca0e4408584b508c6041c1df43159cce061c20785e5062a0f0c1df806b0a4a147c1c8810b09da12ec1838451176d0c56085840f072212d425483bb081e0034225810707da157418a436796c20b7c16d8dce862b047c08b811b21ca062a0c3c00d030d0c1e0dc83ed0af20efa163c20303fe391a006c00d06d5061e01b840f0bca0dbc0c383bf0a52148c1c8810b09da06e422884310c2d09fe13f801f0032309213fcc870036301a0c3c187006e0d320edc05f00c6337a0c5c2c714c9061e0c58a55030e103c085842f16162ef45d9418b94aa0f240c3840f006e17946d7836f06d61e84258845f07660da402a842f0aba156c1ec818b0d86098430e418b822e0b1c3d088350e02062c13f8213185606da0c5c48d04ce062c1b38e19184a389c6438dad19e603e421d8f1e83171f5c2e8814f0316035c67882a519bd062e7098e051b52308423880f9004a3e120c3c40f03160d4c1af84570232046c3ae8307062a061c0ed839106d2112c36186ff0371117e1c887a10986245a0edc40f0eba17946d783bf0a520e440ed81b88317062c22bc40f0bf216cc01b85e506de10bc65183bf0a9a1aca21dc2030402321a217c391089615541f6418b881e179408c811b0eba16cc0c587210aba0efa1b3c5cb18963b546908de1085e3aba1a8c3a30371094e2f283510215084e1b3821304a6186a140c281036d0b0e32582c317c20e4a0a6c2bb029910c635c85c4885f006c0128a84885701b45418195082e153c05f819f0a5d102654c84f30371101e6488c6d18ce31fc0118a9087f7123485643eb80c21cc21f3c63708d211b41b88ac903220acc346847d0c161bbc1d385da87cb41fc85e87a087b700b41fc8f9717a10ef62468c56877300dc40943b78b0a04dc0d343a589e228da1cec4d9195d0e6e16580431ea50d861b6874286b313b4265434d86de29821a4c3f7043e3cd21a3c41503710d064df8e2486630b7c3044313802a004c5ac430fa14604ba184cce100ca341217bc2f519a200ac17b430589e24192181d099025e16243d042ff843e0bba17bc02518250bd60158027181d0bce032851520050bc60158cec85df00ac82542eb803e317a171cd01043e39aa15ac51f03710ace34681910cfa0ce428442b18b12061213ec581213d08b653b822c84ef0ca43d3425b80b61a9212bc1b30699095626b847684a30ab4286424f80be3f9a125d09b1a8508fe2b78bc2847b0ac45f4421b81e6424a102c065162907d603381f483db14fc5f241e18206293a0efc36f0f3d06c619582508327162466541918c5e421a0bdc337173905e631c8ba882db04045464163866e29020a9c4f51645053e01181de828b15ec719411d82060baa083c4f3130503b607c8b7481d31a343178659061e4242073c67d0b0619ea06dc211049e) (q (ReplayFast.packedGroup 6 0xe744d64217806e020c2f780df8dce26e206bc03f0ace00dc17485c100260b6410b80d707b207b44d784450886268c4d280df02ce233c087846b1f8e26aa11fc037045625441b283d30a32344206fc03f042e035c0f68447002616f48608fb1025e05ec30c813718f608ba06bc56705b200dc174803f0106085c2e0801301ae3fe40dc844513460fb40a289a50806096406f40d7842e159c16c803f006e0ba404185c10a5e05ac4d781b909aa13c427b84fb09fa26b44d58393136e116c21485fd047e059c467810d01ae19743218e90847f085c2b382d9006e0ba4860812f02f626ec08f823e842f159c16c803f006e0ba42c0857b0b1203044d689af02ce233c10b8413045625441e7845b05ab043c4d54217807e084606082b283db020c0dc842309e213ec1c941818af606020b5c0370106003c2de85a50a5e442a06fc95106ea0b8a06bc96f11de05ac4bd40c18b82004c857403f88be00fa022c3d70b5500fe01f803705d2003c2de81bf134e01141e183c70182254406f81ed03020f7c06b842e83db00dc17489a7008a003c2de83c701822544009857d0afe18742af88f50146342a0c0c03701061704009852f1ff206e206bc1fb0f42003c2de83c3037e0f7c227844b01ae0b5206fc1bf074a0f7c227821110ea24d406bc09f01ad03062de800f008a0f1c1e1803705d2269c01f81bf04562f4c5fb893501be185c060844d0749037e009800f006e0ba45fa88f5010617040df857d067a14bc10b8ff910ea0eec04e80d6818300dc17489ad0026003c2de8045078e2fd447a85c1137611dc4c3867f028e04b43348d78808b00dc17489a7007e020c2e08013001e011447a80c10a6211841ea857d135a26ec06f8477130e19fc0a3812d0cd232e206fc0c1010600dc298857d0026003c174804511ea269c2de89510c3a157c05180de8183004c007803705d2011447a89a7007e020c4d782e509e207b42c181b90182254405181810e1619bc1e983af180226921e9c3431a65060604184f1108206e2060c583006e11e4387833d0cde03040c041ed807e00dc17489af134e004c007804511ea15d404185c1137611d4195822b17a611e423b85fd130e054c42d8f41056611ac7b18111021e1b944b788cf109e07b20a9c03705d226bc2e080130dea3d1434f86610cca26e47af89b702a611aa172c0130b8211b41594045807e122415985c100260f4c09b846c807f00dc1748013001e16f402282e508fa121c01f861d08be269c47a855f09123dec4d74489806e020c2bf8530807f004c2de822b007e203a243c037002643040a0907f027d11f61728045006e004c0c68141027e118483f847708be11d223dc567006e0b6416d8e0088ef16f41158bd308f21f8c30b4475806e0ba44d385bd12a218742af80a319d634cc1d58d3c85cb011401b82e90106004c00782e508b20f4c22f88a7134e23d423a89af0a6211842be89ad1376048c26e847712a2028c66844778456115c2fe823f847e261a23ac03705d2269c009800f07a623d423a8951014613fc23d847d130e048423b83ab19ad11f601b82e9134e004c00783d311ea254405185c108da16f4150907f056e18742af8ac1075634ca23dc9a712a2028c01b8d1088eb13fc009800f006e0ba41e988f508ae261c090847708ea35ea23bc5670026352c1258ccd07ea0adc6a44475806e0ba41d58d6e88e3159c16c8567006e0b6c6a94461806e020c62a417d82fa257222fc567006e0aa222bc59b1ef90f4e2e080131586426423642e5808a0ace01b85330ace0ba47af89af05530b6483d40458ace00dc17480830b82004c00785bd078e011429788370afa15fc3d08141055219fc12f89ad13260b6412542a9806e003c2de8045106e004c1e380830a5e15fc0a0857d0b4617040df82a10b3619e47be80330c3a0a6c159835309160a1c08c42738ace00dc7518dc71cf23a3c6ba82db0c9d01162de800f078e0f0c292804505ca020c0dc844f009a0eec0df82110722004c5d98463090a0614139814107a6379c1a9835f06ba2f4c14d81f105522a740958c0a87a7113c02681bf089a2ed41e98c00808b16f400783c30106004c3bd87f7027a11fc5d9811909de060c77380448213113c084443b801e1dda218cee7027910be10889348393176c2f0861303e607240264409801e16f42228408884b13f4247440f89ea1a3c27e8b10880f145c4d743ed8b82004c00785bd175e11b21ecc037010615ec29843d78b961f821e4c5c100263fe425683c1830a05021dfc63708d61ee46d143b3843e1bda1d1c24704520d4c10743698c6e2f34292846a84c70b741314351888a0a4a1a3c405068d0d0e10f8d04860f00dc60a416f837213bc27a816e85e302bc7d842e785ce0b6416f8ebc85cf374416d8dee858f18dc6d88f4c81df0e7c03682b507820eec077428b960a046a077cb3301de1fbc1ab901884a701b464042138c7206e417384b908d9077e07e8424830f3e6c1a883928187126c52d400d8bca103c0c380c3001a0e4463a87a10766094c24685d70426077c14583430b921744724428b8bca103c00683b3072231d412985d7030e084c06190dd03bf062c3d0848d068639c20c5cfc91bc100361d980c30bca103c0c3828b001a4404085848d031603dc1df839108960f2400784591b5e0fb42d08f2903be) (ReplayFast.packedGroup 6 0x10601b82e9008a160c4dd85850b0201044a8823b06ae16944d380750bfe18b44d94075806e0ba4022800f0af226bc2d185bd01061c547bd4045806e0ba40208951007e020c02281b900ea115422980dd03e6177a03ac03705d201d44d3804112a22acc4dd803f0132004c0078b33017221d40ce808d026e012448d88a701af26cc01d85ff171d01d60418045037210b401b82e90082254455989bb0e2e00fc04c8013001e0d1c1518449088e110c1f08531134621d44d989a511ea26bc0da82450a760cac2bb80d7114a01d456f8a5f0e9e1dfc0cc8167119e137c16a4075934a06fc03a83a31269035e0da84e7007a167c3ac881e808b00dc174804112a213c427784ed039200dc174800f002613c4453804112a22acc4dd8045130e0c9403c85c109de19ec275803f010616f45998f2905e211ac11d853106a610c41e14045806e0ba40208951066a1a1406b823a808300fc04c803705d2004c0078219008241fc34289bb11ea030426a84f109de229c4db82bb008a0a8408f81b10f061d8c0a54045808200fc10c800f0d0a02fc06080d706a600dc00984f109d6160405b827b0106011206bc4ef01060a8c06b817b0535035e2778083054612cc88a85e0808b16f425583010a5e0f1477381168083086401f803705d2020c02088a509e203042c283b703720cfc02240c18106003c05f827b0b0206e2020c03705d2261c190803f0106004c0a48041027e1a8c0ce909d137601e402281b880f3047c01b82e909aa12c425984ef09da26dc4d1866504a239bc1cc8e7c808300dc17489870ace020c009800f037e07f4090828f11ea289c2c28041008a06e4255831e808b00dc17489bb043200fc04180450a6226bc7bd855f0c02269c22389b2808b003c2de8253080a113c05d4041944e00fc2e085bd05662a7c03984ce807f00dc1748013001e011409180c12132117c45388f50216261c090803f04562544668821f1ac100fe022803705d2003c009845f114e048c060909911ea042c4c38121007e020c15189a30b02035c20181b909de04ac4a8847900f20104609412b806e0ba422f80c1010600fc2c080d7080606e427589ab09de0a8c007836b008a004c4538123213223d408589870242268c09584cf07da05146b58373134904ae4db85fd0b82198433d860f136608e40d4410b808a00dc174800f0026117c453803f0106030415189a309ce048c84c88f50b02035c83f8457054219cc4dd89510cc226dc19485770576042c2fe84031e8a06e442e84eb010226ac34388d90c76144c6f4896e8217117c01b82e90246115c4a882a1007e020c06082a31346160406b800f0b7a124c1e289a50a5e118c17183731355030622f803f01ae042c209822b081a03042c48123008a00dc17480e512a2334410f82728217048c06b8045007e00dc17485c10026061408583ed08d20514204845f134a03944d183751ad50396009800f01ca229a085c123007e0114085808301ae05ac0dc812b02b610a42e0817d0cf2183c383829b057e17720d4c43d20b905f600981bf006613d43478b1082b71704348867c825700dc0858013008a061409182e9054204ac238825f135904ae54e82151165042e0098045030a048c06b803f006e0ba404185c1001e042c20083930b6a0c642348f490e160a840d58a350256229c54e8d78825708ac091804508e211ec10f817c8247011401f801302b600fc04181f105462e0c0f8803f0b020114009812b027e06a41ab835501060a8c0dc82fb09de048a0f8c03f0b020114009812b027e06a41ab835501060a8c0df81f107420132095c03f01060a8c06b804502561124223816b009a12fc2ef82bf02620d5c88a412b807e160404182a303720f2425984ef025605ee15f85e08257035c2de800f007e160404180370a5e0f140dc84ef0546004c14e835306ae10c4091c0450b4d035e01f83d9008a048c2228449009a035c0df8473025600dc1748c41183a0eac61a40d781ae048e09182b282b70ac40a04123807e00dc04185c10026030451d8c59084503964d6812311e9035e01f8045006e020c2e080130b4a16bc06b848702b610640bd80e503db28ec159417b98a600fa0adc0d70b4a00fc1ec8037002608bc15982b70e15035e06b803f088e11241ec8567006e0ba42e080130b7a186411782b30eaa0adc150815b0496085c4c3415b807e0f642b3803705d20b6411f89ae81af011401f8449088a013422385a5037e06a41aa83572111011601f80130b7a01142c490c11f6204bc0bd813718f6035c0f6822f01bf111c30c40d7808a43042e0803f0b1204bc09b817b0cfe035c04181bf05ca037c0dc815b1bca17446db40df80be00dc00785bd2216100c27f8dc71b9a085c61b8dca808b011406f803f010608ac12c8613082610940dc404581be035c01f803705ca011401b82e9010625441b2821f0892371c0c0841307da26bc0dc8dc309e213dc11642e581ae3382116c9ad08b626aa06fc0d719c2037c01b82e908be00fc1b284490749037e06b80df042f159c01b907a81bf08ac2fe803f0c2600dc8288bd307b20ba40418013001e23d44d789bb136606bc2b5832b075e14ec21c821705ca21d4116869f01bd0ebe01b82e9007e269422183a5842207b2172c03720a226ec11585fd08f22f4c2248ba100a607b44d189870b02))))) (q (q (q (ReplayFast.packedGroup 6 0xba404185c1002616f40df803b0cda26ec02089512146049c30e83290372105c05884d507b221d44d781b5046e01144c38685174626b451d82a700660af42cb89b701a6042c4b74045806e0ba401d866d137600f42de80410c3a00fc20b83d9135e15a44a880b110ea08dc09390a30bfa0264041801304ee0acc332816f136d010601d803d007e00dc17485c100260cec022811f034e16142bf8040808b00dc174803b007e02d44d380af10ea10d404c8013001e011410e8ba31f42229c019891b136e090413a4045806e0ba401d803f016a269c057866d137600f42fe80990106004c0078987008a2ccc02481b920f2268c03a89ad092e40dc1a74075806e0ba401d866d13760c94009800f026e01e44534049806e0ba401d866d13760c9401f80b5134e02bc43a8435036a15cc01e85bd0c2e1c5c2fe8099001e114422689a30786269424489af0a76065c1ce84e7135a04dc4524045806e0ba401d803d007e170400985850afe067c020c9ad072a09a201dc03705d2020c2e08013007626ec020870f0b46160c2be8bab135a1d441344041806e0ba401d89bb0026003c47a803d007e159c0418951017e09ec20b841f0c1e0a4c1ec90bb136626bc4c382390ad6010484d812107fe13c44524041806e0ba44a88327007a17f401f809903361e143d282208077004c007803705d223d401e85fd007e02642de86eb0aee0cac0208045130e0a8408f81b10f0a1e1c3d288610dea00ec4a880bf0c32105c1ec89af0d3e26e427189350466088201dc013001e00dc17488f5007e02640208045130e0a8408f81b10f061d8c3c3832b0e2e06bc01e81bf066a1d44111829d222a04e41ae8033057a246c45389b712de13a40a6823d164e00ec49a88cf10ea021c10640458026003c01b82e911ea0cac2bb86eb007a17f401f80990ace020c2de828f0cd219940d889ad136e1e1c277803310c2030424e82d1016606e42bc910102a50106009800f006e0ba447a832b0aee00f42fe803f0132159c04181bf1e8a21843c381b10332047c07a82a1130e048409483ff114a385427880630182127410c839b0dee246c0e281c7054900f601f803705d2004c0078041135a011401e89a70f4202ec068870b1376012403a80bf130e051c3348da11b2a17fc1c189b3134611447e84049806e0ba405d80d10e1626ec02089ad0092034c33480331746261a024c0bb006e0344385803d05d2269c01f81bf01ae067418e89bb0abe17fc02489b281af02ec01b80d10e160ba401e89a7008a36840d3833b0abd034605d803d008a00dc1748041135a00fc2b385c1002603444c380d7137619a4091857f033e11b44d7824b1b4e145c6ce4123806e0ba402089ad007a03444c3803f0176035c4dd86690f42269c02285670026003c0df814711ea092c6b28da71b2a2dcc07c8063070a1bdc0e681cf1879035e01b800f0b161c3419e80be817700f4020803f0b82003c05d80d10cfe162c384823b017d034601f8075033e023205dc661006e0ba401e89a7008200fc04c85c10026003c06889bb0cfe19e403a8337011a04d445380bb05e23574024887501ae246a05dc03705d200fc01e80d1137601044d689a70ada0264041800f12a202ec2af83291e8a217c3f3834f1346114c27c81b881a300dc00787111566374a01ec041007e00dc04185c1007a034433f90510b0e42c419f827b02b606e2068c03f01a2105410840d1806e0ba402089ad007a261c08489bb0cd2034401f8083024a0d1c0914125806e0ba44c380450082159c04185c1002613f427a814308d2092c6d38d9d0a5e101a084c5870e15034601b82e9007a26dc06888a5007e020c084812302aa0d1a091c041006e170400981ec82171c6c137826b2169042601b82e9008226b401e89870cce01146bc40d1806e0ba402089ad130e199c26d8045002606fc0a481431aca173c250403d808a00dc1748041135a00fc2b38013001e06fc08480b501620cdc046895110ea42c409a82371376229c38b8329007a0a7488a8033057a246c02589b701a625bc01d834b04d630b201ec03705d201044d6800f002604240468135114e137401f80b512a20cdc85889bb065215bc0588875046e16240228099010617043308f4d0632268c21f803d01a21d3c12b8af30ff21bcc25284590a0214bc4d74109806e010401f80830b82004c084810b1e9a00cc14d814109fa0d1c0f6410b80263eb41504109806e0ba402089ad0026003c47a8571008a00fc04c85c1062e0d4c1aa8339066a066c4a8827b016e1dfc3c3886102120a840a0818107ba11b408584fb09fa1782085c03f01060d1c159410993761c5c4d68571035e00dc04185c1037e19847a68f450c0226cc2ea819112360a1c372823512de213c754408d8542170451383370cf200cc14d4075801e02fc19a823a808b047c01b82e9008226b401f8083001e16f40228075011a042c1e181091665042e02080130b82047c022808d08d200dc17489ad007e020c00783471ff213d44538f4d024a0a844c3408d807e010401b82e9135a01d400985bd153e020c2e0800f037e097c297816b078e06e47a68033081d01d62de8a9f0b82003c20a83c70a4a15fc2be843b04be08ec19a867e808b00dc1748041135a00fc04185c10026003c1598a3b08da14c4244843b11ea08ec0968335130d) (ReplayFast.packedGroup 6 0x168c07541c980be3fba0bfc06302fd071e00e8d9a80672fac2548032838b3a6473641bfa23e39420dac5d10367172c73441b18ba239a20d7c63717d9065603280fb032905b60f78a96806712d40194113819e0d8206ec0d30c7205b408980dd074e34b20d5c069015906a607c87310395056e0ad80828337172c57f4199893629220cbc3f32245065600587dd2245062e07c80f319a5060666a85c919b105f67b183bd0e4905ee2f186f90666109a0b7c5cf1b1905ae25d8a8882cf0dc41dc4163897a2912069c63901a5056e0e681cf0549035e30c861d019e035a0aac48d1691054e1448bee822b04542ac8118829b2a1c0108dac8297017c1d9414980da02b20a2c06d06de02b20a0ccf30042316a09dcf270f9612641c54139891a0634522412b80d604aa098c5cb1da104ae08085ac825303ec237845b0515049e2e58ed6824b14ac7b1412382023282089c1030425042e7b18725091a17d2072c183011d035e313842281a714847ec40d18fb60ed2019c1b9073e00ca060c4bb222d003e0078696817f003c57340bb801e20ca059c00f05f102c60078f02815f003c81240ad801e3c8a00bc00f002d02ae25f810300ea11b2046c00f06e21f542428f630d6a41b2024c4bd009100ce0198392810f17446de4083a20a062a040c4bd0eaa040c105407d83d6439441e8b350eda02b473d4079801e171203ac00f06e20f9c56486bb032101c60078a4502a23c8c53f833700962f2414e80ab022a0d8c03e8b98808b01146ee40498c66040c1058788806700cc1c840458b9237c2020c0511136178201fc27903cd00f6007834c807712f40818466806f15e403840338952106a009c5c90fc1003e22f803f006e0ba404185c10026003c01e803b008a010438287070066049c0dc80491366183c05f8a27096612544024049807617040228083007a0104382803f0066049c0dc8bd7002616f430f861b082e0f6423582b2806700dc1748045130e00f401f82230076010438387050b82012440280330c2226cc03c8075015e21d404c85fd0102246c0df90df105220ac3ab8a4d14be01bc0ff842e810304ec0984079806e0ba401e80410c2a269c02489ad0ada00ec38285c1008a1c1c40289870bfa00fc04c80830026003c47a8323025a066c3c287e7069e268c27c8c8d0371012601b82e9007a010430a89a70c2226cc219871d00761c1402289870cc217f401f80990106004c007866f136e0abc02488f5017206bc2ba83230226268c2cc84e5106220ec3f2877f0e7e0ff40cc83ad0a0e14c44d74049806e0ba401d80410cde26dc01e8615134e18444d984330e0e19842fe8013001e01d41db905d114d010601b82e9008a261c01d8661007a17f401f85c10026003c2de89bb0cfe19ec38b8041064a00cc4a88223044a06dc1768049015e0edc05a8875114e269c30b8f470baa246c24882ad10c609047ab4049806e0ba44dd804112a201142e0803b0cf619fc277803d007e020c00785bd093a0b4405981b9096e20dc15940458076198401e85fd007e026401b82e90026003c0248345008a26dc03c907f0d0a26ec47a80410aee25447a2822510ba21843c381b1023e0a6c1608bfb114d011601d803705d219c402289ba80f3012401d803d006e0ba42e086810cf201e4828860f12a208e44d94079807600f42e086810cf21c1c024803f006e0ba40078079011a0a6c05f82bf0c22246c12189b280f300dc17489a7007600f42e086810cf21c144d684db009219842fe803f0132020c009800f023e021c4d1807900ea050464684fb037101e62de89510c3608d42eb891a80eb00f401f803705d2184405789b3048a21d2024c03b0cc200f42fe803705d2004c0078049137641fc33889ad136e01d40b188a700f2289c08f84db007600f438286610bfa00fc04c803705d2020c09381b90102269c04389a30ef610ac15940878ada0e0c1a787ff094d02060d98a27023e1c6c01d8661007a17f401f803705d2105c30780b107b226cc43a89af088206a412a89a309e626aa03ac03705d200ec02489bb0ce226dc83f89ad09b600fc01e87070026003c03a829b0282020405f80b70c1e0f742ee40818076198401e85fd007e00dc174800f0c2a18444d380b913660f74219891b20b629b203ac013001e00dc17488f5007601244dd8671136e41fc4d68661007a17f401f8099054e0b0445380e500ea0c9c4a880798c2a18444d389b30866417203ac57103361e0c3b1880c809300ec330803d0bfa00fc04c8567006e0ba42e08013001e1bac38b804112a2089402289b70cf21a1447a81af0aee0cac7a2885d10c22bcc04087870362047c14d82a705820af43dd88a712de09b43ce4045807a00fc01b82e900822544112803b0cc217f404c8013001e00cc339829b135a047c2b78045033e23d4195908e808b1bac01e803f006e020c2e08013001e16f4022846d08d214c427a834707860ad42268616808b00fc01e8395006e0ba44d686eb0106003c2de852f135e06542ce80450372102c16882b9134e11441c189a2808b00cc01d8013037e103a020c6eb0076198401e85fd007e00dc17480830b7a086419481270c3a105c20f83d9037226bc2b48f4510ba0204348803705d200f401f8083083e06e401d86610b82004c00789b70cf213c41f488a6807700f401f8567006e)) (q (ReplayFast.packedGroup 6 0x365a015c02b1cbe00d4006802b0472025c72d81f31cc100ae04b803500e2040c01e802b0472003404f8ea1193e087c010817f004a01f461f409f94a607cc01a800d009206c204bc0131b2d00ae0098239006a00340158637010235aa015cd6b1cde39c40f98e6a802708e401a802b002636f422c81f90c6e12ec15b811d08d1004e08f802b097618dc02e8035001a08e411582e9031e025c08082b708d2147c0f3838f0bf20ad4229801315f62c3c04f8a42812f08ac17482e306ce2bea02ed0c11eaa0cdc33f402b80ba372c080805d1cde397c0158035001a025c10a8ea0812f00d4010803d193d01760808035001a08e40ad805d012e36ec1108dcc812f008401e8c7280bb00ac11c8035001a03cc04b805d1cb60724730405d81e601741064097831e025c0388035001a08e40ad8021020a01f41164105823e0a84174828f020a08ec2fb866d025e3d545a88b570b460d5433187250d362d52082c03500d60b64583812f1586103488183c6812f08e401a800d023e4264246815b054200f40828dbb023e00d401e800d04720a840ad848d2132041402f8c730042025a082c02b01e6063c11d8021172e04143cc8e5b2212398211dc2e90bee09c4583415b85c6047c150822b05d2056c1b3866d21322d2c5a086691689025e07a8013012d08e605d803482b708ac17186611ca2056c6de4035806a086e8038e6483b338b40108c94823b147c0f3838f0bf204720e4c2df029504ce2e68e8680e301c4006813280e301c4702807105f904761cf82b480e304cc08e80711c2233bc70b81011c0e07640e48d55035e36a470a81f3a0360cc20ecc021007a320a038c0710ba239aa038c10103b21744099811d04720db40d7801706ce086c02a8bd10f3207cc6898c3100e235aa11cc03d03fd085607c821483c3078441a422181ea0b6c02f8096843700ac07a83670295085616c814a841b0b6404b4133806a04cc01a819a812f00ac04b41e187de18220e4c0f50056061e16d814a8267388c093c5c91c71007e5ee8cab003e388a08ec101023a049c05d8083006a131c6b78d05056e13fc07985b9026605ae16c8e1a824f02ec31c81e1006a02ec0938d048267341474281c91d05049e08e80bb010600d46b78127091a3f3c2908527030d049e10d8e89051e395208ec0bb006a382c0118e6481db171c73440a59b1e008c6b240619f16439201ac03501da05ac1168060806b049c076816b023a12ec03081010e4a0adc27f8307006a085400e8c190b9a305a01ac239006a36f400e8c1c806b063c00180010266007401a8e6b07ee02945fc4133841a30ea076c0ed00fa04ca0adc091031e2be2099c061026603b4093830700c201c40ad80610106088401182e31ad639ac1fb82ee8443365c708820d87ee0bfa0ffce07003e3262076c0610472049c08e81ff01da3abc813820c81db07fc09380611b2e04040488005000600046de8e6f031e0b6407641ff824e018408e822d020200740028003000230fc60e8a7b051e063c7fb80eda03e03b43d484ff14e641347e74127824e058e08081ae824f058c03e816300c2049c1168221047600740ff8dbc847730740ffd0851e1e07fa119c1a314f230c20b1c163046501c608184bd06da01c20b1c127097a2a22038c16314fe1c947d0807084670184111cfaf0445049e119807d0466049c0808c45043908e6607801d1a0108ce093806102b733bc0118d008283050401182ea824f365c093807d024e056c1198c43020231141f84233824e018422c801d172a3114758422d985e0074728415b824e056c03e822180c239c400e8c40834700740d1415b824e01f40ad8c3f00c20074737415b80c2000c147822102b630720d1c0211809056e0d18060824f0184093815b1aae008c6be415b82b63552111c5ed1c0d08860c782dd0441049e0308127026739440118e04824f01841118133045a0a3c0938e2a845b000c0418367031e4004076413380c200140998e2b1dc23b7c16d8f1b0f5e1dc40418519103904ce1478061000a000404182e906060d9c0c7901f160e1ea41f282c314e62c6c58b86630265088e03080230542385c70a82db051e0c0c04182e9031e2c1a110c51901d9087610e8d210b8e349210ec5c91a6d085e6a685c91a8d084e109811a842b36342e38d8a842707547cf81d682df084c2e8816e8427358c2e68d58842316a42d184a9030d08365388eb2820b0a3c10d407f80fe074a030c061020a082e72881f381f236f2082c5c900c2396407c8dc480c304140308e50820b172408241b18b9a3a7a082ce5900c306c403e8105023a0c1c17b81f31ad6340473482e31cd601841f58f51049e0fdc40d87dd0c0d07ce08e83070b9235cc0f98dc4820b06c4082820d04260844105421380fa3edc68042119ad601247fd420d836208342e4807d18720094684420d8b92082e082820d00161f74105420d875a0184184420b9ae63a746e281ff906a0fbc7c84105836201f417a810500ce1cb43958f190f2a39c416d8b1c820b17240ff407d820a01f20ffc06703623a7468490f705b60fac3cc87af163901f61b6807d002d07f607c808283e73a5c82f8d08836302f47da81b083e339bc2e48e9a83db172468041e7801a0b1a03ac0751b4502ae31b80aa829f053c13f41cf81fe1d220e5c44504f9064e224819281d7) (ReplayFast.packedGroup 6 0x5e006802a8017047402a80131a062d8c664812500aa004c681802f19a2040c0058c0f06e201fc00b41258026015400581eb181d0156080815b1a1a01540928d0480ab0dc40ad8d0d015e342c02a80130216340a0adc5cd1a01015602a85ad0611021616c8084801700a400541539d1e081c735414f83da34220a6ce6120ae36ea005c0251a050006005837906fe00020a5c14b01f203f46e1414b9b7603ec72b40a980be3ef2046c101090a023405440db81b6024a053c06b0bca029a082c2dd0a2e03f4792810482830cd456c413983d2082407b81d703ca0a02019c209006608a2099c3f50f9a1f7442c860d076901a60348b5c82630cbc096c1b7041200ca069c5e501a502b605681eb00fd029e3f68101014d04762428f37170a3d8c08e863303a20c446c1412787ea0fdc764411d820212146b840f78412074a07ac225033a02da079c17b084503be0348b2a813f027c0ff40d38c66034a074c37b1021017684c805c80f30dc42f2863700f1034e1b88078800b000c7044001800a0004069838881bb0fd4016816281a30f4457b40c789363e62055c0f7033102a634686330cb203a424040a7818e0efa052c063035102061418ff280eb080c819406d9f3a215c64b405780c603e43998b528077145c16f80630f35006601280188073019401c401980ae006201cc5151e15000e00181010006381c10389be8007000c21b401f86fa237a001c03b003e000c01c8cef0106381403682d9029e3f3a036c4ff023a0d2201dc003003e00e4099806707e6385c085825d043e3cbc041401f800600e400f8b6f06e202c4033803b1c0e05a4010810b010100ee04180d101f2355a00fc0390076037401c803b1c0e000c04183f3003e173470980ab1c29007e00f8e168077381c00180390106019c01d8c230052042c3a6403b80ce03e42e481c71851007e3768519014d000e7038127003e381c01c806d017e00840018bdf0b5a05340a08c85161231aa001c0bf02620014001800119de0fe410f803b00ea3ba41ed80a916da04b43d68daa80eb36e45848e208077359c6ab8d41007603bc1ed816f014a123403a406d803e00e4036815b03b603cc0cb90ad091a03d4068810919dd03d66ab8d41042a333a079cee901e603440a5818b19e103ce6ab8d41199e03e40c340d181e603d46d5406d830200e200fce0700720dc40c28001003a01b4613801f0162020c67b816b027101b601c837100da0084111803d0282321463880d105b2324c0a983db07f607620c2ce0b032a04cc7028da9042a33ba068c151097e034452285250309065e7108db919fa00b410a4195807205261b881488317061c677418186e201b20a9c3f90c11053e24683da826300f40a74039886e0d0401c8e070262019c3e48a7a8263381c098805f00b6382c1b78cef0162320a098c5c90f92357a01cc34100720fcc03381310106065c28a87d90ede381416c8a5d03be054c0b94109805a0fe441f40399c1600e488381311c3236b416c8109000202fc679813987f2087c054813907b5042601e8c87021200b405f8cf282130b64031872b0f2a0424713400b80161f3424c838906ee3e1201cc4370072381c0418067184200741f98029038e065407c8e1c82d30fcc0b1c0670bd60dd41d840399c1602fc8838038826303ec7e14039826230946798dad1c32087c1fc821505b22f443c98efd1e5a00e2036c06d002d030e28a80c281a312fc6d140a785be034201cc3870072029a0adc02d005e333a099c02d19dd04c601680291819006600c81ba825f0b6428a8f34823b0b64041410980b62f02082c8431f3903be1fc833081a71fa422e40c7856a11fc1b440c1850a084a015c02b00fa020a024c289039d00ae024802b00fa382a024c5d10056399201ac73720dd00ae7b5807d002600ac00987d6805704c47124013806a12f4009866b005601240998e6480570304024802b002600d408181af097a0e542e68ea71cba3a9474f883507de3e3c6e440c18056004c01a8103035e12f41ca8e711cd639bc728883507de3e3c6de4049809200d205dc0f904c5027e01180211905025e8058f6e806b058c01a40818b9a174464840718336382a01ac035037d01862e88e0480770b6c16c8d52806b07c46cb80130076107404b80f5051e0c1c01a8e651d1641d461a80c7003a1ebc0448730806b004c20e806701ea0aa480f87af0f563c3c0308aa11882307401a8c3880c3019c6de8e711cd2146482c8204807707c46cb802b00760a3c04b82a105520ba45ab808100c201c204bc01304221044335839121ca12d407740819d0a1bb474540618552407c3d78f0f01ea019c55080610dda1744620807d1c2d01861d68c3b1ef60182038ce6b0dda39c2015c639005500ee88e81090f4100d61e582048067078c0e9402b8026040406980328027004c01a84bd15363e6c56982b50372120c01d4013802600d401580b3001a030410e402b8056004c67185c919d100ae0098cff002600d4006802b1a46172469a402b8026062c1508081030201c403e80130d3a0ba46808c0f1a1e0b7434e86ed203e00ac35587af02d22a82040c013006a02ec688402b851e1bb4583866d16ad004e009802b012e18dc0408216812f00ac0098239012e350c7608035001a372c6e68dc705b6078204bcdbd0057004c01586370102))) (q (q (ReplayFast.packedGroup 6 0x1c143838015002206dc04081831fe6045c7b88107012901ce02580e101c601c4064870706de07bc0db80730b520f8c00a801103063fcc0de809480e70324038870703de1c140308099002a01cc14d8677078101ce06480710e0a16ec02480730c3617540308099002a16fc33e836100ff430409f404b80e216ec02480730c36023c03f804a811f01c42dd804900e6186c0648707002a00441b78f15016a013c0db8abd0c4e0f8c0c48555011e06f408d407f80e216ec02480730c360324382801109f618a47f284510372005400881070aba023c107830b023501ce03880c90e0a1c1c03080990022089c124824701b60384027808f012613ec2258c7c80c3032402480710022053c06a8f050172018403980710092004406a80b90b76185c03f8135009501fe2dd80710092185c06a80c90b7e3dcc33d406186de020c1b885bb0df20ba4608806080e701c40248f05044a004406a80b901920dc42df836d00fe0a6c03940c9809201c42fe837106da01bc01880c90132035478280e51b2e133c150825f13da26544428435019a1d3c57980f3143a18445c78a1481e70c947a3828f0a8903960bd80c881970ce4065814702b23e0a065c33f067204fa064c0cb0192012403885bb02a2036c30d862901ca0cfc19c81ce81cb05441b8836d01ca01441d48f8321822912072c371002a0db40f78163036e3e0c0c1813c809701342eb804a81b70cf411380e1113d032e0648371029e01241b684cf04be19344f68905014602744af8885067a038411340c986e2053c024807106da16ec30e8617049a3df4113833b039e020c6cb84cf04be063c4824049819601240a880c88093032c02480710b7e00442dd80db01aa02dc0ce80f30c3203941db868516be175433d40f386de020c1b886f90a660ba4030cf5f13620d9c16c806081cb03542df85bb0c323dcc33c40db8196012403885bb01b603948518a4481cb00540a883c081b70db41b784c50396108c2248d2c8197032c1b78083009201c41b685bb1b2e036c0ad814f1642063c02e811301c901762df805d06e20db42dd836f05360ce41968619088e108c2bd8bcf121103961b885bf06de1b4c33f85331ebe1c1c0c240db8106012403885fd06e20db40378031099e0a8412f895f01b6026406a80c281b70db41b8825f099e365c2dd814f031e0c3c48240cb81060124038837106da0d541ae82e10196365c5d3814f1eaa063c06d84cf02dd036e1b8836d06de036c2bd80f30a65036e1b8836f179e0612065c35506ba0b84024807106e20dbc018811f02ae032433082970d2606042998f5f1446258c4d88999117213a418d825081932e2c00a814321b60f02061c37106da133c12f8885132a08dc06583210f461d3a05ac04f05960132024c3ef00e2086430980ab016a026406a822500e217f41b8801106de01bc0a580830186012406480db04ca039417040c99c1a04bc702404986e20dbc7408e5501920b6403187ad0092365a06dc36f06e2030c06d8e5705b221dc4da8f33079614d206dd1230fba1cdc09781f51cb1030e7338e65025e394205ac0ab07de030c11380e10169030e1b8814f017a08641b6836f066a073c6cb80830e96040c0118e650186398a05ac36d06de2c8405e80710c2a16fc00885bb044e163c124808f0096013c1d3826105220434364811481570db4008836f0676064c05a85890b1e18f4211407186e216fc1b680110b760dbc06d815102ba057c6cb80ab01aa065c03883ef01720cec114829b06be069c51383b705c215fc364867f1ebe062a038c36f02e20534038417181b605440af8d970156065c06a809902ba00440378031017221fc19d8229053608c4124898f0196248c1558bfd0ea505361b8836d06de2cf40a6857b0a5905361b7836d167a036c0a8815f06e2365c0558197043216fc2dd814b010601940bf8f0d0fb21f743b78737033205d40c1817105a60534364833d06a219d45c4414d85b205320ccc36f165203ba0bfc5151cce39d47068e57004600bc0bf419781aa0dc42df836d002216ec1b78f05016e2cf42c484cb02b6289c788852d04be04963648f5f142102ae1b6836f017a053c117822b0232008c093802b12b20494055816d843e39e2092c3431d09036e06d80d50249049e0938e7307ee39e2093c3f907ea3a12092c0bd0ba20466115836d06de08bc0a78e6505c6049c4ac411586e20dbc09240db8096004406d804d074e045408c836f06b50466025804d002a16fc58883a70bb21964867801101b5045608a8119058a0ea40284119822a005408c84f302d904560cb8371002a0b2434a8114832f07bc1b1804b01c64052092c5331ebe04920cacf5f0309062e12f8a10830b053c6cb8f55166106062df82970d262a8a0b7c25f120905ae1b8801506da004405c81470b0213220a1c0d5002a2d7c832816f21b2050c0b58055053905be008819f02dd05ee06a837106da00440a88b5f20ca058c2768ab9099205be5c580b882d700540ab82bf0285058e53f8fa11489039e1b8836f0a6501fe1b885bf06da058c03f867d01ce132c1ac830482c70b341678b5e82b70dc42df836d002203545d380b700aa01ce5138072824b25f449481c31285040e7338e7519823a0203fc2c1057e2d7a034c30d00d101560088335066e02da015c37106da0dbc11783cf12b1) (ReplayFast.packedGroup 6 0x2d941008e6880ab088c008809e80a739dc731402787e63e54013883e80a339ac2e48e96804f123427f80268063034c0e24005802606d40188005023a0712006c00d018101260068132808f0034094403d801a00f201dc00d02f100e600680b0806b003405f4011801a0042015c00d2159009e006846c802f17346de401594a639c2006c049001a081c0d9400d8092081c00680150076126c017845902a6009c00b8e64804f012400a8381001a001410380271ce236f40248047007641c40634027862600ca00bc0391b79005602482071cc600547388e69005636f200ac049040e005c1898014802f01241038e63008e39947348dbd0b960bcc8428e06802b3ff4734400d8092081c06c8049040e00347318dbd0076005c7328015193201640248047040e03c484282d91a7e40ac0f58c30802f00ec0248207001a398c6de8ded008d003602482071b7a011c01d800d002e3994618900f004e2a5401a8222808f011c024404d85b23c02025c0131ced01260808fff1d19010e0e687c4807703fc01d8a7b1b1100ee1038d6a802b39a401d8e6f002a02cc738403b9cd200bc01d80151ce100ee734806b01f6179c09d85cb1c0e421472840159ca203147fe90851e4e3e6424684991cde18bc082879702ca326400a81388057394428b85cb1c0e00ac10d800d0b8e39ac0e2804300c600ea021c2dd08ca1dc43d5884501763e4c3548267051a39ba01dc51705ba03ec0b9818d0076413c842403b8b8e07140068e6b007639bc31781050cd61e5c672814e80770034735803b04320b8c20886e28057172c7038e5100ca145c07d802b2109010670680131c1100fe2e681c5006f3bbc1194033838a00c62e680ec80573c3c7938f78802b1a3433e8339032100460588049007e0dc41b685bb06de0054019802b099e097c008814f0062193419d8037045e1624028403786da16ec1b789ed0c3a049a018c04906e200440a7836d002a00ac12f84cf0066365c482818f006227b4051809d12be221419a8995024222d40b08043138e07540e98111011628044ed83731b7900c6024801106da0dbc018842321a6038c7ad403186da0dbc0088371002a00ac267804904be24140a780331b2e16fc2dd857b0b0e28444508061065a257c4ca809b0242221445a816100862e14020401186da00541b8802b04be133c01985bf0b760dbc018833d065e01c4008857b024900461b6801506e200ac12f84cf1b2e03540198055132a00c419d8905024222d4112807106de2cf4197833d00221084646844301de043c296805280630354019805501320db400a83710056097c267801106de01bc0188f05016e257c0d080c30bfa065c2d7842080570054015815b005603540198055009216fc1b6836f044a0cf4038867f03d62cf41518faa805700cc1b880151b2e16ec2df836d06de053c0158061067a0cec0a083350cfe329459784ef006e0d8436488a10b0226c448489f105ce063c1fa804480570dc40a7803306da0dbc01587070dfa08bc09380e71ebe27c2015c03300960dbc0a7805f002a365c1b6804d0232049c01587c902d901361b8814f006600546cb85bb0b7e0db41b7861d0c32111c21180cf0af619fc196805d0d9222840c78dcd13620b6c6dd404b86e216fc2dd836f00961c1c30e804d0b0215ec33f8963065a2282025c14f06da0dbc117804a809b053c1b685bb06de0134117805181be108a026c36d0b760dbc30e804b824e2562019c073009100560248073006600c418b804b002a0cec19b833f14fe053c08f837106da16ec1b790db026e2ae430e84d509de049c4fb89fd131e22bc3328250802b00cc1b8801506da032c034804d0066012c02881ce80a70dc42df85bb06de1b2445089b1140a277c4e5837306cd01461b7814f00be0d4c08f836d0b76014c196861d0232049c015805112b223fc4fe89a901fa05b4050800105ad01a6019804b21b62912026c3710066012c0a780150b7e0db42dd836f009a051c19a8339065a01a41178619088e108c2bd88a112c6242404d888880d30db42dd836f0c3a01fa026c03300d20564276804c80d3436c1b8814f0b7e0db42dd836f1f0613242bc806911420184067807f824e256443f809b11fd01a64f88909013a2222025c01501aa067402a814702d613c409f40338022012c06a803301ea0124104812d00d2075a019c04b01aa01240088033016e0674039403386de0db40258071167a03540248015015600cc02a8147054607ac7d5403380660122038c0d50092004478280b9067601ca025c36d06de012c11780490456053c09389590cc2047c0e0803103d603dc4918299046a07744c782950f15012e024804b00e201ce0f580f680e316fc1b685bb06de0a6438380d70cfd012e0248bd3025a0cec025406180922f4c098405186da0dbc72a8e5307ea396c10f895880970a640e740498b7601c402480610132012c30e8617049a089c7be833b039e01242df804b01920dc403080990b7601c430e8617049a3df433f8015044e0cec075832f06da0dbc6cb9119010618d40c78f5f1211012e0308099019201c438386f900e6054403880c90df21c1c03080990096014414b807386e20dbc041853303290146064807100961a4c03980510e0a018404c8371002a16fc1b6867d00fe0d62025c07300a2012c07080710192)) (q (ReplayFast.packedGroup 5 0xf400185c91d1a173400581c4801f009401a814e80173cdc00681fb08de01b486e4005817a17340e2800514a5002603387991e1e3c9c0748076800b0dbc8214003800600140da8e0e800b3ed4001c00300aa00ca001c04b037e004400583710026000c00f80090292006c095800480130dc400580110026000c00b801f001e00240a2814e8013002c00a8009005a04240c3848d0031003e61d8177001e00d40fd801b1b8e053c0168056803f004c001801f005a005c008821b0042002c1b8814f035600540118c05183a0f34865902c804705dc53781fb04ce17241528dc4804330ec0bb8a6f03f6099c1528dc6803f005c00980030022086c005801500120dc4010848d003e053c0d5803f0e5605a414f8745187632741cb817703d60f3402781fb00f5007e00f8a4880431c94019401b815a068a00cc02b14a5005e008801d001200a4005801507320a7c2e6848d0e4a071200ac3710029004e2e880118026000c0088c310052006c0528dbc802300440a7802d0026000c005800905c6096c64c800f0436173c0be81c48023004c7358011193200d410d808307e60b640688e688027004c0bb8a6f03f6099c1528dbc8027002c1b88013002b017c02d8063029e06ac6394013800a30c40148e6b001218e4009814f05c60fe400c8c990256086c0248737009a36f2009c6390d3a002c00483710356004c11980268017005c0118d970096002c00a869d000900561d68009002600540a7802b00be12340178021193a2c246394021804217240848e96805f36f45848e6a802f00bc00b800a805f008c00583ad1b2e00240178013002a053c0b3805f1cd2326404881ad1b7900be011800b1b2e002403c8e691932024403a40238096002c6cb812b005e00440188023017900c60a785d1025600540048dbd06ce017c5b68e6b014e39bc0488043044100be0058d97009600c4111802f007607140698003014a021a01dc223005e17347038a851b7900c60958023823a00ca005c04b0066086c033803b1b2e00bc0048633008200c4017821b00ce0114017821b00ce042c0118003004230ec64e817d0022002a01dcd97005e002410d80330082019c01d801d008b042c735403b805e18cc018c02700a1005e2e680308027086c0918014801303e46de8009002600ec2428314802707f408e8314801303e402281fd01f2002408e80170389002600980f90012001c10583071b8e042c873401381f2004c6df4041808201561b880af02390106020804b029e05f410d404b8026012c7314041811a016404185d10112116402a80411aaa381470a81a5010901667038083002601546b58e631ca2) (q (ReplayFast.packedGroup 3 0x2f473480030436171c0e2803d1932080c00480071932016c72880051fba099c537800f186100261018e510012015c6de400980de00da002c2d91b79000e0008e51000202f473480031cce36f416c80670b8e421483881c50ee22ab452c8285008d000605e85cd038a1724002821b002200245298e591e6e000c74680fd03f6004c0a7800d00a6002c0018e8d00ce071c01483991d2e000414f81551d3500360018e8d06da00e404b800d08de0e346e2401381ba014c574807d1d2e30e401280a880133cdc0fd800905b63962004c0031d1a019c0fb800901f63712008c5cd038a172400e800b9dde30e2002c0bd000a) (ReplayFast.packedGroup 0 0x1b50002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33831 : (runProg 6 (evenMask 217) (s33831,get4 s33831 0) p33831).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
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
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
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
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1257 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1379 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1635 := (m.upC 31 0 [29, 63] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1647 := (m.upC 31 1 [30, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1650 := (m.upC 31 1 [29, 15] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1654 := (m.upC 31 1 [27, 63] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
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
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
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
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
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
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [39, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2480 := (m.upC 47 1 [45, 15] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2482 := (m.upC 47 1 [43, 63] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3128 := (m.lowC 60 0 [61, 62, 56, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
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
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3375 := (m.bitC 5 2 (by decide))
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
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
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
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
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
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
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
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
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
  have Z4352 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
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
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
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
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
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
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [63] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6243 := (m.poolC false [10, 18] [63] 0 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6315 := (m.poolC false [12, 34] [63] 0 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [15] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6433 := (m.poolC false [18, 54] [15] 0 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6441 := (m.poolC false [18, 58] [15] 0 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6522 := (m.poolC false [24, 57] [15] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6613 := (m.poolC false [36, 54] [15] 0 0 (by decide))
  have Z6634 := (m.poolC false [40, 53] [15] 1 0 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [15] 1 0 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  intro h19 h21 h50 h66 h67 h74 h77 h83 h85 h89 h98 h115 h116 h118
  have u19 := negOk (f:=f) (i:=19) (fun eq => h19 ((cell (p:=z) (x:=18) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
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
  have u114 := (R u50 Z2522 50)
  have u52 := (R u116 Z2628 116)
  have good : Claims4 f s33831 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3724,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u21 Z1102 21),Z4652,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨Z2004,(R Z6716 u77 77),Z2004,Z2004⟩,⟨Z2796,(R Z7485 u77 77),Z2796,Z2796⟩⟩,⟨⟨Z281,Z4022,Z281,Z281⟩,⟨Z1351,Z5057,Z1351,Z1351⟩,⟨Z2168,(R Z6945 u77 77),Z2168,Z2168⟩,⟨Z3052,(R (R Z7605 u19 19) u83 83),Z3052,Z3052⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z4226,(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨(R u32 Z1535 32),Z5230,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2301,(R (R (R Z7097 u19 19) u83 83) u98 98),Z2301,Z2301⟩,Z3252⟩,⟨⟨(R Z697 u10 10),Z4458,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨Z1765,Z6066,Z1765,Z1765⟩,⟨(R u112 Z2432 112),(R (R Z7348 u89 89) u118 118),(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3462⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3827,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1173 u19 19),Z4698,(R Z1173 u19 19),(R Z1173 u19 19)⟩,⟨Z2024,(R (R Z6793 u19 19) u83 83),Z2024,Z2024⟩,⟨Z2864,(R Z7521 u89 89),Z2864,Z2864⟩⟩,⟨⟨Z317,Z4070,Z317,Z317⟩,⟨(R (R Z1410 u83 83) u89 89),Z5077,(R (R Z1410 u83 83) u89 89),(R (R Z1410 u83 83) u89 89)⟩,⟨Z2208,(R (R Z6970 u19 19) u83 83),Z2208,Z2208⟩,⟨Z3109,(R (R Z7628 u19 19) u83 83),Z3109,Z3109⟩⟩,⟨⟨Z518,Z4282,Z518,Z518⟩,⟨(R u32 Z1577 32),Z5271,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2327,(R (R Z7132 u98 98) u118 118),Z2327,Z2327⟩,(R u112 (R u96 Z3306 96) 112)⟩,⟨⟨Z770,Z4510,Z770,Z770⟩,⟨Z1851,(R Z6254 u98 98),Z1851,Z1851⟩,⟨(R u112 Z2472 112),Z7393,(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3533⟩⟩,⟨⟨⟨Z161,Z3869,Z161,Z161⟩,⟨(R u32 Z1218 32),Z4769,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u48 Z2050 48),(R (R Z6817 u19 19) u83 83),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2959,Z7549,Z2959,Z2959⟩⟩,⟨⟨Z353,Z4122,Z353,Z353⟩,⟨(R u96 Z1445 96),Z5143,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2232,(R Z7028 u118 118),Z2232,Z2232⟩,⟨Z3153,(R Z7708 u89 89),Z3153,Z3153⟩⟩,⟨⟨(R Z560 u67 67),Z4350,(R Z560 u67 67),(R Z560 u67 67)⟩,⟨Z1624,Z5521,Z1624,Z1624⟩,⟨(R u48 Z2359 48),(R Z7293 u77 77),(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z3339⟩,⟨⟨Z883,Z4558,Z883,Z883⟩,⟨Z1919,(R Z6364 u98 98),Z1919,Z1919⟩,⟨(R u113 Z2519 113),(R (R (R Z7415 u19 19) u77 77) u83 83),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3617⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3885,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R (R Z1278 u17 17) u57 57),Z4929,(R (R Z1278 u17 17) u57 57),(R (R Z1278 u17 17) u57 57)⟩,⟨(R (R Z2109 u33 33) u57 57),Z6892,(R (R Z2109 u33 33) u57 57),(R (R Z2109 u33 33) u57 57)⟩,⟨Z2999,(R (R (R Z7587 u19 19) u83 83) u89 89),Z2999,Z2999⟩⟩,⟨⟨Z391,Z4174,Z391,Z391⟩,⟨(R (R (R Z1513 u77 77) u85 85) u89 89),Z5195,(R (R (R Z1513 u77 77) u85 85) u89 89),(R (R (R Z1513 u77 77) u85 85) u89 89)⟩,⟨(R u48 Z2254 48),(R (R (R Z7069 u19 19) u77 77) u83 83),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3191,(R Z7768 u98 98),Z3191,Z3191⟩⟩,⟨⟨Z616,Z4402,Z616,Z616⟩,⟨(R u96 Z1650 96),Z5738,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨Z2399,Z7316,Z2399,Z2399⟩,Z3433⟩,⟨⟨(R Z1015 u52 52),Z4606,(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨Z1959,(R Z6498 u89 89),Z1959,Z1959⟩,⟨(R u116 (R (R Z2678 u114 114) u115 115) 116),(R (R (R Z7448 u77 77) u98 98) u118 118),(R u116 (R (R Z2678 u114 114) u115 115) 116),(R u116 (R (R Z2678 u114 114) u115 115) 116)⟩,Z3675⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3758,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1133,Z4662,Z1133,Z1133⟩,⟨Z2010,Z6730,Z2010,Z2010⟩,⟨(R (R Z2813 u51 51) u53 53),(R (R Z7492 u19 19) u83 83),(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩⟩,⟨⟨Z288,Z4032,Z288,Z288⟩,⟨Z1360,Z5061,Z1360,Z1360⟩,⟨(R u74 Z2181 74),Z6950,(R u74 Z2181 74),(R u74 Z2181 74)⟩,⟨(R Z3077 u52 52),(R (R Z7610 u19 19) u83 83),(R Z3077 u52 52),(R Z3077 u52 52)⟩⟩,⟨⟨(R u74 Z491 74),Z4236,(R u74 Z491 74),(R u74 Z491 74)⟩,⟨(R u96 Z1549 96),Z5253,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2305,(R (R (R Z7102 u19 19) u83 83) u118 118),Z2305,Z2305⟩,Z3256⟩,⟨⟨Z717,Z4474,Z717,Z717⟩,⟨(R (R Z1789 u33 33) u51 51),Z6098,(R (R Z1789 u33 33) u51 51),(R (R Z1789 u33 33) u51 51)⟩,⟨(R u112 Z2436 112),(R Z7355 u98 98),(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3467⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3831,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R (R Z1196 u83 83) u85 85),Z4710,(R (R Z1196 u83 83) u85 85),(R (R Z1196 u83 83) u85 85)⟩,⟨Z2028,(R Z6801 u118 118),Z2028,Z2028⟩,⟨(R u116 Z2873 116),(R Z7527 u98 98),(R u116 Z2873 116),(R u116 Z2873 116)⟩⟩,⟨⟨Z326,Z4082,Z326,Z326⟩,⟨(R u32 Z1414 32),Z5097,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2217,(R Z6991 u89 89),Z2217,Z2217⟩,⟨(R (R Z3130 u53 53) u57 57),(R (R Z7632 u19 19) u83 83),(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩,⟨⟨Z529,Z4296,Z529,Z529⟩,⟨(R u32 Z1581 32),Z5287,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2335,(R Z7140 u118 118),Z2335,Z2335⟩,Z3320⟩,⟨⟨(R Z774 u77 77),Z4524,(R Z774 u77 77),(R Z774 u77 77)⟩,⟨(R u116 Z1864 116),(R (R (R Z6298 u19 19) u77 77) u83 83),(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨(R u112 Z2477 112),(R (R (R Z7398 u19 19) u77 77) u83 83),(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3555⟩⟩,⟨⟨⟨Z187,Z3873,Z187,Z187⟩,⟨(R u96 Z1232 96),Z4854,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u112 Z2065 112),(R Z6841 u98 98),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2965,(R Z7560 u118 118),Z2965,Z2965⟩⟩,⟨⟨Z372,Z4134,Z372,Z372⟩,⟨(R u96 Z1452 96),Z5147,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2236,Z7034,Z2236,Z2236⟩,⟨Z3157,(R Z7737 u98 98),Z3157,Z3157⟩⟩,⟨⟨Z565,Z4362,Z565,Z565⟩,⟨(R u32 Z1635 32),Z5540,(R u32 Z1635 32),(R u32 Z1635 32)⟩,⟨(R u48 Z2363 48),(R Z7298 u77 77),(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3384⟩,⟨⟨(R u50 Z898 50),Z4570,(R u50 Z898 50),(R u50 Z898 50)⟩,⟨Z1924,(R (R (R Z6410 u19 19) u83 83) u98 98),Z1924,Z1924⟩,⟨(R u50 (R u49 Z2528 49) 50),(R (R (R Z7420 u19 19) u77 77) u83 83),(R u50 (R u49 Z2528 49) 50),(R u50 (R u49 Z2528 49) 50)⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3982,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1309,Z4933,Z1309,Z1309⟩,⟨Z2133,Z6900,Z2133,Z2133⟩,⟨Z3018,(R (R (R (R Z7592 u19 19) u83 83) u98 98) u118 118),Z3018,Z3018⟩⟩,⟨⟨Z401,Z4190,Z401,Z401⟩,⟨(R (R (R Z1517 u77 77) u85 85) u89 89),Z5199,(R (R (R Z1517 u77 77) u85 85) u89 89),(R (R (R Z1517 u77 77) u85 85) u89 89)⟩,⟨(R u48 Z2261 48),(R (R Z7077 u77 77) u118 118),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R Z3210 u118 118),Z7775,(R Z3210 u118 118),(R Z3210 u118 118)⟩⟩,⟨⟨Z633,Z4414,Z633,Z633⟩,⟨(R u96 Z1655 96),Z5746,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2404 48),(R (R (R Z7321 u19 19) u83 83) u89 89),(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3439⟩,⟨⟨(R u116 Z1030 116),Z4622,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨(R Z1974 u118 118),(R (R Z6550 u98 98) u118 118),(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R u50 Z2745 50),(R Z7453 u77 77),(R u50 Z2745 50),(R u50 Z2745 50)⟩,Z3699⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3762,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z1144 u85 85) u118 118),Z4676,(R (R Z1144 u85 85) u118 118),(R (R Z1144 u85 85) u118 118)⟩,⟨Z2016,Z6765,Z2016,Z2016⟩,⟨Z2822,(R (R Z7497 u19 19) u83 83),Z2822,Z2822⟩⟩,⟨⟨(R Z295 u66 66),Z4046,(R Z295 u66 66),(R Z295 u66 66)⟩,⟨Z1379,Z5065,Z1379,Z1379⟩,⟨Z2193,Z6956,Z2193,Z2193⟩,⟨(R u116 Z3086 116),(R (R Z7615 u19 19) u83 83),(R u116 Z3086 116),(R u116 Z3086 116)⟩⟩,⟨⟨(R u74 Z501 74),Z4250,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u96 Z1559 96),Z5262,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2311,(R (R Z7106 u19 19) u83 83),Z2311,Z2311⟩,Z3261⟩,⟨⟨Z736,Z4486,Z736,Z736⟩,⟨(R (R Z1814 u67 67) u115 115),(R Z6126 u89 89),(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,⟨(R u48 Z2458 48),(R Z7361 u98 98),(R u48 Z2458 48),(R u48 Z2458 48)⟩,Z3515⟩⟩,⟨⟨⟨Z141,Z3858,Z141,Z141⟩,⟨Z1201,Z4726,Z1201,Z1201⟩,⟨(R u48 Z2035 48),(R (R (R Z6808 u19 19) u83 83) u98 98),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R u113 Z2924 113),(R Z7534 u118 118),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z335,Z4094,Z335,Z335⟩,⟨(R u32 Z1424 32),Z5122,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2224,(R Z6998 u98 98),Z2224,Z2224⟩,⟨Z3135,(R (R Z7694 u89 89) u98 98),Z3135,Z3135⟩⟩,⟨⟨Z534,Z4318,Z534,Z534⟩,⟨(R u96 Z1601 96),Z5304,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R Z2345 u77 77),(R Z7147 u118 118),(R Z2345 u77 77),(R Z2345 u77 77)⟩,Z3325⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4536,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R (R Z1894 u33 33) u53 53),(R Z6315 u77 77),(R (R Z1894 u33 33) u53 53),(R (R Z1894 u33 33) u53 53)⟩,⟨(R u112 Z2482 112),(R Z7404 u77 77),(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3561⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z3877,(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,⟨(R u96 Z1241 96),Z4921,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u112 Z2073 112),Z6855,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2984,(R (R (R (R Z7578 u19 19) u83 83) u89 89) u98 98),Z2984,Z2984⟩⟩,⟨⟨Z378,Z4148,Z378,Z378⟩,⟨Z1463,Z5167,Z1463,Z1463⟩,⟨Z2240,(R (R Z7055 u19 19) u83 83),Z2240,Z2240⟩,⟨Z3175,(R (R Z7749 u98 98) u118 118),Z3175,Z3175⟩⟩,⟨⟨(R u74 Z593 74),Z4378,(R u74 Z593 74),(R u74 Z593 74)⟩,⟨(R u32 Z1642 32),Z5657,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2377 112),(R Z7305 u77 77),(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3393⟩,⟨⟨Z920,Z4582,Z920,Z920⟩,⟨Z1934,(R (R Z6422 u19 19) u83 83),Z1934,Z1934⟩,⟨(R u50 (R u49 Z2532 49) 50),(R (R Z7435 u77 77) u89 89),(R u50 (R u49 Z2532 49) 50),(R u50 (R u49 Z2532 49) 50)⟩,Z3656⟩⟩,⟨⟨⟨Z261,Z3998,Z261,Z261⟩,⟨(R Z1328 u10 10),Z4941,(R Z1328 u10 10),(R Z1328 u10 10)⟩,⟨Z2144,(R Z6932 u77 77),Z2144,Z2144⟩,⟨Z3032,(R (R (R Z7596 u19 19) u83 83) u98 98),Z3032,Z3032⟩⟩,⟨⟨Z406,Z4206,Z406,Z406⟩,⟨(R u32 Z1521 32),Z5211,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u112 Z2275 112),(R Z7084 u89 89),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3233,(R Z7808 u118 118),Z3233,Z3233⟩⟩,⟨⟨Z643,Z4430,Z643,Z643⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5954,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u48 Z2408 48),(R (R Z7325 u19 19) u83 83),(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3447⟩,⟨⟨(R Z1036 u83 83),Z4632,(R Z1036 u83 83),(R Z1036 u83 83)⟩,⟨Z1987,Z6602,Z1987,Z1987⟩,⟨Z2749,(R (R Z7463 u77 77) u118 118),Z2749,Z2749⟩,Z3706⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3823,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1148,Z4686,Z1148,Z1148⟩,⟨Z2020,Z6776,Z2020,Z2020⟩,⟨(R Z2835 u115 115),(R (R Z7512 u89 89) u98 98),(R Z2835 u115 115),(R Z2835 u115 115)⟩⟩,⟨⟨Z300,Z4062,Z300,Z300⟩,⟨Z1405,Z5069,Z1405,Z1405⟩,⟨Z2203,(R (R (R Z6961 u19 19) u83 83) u98 98),Z2203,Z2203⟩,⟨(R u116 Z3098 116),(R (R (R Z7624 u19 19) u83 83) u118 118),(R u116 Z3098 116),(R u116 Z3098 116)⟩⟩,⟨⟨(R u74 (R Z509 u66 66) 74),Z4266,(R u74 (R Z509 u66 66) 74),(R u74 (R Z509 u66 66) 74)⟩,⟨(R u32 Z1573 32),Z5266,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2315,(R (R Z7123 u89 89) u118 118),Z2315,Z2315⟩,(R u48 (R u32 Z3280 32) 48)⟩,⟨⟨Z748,Z4496,Z748,Z748⟩,⟨Z1822,Z6162,Z1822,Z1822⟩,⟨(R u48 Z2466 48),Z7375,(R u48 Z2466 48),(R u48 Z2466 48)⟩,Z3524⟩⟩,⟨⟨⟨Z154,Z3862,Z154,Z154⟩,⟨(R u32 Z1210 32),Z4743,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u48 Z2044 48),(R (R (R Z6813 u19 19) u83 83) u118 118),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u113 Z2936 113),(R Z7541 u118 118),(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨(R Z348 u67 67),Z4104,(R Z348 u67 67),(R Z348 u67 67)⟩,⟨(R u32 Z1431 32),Z5139,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2228,Z7006,Z2228,Z2228⟩,⟨Z3143,(R Z7701 u89 89),Z3143,Z3143⟩⟩,⟨⟨Z548,Z4334,Z548,Z548⟩,⟨(R u96 Z1605 96),Z5368,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2349 48),(R Z7166 u118 118),(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3331⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4546,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1900,(R Z6346 u77 77),Z1900,Z1900⟩,⟨(R u113 Z2515 113),(R Z7410 u77 77),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3613⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3881,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u96 Z1247 96),Z4925,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2083,Z6878,Z2083,Z2083⟩,⟨(R Z2993 u114 114),(R (R (R (R Z7583 u19 19) u83 83) u89 89) u118 118),(R Z2993 u114 114),(R Z2993 u114 114)⟩⟩,⟨⟨Z383,Z4162,Z383,Z383⟩,⟨(R u21 Z1483 21),Z5184,(R u21 Z1483 21),(R u21 Z1483 21)⟩,⟨(R u48 Z2247 48),(R Z7063 u118 118),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3181,(R (R Z7762 u98 98) u118 118),Z3181,Z3181⟩⟩,⟨⟨Z600,Z4392,Z600,Z600⟩,⟨(R u96 Z1646 96),Z5663,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2387 112),(R Z7310 u98 98),(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3399⟩,⟨⟨Z989,Z4598,Z989,Z989⟩,⟨Z1946,(R (R Z6441 u19 19) u83 83),Z1946,Z1946⟩,⟨(R u116 Z2674 116),(R (R Z7443 u77 77) u89 89),(R u116 Z2674 116),(R u116 Z2674 116)⟩,Z3666⟩⟩,⟨⟨⟨Z267,Z4010,Z267,Z267⟩,⟨(R u74 Z1347 74),Z5004,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨(R Z2161 u10 10),(R Z6937 u77 77),(R Z2161 u10 10),(R Z2161 u10 10)⟩,⟨(R Z3046 u115 115),(R (R Z7601 u19 19) u83 83),(R Z3046 u115 115),(R Z3046 u115 115)⟩⟩,⟨⟨(R u1 Z423 1),Z4216,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R u32 Z1531 32),Z5223,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u112 Z2285 112),(R Z7090 u118 118),(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3248⟩,⟨⟨Z680,Z4446,Z680,Z680⟩,⟨(R u50 Z1728 50),Z6038,(R u50 Z1728 50),(R u50 Z1728 50)⟩,⟨(R u112 Z2428 112),(R (R Z7330 u19 19) u83 83),(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3455⟩,⟨⟨(R (R u21 (R Z1068 u17 17) 21) u53 53),Z4642,(R (R u21 (R Z1068 u17 17) 21) u53 53),(R (R u21 (R Z1068 u17 17) 21) u53 53)⟩,⟨Z1996,(R Z6678 u118 118),Z1996,Z1996⟩,⟨(R u50 Z2753 50),(R Z7471 u77 77),(R u50 Z2753 50),(R u50 Z2753 50)⟩,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3733,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u21 Z1105 21),Z4654,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨Z2006,Z6717,Z2006,Z2006⟩,⟨Z2797,(R Z7487 u77 77),Z2797,Z2797⟩⟩,⟨⟨Z282,Z4026,Z282,Z282⟩,⟨(R u74 Z1352 74),Z5058,(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨(R u74 Z2169 74),(R (R Z6946 u19 19) u83 83),(R u74 Z2169 74),(R u74 Z2169 74)⟩,⟨Z3055,(R (R (R Z7607 u19 19) u83 83) u118 118),Z3055,Z3055⟩⟩,⟨⟨(R u65 Z447 65),Z4230,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u96 Z1546 96),Z5237,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2302,(R (R Z7098 u19 19) u83 83),Z2302,Z2302⟩,Z3253⟩,⟨⟨(R u74 Z714 74),Z4462,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨Z1770,Z6074,Z1770,Z1770⟩,⟨(R u112 Z2433 112),(R Z7350 u89 89),(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3463⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3828,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1184,Z4700,Z1184,Z1184⟩,⟨Z2025,(R Z6795 u89 89),Z2025,Z2025⟩,⟨(R Z2865 u52 52),(R Z7523 u98 98),(R Z2865 u52 52),(R Z2865 u52 52)⟩⟩,⟨⟨Z320,Z4074,Z320,Z320⟩,⟨(R Z1411 u83 83),Z5083,(R Z1411 u83 83),(R Z1411 u83 83)⟩,⟨Z2209,(R Z6983 u89 89),Z2209,Z2209⟩,⟨Z3115,(R (R Z7629 u19 19) u83 83),Z3115,Z3115⟩⟩,⟨⟨Z519,Z4284,Z519,Z519⟩,⟨(R u32 Z1578 32),Z5272,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2329,(R Z7133 u98 98),Z2329,Z2329⟩,(R u112 (R u96 Z3309 96) 112)⟩,⟨⟨(R Z771 u77 77),Z4514,(R Z771 u77 77),(R Z771 u77 77)⟩,⟨(R u116 Z1852 116),(R Z6274 u118 118),(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R u112 Z2473 112),Z7395,(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3536⟩⟩,⟨⟨⟨Z184,Z3870,Z184,Z184⟩,⟨(R u32 Z1219 32),Z4773,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u112 Z2058 112),(R (R Z6829 u89 89) u98 98),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2962,Z7551,Z2962,Z2962⟩⟩,⟨⟨Z354,Z4124,Z354,Z354⟩,⟨(R u96 Z1446 96),Z5144,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2233,(R Z7029 u118 118),Z2233,Z2233⟩,⟨Z3154,(R Z7716 u89 89),Z3154,Z3154⟩⟩,⟨⟨(R Z562 u67 67),Z4352,(R Z562 u67 67),(R Z562 u67 67)⟩,⟨(R u32 Z1628 32),Z5524,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2360 48),(R (R (R Z7294 u19 19) u77 77) u83 83),(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3341⟩,⟨⟨Z894,Z4562,Z894,Z894⟩,⟨Z1920,Z6374,Z1920,Z1920⟩,⟨(R u113 Z2520 113),(R (R (R Z7416 u19 19) u77 77) u83 83),(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3618⟩⟩,⟨⟨⟨(R u21 (R u1 Z211 1) 21),Z3886,(R u21 (R u1 Z211 1) 21),(R u21 (R u1 Z211 1) 21)⟩,⟨(R (R Z1279 u17 17) u57 57),Z4930,(R (R Z1279 u17 17) u57 57),(R (R Z1279 u17 17) u57 57)⟩,⟨Z2110,(R Z6896 u118 118),Z2110,Z2110⟩,⟨Z3005,(R (R (R Z7588 u19 19) u83 83) u98 98),Z3005,Z3005⟩⟩,⟨⟨Z392,Z4178,Z392,Z392⟩,⟨(R (R Z1514 u85 85) u89 89),Z5196,(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨(R u48 Z2255 48),(R (R Z7072 u77 77) u98 98),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R Z3206 u118 118),Z7769,(R Z3206 u118 118),(R Z3206 u118 118)⟩⟩,⟨⟨Z621,Z4404,Z621,Z621⟩,⟨(R u96 Z1652 96),Z5743,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨Z2401,Z7317,Z2401,Z2401⟩,Z3434⟩,⟨⟨Z1027,Z4610,Z1027,Z1027⟩,⟨(R (R Z1971 u98 98) u118 118),(R Z6506 u89 89),(R (R Z1971 u98 98) u118 118),(R (R Z1971 u98 98) u118 118)⟩,⟨(R u113 Z2718 113),(R (R Z7450 u77 77) u98 98),(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3677⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3759,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨Z1138,Z4666,Z1138,Z1138⟩,⟨Z2013,Z6732,Z2013,Z2013⟩,⟨Z2815,(R (R Z7493 u19 19) u83 83),Z2815,Z2815⟩⟩,⟨⟨Z289,Z4034,Z289,Z289⟩,⟨Z1363,Z5062,Z1363,Z1363⟩,⟨(R Z2183 u98 98),Z6951,(R Z2183 u98 98),(R Z2183 u98 98)⟩,⟨(R Z3078 u52 52),(R (R Z7611 u19 19) u83 83),(R Z3078 u52 52),(R Z3078 u52 52)⟩⟩,⟨⟨(R u74 Z492 74),Z4238,(R u74 Z492 74),(R u74 Z492 74)⟩,⟨(R u96 Z1556 96),Z5258,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2307,(R (R Z7103 u19 19) u83 83),Z2307,Z2307⟩,Z3258⟩,⟨⟨(R Z721 u77 77),Z4478,(R Z721 u77 77),(R Z721 u77 77)⟩,⟨(R (R Z1791 u33 33) u51 51),(R Z6110 u77 77),(R (R Z1791 u33 33) u51 51),(R (R Z1791 u33 33) u51 51)⟩,⟨(R u112 Z2437 112),(R (R Z7357 u98 98) u118 118),(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3508⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3832,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R (R Z1197 u83 83) u85 85),Z4714,(R (R Z1197 u83 83) u85 85),(R (R Z1197 u83 83) u85 85)⟩,⟨Z2029,Z6802,Z2029,Z2029⟩,⟨(R u116 Z2885 116),(R Z7529 u98 98),(R u116 Z2885 116),(R u116 Z2885 116)⟩⟩,⟨⟨Z328,Z4086,Z328,Z328⟩,⟨(R u32 Z1418 32),Z5100,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2218,(R Z6993 u98 98),Z2218,Z2218⟩,⟨(R (R Z3131 u53 53) u57 57),(R (R Z7689 u89 89) u98 98),(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩,⟨⟨Z530,Z4298,Z530,Z530⟩,⟨(R u32 Z1582 32),Z5293,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2338,Z7141,Z2338,Z2338⟩,Z3321⟩,⟨⟨Z775,Z4526,Z775,Z775⟩,⟨(R Z1866 u98 98),(R (R Z6306 u77 77) u89 89),(R Z1866 u98 98),(R Z1866 u98 98)⟩,⟨(R u112 Z2478 112),(R (R Z7400 u77 77) u89 89),(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3557⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z3874,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,⟨(R u96 Z1235 96),Z4904,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u112 Z2067 112),(R (R Z6843 u98 98) u118 118),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2978,Z7562,Z2978,Z2978⟩⟩,⟨⟨Z374,Z4138,Z374,Z374⟩,⟨(R u96 Z1456 96),Z5152,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2237,Z7035,Z2237,Z2237⟩,⟨Z3158,(R Z7741 u98 98),Z3158,Z3158⟩⟩,⟨⟨(R Z588 u10 10),Z4366,(R Z588 u10 10),(R Z588 u10 10)⟩,⟨(R u32 Z1636 32),Z5541,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2364 48),(R Z7299 u77 77),(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3385⟩,⟨⟨(R u50 Z901 50),Z4572,(R u50 Z901 50),(R u50 Z901 50)⟩,⟨Z1930,(R (R (R Z6412 u19 19) u83 83) u98 98),Z1930,Z1930⟩,⟨(R u50 (R u49 Z2529 49) 50),(R (R (R Z7421 u19 19) u77 77) u83 83),(R u50 (R u49 Z2529 49) 50),(R u50 (R u49 Z2529 49) 50)⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3986,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1312,Z4934,Z1312,Z1312⟩,⟨Z2134,Z6918,Z2134,Z2134⟩,⟨(R (R Z3023 u51 51) u57 57),(R (R (R Z7593 u19 19) u83 83) u98 98),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨Z403,Z4194,Z403,Z403⟩,⟨(R (R (R Z1518 u77 77) u85 85) u89 89),Z5201,(R (R (R Z1518 u77 77) u85 85) u89 89),(R (R (R Z1518 u77 77) u85 85) u89 89)⟩,⟨(R u112 Z2269 112),(R Z7078 u77 77),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3211,Z7781,Z3211,Z3211⟩⟩,⟨⟨Z634,Z4418,Z634,Z634⟩,⟨(R u96 Z1658 96),Z5800,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2405 48),(R (R (R Z7322 u19 19) u83 83) u98 98),(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3443⟩,⟨⟨(R u116 Z1031 116),Z4626,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨(R (R Z1975 u98 98) u118 118),(R Z6558 u98 98),(R (R Z1975 u98 98) u118 118),(R (R Z1975 u98 98) u118 118)⟩,⟨(R u50 Z2746 50),(R Z7454 u77 77),(R u50 Z2746 50),(R u50 Z2746 50)⟩,Z3701⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3763,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z1145 u85 85) u118 118),Z4678,(R (R Z1145 u85 85) u118 118),(R (R Z1145 u85 85) u118 118)⟩,⟨Z2017,(R (R Z6766 u19 19) u83 83),Z2017,Z2017⟩,⟨Z2823,(R (R Z7498 u19 19) u83 83),Z2823,Z2823⟩⟩,⟨⟨(R Z296 u66 66),Z4054,(R Z296 u66 66),(R Z296 u66 66)⟩,⟨Z1383,Z5066,Z1383,Z1383⟩,⟨Z2197,Z6957,Z2197,Z2197⟩,⟨(R u116 Z3087 116),(R (R Z7616 u19 19) u83 83),(R u116 Z3087 116),(R u116 Z3087 116)⟩⟩,⟨⟨(R u74 Z504 74),Z4254,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u96 Z1560 96),Z5263,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2312,(R (R Z7118 u89 89) u98 98),Z2312,Z2312⟩,Z3262⟩,⟨⟨Z737,Z4490,Z737,Z737⟩,⟨(R (R Z1815 u67 67) u115 115),Z6142,(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,⟨(R u48 Z2460 48),Z7363,(R u48 Z2460 48),(R u48 Z2460 48)⟩,Z3519⟩⟩,⟨⟨⟨Z149,Z3859,Z149,Z149⟩,⟨(R u32 Z1203 32),Z4730,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u48 Z2038 48),(R (R Z6809 u19 19) u83 83),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u113 Z2927 113),Z7535,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z336,Z4098,Z336,Z336⟩,⟨(R u32 Z1425 32),Z5127,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2225,(R Z7000 u98 98),Z2225,Z2225⟩,⟨Z3138,(R (R Z7695 u89 89) u98 98),Z3138,Z3138⟩⟩,⟨⟨Z538,Z4322,Z538,Z538⟩,⟨(R u96 Z1602 96),Z5305,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R Z2346 u77 77),Z7148,(R Z2346 u77 77),(R Z2346 u77 77)⟩,Z3326⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4538,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R (R Z1896 u33 33) u53 53),(R Z6322 u77 77),(R (R Z1896 u33 33) u53 53),(R (R Z1896 u33 33) u53 53)⟩,⟨(R u112 Z2483 112),(R (R Z7406 u77 77) u118 118),(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3564⟩⟩,⟨⟨⟨(R Z193 u66 66),Z3878,(R Z193 u66 66),(R Z193 u66 66)⟩,⟨(R u96 Z1242 96),Z4922,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u112 Z2074 112),Z6862,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z2985,(R (R (R Z7579 u19 19) u83 83) u89 89),Z2985,Z2985⟩⟩,⟨⟨Z379,Z4150,Z379,Z379⟩,⟨Z1466,Z5173,Z1466,Z1466⟩,⟨Z2241,(R Z7057 u89 89),Z2241,Z2241⟩,⟨Z3176,(R Z7753 u98 98),Z3176,Z3176⟩⟩,⟨⟨(R u74 Z594 74),Z4382,(R u74 Z594 74),(R u74 Z594 74)⟩,⟨(R u96 Z1643 96),Z5658,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2378 112),(R Z7306 u77 77),(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3394⟩,⟨⟨(R (R Z932 u66 66) u114 114),Z4586,(R (R Z932 u66 66) u114 114),(R (R Z932 u66 66) u114 114)⟩,⟨Z1937,(R (R (R Z6432 u19 19) u83 83) u118 118),Z1937,Z1937⟩,⟨(R u116 Z2671 116),(R (R Z7437 u77 77) u89 89),(R u116 Z2671 116),(R u116 Z2671 116)⟩,Z3660⟩⟩,⟨⟨⟨Z262,Z4002,Z262,Z262⟩,⟨Z1329,Z4968,Z1329,Z1329⟩,⟨(R Z2158 u10 10),(R (R (R Z6933 u19 19) u77 77) u83 83),(R Z2158 u10 10),(R Z2158 u10 10)⟩,⟨Z3035,(R (R Z7597 u19 19) u83 83),Z3035,Z3035⟩⟩,⟨⟨(R u1 Z417 1),Z4210,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R u32 Z1522 32),Z5212,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u112 Z2279 112),(R Z7085 u98 98),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3234,(R Z7809 u118 118),Z3234,Z3234⟩⟩,⟨⟨Z644,Z4434,Z644,Z644⟩,⟨Z1723,(R Z5986 u89 89),Z1723,Z1723⟩,⟨(R u48 Z2409 48),(R (R (R Z7327 u19 19) u83 83) u118 118),(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3451⟩,⟨⟨(R u21 Z1044 21),Z4634,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨Z1989,Z6613,Z1989,Z1989⟩,⟨Z2750,(R Z7464 u77 77),Z2750,Z2750⟩,Z3707⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3824,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u21 Z1151 21),Z4690,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨Z2021,Z6778,Z2021,Z2021⟩,⟨(R Z2836 u115 115),(R Z7514 u89 89),(R Z2836 u115 115),(R Z2836 u115 115)⟩⟩,⟨⟨Z308,Z4064,Z308,Z308⟩,⟨(R (R Z1407 u83 83) u89 89),Z5070,(R (R Z1407 u83 83) u89 89),(R (R Z1407 u83 83) u89 89)⟩,⟨Z2204,(R (R (R Z6966 u19 19) u83 83) u118 118),Z2204,Z2204⟩,⟨Z3101,(R (R (R Z7625 u19 19) u83 83) u118 118),Z3101,Z3101⟩⟩,⟨⟨(R u74 (R Z510 u66 66) 74),Z4270,(R u74 (R Z510 u66 66) 74),(R u74 (R Z510 u66 66) 74)⟩,⟨(R u32 Z1574 32),Z5267,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2316,(R Z7124 u89 89),Z2316,Z2316⟩,(R u48 (R u32 Z3283 32) 48)⟩,⟨⟨Z749,Z4498,Z749,Z749⟩,⟨Z1840,Z6166,Z1840,Z1840⟩,⟨(R u48 Z2467 48),(R Z7378 u118 118),(R u48 Z2467 48),(R u48 Z2467 48)⟩,Z3525⟩⟩,⟨⟨⟨Z158,Z3863,Z158,Z158⟩,⟨(R u32 Z1212 32),Z4751,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u48 Z2045 48),(R (R Z6814 u19 19) u83 83),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2946,Z7543,Z2946,Z2946⟩⟩,⟨⟨(R Z349 u67 67),Z4106,(R Z349 u67 67),(R Z349 u67 67)⟩,⟨(R u32 Z1432 32),Z5140,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2229,(R Z7011 u118 118),Z2229,Z2229⟩,⟨Z3145,(R Z7703 u89 89),Z3145,Z3145⟩⟩,⟨⟨Z551,Z4338,Z551,Z551⟩,⟨(R u96 Z1606 96),Z5455,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2350 48),Z7167,(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3333⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4550,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1901,(R (R Z6350 u19 19) u83 83),Z1901,Z1901⟩,⟨(R u113 Z2516 113),(R (R (R (R Z7412 u19 19) u77 77) u83 83) u89 89),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3614⟩⟩,⟨⟨⟨(R u21 (R u1 Z200 1) 21),Z3882,(R u21 (R u1 Z200 1) 21),(R u21 (R u1 Z200 1) 21)⟩,⟨Z1255,Z4926,Z1255,Z1255⟩,⟨Z2084,Z6887,Z2084,Z2084⟩,⟨(R Z2994 u114 114),(R (R (R Z7584 u19 19) u83 83) u89 89),(R Z2994 u114 114),(R Z2994 u114 114)⟩⟩,⟨⟨Z385,Z4166,Z385,Z385⟩,⟨(R u21 Z1484 21),Z5185,(R u21 Z1484 21),(R u21 Z1484 21)⟩,⟨(R u48 Z2248 48),Z7064,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3182,(R Z7763 u98 98),Z3182,Z3182⟩⟩,⟨⟨Z601,Z4394,Z601,Z601⟩,⟨(R u96 Z1647 96),Z5712,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2388 112),Z7311,(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3424⟩,⟨⟨(R (R Z1011 u19 19) u52 52),Z4600,(R (R Z1011 u19 19) u52 52),(R (R Z1011 u19 19) u52 52)⟩,⟨Z1948,(R (R Z6442 u19 19) u83 83),Z1948,Z1948⟩,⟨(R u116 (R (R Z2675 u114 114) u115 115) 116),(R (R Z7444 u77 77) u98 98),(R u116 (R (R Z2675 u114 114) u115 115) 116),(R u116 (R (R Z2675 u114 114) u115 115) 116)⟩,Z3668⟩⟩,⟨⟨⟨Z270,Z4014,Z270,Z270⟩,⟨Z1348,Z5007,Z1348,Z1348⟩,⟨(R Z2162 u10 10),(R Z6939 u77 77),(R Z2162 u10 10),(R Z2162 u10 10)⟩,⟨(R Z3047 u115 115),(R (R Z7602 u19 19) u83 83),(R Z3047 u115 115),(R Z3047 u115 115)⟩⟩,⟨⟨(R u1 Z424 1),Z4218,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u32 Z1532 32),Z5224,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u112 Z2286 112),Z7091,(R u112 Z2286 112),(R u112 Z2286 112)⟩,Z3249⟩,⟨⟨(R Z692 u10 10),Z4450,(R Z692 u10 10),(R Z692 u10 10)⟩,⟨(R u50 Z1729 50),(R Z6042 u77 77),(R u50 Z1729 50),(R u50 Z1729 50)⟩,⟨(R u112 Z2429 112),(R (R Z7331 u19 19) u83 83),(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3456⟩,⟨⟨Z1095,Z4646,Z1095,Z1095⟩,⟨Z1999,(R Z6686 u118 118),Z1999,Z1999⟩,⟨Z2754,(R Z7473 u77 77),Z2754,Z2754⟩,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3735,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1114,Z4656,Z1114,Z1114⟩,⟨Z2007,(R (R Z6718 u19 19) u83 83),Z2007,Z2007⟩,⟨Z2807,(R (R (R Z7490 u19 19) u83 83) u89 89),Z2807,Z2807⟩⟩,⟨⟨Z283,Z4028,Z283,Z283⟩,⟨(R u74 Z1353 74),Z5059,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨(R u74 Z2172 74),(R Z6948 u89 89),(R u74 Z2172 74),(R u74 Z2172 74)⟩,⟨Z3056,(R (R Z7608 u19 19) u83 83),Z3056,Z3056⟩⟩,⟨⟨(R u74 Z488 74),Z4232,(R u74 Z488 74),(R u74 Z488 74)⟩,⟨(R u96 Z1547 96),Z5242,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2303,(R (R Z7099 u19 19) u83 83),Z2303,Z2303⟩,Z3254⟩,⟨⟨(R u74 Z715 74),Z4466,(R u74 Z715 74),(R u74 Z715 74)⟩,⟨Z1783,Z6076,Z1783,Z1783⟩,⟨(R u112 Z2434 112),(R Z7351 u89 89),(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3464⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3829,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1194,Z4702,Z1194,Z1194⟩,⟨Z2026,(R Z6796 u98 98),Z2026,Z2026⟩,⟨(R Z2866 u52 52),(R Z7524 u98 98),(R Z2866 u52 52),(R Z2866 u52 52)⟩⟩,⟨⟨Z322,Z4078,Z322,Z322⟩,⟨(R (R Z1412 u83 83) u89 89),Z5091,(R (R Z1412 u83 83) u89 89),(R (R Z1412 u83 83) u89 89)⟩,⟨Z2212,(R (R Z6987 u89 89) u118 118),Z2212,Z2212⟩,⟨Z3121,(R (R Z7630 u19 19) u83 83),Z3121,Z3121⟩⟩,⟨⟨Z522,Z4290,Z522,Z522⟩,⟨(R u32 Z1579 32),Z5274,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z2332,(R Z7134 u98 98),Z2332,Z2332⟩,(R u112 (R u96 Z3310 96) 112)⟩,⟨⟨(R Z772 u77 77),Z4518,(R Z772 u77 77),(R Z772 u77 77)⟩,⟨(R u116 Z1854 116),Z6282,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u112 Z2474 112),Z7396,(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3540⟩⟩,⟨⟨⟨Z185,Z3871,Z185,Z185⟩,⟨(R u32 Z1221 32),Z4775,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u112 Z2061 112),(R Z6835 u89 89),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u50 Z2963 50),(R Z7557 u118 118),(R u50 Z2963 50),(R u50 Z2963 50)⟩⟩,⟨⟨Z359,Z4126,Z359,Z359⟩,⟨(R u96 Z1450 96),Z5145,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2234,(R Z7030 u118 118),Z2234,Z2234⟩,⟨Z3155,(R (R Z7726 u89 89) u118 118),Z3155,Z3155⟩⟩,⟨⟨(R Z563 u67 67),Z4354,(R Z563 u67 67),(R Z563 u67 67)⟩,⟨(R u32 Z1629 32),Z5536,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2361 48),(R (R Z7296 u77 77) u89 89),(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3375⟩,⟨⟨Z895,Z4566,Z895,Z895⟩,⟨Z1922,(R Z6382 u118 118),Z1922,Z1922⟩,⟨(R (R (R u113 Z2521 113) u114 114) u115 115),(R (R (R (R Z7418 u19 19) u77 77) u83 83) u118 118),(R (R (R u113 Z2521 113) u114 114) u115 115),(R (R (R u113 Z2521 113) u114 114) u115 115)⟩,Z3619⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3974,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R (R Z1280 u17 17) u57 57),Z4931,(R (R Z1280 u17 17) u57 57),(R (R Z1280 u17 17) u57 57)⟩,⟨Z2112,Z6897,Z2112,Z2112⟩,⟨Z3006,(R (R (R Z7589 u19 19) u83 83) u98 98),Z3006,Z3006⟩⟩,⟨⟨Z398,Z4182,Z398,Z398⟩,⟨(R (R Z1515 u77 77) u89 89),Z5197,(R (R Z1515 u77 77) u89 89),(R (R Z1515 u77 77) u89 89)⟩,⟨(R u48 Z2259 48),(R Z7073 u77 77),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3207,(R Z7771 u118 118),Z3207,Z3207⟩⟩,⟨⟨Z622,Z4406,Z622,Z622⟩,⟨(R u96 Z1653 96),Z5744,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2402 48),Z7318,(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3436⟩,⟨⟨(R u116 Z1028 116),Z4614,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨(R Z1972 u98 98),(R Z6522 u89 89),(R Z1972 u98 98),(R Z1972 u98 98)⟩,⟨(R u113 Z2719 113),(R (R Z7451 u77 77) u98 98),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3680⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3760,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1142 u85 85),Z4670,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨Z2014,Z6734,Z2014,Z2014⟩,⟨Z2817,(R (R Z7494 u19 19) u83 83),Z2817,Z2817⟩⟩,⟨⟨Z293,Z4038,Z293,Z293⟩,⟨Z1372,Z5063,Z1372,Z1372⟩,⟨Z2189,(R Z6954 u118 118),Z2189,Z2189⟩,⟨(R u116 Z3080 116),(R (R (R Z7613 u19 19) u83 83) u118 118),(R u116 Z3080 116),(R u116 Z3080 116)⟩⟩,⟨⟨(R u74 Z497 74),Z4242,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u96 Z1557 96),Z5259,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2308,(R (R Z7104 u19 19) u83 83),Z2308,Z2308⟩,Z3259⟩,⟨⟨Z724,Z4482,Z724,Z724⟩,⟨Z1796,Z6115,Z1796,Z1796⟩,⟨(R u48 Z2456 48),(R Z7359 u98 98),(R u48 Z2456 48),(R u48 Z2456 48)⟩,Z3510⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3854,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z1198 u85 85),Z4718,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨Z2030,Z6804,Z2030,Z2030⟩,⟨(R Z2890 u118 118),(R Z7530 u98 98),(R Z2890 u118 118),(R Z2890 u118 118)⟩⟩,⟨⟨Z330,Z4090,Z330,Z330⟩,⟨(R u32 Z1419 32),Z5104,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2219,(R Z6994 u98 98),Z2219,Z2219⟩,⟨Z3133,(R (R Z7690 u89 89) u98 98),Z3133,Z3133⟩⟩,⟨⟨Z531,Z4310,Z531,Z531⟩,⟨(R u96 Z1599 96),Z5298,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R Z2343 u77 77),Z7143,(R Z2343 u77 77),(R Z2343 u77 77)⟩,Z3323⟩,⟨⟨Z777,Z4530,Z777,Z777⟩,⟨Z1871,(R (R Z6310 u77 77) u98 98),Z1871,Z1871⟩,⟨(R u112 Z2480 112),(R (R Z7401 u77 77) u98 98),(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3559⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z3875,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,⟨(R u96 Z1236 96),Z4910,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u112 Z2070 112),(R Z6847 u98 98),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2979,Z7564,Z2979,Z2979⟩⟩,⟨⟨Z375,Z4142,Z375,Z375⟩,⟨(R u96 Z1457 96),Z5158,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2238,(R Z7053 u77 77),Z2238,Z2238⟩,⟨Z3163,(R (R Z7743 u98 98) u118 118),Z3163,Z3163⟩⟩,⟨⟨Z590,Z4370,Z590,Z590⟩,⟨(R u32 Z1638 32),Z5583,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u112 Z2375 112),(R (R Z7302 u77 77) u118 118),(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3388⟩,⟨⟨(R u50 Z902 50),Z4574,(R u50 Z902 50),(R u50 Z902 50)⟩,⟨Z1931,(R (R Z6414 u19 19) u83 83),Z1931,Z1931⟩,⟨(R u50 (R u49 Z2530 49) 50),(R (R (R Z7422 u19 19) u77 77) u83 83),(R u50 (R u49 Z2530 49) 50),(R u50 (R u49 Z2530 49) 50)⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3990,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1314,Z4935,Z1314,Z1314⟩,⟨Z2135,Z6929,Z2135,Z2135⟩,⟨Z3028,(R (R (R Z7594 u19 19) u83 83) u98 98),Z3028,Z3028⟩⟩,⟨⟨Z404,Z4198,Z404,Z404⟩,⟨Z1519,Z5203,Z1519,Z1519⟩,⟨(R u112 Z2273 112),(R Z7079 u77 77),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3222,(R Z7787 u118 118),Z3222,Z3222⟩⟩,⟨⟨Z639,Z4422,Z639,Z639⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5883,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u48 Z2406 48),(R (R Z7323 u19 19) u83 83),(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3445⟩,⟨⟨(R u116 Z1034 116),Z4628,(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨(R (R Z1976 u98 98) u118 118),(R Z6566 u98 98),(R (R Z1976 u98 98) u118 118),(R (R Z1976 u98 98) u118 118)⟩,⟨(R u50 Z2747 50),(R (R Z7456 u77 77) u118 118),(R u50 Z2747 50),(R u50 Z2747 50)⟩,Z3703⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3764,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z1146 u85 85) u118 118),Z4680,(R (R Z1146 u85 85) u118 118),(R (R Z1146 u85 85) u118 118)⟩,⟨Z2018,(R Z6768 u89 89),Z2018,Z2018⟩,⟨Z2833,(R (R Z7499 u19 19) u83 83),Z2833,Z2833⟩⟩,⟨⟨(R Z298 u66 66),Z4056,(R Z298 u66 66),(R Z298 u66 66)⟩,⟨(R Z1385 u19 19),Z5067,(R Z1385 u19 19),(R Z1385 u19 19)⟩,⟨Z2199,Z6958,Z2199,Z2199⟩,⟨(R u116 Z3093 116),(R (R Z7617 u19 19) u83 83),(R u116 Z3093 116),(R u116 Z3093 116)⟩⟩,⟨⟨(R u74 (R Z506 u66 66) 74),Z4258,(R u74 (R Z506 u66 66) 74),(R u74 (R Z506 u66 66) 74)⟩,⟨(R u96 Z1561 96),Z5264,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2313,(R Z7119 u89 89),Z2313,Z2313⟩,Z3264⟩,⟨⟨Z740,Z4492,Z740,Z740⟩,⟨(R (R Z1817 u67 67) u115 115),(R Z6150 u118 118),(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,⟨(R u48 Z2461 48),Z7368,(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3521⟩⟩,⟨⟨⟨Z152,Z3860,Z152,Z152⟩,⟨(R u32 Z1206 32),Z4734,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u48 Z2039 48),(R (R Z6810 u19 19) u83 83),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u113 Z2930 113),Z7538,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z346,Z4100,Z346,Z346⟩,⟨(R u32 Z1426 32),Z5133,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2226,(R Z7004 u118 118),Z2226,Z2226⟩,⟨Z3139,(R (R Z7696 u89 89) u98 98),Z3139,Z3139⟩⟩,⟨⟨Z544,Z4326,Z544,Z544⟩,⟨(R u96 Z1603 96),Z5306,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R Z2347 u77 77),(R Z7163 u118 118),(R Z2347 u77 77),(R Z2347 u77 77)⟩,Z3327⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4540,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R (R Z1897 u33 33) u53 53),(R Z6324 u77 77),(R (R Z1897 u33 33) u53 53),(R (R Z1897 u33 33) u53 53)⟩,⟨(R u112 Z2485 112),(R Z7408 u77 77),(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3566⟩⟩,⟨⟨⟨Z194,Z3879,Z194,Z194⟩,⟨(R u96 Z1244 96),Z4923,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u112 Z2076 112),(R Z6875 u118 118),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2988,(R (R (R Z7580 u19 19) u83 83) u89 89),Z2988,Z2988⟩⟩,⟨⟨Z380,Z4154,Z380,Z380⟩,⟨(R u21 Z1471 21),Z5176,(R u21 Z1471 21),(R u21 Z1471 21)⟩,⟨Z2242,(R Z7058 u98 98),Z2242,Z2242⟩,⟨Z3179,(R (R Z7760 u98 98) u118 118),Z3179,Z3179⟩⟩,⟨⟨(R u74 Z595 74),Z4386,(R u74 Z595 74),(R u74 Z595 74)⟩,⟨(R u96 Z1644 96),Z5660,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2385 112),(R (R Z7307 u19 19) u83 83),(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3395⟩,⟨⟨(R (R Z933 u66 66) u114 114),Z4590,(R (R Z933 u66 66) u114 114),(R (R Z933 u66 66) u114 114)⟩,⟨Z1941,(R (R Z6433 u19 19) u83 83),Z1941,Z1941⟩,⟨(R u116 Z2672 116),(R (R (R Z7439 u77 77) u89 89) u118 118),(R u116 Z2672 116),(R u116 Z2672 116)⟩,Z3663⟩⟩,⟨⟨⟨Z263,Z4006,Z263,Z263⟩,⟨(R Z1330 u10 10),Z4971,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R Z2159 u10 10),(R (R Z6935 u77 77) u89 89),(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨Z3037,(R (R Z7598 u19 19) u83 83),Z3037,Z3037⟩⟩,⟨⟨(R u1 Z420 1),Z4212,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u32 Z1523 32),Z5213,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u112 Z2280 112),Z7086,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3235,(R Z7824 u118 118),Z3235,Z3235⟩⟩,⟨⟨Z671,Z4438,Z671,Z671⟩,⟨(R u50 Z1724 50),Z6026,(R u50 Z1724 50),(R u50 Z1724 50)⟩,⟨(R u48 Z2410 48),(R (R Z7328 u19 19) u83 83),(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3452⟩,⟨⟨(R (R u21 (R Z1065 u17 17) 21) u53 53),Z4638,(R (R u21 (R Z1065 u17 17) 21) u53 53),(R (R u21 (R Z1065 u17 17) 21) u53 53)⟩,⟨Z1990,(R Z6634 u118 118),Z1990,Z1990⟩,⟨(R u50 Z2751 50),(R Z7465 u77 77),(R u50 Z2751 50),(R u50 Z2751 50)⟩,Z3708⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3825,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u21 Z1162 21),Z4692,(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨Z2022,(R (R (R Z6780 u19 19) u77 77) u83 83),Z2022,Z2022⟩,⟨(R Z2839 u115 115),(R Z7515 u89 89),(R Z2839 u115 115),(R Z2839 u115 115)⟩⟩,⟨⟨Z309,Z4066,Z309,Z309⟩,⟨(R (R Z1408 u83 83) u89 89),Z5071,(R (R Z1408 u83 83) u89 89),(R (R Z1408 u83 83) u89 89)⟩,⟨Z2205,(R (R Z6967 u19 19) u83 83),Z2205,Z2205⟩,⟨Z3105,(R (R (R Z7626 u19 19) u83 83) u118 118),Z3105,Z3105⟩⟩,⟨⟨(R u74 (R Z511 u66 66) 74),Z4274,(R u74 (R Z511 u66 66) 74),(R u74 (R Z511 u66 66) 74)⟩,⟨(R u32 Z1575 32),Z5268,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2319,(R Z7129 u98 98),Z2319,Z2319⟩,(R u48 (R u32 Z3284 32) 48)⟩,⟨⟨Z767,Z4502,Z767,Z767⟩,⟨(R Z1843 u52 52),(R (R Z6242 u19 19) u83 83),(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R u48 Z2469 48),Z7381,(R u48 Z2469 48),(R u48 Z2469 48)⟩,Z3530⟩⟩,⟨⟨⟨Z159,Z3864,Z159,Z159⟩,⟨(R u32 Z1215 32),Z4757,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u48 Z2047 48),(R (R Z6815 u19 19) u83 83),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u50 Z2957 50),Z7545,(R u50 Z2957 50),(R u50 Z2957 50)⟩⟩,⟨⟨(R Z351 u67 67),Z4114,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨(R u96 Z1440 96),Z5141,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2230,(R Z7017 u118 118),Z2230,Z2230⟩,⟨Z3147,(R Z7704 u89 89),Z3147,Z3147⟩⟩,⟨⟨Z557,Z4342,Z557,Z557⟩,⟨(R u96 Z1607 96),Z5459,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2351 48),Z7169,(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3335⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4554,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1912,(R Z6358 u89 89),Z1912,Z1912⟩,⟨(R u113 Z2517 113),(R (R (R (R Z7413 u19 19) u77 77) u83 83) u98 98),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3615⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3883,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨Z1257,Z4927,Z1257,Z1257⟩,⟨(R (R Z2107 u33 33) u57 57),(R (R Z6888 u19 19) u83 83),(R (R Z2107 u33 33) u57 57),(R (R Z2107 u33 33) u57 57)⟩,⟨(R Z2996 u114 114),(R (R (R Z7585 u19 19) u83 83) u89 89),(R Z2996 u114 114),(R Z2996 u114 114)⟩⟩,⟨⟨Z386,Z4170,Z386,Z386⟩,⟨Z1485,Z5186,Z1485,Z1485⟩,⟨(R u48 Z2249 48),Z7066,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3184,(R Z7764 u98 98),Z3184,Z3184⟩⟩,⟨⟨(R u74 Z605 74),Z4398,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨(R u96 Z1648 96),Z5727,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2389 112),Z7312,(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3427⟩,⟨⟨(R (R Z1012 u19 19) u52 52),Z4602,(R (R Z1012 u19 19) u52 52),(R (R Z1012 u19 19) u52 52)⟩,⟨Z1950,(R (R Z6446 u19 19) u83 83),Z1950,Z1950⟩,⟨(R u116 (R (R Z2676 u114 114) u115 115) 116),(R (R Z7445 u77 77) u98 98),(R u116 (R (R Z2676 u114 114) u115 115) 116),(R u116 (R (R Z2676 u114 114) u115 115) 116)⟩,Z3670⟩⟩,⟨⟨⟨Z275,Z4018,Z275,Z275⟩,⟨(R u74 Z1349 74),Z5031,(R u74 Z1349 74),(R u74 Z1349 74)⟩,⟨Z2165,(R (R Z6941 u77 77) u118 118),Z2165,Z2165⟩,⟨(R Z3049 u115 115),(R (R Z7603 u19 19) u83 83),(R Z3049 u115 115),(R Z3049 u115 115)⟩⟩,⟨⟨(R u1 Z426 1),Z4222,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u32 Z1533 32),Z5225,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u112 Z2287 112),Z7094,(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3250⟩,⟨⟨(R Z694 u10 10),Z4452,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R u50 Z1731 50),Z6046,(R u50 Z1731 50),(R u50 Z1731 50)⟩,⟨(R u112 Z2430 112),(R (R Z7343 u89 89) u98 98),(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3458⟩,⟨⟨(R u21 Z1096 21),Z4648,(R u21 Z1096 21),(R u21 Z1096 21)⟩,⟨Z2001,Z6698,Z2001,Z2001⟩,⟨Z2787,(R (R Z7480 u77 77) u118 118),Z2787,Z2787⟩,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3756,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1121,Z4658,Z1121,Z1121⟩,⟨Z2009,(R Z6721 u98 98),Z2009,Z2009⟩,⟨(R (R Z2810 u51 51) u53 53),(R (R (R Z7491 u19 19) u83 83) u98 98),(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩⟩,⟨⟨Z287,Z4030,Z287,Z287⟩,⟨(R Z1355 u89 89),Z5060,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨(R u74 Z2178 74),(R Z6949 u98 98),(R u74 Z2178 74),(R u74 Z2178 74)⟩,⟨Z3075,(R (R Z7609 u19 19) u83 83),Z3075,Z3075⟩⟩,⟨⟨(R u74 Z489 74),Z4234,(R u74 Z489 74),(R u74 Z489 74)⟩,⟨(R u96 Z1548 96),Z5247,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2304,(R (R Z7100 u19 19) u83 83),Z2304,Z2304⟩,Z3255⟩,⟨⟨(R u74 Z716 74),Z4470,(R u74 Z716 74),(R u74 Z716 74)⟩,⟨(R (R Z1788 u33 33) u51 51),Z6090,(R (R Z1788 u33 33) u51 51),(R (R Z1788 u33 33) u51 51)⟩,⟨(R u112 Z2435 112),(R Z7353 u98 98),(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3465⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3830,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R (R Z1195 u83 83) u85 85),Z4706,(R (R Z1195 u83 83) u85 85),(R (R Z1195 u83 83) u85 85)⟩,⟨Z2027,Z6798,Z2027,Z2027⟩,⟨(R u116 Z2872 116),(R (R Z7526 u98 98) u118 118),(R u116 Z2872 116),(R u116 Z2872 116)⟩⟩,⟨⟨Z323,Z4080,Z323,Z323⟩,⟨Z1413,Z5093,Z1413,Z1413⟩,⟨Z2214,(R Z6989 u89 89),Z2214,Z2214⟩,⟨(R Z3128 u57 57),(R (R Z7631 u19 19) u83 83),(R Z3128 u57 57),(R Z3128 u57 57)⟩⟩,⟨⟨Z524,Z4294,Z524,Z524⟩,⟨(R u32 Z1580 32),Z5275,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2333,(R Z7136 u98 98),Z2333,Z2333⟩,Z3319⟩,⟨⟨(R Z773 u77 77),Z4522,(R Z773 u77 77),(R Z773 u77 77)⟩,⟨(R u116 Z1863 116),Z6290,(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R u112 Z2476 112),Z7397,(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3543⟩⟩,⟨⟨⟨Z186,Z3872,Z186,Z186⟩,⟨(R u96 Z1229 96),Z4779,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u112 Z2064 112),(R Z6836 u89 89),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u50 Z2964 50),(R Z7558 u118 118),(R u50 Z2964 50),(R u50 Z2964 50)⟩⟩,⟨⟨Z360,Z4130,Z360,Z360⟩,⟨(R u96 Z1451 96),Z5146,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2235,Z7032,Z2235,Z2235⟩,⟨Z3156,(R Z7731 u89 89),Z3156,Z3156⟩⟩,⟨⟨(R Z564 u67 67),Z4358,(R Z564 u67 67),(R Z564 u67 67)⟩,⟨(R u32 Z1630 32),Z5537,(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨(R u48 Z2362 48),(R (R Z7297 u77 77) u98 98),(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3378⟩,⟨⟨Z897,Z4568,Z897,Z897⟩,⟨Z1923,(R (R (R Z6406 u19 19) u83 83) u89 89),Z1923,Z1923⟩,⟨(R u50 (R u49 Z2527 49) 50),(R (R (R Z7419 u19 19) u77 77) u83 83),(R u50 (R u49 Z2527 49) 50),(R u50 (R u49 Z2527 49) 50)⟩,Z3620⟩⟩,⟨⟨⟨(R u21 (R u1 Z213 1) 21),Z3978,(R u21 (R u1 Z213 1) 21),(R u21 (R u1 Z213 1) 21)⟩,⟨Z1307,Z4932,Z1307,Z1307⟩,⟨Z2131,Z6898,Z2131,Z2131⟩,⟨Z3009,(R (R (R Z7590 u19 19) u83 83) u98 98),Z3009,Z3009⟩⟩,⟨⟨Z400,Z4186,Z400,Z400⟩,⟨(R (R Z1516 u77 77) u85 85),Z5198,(R (R Z1516 u77 77) u85 85),(R (R Z1516 u77 77) u85 85)⟩,⟨(R u48 Z2260 48),(R Z7074 u77 77),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R Z3208 u118 118),Z7773,(R Z3208 u118 118),(R Z3208 u118 118)⟩⟩,⟨⟨Z628,Z4410,Z628,Z628⟩,⟨(R u96 Z1654 96),Z5745,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2403 48),Z7319,(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3437⟩,⟨⟨Z1029,Z4618,Z1029,Z1029⟩,⟨(R (R Z1973 u98 98) u118 118),(R Z6542 u98 98),(R (R Z1973 u98 98) u118 118),(R (R Z1973 u98 98) u118 118)⟩,⟨(R u113 Z2724 113),(R (R Z7452 u77 77) u98 98),(R u113 Z2724 113),(R u113 Z2724 113)⟩,Z3684⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3761,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z1143 u85 85) u118 118),Z4674,(R (R Z1143 u85 85) u118 118),(R (R Z1143 u85 85) u118 118)⟩,⟨Z2015,(R (R Z6735 u19 19) u83 83),Z2015,Z2015⟩,⟨Z2821,(R (R (R Z7496 u19 19) u83 83) u118 118),Z2821,Z2821⟩⟩,⟨⟨(R Z294 u66 66),Z4042,(R Z294 u66 66),(R Z294 u66 66)⟩,⟨Z1376,Z5064,Z1376,Z1376⟩,⟨Z2191,Z6955,Z2191,Z2191⟩,⟨Z3081,(R (R Z7614 u19 19) u83 83),Z3081,Z3081⟩⟩,⟨⟨(R u74 Z498 74),Z4246,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R u96 Z1558 96),Z5260,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2310,(R (R Z7105 u19 19) u83 83),Z2310,Z2310⟩,Z3260⟩,⟨⟨Z735,Z4484,Z735,Z735⟩,⟨(R Z1812 u115 115),(R (R Z6118 u19 19) u83 83),(R Z1812 u115 115),(R Z1812 u115 115)⟩,⟨(R u48 Z2457 48),(R Z7360 u98 98),(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3512⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3856,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R (R Z1200 u83 83) u85 85),Z4722,(R (R Z1200 u83 83) u85 85),(R (R Z1200 u83 83) u85 85)⟩,⟨(R u48 Z2032 48),(R (R (R Z6807 u19 19) u83 83) u89 89),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u113 Z2921 113),Z7532,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z334,Z4092,Z334,Z334⟩,⟨(R u32 Z1420 32),Z5110,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2223,(R (R Z6996 u98 98) u118 118),Z2223,Z2223⟩,⟨Z3134,(R (R (R Z7692 u89 89) u98 98) u118 118),Z3134,Z3134⟩⟩,⟨⟨Z533,Z4314,Z533,Z533⟩,⟨(R u96 Z1600 96),Z5303,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R Z2344 u77 77),Z7145,(R Z2344 u77 77),(R Z2344 u77 77)⟩,Z3324⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4534,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1873,(R Z6314 u77 77),Z1873,Z1873⟩,⟨(R u112 Z2481 112),(R Z7403 u77 77),(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3560⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z3876,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,⟨(R u96 Z1238 96),Z4916,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u112 Z2071 112),(R Z6851 u118 118),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2982,Z7565,Z2982,Z2982⟩⟩,⟨⟨Z377,Z4146,Z377,Z377⟩,⟨(R u96 Z1458 96),Z5163,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2239,Z7054,Z2239,Z2239⟩,⟨Z3167,(R Z7747 u98 98),Z3167,Z3167⟩⟩,⟨⟨(R Z591 u10 10),Z4374,(R Z591 u10 10),(R Z591 u10 10)⟩,⟨(R u32 Z1639 32),Z5603,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R u112 Z2376 112),(R Z7304 u77 77),(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3392⟩,⟨⟨(R u50 Z903 50),Z4578,(R u50 Z903 50),(R u50 Z903 50)⟩,⟨Z1933,(R (R Z6418 u19 19) u83 83),Z1933,Z1933⟩,⟨(R u50 (R u49 Z2531 49) 50),(R (R (R Z7434 u77 77) u89 89) u98 98),(R u50 (R u49 Z2531 49) 50),(R u50 (R u49 Z2531 49) 50)⟩,Z3654⟩⟩,⟨⟨⟨Z247,Z3994,Z247,Z247⟩,⟨Z1316,Z4936,Z1316,Z1316⟩,⟨Z2136,Z6931,Z2136,Z2136⟩,⟨Z3031,(R (R (R Z7595 u19 19) u83 83) u98 98),Z3031,Z3031⟩⟩,⟨⟨Z405,Z4202,Z405,Z405⟩,⟨(R u32 Z1520 32),Z5205,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u112 Z2274 112),(R (R Z7082 u19 19) u83 83),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3228,Z7795,Z3228,Z3228⟩⟩,⟨⟨Z640,Z4426,Z640,Z640⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5951,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u48 Z2407 48),(R (R Z7324 u19 19) u83 83),(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3446⟩,⟨⟨(R u116 Z1035 116),Z4630,(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨Z1977,Z6574,Z1977,Z1977⟩,⟨Z2748,(R Z7460 u77 77),Z2748,Z2748⟩,Z3704⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u67 67),Z3820,(R (R (R u65 Z34 65) u66 66) u67 67),(R (R (R u65 Z34 65) u66 66) u67 67)⟩,⟨(R Z1147 u118 118),Z4682,(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨Z2019,(R Z6769 u98 98),Z2019,Z2019⟩,⟨(R Z2834 u115 115),(R (R Z7500 u19 19) u83 83),(R Z2834 u115 115),(R Z2834 u115 115)⟩⟩,⟨⟨(R Z299 u66 66),Z4058,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨Z1396,Z5068,Z1396,Z1396⟩,⟨Z2202,(R (R (R Z6960 u19 19) u83 83) u89 89),Z2202,Z2202⟩,⟨Z3094,(R (R (R Z7623 u19 19) u83 83) u118 118),Z3094,Z3094⟩⟩,⟨⟨(R u74 (R Z507 u66 66) 74),Z4262,(R u74 (R Z507 u66 66) 74),(R u74 (R Z507 u66 66) 74)⟩,⟨Z1572,Z5265,Z1572,Z1572⟩,⟨Z2314,(R Z7120 u89 89),Z2314,Z2314⟩,(R u48 (R u32 Z3274 32) 48)⟩,⟨⟨Z747,Z4494,Z747,Z747⟩,⟨Z1818,Z6158,Z1818,Z1818⟩,⟨(R u48 Z2463 48),Z7374,(R u48 Z2463 48),(R u48 Z2463 48)⟩,Z3522⟩⟩,⟨⟨⟨Z153,Z3861,Z153,Z153⟩,⟨(R u32 Z1209 32),Z4737,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u48 Z2041 48),(R (R Z6811 u19 19) u83 83),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u113 Z2933 113),Z7539,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R Z347 u67 67),Z4102,(R Z347 u67 67),(R Z347 u67 67)⟩,⟨(R u32 Z1430 32),Z5138,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2227,Z7005,Z2227,Z2227⟩,⟨Z3141,(R Z7697 u89 89),Z3141,Z3141⟩⟩,⟨⟨Z545,Z4330,Z545,Z545⟩,⟨(R u96 Z1604 96),Z5363,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z2348,(R Z7164 u118 118),Z2348,Z2348⟩,Z3328⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4542,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1899,(R (R Z6330 u77 77) u118 118),Z1899,Z1899⟩,⟨(R u112 Z2487 112),(R Z7409 u77 77),(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3572⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3880,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u96 Z1245 96),Z4924,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2079,(R Z6877 u118 118),Z2079,Z2079⟩,⟨Z2991,(R (R (R Z7581 u19 19) u83 83) u89 89),Z2991,Z2991⟩⟩,⟨⟨Z382,Z4158,Z382,Z382⟩,⟨(R u21 Z1477 21),Z5183,(R u21 Z1477 21),(R u21 Z1477 21)⟩,⟨(R u48 Z2243 48),Z7060,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3180,(R (R Z7761 u98 98) u118 118),Z3180,Z3180⟩⟩,⟨⟨Z599,Z4390,Z599,Z599⟩,⟨(R u96 Z1645 96),Z5662,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2386 112),(R Z7309 u89 89),(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3397⟩,⟨⟨(R (R Z934 u66 66) u114 114),Z4594,(R (R Z934 u66 66) u114 114),(R (R Z934 u66 66) u114 114)⟩,⟨Z1943,(R (R Z6434 u19 19) u83 83),Z1943,Z1943⟩,⟨(R u116 Z2673 116),(R (R Z7441 u77 77) u89 89),(R u116 Z2673 116),(R u116 Z2673 116)⟩,Z3665⟩⟩,⟨⟨⟨Z264,Z4008,Z264,Z264⟩,⟨(R Z1333 u10 10),Z4974,(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨(R Z2160 u10 10),(R (R Z6936 u77 77) u98 98),(R Z2160 u10 10),(R Z2160 u10 10)⟩,⟨Z3044,(R (R (R Z7600 u19 19) u83 83) u118 118),Z3044,Z3044⟩⟩,⟨⟨(R u1 Z421 1),Z4214,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R u32 Z1530 32),Z5217,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u112 Z2281 112),Z7087,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3236,(R Z7847 u118 118),Z3236,Z3236⟩⟩,⟨⟨Z679,Z4442,Z679,Z679⟩,⟨(R u50 Z1726 50),Z6030,(R u50 Z1726 50),(R u50 Z1726 50)⟩,⟨(R u48 Z2411 48),(R (R Z7329 u19 19) u83 83),(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3454⟩,⟨⟨(R (R u21 (R Z1067 u17 17) 21) u53 53),Z4640,(R (R u21 (R Z1067 u17 17) 21) u53 53),(R (R u21 (R Z1067 u17 17) 21) u53 53)⟩,⟨Z1993,Z6642,Z1993,Z1993⟩,⟨(R u50 Z2752 50),(R (R Z7469 u77 77) u118 118),(R u50 Z2752 50),(R u50 Z2752 50)⟩,Z3710⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3826,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u21 Z1164 21),Z4694,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨Z2023,(R Z6790 u77 77),Z2023,Z2023⟩,⟨Z2840,(R Z7519 u89 89),Z2840,Z2840⟩⟩,⟨⟨Z310,Z4068,Z310,Z310⟩,⟨(R Z1409 u89 89),Z5072,(R Z1409 u89 89),(R Z1409 u89 89)⟩,⟨Z2206,(R (R Z6969 u19 19) u83 83),Z2206,Z2206⟩,⟨Z3108,(R (R Z7627 u19 19) u83 83),Z3108,Z3108⟩⟩,⟨⟨Z512,Z4278,Z512,Z512⟩,⟨(R u32 Z1576 32),Z5270,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2326,(R Z7130 u98 98),Z2326,Z2326⟩,(R u112 (R u96 Z3300 96) 112)⟩,⟨⟨Z768,Z4506,Z768,Z768⟩,⟨(R u116 Z1850 116),(R (R Z6243 u19 19) u83 83),(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R u48 Z2471 48),(R Z7391 u118 118),(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3531⟩⟩,⟨⟨⟨Z160,Z3868,Z160,Z160⟩,⟨(R u32 Z1216 32),Z4763,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u48 Z2048 48),(R (R Z6816 u19 19) u83 83),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2958,(R Z7547 u118 118),Z2958,Z2958⟩⟩,⟨⟨(R Z352 u67 67),Z4118,(R Z352 u67 67),(R Z352 u67 67)⟩,⟨(R u96 Z1444 96),Z5142,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2231,(R Z7027 u118 118),Z2231,Z2231⟩,⟨Z3152,(R (R Z7707 u89 89) u118 118),Z3152,Z3152⟩⟩,⟨⟨(R Z559 u67 67),Z4346,(R Z559 u67 67),(R Z559 u67 67)⟩,⟨(R u96 Z1608 96),Z5501,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2352 48),Z7171,(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3337⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4556,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1918,(R Z6362 u98 98),Z1918,Z1918⟩,⟨(R u113 Z2518 113),(R (R (R Z7414 u19 19) u77 77) u83 83),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3616⟩⟩,⟨⟨⟨(R u21 (R u1 Z206 1) 21),Z3884,(R u21 (R u1 Z206 1) 21),(R u21 (R u1 Z206 1) 21)⟩,⟨(R (R Z1276 u17 17) u57 57),Z4928,(R (R Z1276 u17 17) u57 57),(R (R Z1276 u17 17) u57 57)⟩,⟨(R (R Z2108 u33 33) u57 57),(R Z6891 u98 98),(R (R Z2108 u33 33) u57 57),(R (R Z2108 u33 33) u57 57)⟩,⟨(R Z2997 u114 114),(R (R (R Z7586 u19 19) u83 83) u89 89),(R Z2997 u114 114),(R Z2997 u114 114)⟩⟩,⟨⟨Z389,Z4172,Z389,Z389⟩,⟨(R u21 Z1486 21),Z5193,(R u21 Z1486 21),(R u21 Z1486 21)⟩,⟨(R u48 Z2253 48),(R Z7068 u77 77),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3190,(R Z7766 u98 98),Z3190,Z3190⟩⟩,⟨⟨(R u74 Z606 74),Z4400,(R u74 Z606 74),(R u74 Z606 74)⟩,⟨(R u96 Z1649 96),Z5733,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2390 112),(R Z7315 u118 118),(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3432⟩,⟨⟨(R (R Z1014 u19 19) u52 52),Z4604,(R (R Z1014 u19 19) u52 52),(R (R Z1014 u19 19) u52 52)⟩,⟨Z1954,(R (R Z6494 u89 89) u98 98),Z1954,Z1954⟩,⟨(R u116 (R (R Z2677 u114 114) u115 115) 116),(R (R Z7446 u77 77) u98 98),(R u116 (R (R Z2677 u114 114) u115 115) 116),(R u116 (R (R Z2677 u114 114) u115 115) 116)⟩,Z3672⟩⟩,⟨⟨⟨Z276,Z4020,Z276,Z276⟩,⟨(R u74 Z1350 74),Z5055,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨(R u74 Z2166 74),(R Z6943 u77 77),(R u74 Z2166 74),(R u74 Z2166 74)⟩,⟨(R Z3051 u115 115),(R (R Z7604 u19 19) u83 83),(R Z3051 u115 115),(R Z3051 u115 115)⟩⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z4224,(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨(R u32 Z1534 32),Z5227,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2295,(R (R (R Z7096 u19 19) u83 83) u89 89),Z2295,Z2295⟩,Z3251⟩,⟨⟨Z695,Z4454,Z695,Z695⟩,⟨(R u50 Z1732 50),(R Z6058 u89 89),(R u50 Z1732 50),(R u50 Z1732 50)⟩,⟨(R u112 Z2431 112),(R Z7345 u89 89),(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3460⟩,⟨⟨(R u21 Z1101 21),Z4650,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨Z2002,Z6710,Z2002,Z2002⟩,⟨Z2795,(R (R Z7482 u77 77) u118 118),Z2795,Z2795⟩,Z3721⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33831 ok33831)
