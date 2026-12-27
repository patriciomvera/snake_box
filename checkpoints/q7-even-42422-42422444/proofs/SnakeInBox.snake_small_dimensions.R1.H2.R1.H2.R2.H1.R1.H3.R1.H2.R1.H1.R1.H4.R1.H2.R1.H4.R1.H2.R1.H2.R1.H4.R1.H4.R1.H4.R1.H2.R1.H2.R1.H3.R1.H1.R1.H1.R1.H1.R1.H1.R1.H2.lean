import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s14483 : Store4 := (node (node (node (node (node (node (lf 1597579) (lf 1126015363751493682) (lf 1597579) (lf 1597579)) (lf 954875284611965122) (lf 2089087) (lf 1125974681820758024)) (node (lf 14563877001) (lf 16174948559) (lf 3318163) (lf 9529622542)) (node (lf 128104447402121) (lf 16980353243) (lf 8043492068447412797464) (lf 137447141097492)) (node (lf 12416622761) (lf 1144046262788374702) (lf 725157614727577612) (lf 130852219371546))) (node (node (node (lf 13624369291) (lf 111063962566726) (lf 13624369291) (lf 13624369291)) (lf 57729259986953) (lf 2105593) (lf 9127215112)) (node (lf 981886983818403978) (lf 64327135043605) (lf 3285391) (lf 9529868302)) (node (lf 1433647) (lf 1827033) (lf 9150422815860589019164) (lf 1126007667169984532)) (node (lf 137451571470490) (lf 8255332435) (lf 88521021014036) (lf 137450094542886))) (node (node (node (lf 96216999387275) (lf 137453047332946) (lf 96216999387275) (lf 96216999387275)) (lf 1486246157188972619) (lf 3522833) (lf 9224317867551502254088)) (node (lf 270367) (lf 5973385241) (lf 3383707) (lf 9076897040647423164430)) (node (lf 3288702993) (lf 15638241477) (lf 8855419026968287068190) (lf 1071972167417741332)) (node (lf 4228309023) (lf 139654621749462) (lf 111055640870945) (lf 13556596778))) (node (node (lf 679957) (lf 61028197556239) (lf 3522881) (lf 76969169731596)) (node (lf 15302295724) (lf 121510733439179) (lf 7526983229984559317008) (lf 909818389160312852)) (node (lf 16443220149) (lf 8255266891) (lf 9298140900131284402234) (lf 891797393312661530)) (node (lf 1548473) (lf 69827243499579) (lf 7305541231908302716936) (lf 1044943972181000242)))) (node (node (node (node (lf 40133852274697) (lf 15972810802) (lf 40133852274697) (lf 40133852274697)) (lf 1630279) (lf 140204578889967) (lf 9224065665972369047560)) (node (lf 50029859676187) (lf 16174948553) (lf 3490145) (lf 1125977980355641358)) (node (lf 15637881001) (lf 14832803997) (lf 6346391615862070296604) (lf 115454224252948)) (node (lf 16711622809) (lf 111225898279995991730552880) (lf 891801246301208588) (lf 9224480007033692536858))) (node (node (node (lf 42334217805837) (lf 134153707094086) (lf 42334217805837) (lf 42334217805837)) (lf 110514274869385) (lf 3350935) (lf 7453376393276635529224)) (node (lf 51129237069845) (lf 134704470319301) (lf 3178869) (lf 107761669537806)) (node (lf 61026049777679) (lf 1810641) (lf 9150566931048665137180) (lf 1071965570347876372)) (node (lf 4094009373) (lf 13724918087124272185396) (lf 108862456250388) (lf 115454224252970))) (node (node (node (lf 927837191354318991) (lf 137454926381166) (lf 927837191354318991) (lf 927837191354318991)) (lf 8634058124478159274122) (lf 3490079) (lf 693631310173995020)) (node (lf 1319071) (lf 14564384969) (lf 981891933633462330) (lf 891797393312530452)) (node (lf 11879702697) (lf 1876165) (lf 8043618178033072422952) (lf 1071984262045827092)) (node (lf 12819292335) (lf 66528440393833) (lf 1318962) (lf 15570108458))) (node (node (lf 1946361877) (lf 131405532717199) (lf 3293509) (lf 9395650572)) (node (lf 161631833538599) (lf 138003676356819) (lf 7600833256674315042832) (lf 1098969576328445972)) (node (lf 12416639143) (lf 16040943819) (lf 9371873840927309676616) (lf 909811792090644506)) (node (lf 1515681) (lf 138004481663163) (lf 9076437670186895654920) (lf 1107994367903711282)))) (node (node (node (node (lf 109961364504713) (lf 1099009158747635762) (lf 109961364504713) (lf 109961364504713)) (lf 179226167279687) (lf 9445881521099197104318) (lf 9127149576)) (node (lf 3959676955) (lf 120410953392339) (lf 3195235) (lf 8781343811501069385742)) (node (lf 1342130966965354539) (lf 14967070927) (lf 9297870667660967264284) (lf 134148203626516)) (node (lf 67623924949035) (lf 1153054011328954544) (lf 88520215904270) (lf 945847186716246054))) (node (node (node (lf 1171471) (lf 9076843030437243453514) (lf 1171471) (lf 1171471)) (lf 8560262142083443769540) (lf 3547567) (lf 9224263824355973709832)) (node (lf 1302559) (lf 119311441748167) (lf 3449251) (lf 9002920913168100835342)) (node (lf 131403384938639) (lf 1712289) (lf 7600896314765679738910) (lf 1044946171204288532)) (node (lf 12685107357) (lf 136905641074869) (lf 88521021210650) (lf 135247849472042))) (node (node (lf 82209907429036952849072136) (lf 121509793849541) (lf 3195179) (lf 882782497342128140)) (node (lf 12148121769) (lf 16711885013) (lf 6420169578360718196752) (lf 10334978068)) (node (lf 16174686381) (lf 136905372803241) (lf 7600959373956556062766) (lf 16375513108)) (node (lf 17114325151) (lf 9445854497302812229816) (lf 909835987185123398) (lf 1126035154961088554))) (node (node (lf 12215107736) (lf 8781650092566125297806) (lf 3227975) (lf 693632409685622798)) (node (lf 12215238823) (lf 138003407790235) (lf 7379535378184181071888) (lf 107756703268884)) (node (lf 3825655833) (lf 69826572574767) (lf 88519813005320) (lf 1107970178647736346)) (node (lf 1630403) (lf 1135045110511911098) (lf 882780298318872584) (lf 13556596786)))) (node (node (node (node (lf 10403029131) (lf 9076707919149887209540) (lf 10403029131) (lf 10403029131)) (lf 117661570228418) (lf 1056889) (lf 891787497708077064)) (node (lf 120407194820747) (lf 1744981) (lf 3211625) (lf 891790796242960398)) (node (lf 1351112876781576204) (lf 17114587351) (lf 7600842270470639566876) (lf 909834881834975252)) (node (lf 138001528610971) (lf 7852679219) (lf 1044923633766301710) (lf 1125991174495420454))) (node (node (node (lf 43433863667727) (lf 9224480033421971603530) (lf 43433863667727) (lf 43433863667727)) (lf 8560262142083443769480) (lf 3293455) (lf 9002920909869565952008)) (node (lf 10551960982613844549658) (lf 14430134471) (lf 3219847) (lf 134149948997646)) (node (lf 1071961176731410574) (lf 1925349) (lf 9297996769550045495326) (lf 1107996566926999572)) (node (lf 16980091061) (lf 13798732086116386258998) (lf 115459526115370) (lf 1071964470836232234))) (node (node (lf 7674638256168252850312) (lf 990906280989769868) (lf 3506477) (lf 9395404812)) (node (lf 12081004712) (lf 1794139) (lf 8043483056850111528976) (lf 1125984577425457172)) (node (lf 7717969971) (lf 1925227) (lf 8043708259921224646714) (lf 1126035154961088532)) (node (lf 1564861) (lf 69827377979483) (lf 1044946175029739594) (lf 1044942872669356082))) (node (node (lf 14362787998) (lf 5436416017) (lf 3195211) (lf 882783596853755918)) (node (lf 11879653543) (lf 6241820701) (lf 7600977371862391160848) (lf 344084)) (node (lf 12416639157) (lf 140203907735759) (lf 891801246032773128) (lf 9002902905366661087258)) (node (lf 178125984563269) (lf 14020102025499227422780) (lf 1044909887320129544) (lf 1126010965704917042))))) (node (node (node (node (node (lf 1589386) (lf 15570108466) (lf 1589386) (lf 1589386)) (lf 1026932878649893058) (lf 69827243729007) (lf 693629112224530440)) (node (lf 972878685320454280) (lf 14027448465) (lf 3375457) (lf 1071934784021889038)) (node (lf 11879653513) (lf 14832853149) (lf 7600842268271616311320) (lf 107756703334420)) (node (lf 12416622745) (lf 1144046262788145326) (lf 88520081440780) (lf 137449289236506))) (node (node (node (lf 909811796654784651) (lf 9002956972751445442630) (lf 909811796654784651) (lf 909811796654784651)) (lf 57729259970569) (lf 2105585) (lf 1071931485487251464)) (node (lf 981886983952621706) (lf 119311307530437) (lf 3457393) (lf 1071934784022134798)) (node (lf 25841409253391) (lf 1827025) (lf 9297996768450533867548) (lf 909835981346619412)) (node (lf 137451705688218) (lf 8255332403) (lf 10804871188) (lf 107756703334442))) (node (node (node (lf 113811198713999) (lf 9224471030620763357266) (lf 113811198713999) (lf 113811198713999)) (lf 8634058124478226456770) (lf 3424537) (lf 9003083039456151584776)) (node (lf 270365) (lf 5973286937) (lf 3506559) (lf 84665214124052)) (node (lf 3288670225) (lf 1908965) (lf 9150566932148176764958) (lf 1108000964973576212)) (node (lf 4228243487) (lf 139654621749430) (lf 111061479538738) (lf 14093533226))) (node (node (lf 417819) (lf 61028197523471) (lf 3547567) (lf 945832893065019404)) (node (lf 1368103) (lf 138003542139091) (lf 8043492064049366286352) (lf 945847186716147732)) (node (lf 134153036562613) (lf 8255266859) (lf 9371927876426256826426) (lf 10335109146)) (node (lf 1548465) (lf 140204713140459) (lf 7748263089678137262088) (lf 13288128562)))) (node (node (node (node (lf 1188989886728896521) (lf 16375513138) (lf 1188989886728896521) (lf 1188989886728896521)) (lf 1468220762757857351) (lf 140204578889919) (lf 74770146476040)) (node (lf 3959660571) (lf 14027399313) (lf 3514795) (lf 693632411296284686)) (node (lf 15637749897) (lf 6375989279) (lf 6862900449926877265948) (lf 127550328553492)) (node (lf 67624059232283) (lf 132507192074417) (lf 909815644810723340) (lf 11140415526))) (node (node (node (lf 112711552835723) (lf 137452242026566) (lf 112711552835723) (lf 112711552835723)) (lf 128107132035269) (lf 3449251) (lf 7748524298456525225992)) (node (lf 33537051025421) (lf 1098999269854716114) (lf 3252619) (lf 9076680867865308987406)) (node (lf 131403519221927) (lf 1810593) (lf 9298140883638609985564) (lf 1107994367903711252)) (node (lf 8389107741) (lf 139104933028053) (lf 111061479538708) (lf 409642))) (node (node (node (lf 927837191354310794) (lf 135256305746036) (lf 927837191354310794) (lf 927837191354310794)) (lf 1679437) (lf 3211559) (lf 747674506507747340)) (node (lf 1319069) (lf 16711885015) (lf 927851487487967304) (lf 909811792090447892)) (node (lf 11879702673) (lf 1908841) (lf 7527172394363048755240) (lf 1108013059601661972)) (node (lf 12819292319) (lf 113643749955258445950812216) (lf 2105394) (lf 15972810794))) (node (node (lf 46731190542357) (lf 8781650092566125297862) (lf 3342661) (lf 1098955282677383180)) (node (lf 100617059377319) (lf 138003407855819) (lf 7379481334988652527632) (lf 1107976775717404692)) (node (lf 12819292327) (lf 16846250187) (lf 137449759055994) (lf 1044919782925025306)) (node (lf 1450145) (lf 1144052860663447770) (lf 693629111150739464) (lf 1126008766681628722)))) (node (node (node (node (lf 109962438246537) (lf 1108019656671526962) (lf 109962438246537) (lf 109962438246537)) (lf 179226167328839) (lf 9445881518900173848766) (lf 1071931485487185928)) (node (lf 6107160603) (lf 117661972979906) (lf 3228003) (lf 747675606824828942)) (node (lf 1342130966965370923) (lf 17114587355) (lf 9371657643955939688476) (lf 135247849472020)) (node (lf 67623924949019) (lf 7986913395) (lf 882794047180668942) (lf 11140481062))) (node (node (node (lf 25840603766799) (lf 137452510462026) (lf 25840603766799) (lf 25840603766799)) (lf 7969930299079227113608) (lf 3326217) (lf 7748542312855034740744)) (node (lf 34636696870927) (lf 14564384979) (lf 3473785) (lf 9076707889463073259534)) (node (lf 131404458745999) (lf 9445732885817342951584) (lf 8043618172535514284062) (lf 13556596756)) (node (lf 16980091067) (lf 1135043461982748852) (lf 10805788698) (lf 137447141163050))) (node (node (lf 82209907429036952849055752) (lf 114912724033677) (lf 3244331) (lf 891789696731086860)) (node (lf 15369347241) (lf 14564368537) (lf 6862891436130552741904) (lf 1071941381091704852)) (node (lf 11879653521) (lf 136904835670185) (lf 8043618184630142189620) (lf 16509747220)) (node (lf 516145) (lf 9445854497302006923448) (lf 1044943976006484038) (lf 891820483057057842))) (node (node (lf 14362591384) (lf 8781650092566125265038) (lf 3293511) (lf 747675606019375118)) (node (lf 1384489) (lf 9224371956933029675210) (lf 8043618164838932889616) (lf 108856349114388)) (node (lf 3825639449) (lf 62129856700463) (lf 88519813185544) (lf 1125984577425653786)) (node (lf 1663171) (lf 1144052309766652090) (lf 891787497707831304) (lf 1071967769371164722)))) (node (node (node (node (lf 13624254603) (lf 130855037943876) (lf 13624254603) (lf 13624254603)) (lf 1646665) (lf 1056881) (lf 909801896485994504)) (node (lf 837756402579759242) (lf 64327135158341) (lf 3309929) (lf 909805195020877838)) (node (lf 11879686285) (lf 14967038111) (lf 7600896313666168111132) (lf 945863679390810132)) (node (lf 104466222637210) (lf 8255365235) (lf 10805690382) (lf 115459861659686))) (node (node (node (lf 1215997190170869775) (lf 130855977467986) (lf 1215997190170869775) (lf 1215997190170869775)) (lf 1663051) (lf 3326223) (lf 9076707886164538376200)) (node (lf 10671579279) (lf 16577650899) (lf 3391869) (lf 135249460641806)) (node (lf 1071961176664227982) (lf 1876163) (lf 9371783745845017919518) (lf 1126010965704917012)) (node (lf 12684992669) (lf 140204444672215) (lf 127554154201130) (lf 13288128554))) (node (node (lf 7674638256168252833928) (lf 1695823) (lf 3350935) (lf 1071933684510261260)) (node (lf 125356406571176) (lf 67626206978075) (lf 6346391609265000529936) (lf 91262283989012)) (node (lf 7718002739) (lf 8255299691) (lf 8043735281518988918842) (lf 91269800181786)) (node (lf 1564857) (lf 69827377979451) (lf 15973228654) (lf 13153894450))) (node (node (lf 10330573028833030774804) (lf 7583965201) (lf 3244363) (lf 891790796242714638)) (node (lf 12416524455) (lf 8389369885) (lf 6862891440528599253016) (lf 130849266024468)) (node (lf 12416639145) (lf 140203907735727) (lf 909815644542287880) (lf 9224263834251578359834)) (node (lf 178126521434181) (lf 1153060609606975708) (lf 9126969352) (lf 14093533234))))) (node (node (node (node (node (lf 1122313) (lf 1099005860212703282) (lf 1122313) (lf 1122313)) (lf 1026937276696404162) (lf 115457138711704186634616894) (lf 693629112761401352)) (node (lf 2080612379) (lf 14027432137) (lf 3408225) (lf 1098956382188765198)) (node (lf 15637815465) (lf 14832804045) (lf 8043618169236979400728) (lf 108856349179924)) (node (lf 12416524441) (lf 1144045712696787118) (lf 882794047046451212) (lf 9076897047244492931098))) (node (node (node (lf 42333143965709) (lf 9224317901636362715206) (lf 42333143965709) (lf 42333143965709)) (lf 114912455614661) (lf 3219847) (lf 1107960283043086344)) (node (lf 15944730714125) (lf 134704738771155) (lf 3506545) (lf 1098956382189010958)) (node (lf 61026049810471) (lf 1826977) (lf 9371783744745506291740) (lf 945864778902454292)) (node (lf 4094124077) (lf 7718199347) (lf 17247322132) (lf 108856349179946))) (node (node (node (lf 783713206245908618) (lf 9224480037820018114642) (lf 783713206245908618) (lf 783713206245908618)) (lf 8634004080183119200394) (lf 3490073) (lf 9076870015751124008968)) (node (lf 270361) (lf 8120901657) (lf 3539327) (lf 84665750994964)) (node (lf 7583703057) (lf 16443547845) (lf 9298140884738121613342) (lf 1126015363751493652)) (node (lf 8523341855) (lf 136356019486902) (lf 111059332055090) (lf 1098993765584617514))) (node (node (lf 679963) (lf 131405532717255) (lf 3178821) (lf 891789696731332620)) (node (lf 161631296618535) (lf 121510733439131) (lf 6420241635954756255760) (lf 11140382740)) (node (lf 1499191) (lf 7181262891) (lf 7600977402648716738632) (lf 1125984577425588250)) (node (lf 1548449) (lf 140204713140443) (lf 639585915219591176) (lf 1071965570347876402)))) (node (node (node (node (lf 110512261243017) (lf 16509747250) (lf 110512261243017) (lf 110512261243017)) (lf 1468220762757857351) (lf 140204578824415) (lf 882780298319052808)) (node (lf 6107144219) (lf 16174948497) (lf 3539297) (lf 7231817309306648477710)) (node (lf 8560118009301034123400) (lf 8523603999) (lf 7600770212876601507868) (lf 409620)) (node (lf 67624193450011) (lf 1153054011731607728) (lf 88520215658510) (lf 891803990382493734))) (node (node (node (lf 918820095555379338) (lf 115462277578826) (lf 918820095555379338) (lf 918820095555379338)) (lf 114912455598217) (lf 3482023) (lf 9002902895471056437256)) (node (lf 121506572230797) (lf 1098999269854716100) (lf 3277175) (lf 108861181181966)) (node (lf 131403519221903) (lf 1777873) (lf 9371927859933582409756) (lf 1126008766681628692)) (node (lf 12685107381) (lf 139104933028021) (lf 115459526115348) (lf 130849266090026))) (node (node (node (lf 9346855575561) (lf 9224480056511715786868) (lf 9346855575561) (lf 9346855575561)) (lf 42336231399437) (lf 3309863) (lf 76968632680460)) (node (lf 1319065) (lf 14564384921) (lf 1080973874818842696) (lf 945840589646282772)) (node (lf 16174686383) (lf 1621361843598065704) (lf 8043618180232095678508) (lf 1126027458379579412)) (node (lf 17114325175) (lf 113643749955258445145505848) (lf 891820489163980868) (lf 16778215466))) (node (node (lf 14429905049) (lf 8191291231262545068174) (lf 3162439) (lf 1125976880844259340)) (node (lf 11678318759) (lf 120410684874907) (lf 7527055287578597376016) (lf 1125991174495322132)) (node (lf 16577388711) (lf 137454927306954) (lf 725156514947497992) (lf 10335174682)) (node (lf 9445588753034933305504) (lf 1144052860663447738) (lf 74769609424904) (lf 945866977925742642)))) (node (node (node (node (lf 109962438312073) (lf 1126034055449444402) (lf 109962438312073) (lf 109962438312073)) (lf 113263121064130) (lf 1056895) (lf 1098953083654062088)) (node (lf 50031738740763) (lf 119860996235458) (lf 3260771) (lf 78068681359374)) (node (lf 1417261) (lf 14967070879) (lf 7379472334386467536924) (lf 137447141163028)) (node (lf 67623924883483) (lf 8255348851) (lf 891801246435426318) (lf 1098969576328544294))) (node (node (node (lf 43432789811215) (lf 9076897073632771997770) (lf 43432789811215) (lf 43432789811215)) (lf 8560226109437932765320) (lf 3211535) (lf 8560199052099731406856)) (node (lf 52228882915343) (lf 14967038163) (lf 3506553) (lf 115458251046926)) (node (lf 855780697969049742) (lf 942187) (lf 8855274911780210950174) (lf 1071967769371164692)) (node (lf 12685058221) (lf 1117027413064843444) (lf 10804936746) (lf 945863679390810154))) (node (node (lf 6493974569610265067656) (lf 990906280989769924) (lf 3309867) (lf 909804095509004300)) (node (lf 15369412777) (lf 14564270233) (lf 7379400270195359711248) (lf 1098962979258581012)) (node (lf 16174686377) (lf 1117024664621449384) (lf 8043618185729653817398) (lf 16778215444)) (node (lf 1056831) (lf 9445854496202495295672) (lf 13288874054) (lf 909834881834975282))) (node (node (lf 117659959279768) (lf 8781650092016033906830) (lf 3342663) (lf 78068144308238)) (node (lf 31338833174537) (lf 8191345281055680184474) (lf 7527172381168909221904) (lf 111055640805396)) (node (lf 3825541145) (lf 13503521126143666798638) (lf 88519813251080) (lf 107762474844186)) (node (lf 1728707) (lf 68727732084797) (lf 909801896485748744) (lf 1098989367538040882)))) (node (node (node (node (lf 10403045515) (lf 135253084520516) (lf 10403045515) (lf 10403045515)) (lf 57729259987013) (lf 2105599) (lf 945830694041829384)) (node (lf 981871590655615114) (lf 46734814781461) (lf 3211631) (lf 945833992576712718)) (node (lf 12684992653) (lf 17114587295) (lf 8043618171436002656284) (lf 13153894420)) (node (lf 137451705696443) (lf 7986896979) (lf 1071945231530573838) (lf 130853024677926))) (node (node (node (lf 1216014783430656015) (lf 134154512400466) (lf 1216014783430656015) (lf 1216014783430656015)) (lf 1486246156383649867) (lf 3440913) (lf 115457848393736)) (node (lf 8191210140627843104910) (lf 16577650887) (lf 3416479) (lf 9003083042754686468110)) (node (lf 3288719377) (lf 15705342146) (lf 7527172388865490616350) (lf 1044950569250865172)) (node (lf 16980091053) (lf 140204444672183) (lf 1318954) (lf 1126008766681628714))) (node (node (lf 221205) (lf 61028197556295) (lf 3408193) (lf 1125976880844013580)) (node (lf 15302230184) (lf 67626341195803) (lf 6862900443329807499280) (lf 91262820859924)) (node (lf 1482805) (lf 7449960523) (lf 8855419042361449857082) (lf 84665751126042)) (node (lf 1564849) (lf 68727731871803) (lf 630578715964833800) (lf 909835981346619442))) (node (node (lf 10330573028833030774792) (lf 14027448525) (lf 3293515) (lf 909805195020632078)) (node (lf 11342766217) (lf 14832853205) (lf 8043483061248158040088) (lf 134148203560980)) (node (lf 12416639129) (lf 132507191861423) (lf 1044923633363648520) (lf 115459056353306)) (node (lf 178126521466949) (lf 1153060609606779068) (lf 1098953083653881864) (lf 1071972167417741362))))) (node (node (node (node (node (lf 22541666230281) (lf 1108013059601662002) (lf 22541666230281) (lf 22541666230281)) (lf 1026937276964839618) (lf 115457138711704186097745982) (lf 9076491713382424199176)) (node (lf 32437673631771) (lf 16174948557) (lf 3440993) (lf 1107963581577723918)) (node (lf 12416524425) (lf 16980353237) (lf 7527172385566955733016) (lf 111055640870932)) (node (lf 16711622825) (lf 13577380161132323012656) (lf 1157532865769537548) (lf 9224470999834437779482))) (node (node (node (lf 42334217707533) (lf 130855172161606) (lf 42334217707533) (lf 42334217707533)) (lf 128106595147973) (lf 3318163) (lf 1125974681821003784)) (node (lf 33537051025429) (lf 121510330785989) (lf 3539313) (lf 1107963581577969678)) (node (lf 61026049810447) (lf 1810649) (lf 8855419025868775440412) (lf 13288128532)) (node (lf 4094074909) (lf 2007157) (lf 10804936724) (lf 111055640870954))) (node (node (node (lf 927828394321764490) (lf 130857453863016) (lf 927828394321764490) (lf 927828394321764490)) (lf 8634058123378647646346) (lf 3522841) (lf 639588114242846732)) (node (lf 270353) (lf 14564384981) (lf 900827139535339566) (lf 882790193923571732)) (node (lf 11879702701) (lf 2007269) (lf 9371927861033094037534) (lf 15570108436)) (node (lf 12819325111) (lf 139654554370230) (lf 127554154201138) (lf 1126015363751493674))) (node (node (lf 679987) (lf 113813078204559) (lf 3195205) (lf 945832893065084940)) (node (lf 161631833489447) (lf 122610245066955) (lf 7379472327789397770256) (lf 1071947978161569812)) (node (lf 65424633258023) (lf 16846282987) (lf 8855365006862502707272) (lf 891797393312727066)) (node (lf 1515697) (lf 140204578791643) (lf 639585917232857096) (lf 1098987168514752562)))) (node (node (node (node (lf 92369178460297) (lf 16778215474) (lf 92369178460297) (lf 92369178460297)) (lf 179225630408775) (lf 9445881521099733975230) (lf 945830694041763848)) (node (lf 50031738724379) (lf 6107603027) (lf 3162467) (lf 8559982882616152113166)) (node (lf 1342130966160048171) (lf 14967070935) (lf 8043492070646436053020) (lf 130849266090004)) (node (lf 32439015923739) (lf 9445818464106941382832) (lf 88520215838734) (lf 909818389160411174))) (node (node (node (lf 918828892453732493) (lf 9224317903835385970762) (lf 918828892453732493) (lf 918828892453732493)) (lf 119310502109321) (lf 3514795) (lf 9076689871766028861448)) (node (lf 990895282853224588) (lf 1761367) (lf 3424633) (lf 9002902898769591320590)) (node (lf 131404458746023) (lf 1777825) (lf 7379481342685233922078) (lf 945866977925742612)) (node (lf 12685107373) (lf 136905641205973) (lf 2105364) (lf 134148203626538))) (node (node (lf 82209907429036952849072140) (lf 114912724082885) (lf 3326247) (lf 76969169551372)) (node (lf 1319057) (lf 14564368585) (lf 5829873768000938803216) (lf 1044919782924828692)) (node (lf 11879686313) (lf 136904835899561) (lf 8043618181331607306286) (lf 15972810772)) (node (lf 12819226783) (lf 136905775554793) (lf 1044942876494856260) (lf 1126034055449444394))) (node (node (lf 14429905055) (lf 8781587041621250719886) (lf 3211591) (lf 115458116829196)) (node (lf 12215189671) (lf 138003407855771) (lf 7600842263873569800208) (lf 3355787284)) (node (lf 1107989974287311014) (lf 1957999) (lf 725157614459142152) (lf 1098962979258777626)) (node (lf 1614019) (lf 1144052860663316666) (lf 74770146295816) (lf 1044946171204288562)))) (node (node (node (node (lf 9597722763) (lf 1126035154961088562) (lf 9597722763) (lf 9597722763)) (lf 117661167575234) (lf 1056893) (lf 882780298319118344)) (node (lf 6107389979) (lf 119861130453186) (lf 3309923) (lf 882783596854001678)) (node (lf 33538124898317) (lf 14967038159) (lf 6862972507520915324956) (lf 891820483057057812)) (node (lf 138001394393243) (lf 7852679251) (lf 909815644944941070) (lf 1107976775717503014))) (node (node (node (lf 43433863553039) (lf 9224471026222716846154) (lf 43433863553039) (lf 43433863553039)) (lf 8560262138234951729288) (lf 3244303) (lf 111059801817096)) (node (lf 52231030431771) (lf 135804116164807) (lf 3187075) (lf 9224317870850037137422)) (node (lf 1071953480082833550) (lf 23757471850) (lf 9150422816960100646942) (lf 1098989367538040852)) (node (lf 12685058205) (lf 2023543) (lf 108862456250410) (lf 13153894442))) (node (node (lf 7674638256168252850316) (lf 8117504253868195217548) (lf 3326251) (lf 945832893064839180)) (node (lf 15369412781) (lf 16711884953) (lf 7600761199080276983824) (lf 1107970178647539732)) (node (lf 3959873587) (lf 1117020815994978472) (lf 8043681238323460374586) (lf 1126034055449444372)) (node (lf 96718788214909369626001440) (lf 2056315) (lf 945866983227408458) (lf 945863679390810162))) (node (node (lf 14362787992) (lf 5436465169) (lf 3162443) (lf 78068681179150)) (node (lf 57727112241161) (lf 9224371956933029609626) (lf 7600959357463881646096) (lf 115454224187412)) (node (lf 8120639513) (lf 13503584176538449985582) (lf 882794046778015752) (lf 108861986488346)) (node (lf 1613893) (lf 114852675792889672658288700) (lf 945830694041583624) (lf 1107996566926999602)))) (node (node (node (node (lf 13624270987) (lf 137452107808836) (lf 13624270987) (lf 13624270987)) (lf 40136939708425) (lf 2105597) (lf 1044909887320375304)) (node (lf 981886983952629915) (lf 64327135158293) (lf 3244399) (lf 1044913185855258638)) (node (lf 103365905588364) (lf 106390194915959185433296928) (lf 8855274910680699322396) (lf 1107993268392067092)) (node (lf 1126004373065261210) (lf 7986896947) (lf 1107974028549603342) (lf 135251071254566))) (node (node (node (lf 1216014783430770703) (lf 135254024044626) (lf 1216014783430770703) (lf 1216014783430770703)) (lf 1486246157188956235) (lf 3490065) (lf 9076743914961557405704)) (node (lf 1318945) (lf 9076798002144061571270) (lf 3359103) (lf 9076870019049658892302)) (node (lf 3288703017) (lf 16443580645) (lf 7600959365160463040542) (lf 14093533204)) (node (lf 9298010295745849426076) (lf 140204310192311) (lf 108862456250418) (lf 945866977925742634))) (node (node (lf 417813) (lf 43435743043599) (lf 3506497) (lf 693631311784656908)) (node (lf 15302295720) (lf 67626072694859) (lf 7379409277394614468624) (lf 882796790993436692)) (node (lf 16443187381) (lf 7449960491) (lf 9150566947541339553850) (lf 882790193923702810)) (node (lf 1564833) (lf 69827243696187) (lf 630578717978099720) (lf 945864778902454322))) (node (node (lf 84628054252200188107194376) (lf 14027448521) (lf 3342667) (lf 945833992576466958)) (node (lf 15637749927) (lf 14832853197) (lf 6862900447727854010392) (lf 135247849406484)) (node (lf 16711622839) (lf 1144046262788374734) (lf 10805641224) (lf 9224416956638909235226)) (node (lf 117111747322053) (lf 1153060609204125884) (lf 1107960283042840584) (lf 1098993765584617522))))))
set_option maxRecDepth 524288 in
private def p14483 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x78e0f181e702c5151e177854691e707d444b48b183ea120a435c18302f202f4038468f8d1e018c34f452f836a051c0f643f387e60fb418088e8850f043c08a886b01b9057e458852e82ab0d240af815504060a1c42d452f81ba045429748f182a20e32477c05f0e3523b6249833708f611cc246444184be08f21c8c0ff01d9057e1a4839102aa054406e41098212057c22048cd919a11fa475c2d9052e0abc10943eb85320a520d9c3f307d606cc1ff48e983720ffa473c17f07a1123612f848c91cb017c32b448d891a083a471c2b5052d08fe249833708f611a411f88e185b20a5414c81fc91bf0aa425748dd85de0a5245ac2af11690b8e17182e90665236e153829491b30aa4149428f89260cdc23d8469051d235e10d821491ab097425148d388e60842056c09d019602b419948d180c21c0a467c43908a92336214810e844b089410a48cb824e043a464c21b0415084e12e8212918f019c03086dc889311240eb48c585b20902461c12301d12306030864e917f21fc10848bd83de0d0419e48bb88ee08f245cc21b053212ba445c21d04210a3e0fe828f047d21ce091810e90b3088410847c180c21c3a2b4c0fd01b10ea61e483a88ac7097c439823c8333007405d8044832f065c0cc453f869203820ccc19903d904ae09580f901d914ee10f82108a5b0a040aa885a897304c407644b7837a0ffa256c019095307bc001449986ce07c444541af835e047a24bc349040d123611e821b0496080a245c1f1112d116e12f8212884307bc29640c5818a14ea203c0210959030e16080c287f3105c1fc435388420d4a1e6c41907990f2e20a8406818f10641e54053818e014a03fc0c500fd01ee062807a87ef105c1fb438788360e1a224c48b089110ce22d8432891312e424c4487896e12a219bc497066d0c7e246831e890b121c18f445f890a0c7a0ebc45f03ad100e201835b06ed03060f788688173030405c4051818e014213ac35b04e9108e0678562809f031c027441f83de14fa02dc0cf00b50156067805480b3033c02c420383de080a02bc0cf00ad09160f98244871f108c1c7438d88460e32100c1ef0401081e0f78206852707d4149441d86ca08fa10bc1f1042d08560f88214852b07d414a424383e6090a124c1f30491020e0668082848f07cc12343ff883e0ffa1eac42107a9104e20e841287a710841e943d188420f4205ec0c90179104620e8410881f107420743fd883e0ff21fdc41f07f511860eb831f09121182231c1d708c6118224fc36106c61f0213ac35f0f9909be00e856883bb0cdc42c849e827709d4191826e826f04dc0ee813a90cf0d7411e448f891e0cda213c42704820b644338296916f0d7443e4867855e219a45ac2d9052f07d414b487190e20902459c89d041d120625e81f8814702ec051443b88b610ea21cc481087112b617682488943128425648b181e6112a42ec85d08ad22be10988ad90c61142455c25f0acd12ae255849e9153215423348a588ca07f2237c4b908de084a443c4730425219605d8078892b125419b45698176012a24ec4b90939159e44380e88923124419b4551855e084a27cc21d03f113b600b811e89c313b427c803909c113de19b8865041d0dc62a8856906e2159a11bc03709ed030e061806b02ea01fa11ac235065a08da42fc28505fe0cca1c4c41b0711158e1458056815f032c05743f983560fe229dc177058a0c7c452807a8a5b0964100443f891610fa027c14504f6013a03ec0c500f9149619f833c8a270ae403944b1896214b429280950a2512c6258853b0112158a2a3c1f110bd12c604780870a8d08161a482048887031403f8053087b110c258843c888b122c22248a7803e000a452c4430962121a451c01b000511061a380de886310c4220487f90ca0cda251c33710fe08f2216c42d094522860108002913f084444ec1fb097b21b423644bb897a12ea44dc85d022111a62408468888f10c4223489983f2119619b8465096e123a051c01d0145225e00c800290f7093443d44bf85720862241c01d000508660f88218880b0c7c20284bf090506c606581b1038e07b244ac29305e9161e0a3811e8723108c14483908b0b16142c381ec90b7108c1c8453f85fa0bfc103445d88ba075a297c33710b6043a01bc53f006e00d4297453f8a7e00cc2a844af83de0812244c431091910ae21584ae885f10bc244831e89830c8413644bf898212fa449c1dd03b2047a1a9c35307a916961b286f88b47168c2d281ec88970cdc22580e49123215423c4437895610da447c409078d22361b3833c91170d1c19e4473890211ca22bc123022510a6214845691130d94120887790ee044a227c429089d221e2278213085211d221ac4b9086921f643e833688f712ac23d485186be2142225c44b09721242442c12901d1220e10e820e9103109c11f487f90b211ea43ec49708fa090243dc23f10f311dc0fc487788aa11f6240847c884f11f419b8427092d21d612e824110e7084c438c86308f121be11f81fd08ef11dc436c4b708c921ae07980e4884b1144212844b01c921a600b800290cf0cdc10988658922218e25c846e90c30cdc42d811288a712ac229449389260cda42fc2b9052d2146428885d866e216e22988598956124a42bc45110ab12e42254853824a0d7c0894851824a044a427c2a103f9) (q (ReplayFast.packedGroup 6 0x1574258827b061a022c1ff83d106a612141db855705f60b0c202408b819a1414065851d019214cc05f83a707620eb42ad848505f20b0422f408980fa1324064853300ea032c0f28331065607ac20d8415082e15ac2ae84b1090a0f8c42f885a801301f4044806b0116033428280cb0a3a033c27980c90a6601d405f81e50656075c22e8445097600242a480070186156c04783ff090a0bec1fc400980fa0224035808b00ea0022044c4c9019214cc06581c5038212c4043855480d7032c03e851d019214cc0f2832b034e06ac2a980890909002606685050196147406784f3019214cc19780bf03ae117422284bb0012155c1a9808f0ab60b04035807a8013111421f82c30011023e1d383ab090a0bec1fb408b819e13cc0a181450a920d442ae4089875a0ffa043c32f064a07a40ef83bd07a62274473407f866207ac1bd838c8013002413c807f014a014a03ec08b00f902161f1852480fb032406580910a1d01d619280c903be03341eb8085081e01f41de83bb00e901f6042832b03ca0f5c1fe80c9019601f40438095011e0f74288408787ae0c940ef840f076e104406780cb07b2021c06381d30112134c13d82770a3e0de428d40c7831a0b140bb832b03ca0f5c1fe8387082e0b7416d80cf017e032c19881eb079a10bc1a584b510b6031c1fa846103aa022426981450a3d075606780c909ba051429a408787ae063419281df08220dbc20783b703aa021a1ecc0c9019614dc0448520870f0324065852283ab033c06581d30112070c269851704f60dec28f41d3819e032426e827b04ee14d41bc8530831b032406580cd09f6022427f408783a6075416e82db019202fc065833103d60b141e6842f0696129442d83870a6a022428f407d87ae0c940ef808508220dbc19581e507fa033c06480bf066207ac066807d10b61064043853309e61584282855f0aba105c0d58177058a051413d83db0862111c23180b30317013c052807a810f033c06480bf031606341ec80870a86151427183e10a81106606780bf0196033428e852b0a52136427e8527031606341f0c41702ee051413d846307b7129c1c3407d87ae0c940ef8085081e0edc208832b03ca0ff41a5807d032a16f21ecc0c901960334280808709f90f3620c8177058a10ac1e6407d86de033c06480bf0196033429984f30ac21474282855f082e0bec0bb82c5079a12cc25a842d00fa15741bc8559061609dc2174351866207ac1a8885a810b032406584b1065607941eb83fd07b60f6406485330196021428e43db8192032c1f083db12350f6606480cb07b2148e29185389247087445f48fb83060b4c0414375824e0d7c1ba489d881e139c2094883843207b410a4579842e09fc10c420d913a0832297c24704fa0922289c229042d0bfe1af8336850b0bfc1028285127906ce1b581b2893709f4297829712460a5212ac369049108160f78204805b0cc41958255019e032c016437f88120dfa21ec0c9019a144a1abc33f079e0d5a141c223043a15e2021c283008506060c0817901dd0d361508223079207ec24d834c8147007405d80a301360c0c05742c9802a003c164828b03b10e26131888282f70d7447d407d828a09ec1c4405182ee0b1403e843d00a104360bd814901d604324a8c0bd056a0c5414b42cf859e0b1c10b411b823604740d1449b88d2126a4a7c16b01e1251e07e8911120604ac06f812f128e0cca4a6c0fd06860e4406f8911129703bc0e48179066525261a480de928f25140be80ee928b003c21189149287250c3f9c7f304c2098c3ee47f38fe6097c3f249438d461a6412e869a80af03fc0bf80ee8087052c021805692830734207493f86fe05361c2814d10b524f618781d905920b1c10241ed861e07b245dc24d03f10c6e18d88fe88bf117c1fb41fd849a22ec0fe4309861202ba49dc0e103020372083c10701b924e607e8932926f04c407847d98fc2087c3ec4935860a0762499c0dd036a037a498c2bd00ed24be07f80ee925b087c0fc492b85d60a5a0f6c2c903d924a615081fa924f033c06680fd001d24960ce809a92470b1c490c31703b1247e20483c08a5b0e041c2852d01d91456175824685970b2c1e944e786ce14921dfc2bb05250d4e0c3835285af0c640e683bf081d062616b81890105135626a80250052139a26ac515004e135242fc52507fd16be17582948a5f0bfc1828294866716bc29740ad8b5e02b2171c5af05c5065e2d7819683db16bc42f41b18b5e06c20ecc5af0665068e2d781ec834306840ec81a2915b22b4107491d8496096c122491b890a1512291c0890a45226e08a889a880b0c340e2840492330bbc04e488185be220248bc0f701c9172e0c88860890b1584043852a885710ac24241dd88060e6c0ee45af8b5e017c2e5491581fa0052243c487091d244e0c8811290ef21dc11e491181fa0372487c393066d23361b288cd0479243610e84f692170d7c087490988e6083a250c12501c9117e25d845e892b11940fd43b98772128424a4907857a0862482c3650945122624884890699240e07e80ec8903087424044bd897a083a240c481041d2256193832105a60b3444a490185fa0bda0ddc1bb023d23fe0e780bc91fb00340c2808291f7097411e48f9859a020a0afc12302bd23de15788f585320a4a346c2ef052d079e34b80630d19) (ReplayFast.packedGroup 6 0x32406685b50b8616441b28073055e1064090810f08a2218c20b845b0b7d105e0f281eb082d10662c88407124e15d40f281eb0722171c20a85bf082f10f417a4415865e0c941988209044209b411c8036880f00b40f480c903ca07ac0ef80cd00e201cc0b782bb05eb0bd408f43ff87fe0cf2202c2370b9e08842bb440390ae230a015c1e503d600ac08f43ff864a079419581eb06ce047c1eec3db07b90fee0cf83f907f500ce06480cb0a3200cc286402d83d6079408f84a90059067e19281e50656077c0cf43fd83ca07ac08f801900590fee19281e50656077c0ce82f300090eae19281e50656077c1d543f98192032c0f281df123224920cfc19f05ee001217ac3250656006417a43f783ca07ac19e811f069200b21fac35f11950fb612e82610b290bd617a83e087d30a440024101801e040411843ab83360eaa15fc32f064a032406681f103ea01c4039816d057d00de06780c9006d0f8e09180e487bb001419783250192079419881df07b90a0e141806b80c601aa141c5a700ba16c2139c1eb0662216c1394237850615f410f85d2806f00dc11b84eb0072137a11bc0cf019208da139c331064a09cc0fb832f0466166c2bf85d50bb6087c1318370808b0c9406780c906620114023813104d50f8619783250192079419881df000a02b40cd43dd815a067a1e9c19b00090eee1a183ba86ef087444f42cb849a21ba09ac3d3059604d2166c26306ed054e16682d30525016e0a9805a809f0d0c0274307858e0c1c0ec43db8032006c17b43d9839601da1ebc1f3114106ee0a781ba87a30aec34640af836e02ba184c1b7061106a60bc81a8879b04bc4a743cb81fe06f60b680ee831b06f414a4145828a06321e0c49d080505fe48f888d111e05fc1a083d4831b0b1c0c641ed895e081c0f68294877b12bc10182c7126904a609181290f590c7e0f9831e81530dac05440b7816e125a134c3a504d1091e0108246849300841244289851223c21a8c34306a10eee08580de876f07cc453426784ce0862123c36b048d09261b58248876b0d7c41343b381be038407d811a87630da419e404386c61eea009c043002507460e88412875b059c44243ab85ea00121d4c0ff01b90e1e1c387bf06c21f1a1c3c36306ca20ba1bfc36306be21221bec37b093e1f321bdc36306ca20ca1bcc1930f99044e0938112828f249c0a34287824a0a1a1a9c3cf0781023e1da808f076506063e383a30f51051e49c890301fa244407780df028e07240c081a286a30e4407f80df129603721a5c7b107361eca199c1810665055e1b48156863f0dac19e430d873e0e8c3ac43058dde0e7c37f43018ee20bf61cd877285f706b40b142f186ba0cda123c2f1048d0be61d087ea85bb063c42942db83261ef216ac25f10e2116a167c3ff07d90b1623b84f885871d4419f874685830d1c41e42b1868e1f12155c25b0aa10a161a487da84ef09dc2474279801e108c00a415182a2216a13bc86d09f109a61cc83a310850926178824883af087c0eb42558f6e0d7c40d4245881e14b2120c0fd0971080619c893e83bb20241af87aa83af12f449641d5843e083a0e9c21f1251071e1af87c2829b209c1af87ba81570ce4204814d0155016602c802e838b086c12d82148387119404841bd858e0ab20d5c361124506a60e381a2834f0ac41678292831b0924297892083170ca419682ac82ef19ec02f869882e70a4c0b9829682eb017c33e417385fa0ab20b8c30107f5055e1328249110609120a4c21f03f5051617e8305048d050e1b28240827b087c44f40a985d602a424d8248826b0b4414940e985fa0762063c2bd042d03161b0821d0929030e1b2815e817f03f44a240ad803202b205bc1ef050902d6493894681670e4c1d4408d84fa0232055c36706fd02a61b58514814f0d9411e40a583ea101a04bc9271299025616a88fc81270d241014091844607ea047c1bd060e0ff2046c329065a09fc1018201068a0aaa045c2630252159a044c149039203ac09a408786261042042c3e9033901fe1ad81dc80fb21540ab80e880f70aec14b407584d20952035c05f0b4101461548294800b0324065809f000a16ca027c10b01b9002619f83cf06a9001600480970009002600280c901960024046850a8013024c002c0c9019601f429980050aba00240e281c3096201fc2a74009819601f428e80c90a66132419881eb000a15741c6885b009e12140d582fb06de033428280090abe0b140bb8089019e13cc03a80bf00a212c418683cb09861314217846304ee04f42ac837d0a9d014619881eb071a033c27980c90a6602fc03f83790a9e156409e830b04ee1182027c1e506560ff427383fe800b033403e85050012157c16281770112032c28e80cf09e6032429980bf03ca0cac0a2827b009e12141fe83ff000a01ac0d381a9014e02ac2a9854d0886001c0688548800b13240668505019e13cc06485330196071405981c3038212c4028854f0aaa02140028007021a1522035c06b04f6051423081d70152111403d406b828a01aa027c145058a05dc0d5804f00d702dc05a81d7087e11140c5404f83560bec13d8145058a05dc230831f016610c402780a501890026044807d0992033428280cb0a3a033c27980c90a6601d419781e9017e0794195806b001205d40b881730a9215542a98351010e))) (q (ReplayFast.packedGroup 6 0x17c033872484e30d943e1426b84ba2424178425988e611a4107891d03f1095e02f872281d30bb4074829684730d2411bc05f0e3908ce02f80670e7e017c03a872680d70aec03583be80eb0ae403a422b80be018c36341ab85760ae439540c5867e017c3a38219018a0ae402f80630da2017c1a281ab0e39088e11088d28357086402f8345018a0abc11188dd01d2017c39387330eaa0e8c0d5422385321c741bb872681d30ce4176802101d10316062821980be0836033873e818b017c031820d05260a6414b8345074e017c03183a30da20b0c38e82ed00ea1ccc062872680eb01d414b420d8da21a343aa40e981d20a52103c40906ce0e02102c06300ba1b720ffc3350ac507f644b80bc83db0c5405e41c98742220209cc1c9027107ae13f809c83d3185c10e861883cb077c30b8619043a187a0efc7d903b3088411187d283530f6405e41a780be1b620d1c0670ded067e03286c281771f6c12687f0813702ec04d40018002223201ac07300f20b4c01a419d817601ca0cdc6e500be1e4a0cbc299055e0dda0c3c27d02df08ac1014157862e080c13e811a828b0aa4002c293000a07b209cc0050665046e00283bc8203001418340e9800a051206bc0050351034e00283b2819f00141a840a9800a02a2066c00502ad032e002811a8193001416440b7800a02da060c00505c502b60028196813b00140ec4085800a068a03ac00504320c442bc8293034e03a2035c16d01de0f141a78187075e0b441ea4047803e01d2022c33503f900e605d8865006f01cc01ac17d010500ce1a480dc805b11f40bd402b86ca21da014c24d083900961258092800b00142e440118806115a002c005005210f420d4005806a0012003c3430751001614180c9019600a404e80cf019a10f401681e900e2077c03982bb02de01ac00882af052a0a64010802b000a07940ce8331064a0cbc056801d03ea0cac0f5802501da04e400384e70559001e195833104ae0c9413680d70066164c2b785970b020934003403386560cc412b81e9019e032c0f281eb03be011426a85850b16097c10640258192032c04e801d019a01c404480cd019200a4065809d00e6077c067843d005a07a403882bb02de01ac008832b06620084192832f015a095c00e826d005600dc0238039005210f4192833104da0094019406b865e033c19880cd020208ca016c02903d203240ef80cd005a01c403982bb124e05ba01ac029006a0bb40354035819a032403982af05b200d401c805f03d207940f581df0b4608dc2d54035805207d42418282805b00a406480cd010a00b41488072805b00b404281ff065e00a421e8331047200d401c832503ca07ac0ef800507c2066c0ce83f9004209b401588bd06ce04e402f8571004a160a042c32f005210f4198802d04720d04195806b07f200640108259040d00d601481e5018200d414a88bd010a028c035408583ca077c0424035819200a4066807303be07d40f2829109060f4a016c029019203340cf8073005a00e40f283310656077c00e8017076e066c1f48420805b0a0c0188029087a0c94198819f019a032403981e903be0aec01a823b04da097c15780cf002207940f58019005a017c2b885830b4601341b280d30ac500d6102826b004200d2135c1e503be0a441e9419f80d60fe4014403980be163201ac05f0b5500a603380288067017c2b8402980be16b2012c0cf0192009402684e0804b033c0648033004a00d401484db0072139201ac0cf0192032c2688039099d009606480cb004e00d401285088067034c012803281a7033c06584e90052135a023c1e903ca07ac0ef856d0b12087c2c24037806e166a022c0cf019213d429e80350ac900ae20382710056011c25c804501a60ffa023c19f008e09c4192833104da00ac20281e5065607ac19c833b07ee047c05583dc833f00ac203826b033e09cc01583ff000509ce19280c901960cac00081f505e60272135c2bf1119011e20283cb080d00ae0f581df064a0cc4138826b008e04e42038927065e0e4411c838f056e09cc1fd84110056024c06b80370b2e16741f68370856f0cc40f5838f065e08e40f780d70996131c266803706e61672139c407124e09c4192833104d6011c0f581df02720e4407680d300060cbc198823903d6077c09c81e500020cf4015811f01260f8406b83e7006e09cc2c94047819e03240f281eb09da011a138c1e503d6077c13883fd033509c613883ab080a079419581eb023e23cc0cf8367093210241674271864a0cc420283ab056e086417a8270875707940f583ab07fb047c25683fc880b00b40f281eb09da101c01682f50089001e06780cd0a96141c00384f485eb07940f581f110d2047a11bc36505a9035e20282370b9900b6016840701ae0e4420b892708320bd42cb857b0bb210542e8843d00ce175a20cc4070722249c2c785730b76105420c42f583ca07ac1b282f5019a032403982af080e035c1c88417124e0cbc1928331087a09b411c841b08560d1c46f842c88570cbc4938331072210f411c80cd019201cc157842d069210ac257442d865e0cc411c8405006e167c2cc8593073e248a215c32f06560ab401580928837017c2d444198b6e10f403385b881af07ac0ef81390832022420d80d707ff00041ff441b92920ff41414419819203340384417822a) (q (ReplayFast.packedGroup 6 0x1fc40e44bb836e058a0bac1750d35118623087f6896b0e6c1cf87f88967045406e44b18f1e017c37044af873e0e4c3fa41a780c6069a256c48b058512a60c8885089470e7c35d40a784b6086c053449b889a1154143448f842e06a20ddc0df037603821b0c7af072a1eca15cc2b9093507e61b08700838b0934247886d094607140fc44a78d26017c33944a586ca1eaa250c39f07321b0224fc39f0732212a24ec36506c21eca24dc49b072a0e4c40b449b90260e6c40a4497901e0e5440544898f26018c3ad42438692090a0f5c2a303d50a760fb829c878b0d8c489435b832209841ad437183e2120a053c879014d0d5e1e28483078d0a7e1e3805d0e1d0a2600e84a880130d5c1448008853b0dc414f829d0ffd121e3e087fc8857017c3974425884a10aa242c05f0bed120621287fa88f701842f7407d892201f4430442580ce0ef2210c42108491196232872f00be1fb223bc71900be1f52232c06100ce1c1a231c385078d11861cc883488bf1a3415d8686888b017c222445d80be1bca223c05f0df1111637985470ded110e3f680610e0d10f6130886688130e4c3f4428186ce1024140820685570c5c37d41ad862e1ca20bfc05d0e0902ae1b381ef111a0aac0bf81ad015510c61cb87e6885f0e5c335442d883a10ae3fd842780be1cfa212c4230f51105620a876c8847017c37b442180c2019c377441d80ce0f5c20a838e883701843774259843e096220cc5f90a4a17f218cc05d0e150bce13188af05e506ce18c81b2827b24ac2d782af053204f220bc06300ba19da20ac063078b0174386406580ca0f12040c08103510e1603187e2868b097445b42038406092c0bd4301843a0d1217ec30105fa0e8c3c442d186ba0e12154c2a905a1104610f8344878f1db402f86d0857f0f1c15f8770880f218c0ea440584ba084c0a1c8b502850c4e15d8312870b097419b887d08e623aa1a2c20f116611c414c847b118a0a52155c1ef068a0cf2072c85510c610241b380e701ca0594090888f05560e12201c77f07461daa1fec40307fa1e1a201c39507321dca1ffc609074618121fec3a30edd0fee3b283a30eb90fe612e848087ef09740eb43f58ef20e643b343ed80be17aa114c5130452055c10a42d1852a0a4c16c82af05a10fa612688a487cf017c33843a7874e1d7217ec39f05f90f1e1cf83930edd0c6e038831b00ed0c4e0fa83bf02da01ac14b83c7067a0c4c1f3890083a711940e943dd87ba1da21f0c0911152245a1eec05f0d95065e14b819705290f6612f88888087010c3de43d580be1a0a1bcc19106f10e9e02f86c286f30e8c1d34351862a0bda199c76905f7017438342db80ba1bba0e5c1cb013207b2163c2c705b60de43b142db8322063c3c142c78f56203c0ca876c84a30b8446d4037806e01e20c9c1930f4a0b6c3b0419384a2064c0ca87ea84a31d9c0c8877a849f078c0da811e848714fc49d82fa8327064c0c787bc835f0b1c199414f829e06ba0f5c24f054e090c0f58202849f094412742ad877e0aec156426586a205ea066c0cd00420f0413241cd874a0732132c0cd004209941e443d390820d8c3e1426584ca12fa1d9c3b30f69067e030819e87970f041e4c77d078b017439f43c180c2019c03286c4877b018438643b380ce1e8a07dc77500c61f6a07cc0f901f602121d8c16101090ebe19d8002842f054c0b9414b8532227a020c475042d00560628668801f005400780410296108a1d3c36310b90d061b1816703220042054c02101510c2e46c8051055e0b6416a40b9861602e2196c1f3114502ae1a2834101560cb40bf438b832a0d6a07bc0f709410896467803c839b0e5c1d08814810f0f3c1a983c5039a021a08dc38b06a902362898229011a046c10a408d811a08920bfc1ef02fd0a7e1d3829e85a30d7443a41e986c60b420e4c361039107660ec81e8863b07cc1d840b5848202d2089c35f02250ae61cf82b883a30c740e8428786be0a1a1d5c12304be039444880a685030a041c243a980c6192214fc371053e0a843eb40c181820a5a1c7c0610d89090e1b582eb04850d6e1ad8113024e0f042284227824610944394187844e061a012c21b00490e06327837380ba197a0a2c345028906a60d4807286e31c24388829b0e050d4623c88630425027604e80c111c5093e127809c869f007c054433f806a0a4a199c2a7013902ce1c9848701650cc62f6805d0c050cbe305827d80be17b210bc21d04fa222a0c3c341042e08540c383410235062603b818907890cae31b83650c2103c6097852d039a03c218bc1f5111906b619684c081af06b406b411b862e046a192c1f10679006e00d80a886230d240a3430787ea098c45642f587260f2424442f3824a242a178c12301ee109422b42e380c6019c02f86cc85a710e401e42d18746172a167c8ff00f10b2615d892a818b0314161c05f00c61b4215fc39f07321e120e7c94f02d6073c0384231802a003c1458230818b017c10c80e9018a1cca141c283066d08fe1d18399106d08e612f8426818b086416482bf05761a3411c80c500be08fc3ab8399058508fe10c823900be0e8c1b0823e8593086411c805f073e0b0e2d2823f867608fc12688970cb10afe02f875285730e8c1cc884c856f017c39342ad85320a5c16c886e850711cc234821104fb0abc47a81fa84e7) (ReplayFast.packedGroup 6 0xf8420142df866a0e8c008805f048e1a2201dc335007605ec37782df095e1e9a16fc21f05be01741fd42df85da13420bdc3a30981007e0bd81a702f6007c21282df06f60ea430d8365049a0c5c46a86228753017c03185f50bd60d94126868d11620abc2b185e486f702a41bd80a5814a17ba1bdc0a907d90b7e0bd832e84b3059c202417b803e109412c82df02f612941c7417b92560abc29d8475062e05ec40442df871e0d7c1b2813d00be0c5c39a4259803e10943d5821f09320e9a00fc01f0c42017c2fd41d580be0ea200fc01f088e0dec1c78424834f177402f85de80fb017c300401f888e007c212807d0c41029602e860480fb0fb4176805f0c02091c03d85e5068217fa00fc447084a007c16f836300fa13a402e877280fb0d8c16f81a6803f111c212807d014a096400f815f082d0296010825880fb075403e805f00c6096c12c84450246029400f867089ef01743ae4447888e1eaa12cc259066d11ee033847a867b07d419e436d85720db4257823e85bf0d640a44259888a0962165c7df0746209214dc4490f661e9c14d87a90cc20b7c16544f586ee2012264c2eb00f6201a1fac06307e900a6234847d005112be12682ac88c32234230444b89360974484442f885e199a016c02d093500a612688e10051101609188aa86bb126c239847d08090b8e1ae88d48503077406684a484e309c406681c6802b093400a4207819603720a8c20705020542099c3d705c504b60908133025a112c04280f3126510c61af812500f90b4e16984310fbd0b4e1d2839910450986026812309360984169444f895e1a6a1cbc80b072e1fea0bdc429089e0a1a012c34904ba126c239847d041e00940bd44af894a057c3d3446190220e5c3fe436186c20e8c1cc87ce88af136c134c06308ad08fe11f82688877018c21ac89707b910ce34a88ed0f4d0f4e0af869886970f4c0af40f78922057c42a85e70d4603dc34f422782be1a820ddc0e1129206ec0a780a08383120c1ee413f869204fa0c0c349018504fe0708949022a03cc11341178b4a1cca07ac4af08c102e621a8180807713241a5400b809a048c219843b089e10a4005803d0076230c439813f01ea070408b80b8878b048c1e244f3872608e2276c36306ca1cea0fcc1f90de90106235804089d71edc1b1881e882f105c34544e98e2a0d8c37744e58b5e24ac14c82af06ee0c6618c876a84e309c441644bd897a1a9a271c8c10ccd0db633583950cd907ae1b6833c83670a9c175892b036607aa252c4a50fe10f9e03183e688af1d8c1b1878287d7018c22b40a7874a029a14dc7a905361eba0a4c14907d60292134c7f5072a1fe20e6c1cd04d1136e26d87aa89c318741d0862689bf12fc0b687b089bb0e8c3ab446784c6221c17f440780be1a021f5c25b080d052617683eb0291101e2038466890b019c24244db86c6203a26cc3930e25052e2d7814b125511161ac838e87db018c1f6439d91a21f5a009c0130739108e0338422877b01d4222423384661f8a0bfc17f0ecd08ce03a82330ff608cc1de44d780be194a26ac0c5063d134e0d182138f4a0e740d1c45d00be01d40d1421184260844309821f0f71134614b814b0529133e40683931015133603a87e289930e7c1d187d0898f017c39644b580be018c36b449d843e1266346814b11b910ae25a84990fed09d613a842a893312d41d18838874f018c1d34237846e1f6a0e3c1c7107511e637c835f0e9d115e3c0835f0ec5112624e84c30f4d10f64188923103110d61d283a10f6510ae1bf87ca85f30e9417c426984d220041ca87fe884f087410f8634883707d4434416f84a605ba1f1c04d05a50eb6176807a871f087c1414249849a09da08bc1170891052e157814a848f07d445341d78492091c12d824b03ad075643f81d486eb0abc464418985b201ea0b6c16d05760622151c437086a11c423c848c80a30bb4028422984c60dd2060c2a30181031e10e80c71245072622b885707c5056611084f6818f23dc24a401380ce004a053c3a30c81019605380c6802701d4213400d801a004c03a844280270564009800d03e2000c14782290fb6019444b801d039219a2053c0a7120d072612681c9075a1a841cb824d101e202c1a3849909922022032c00d00ca0e3a1d6c36504110e7620d828f80ea1fea104c24d051d023603087148027004c0fb800d00ea0a1404640138412003403281f104521f6c3b688970f260d94006814700260d1c10d88c11176202c2348397066d0e1e1ce880c845300343d5420980ea1fec006c06700ea003421541c5875a224421e4159869208a2006c00d00ea0314046400d80ce0714263800d00ca12b410481f100ea000c1b283c7070e007435a801182b60564008438780ea1df2104c0750cdd071603381f100ea131c26588970412198c1c381810389111602f87448413132c03382090889132e03a82e2898f019c0de43c7849a0d9419b890508d2096c46b88ba801b00340338075042b017c371400d80ce003426381bd00ca0f1c10a807506ca108a10ac1f100ea225c02f81c50cad06f603a88ee8027004c10a400d818e06f40b6800d1261004e48180fd0025132621e847d0935019603a8064898f01d43fd839f107d13161bd80cd06fd130e1b283630ff1130602f8700897f0e7c1c987ae897b0e4c352407f903e)))) (q (q (ReplayFast.packedGroup 6 0x4a60e481df0d3500060f7808709c6000c000848704c206aa053c1ef11190236022803300161f6c0468145092d0116053803307320e9419a800b00be04a400880450df904a6031805f03de007c0a281c50d09007e00f83c8824b018c02f86d909061a2207bc1450115029e01983a5001606f401983a30016017c03e8720806700cc005803b818a0a12019c00b006601d401d80a7019a0e741db8421090e061c1af80f6814f00ec019807503e2110c210836502be021a01dc03300ea07c40058421034e22340d14033814e00cc01d81250252022c2404129807600cc0fc84210f4e1bbc33087a500ba1d74458868d0d2a0abc026825f08b611c421b803d062e04a20fcc125007600cc0b381fb0426113c18b81f884270c5c0e441fb82ce1f740bf836511620f4a0fcc18103bf009435141c983de070401288b1053d06ce1e8817e82cf07bc2218181010d049601d800b0fb500ee01980a7001601f401d8219011706cc2d7403b801600cc03e803b00ce017c0928421074e19d437982ef0d1a01ec15786ff02ce022c155412583921c8c3978317024907260e48181024a0c5c33f41c9818619ea0e1c88d0d7900ee005803300fa07bc033805f00c600ec24183c907ba1b241ae83170da501f602f807d0de100ce053800b038606ec3ed803308421bbc05084f68067136c1db84810142105c09f824f006603cc16381c88377002c05281bb08420e9c050c25105da008405041bb876e101c0dd826902bd06ee00580a5076e101c03380210696094417680a18376093c05782430141029602f806704561bc438d80a50e41070e00581c3084207d40ef84490f461bbc3d2805d0eba120c21941df83ea017c1d386f10de61bd40fc848311da19d20e1c00b03861f6c0ef844f03021a820efc00b0fb607bc1ab41c18e0e01740e041c38016017c03181c303de1b4424181df03f60de433e41fb83021a020efc68903021cea092c1df0e6a195433e81250936098c1f141df804a060434141c589061b520e1c05f00ce08ac38c86510e2e1c6c39081f5090619e409183c5009a097c11241ad854e00120d5c42d0885069e03a81f100ce017c02083c90e820f5c241872f04c219fa0d1c07503e2019c02f83c90e361d141b18191030e120c39e82f10cfd029e05381450849029e0058236814b0bb4123807b0cf20d0438f4087810e01841e084830ced021e1e484830d3901f602f806704561c5c38d82ef116202a4346807b0cf21c6415782590e3d0116211805f028a1bc201dc4830d85007e241867e8017002c032803b00160d0c1a3801f008a01f403a839680fb01f43278665085e12741b9407d83ee077c19a8397099a134409e82d910f61fc2022c01f00160d0c1a3807d00ea0a04022407d803e00ec00581f70686077c1a3848100fa12940a587e280fb0cdc1c784690fce24a4382403b801600ec032c0c50c4100ee0058343068e007c26d803b00ea0734022c29d0386200a01dc4db092e07dc0ef8495053a0e3c3f1401f818a002e005801f007601143108335074a0e7c03e80750c1e18fc2f1831f0c660934032407d8bc218ac31782c9095e18a2022c03b003e002c043804500ea108403e836b064901f603a84e300ea110c1268065070e0a3a022c7a50e0a01f43328705066a1f7412680610fbe07d402e8767055a237445887e905321a641c9804502461fcc3f383e109ce1f82043c08700ea1084043801f00ea0e9419a801100be0f241b8867e810f007c01d800b08ba021c19a801104e6017c1a7867a810f135c1cf833504e6095c126805f055a1caa01dc01f001600ec04384e100ea1862043c0a7074601d4318403b803e002c01d808700ea02363fd83a10119021e19a87a50cca1fac38282f905960e6c3f484af0fba017417e807a80770e941d183bd0746131a00fc00b003e084c01d801f8016007c119407d80c201743ef80a90ecd007e00f8087063e01d403e8040810f002c26b801f0016021c139805f00c602a4364408784e6017c03187230d9222c4126868d0cf606ac0e281ac803f002c00f80870c9e199403a80610ccd021e26b80750083019c472401f803e002c020808709861f8c03a8443014a082438440a580ea011a043c2b700fb01d4033805f078e1cba020c0410465011e03087fa8083010402f80cd00ea019c3a284a90e810106139805f0e5a018c36482ed048e01ec33d83410e5500ee00581a2803f134c005c00b034e002c00f84250076010419780470bde186c126805d0c0a1a3445882af03fe179a023c3350022017c03185e5116217aa020c3350072189c30d839b049a0ab4312403b807602a419880a506d60cd40fa8399073e0044023842900be010420c404781520bac16486070bd20b740238644807700e431385ef0736189402e83ad07fd00e61d1807c8017007c212800b007212741c0849d03a900e633483a300be1972005c21f003e0cd4212800b093a04f401c84d105b221ec1994039866a0e7c02f80630dae12bc1ee400b843e007c19a84250076021c16f84d105b221ec11f842b0e0e17142e0805d07ba0efc15d8299054a07ec01c846b00161a6a16fc3350746017c18684af0e75021e10f82df09a20bb417e805d0e2a0e541cd87110e260c741df82bb053e021c14c812507c21c2a17ec2ed07fa0bf418e83bf05760a7c0438299024a) (q (ReplayFast.packedGroup 6 0xd4a051c109068e032c10380e1020a0ec2018c05f0061011e21480608063011c018805d11e61db2043c25f0d41018612f847508fe050c22d403180be1f8c02f87f100be01840188011068e19a402e87fb0f5602ec3b688b10d42097c1d5812301e612cc4664031806200440058061028a1fb2018c06100be004401881450fbd00c600880310ff6129418586a0806307bc0088031028a021a04dc145002100ee0c280da8023004437c805f007501a61a480f680771eac008c03b018a1c3401d834300220a1403484db0502202c3f1880305420ddc03082af12561fea034c011085a00ec0088285068601d407487e300d20a0c10e831880d3125c49585af055e0a6427a83770726132201dc01100760cb4005403b8e1a017c01d4041898a010201dc011085a004403481dd0076125c05482eb00ba01ec15f403b82be1244249885508a60174143803a80d300441b4833c8023004437c805f00221eaa009c48b0795004600884650022004c03481f5087501a60fa801100260bec21a401180220864034401f83de030c033801e80d31204008c013002203140fa886900ea23cc231834306ca105c12f828506020c62008c06903ea004c00880a3112e030c1f3401180d201d41cc882900d2026c0fa80a306ba0e641b280110385028e20d80128137017c016406980d2004a03ec21d089501a60fa8069018601f2034c0750fc6125c0fa835d00d101f643486a0805b0e6426e401380161eac005802d00fa19a41cb8012805b01f40058001005a110c0068167069207bc230802505a501f600587f1001601f4252866901361c3419b84690fb602ec427880a8137002c252807d0cd21f6c05d880b07260ab4406408d836610243f3407d8016000401687f103ea00341a487e3004a01a64468808805b01a4005808d005a01f2046c06906fa002c3f886690fb609341b688a510160a84386407d85361e8a034c06900161eaa034c069005b0734016406986fa002c24b806911621052034c349044d014629f814f129101061b1882a8073063414b403383ea000a009c00b00260d9422140138016004a016c42d0016138c005816700161124009c39d088608243fd400b8002004c1d28399001601d4006802d01720ac418f402d80ea0e641d282c1001a0c7c03a83a3073e0e9419a884500220af413386b6801700b400580130842017c1d382ef00f60c12016c00b02f6004a005c0c50066002c009802d01ee00e2019c013066a0104008800b073200cc028814500d207bc3588025038501a61cc81ef028a017c03181c480a30e64028814507e9014645881450d5d00ce00983350022002c0f780328083002c0f78013074a0cd4008801f80be007a005c013001600b41cf8041007202a425a4041859200e619a801103e600ce1d18124805b08ec1d2805f0071002e00581f500260e8c1cf83350022017c0318125005a00cc1ae807d1162117a019c3dd116219f2016c06300be19ec24186c88017004c1d1839f074a0cd4000801102b6017c139804107921cbc38d87450e8619fc1268069005a04543a081110016114407280f301ba24cc2c38150802703140198013006601441d3404f82160024027405187ae022c019808d01360144210409b811a00cc19b847308fa026c02f86f30dea123433a409b806622c4210408d87ae00cc19b847d011a22c402f86f30c9a1bd433a8441049a1bc2046c42100670314019407d911a1b4a022c88d0e8100ce022803300fa03dc099407d80fa022e02f811680fb0b0c019805f0512057c3404045858600cc033805f051201f4276804480fb08ec0288038808b057c2034033800200cc00683d7099500ce019804500f901a600e810701ba038408180ad014606dc04d40458066019c02f806300d2022c0468317008a02941af83650da602a439a40a5814a1ccc49580a9055e248c367408d8cae1cf401c83650491022e000803300d2018c02f8067009e0454045808d008a11e4053404580be0112053c0a50e660edc49580a90ce20abc17986d2814b07d4126835d0da61a3424182af0ac61a0a046c05f00ce10c43a0408b862e1cfa034c06300be09cc32986c901522374391829906ca0fa2022c4310cb500ee1db83d70d2100ce019821903ea017c0ea865d09060de43234033843207d4019805f01f6029438b872109061c640c8867902460d041ec81890e3d00ce02f80330eaa017c0c8803b008a0de403488510e6a0edc3414069867a0da4399404586c6093413b8746807706441b180011136013a019c06300be1cb436488b106f219ea005c00b006500e61e483d70e5d00ce027824f0775002e085804f079e24cc08d811e8003000431080c50002002c01d83a5073200e4019860d0c1e051430a4033873200cc0f7848500ea051404586390c5a009444686428077000413e80450002002c01d8069028a022c02f80630bea17ac0c088b10bc901a603a807c80a301440504045800209f40058001006607bc01d805f00c605142f581bb090617d40c085e480770004242403380be17c2000c00b007600cc00580450fb6000421086ef028a01741b084bf0eba0f443d84001801600cc02287db066a038c046800100ea0514002808b014e04a40188123027e1fcc09b813b03c60c2447d850300aa14642778069009a193a094c07503de04a434c848302fd) (ReplayFast.packedGroup 6 0xd6c3a6402b8dce192c0408127049a06440154027858600cc00e80ab0002017c05980650dbe129c0a28027005a03e2059c2c30066007405580c500be00bc05987190e6a05d400f812703d21cea059c2c30066007401780ab018a017c059801f0e3902ce02f830d01f21a02056c71d049a1962055c3d70585009e05484b10512009a047c08f019e02aa047c001015a122405683470626010c18b81e102c2023a056c34711e602ac0218317016a07840b0816d011f04d404780e0815700040cd406b88de01aa053c0750d31027630d87d501ce1c1a046c2c5017100e6193803880171a34005407d864201f2009c01303f9022e06880ef027203b203dc2210199018603a846280bb1f843f386650fd21f4c3ee81d907260172018c0310fc21f9c3f487d3069a1c1202ec24d0121015e3f387e901661f82018c5f300be1862013c145094e08ec0538075020a1bac15d807b0dba02ac16c8399068a1b9a003c36f000e01a402e8031004e022a003c145000e03fc4a48933049e078c0b1816f071a015c1aa403186920514033893902c600c448a822f045a06b404e405d869201d418b87e500ba009c084405d80ea0004188878c804f051403a808d004e01a40a2800101ea05b43c7402782120514000879309be09741a4814503ea042c042812701d200f402e800300c21a3400c8429055e02b413280270cd1042e0a288b100bb05b415f805d09b21c42084c06902160d24045810882170004067879281170254239836f00ea07d4045861b0fde088410781c1128504260348349000201d40fa878d02da000c00f801d08c5022e04a847d08e609740454025843e1342006c025001900260128008820f00941664105804a13ca081c0250821040601288ec81f700940ac40f9804a08e207bc025077103c6012843c81d3009415140e7804a074a072c025055902ce01280b281c7009448640db804a243a066c02505e9032e0128860818f009416a40c3804a21f2060c0250ac502e6012823c815f009408840ad804a043a053c79500be1ba2051c025071d004e0fa80a30002231c00940a5804a22fa051c33b028d025601283368123009444c406b804a1242028c3af028d01161f38416805f01ac052401f83ea05140028003054e0114191801f11e6094c049828b005e04740288005054e011412980931292034c04a81ce80a3058c0ed886a805f14fc49d84bb005d007e00282a7008a0c8c0a2831700460bbc00f853f048624ec057809f02c607440dc83ee803f224c00f824f082601441f7400b80160a5a042c07502ee010605180850081022e107821b0405021604282d1011605d2042c0a30116021403a80a7015a024405c8943004a104418085e7012e1a7a05cc0a7094502b6359839f0d3502460538091014602b41cf86a305521a5a056c0a30d560aa435f40a7810a1a841cc86b9068e02960a3816c81470c5c06286a08123128425e408b80ea1ab403480a903ce021406780a905d6065c34740858002129a03cc025018d019e07e80de808b02741598044807701c403c88f9030600ea021c12b079a02140b483cd01f203ba020c3d50d4500c60c1818501bd0096045841d004a022c09987fa804b022c018802506920c72012c04306b20104045802509d6052422b4043811602a407d808b004a04f40204031804a0104018835f01160dfc000879d0086033c423822100d2052c12a40418062010404883b48083022c06687e3011603341398031011603340208317018a1f8a018c0a3019e00c2021c067038d00c60188043029a024603a827100cf019c0ee4043811600c402180cd09aa1e92021c08b04ea0334021403180620244012808b014e0ecc0eb819f0149029e048808b03e60d241eb819f111a071a052c4d50f51028e000878a8123022c01285af12560a6415787c910b211b44368091011602a403482550ebe0c5c0318284813704bc1c880f08117022c25240818f32017c376407d85660202032c0010961013e1598072808f10341f28295052e062c080402580020092018c04706f900960188025008f0f5c22b4025808e0094027863d00ca0c5a027c47b004b00c401280fd028e240c07783af065a0f5c007806d12560f2a023c03103e6000c0ee802107d500c6012832b028e031425240258f160094018404581820a4a018c365096100963c58363040a231c3d0879b01521d6a00fc4b711d214fa009c2150f21003605988b905e9002e17481a880030004196800d00161c32006c05f0019004605484e4801b000402e83d70ed9002610e890d04d6097c341400180120004399400980020034009801f0062009400880a30e4e002437c84310e9e08340088347062e106c3aa8681008e0f12004c72700220d1c1d2839f07461cfc3a98755062e00241ae874e8063004c00684ad003e00340008011068e1c743a38727043a00c4135874f022e1be448689230186018c12d82af0d021b44137819d10ca05f4096403180220d1c1d283a30e7e1d540fa888d0df201f43a7402580ea083200fc01f001a12b4009401f813600340338001004a00441a3801f0ded00960f78011068e0e941d187250dee1d1401280448027002c006c70d000300c403a801300620034000400980220f3c027840b014a0f0c1578165001203cc073844d08e608443dd4009868e002406e40a58816))) (q (ReplayFast.packedGroup 6 0x34001831101fa03bc14b803900da08c2001c017056a000c00682950692001c1e6840f055e004c00c80750316080413683d70051000e00f8007008624cc00b82b3002607840fa8003010600b400b82b500260f5c01380eb0635007e00383cd000a034a00bc00d052d004e0068297000e04c449b84b9001a006415a82d7003e0ce414a8035031600640038131126e0b5c15a84b9003e0ce40068295006a01bc15781f510d20edc15c8075002e096c00481e500ba0254239820a801b00cc009800703ea000c01b800d0046090419f831512020a4a01bc033002623cc0fa8869000e010c1e6811d03da01cc44a80050ad200da019c01902e2001c0fa830f0066000c47983db03420c0c021811d000a06fa019c1f50006004c14880b700760c3c0038075007a010417b8023065224dc098805b00de012412d84630032004c16c82b900650106009800c807b001c0fa8003002612e4016403b800e0904028802d801a008a009c2e705c2004c01680fd019201b4077402d80260a4405b82af05da00a60048075046a068400383b700320ae40f2812b065a01540528193014e1864332804d09e1004e17682e7076e00640098349091d004e173800706d2004c00f4027800e0da400fc00701360912009c147003e0434009401f800a037a009c2ed05ce0edc167400d83ea225c003812b0032120c006831101fa02fc008c02101dd00360fa8483001a006415c8075003e00144a480f30032002400887ef0c361fdc03d87f4801b07d444b8483003201d4015801905720024008802c800b001c0148147004e001447d8299063a006418b82b9002624dc0ae80cf00ee03bc15780f3007600240088095001a088c3f7403b80ea002402b4027800e00a418e8147002624dc00c81f5079a009c497808b007602f444b8009003200a40a3807500820172014c01301aa03ba009c01903c6001c03a816b00520d241a180d50042009c25c803d04f208c4009804e807b0064014800701aa12e41a48021067205e40b181b903c6035c0b28075007a02141f983f10016100416c82ef05d60abc231804586860d2400c80c701ea00fe07c80f701e100f600c802906920d0c0ae82b9007a002401f4041800e006418b82b9028e00fe3ed86210e1a039c405403d80ea00243f387050fa60a8402b4029800e006418b82b9028e05e40b181b7036a078c06b80cf01ba04340148297052a0abc16b806f056a027c01a818b10b60e0c12d806b00c100d60038155035e0e0c13f8156805307d40018007063a051c18b8029000a107c47d829100e600d40ce83508053001c0a38019019e05e40b181b501ba04340fa8003063a0c5c0f18075004e250401e838310b60ca4146802907b60bdc0cc802b0032001c18b82b9028e0024043802c807b006416c8007063a0c5c15c814704b600a417280610067030c1ee8063005900a600c8027019e0b640fa8003000e0c7418b814700ea0f6c17b8099067e0abc014802b80120172014c007028e006418b82b9012a030c2398477084e082a013c321056a05ca00cc0070032023a003c007004d00860368216800f033c00340178092012c00b805a800f001c03a801f80121f8a008c0f90d41001e0138007002200a40348349005e007a008c027005e001c0108041002200ac0a280328057001c0108041002200cc01582b904ba0bfc1a282e308e60b64125829706ea024a019c6a9024e098c03f402b8056001c010804100ea07d444b832d07ba018c4a1869b0fee0e2c3fc402b8692001415c8027000e00cc010804100560d2402280a102e900d601a8297039601da015c2ff0872049c1318467007e0abc0154007805207d41a48007076e07aa019c349028a24441278066800f00a4013802100120d2400340298022009600487da80430024404401180420104008821d03ea0024334880910d21a8418381270712098c23880e3086e114c255803d022608a40838141034a09ec1ef8119101e116400d843f0fe2040c02940218012200a008c02700120044401876d101200a401082ed00a20094310402983ee02ec1fc87f0804f0004013401180220004102401180be01040fb803300ca063c00887f1017600a406d880b011e20241fb825d0c42023404b880280cb00cc00480650023033c00840658012017c02081f70fe202ec014845501b602bc4058115068e023c488880907ee1882019c0330012203a02fc05f005e0024406405f800200cc040805f09620b24004879680bf0934072879e806700cc0ca800900021e4c017880d0736032c090839100f2200a020c0090f5500ce00482da805b02743fa400d8c7618e40068634804f00243c9401d904202a43bb4019868e0c72004c05f00ea1c9c05582c3018a017c01980190012023c00e80650e6e010c067802f016a24cc39887390bea03cc03d401d858600cc00e805f0d0200040cd805f018a00cc16180190012033c0178317016a0c340138746805702c401a402784be038c12f810101f617c2004c2c300660074055800100be002436d86f50cea00bc18280f880130b0c019801d0156017c013800900ca1cd40ba80cf005e098c3988739073e038a004c02703ee0b0c019801d0032017c004868d00820abc05680c080130b0c019801d00be1a0401382c30066007400c800100be097c01580cf005e0c3400487490e96) (q (ReplayFast.packedGroup 3 0x240f280110122052c05180150c3500460038003062e0d24012400f893e133a005c00b001b00140038003062e0d2400c8051120603f4008800e8017000c005800d00ea0e12006c0750039002e002800700060c5c1a4801900ea08ec0154005801a000c003831703ea21a4042801b06920d9c00c8043079a225c09581e1023a005c005800512a20abc06c807101e6059404480130a5a10040238045007e0b6407a81ff052a0fc4125818b0362016200bc0070086078400681530105004e0068003000e0c5c1a4801900ea0024018400d83ea21a40038003062e0d2400c807501fa23cc077807d004208c2001c01900ea) (ReplayFast.packedGroup 0 0x109400080090f2600bc0678019000e01d4001831706920014006800b001e)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok14483 : (runProg 6 (evenMask 217) (s14483,get4 s14483 0) p14483).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1273 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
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
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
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
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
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
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2904 := (m.upC 56 0 [58, 60, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2910 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2913 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6470 := (m.poolC false [20, 51] [15] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 53] [15] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6501 := (m.poolC false [24, 36] [15] 0 0 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6503 := (m.poolC false [24, 36] [63] 0 0 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 53] [15] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [15] 1 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 60] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h9 h50 h51 h54 h66 h67 h74 h75 h82 h85 h89 h115 h118 h121
  have u9 := posOk (f:=f) (i:=9) ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mpr h9)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u121 := negOk (f:=f) (i:=121) (fun eq => h121 ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u9 (R u1 Z5 1) 9)
  have u3 := (R u9 (R u1 Z9 1) 9)
  have u5 := (R u9 (R u1 Z12 1) 9)
  have u17 := (R u9 (R u1 Z15 1) 9)
  have u33 := (R u9 (R u1 Z16 1) 9)
  have u73 := (R u9 Z406 9)
  have u11 := (R u75 Z512 75)
  have u18 := (R u82 Z883 82)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u81 := (R u113 (R u82 (R u65 Z866 65) 82) 113)
  have good : Claims4 f s14483 := ⟨⟨⟨⟨⟨⟨(R u65 Z30 65),(R Z7717 u89 89),(R u65 Z30 65),(R u65 Z30 65)⟩,(R Z1760 u66 66),Z3211,(R Z6763 u74 74)⟩,⟨(R u75 Z600 75),(R u112 Z2064 112),Z3756,(R (R (R Z7048 u54 54) u74 74) u118 118)⟩,⟨Z1025,(R u112 Z2377 112),Z4932,(R (R Z7237 u74 74) u85 85)⟩,⟨(R u96 Z1450 96),(R Z2835 u115 115),Z6030,(R (R Z7479 u54 54) u118 118)⟩⟩,⟨⟨⟨(R u65 Z238 65),(R (R Z7771 u54 54) u118 118),(R u65 Z238 65),(R u65 Z238 65)⟩,Z1828,(R u112 (R u96 Z3309 96) 112),(R (R (R Z6834 u54 54) u89 89) u118 118)⟩,⟨(R Z669 u73 73),Z2156,Z3823,(R (R (R Z7123 u54 54) u89 89) u118 118)⟩,⟨Z1148,(R u112 Z2473 112),Z5145,(R Z7256 u74 74)⟩,⟨(R (R Z1517 u85 85) u89 89),(R u49 Z2910 49),(R Z6174 u74 74),(R (R Z7626 u54 54) u118 118)⟩⟩,⟨⟨⟨Z329,(R (R Z7826 u54 54) u118 118),Z329,Z329⟩,(R (R Z1897 u5 5) u33 33),Z3399,Z6868⟩,⟨(R u48 (R u32 Z787 32) 48),(R u48 Z2255 48),Z3881,Z7170⟩,⟨(R u32 Z1215 32),(R u113 Z2551 113),Z5303,(R Z7274 u74 74)⟩,⟨(R u32 Z1578 32),(R (R Z3046 u115 115) u121 121),(R Z6501 u89 89),(R (R (R Z7662 u54 54) u85 85) u118 118)⟩⟩,⟨⟨(R u9 (R u1 Z415 1) 9),Z1993,Z3619,(R (R Z6971 u85 85) u89 89)⟩,⟨(R u82 (R (R Z934 u66 66) u81 81) 82),Z2326,Z4775,(R Z7219 u74 74)⟩,⟨(R u82 Z1351 82),(R u49 Z2698 49),Z5745,(R Z7425 u85 85)⟩,⟨(R u96 Z1648 96),Z3121,Z6722,(R Z7699 u89 89)⟩⟩⟩,⟨⟨⟨⟨Z159,(R (R (R Z7723 u54 54) u89 89) u118 118),Z159,Z159⟩,Z1765,Z3248,Z6792⟩,⟨Z622,(R u112 Z2073 112),Z3762,(R Z7052 u74 74)⟩,⟨(R u82 Z1030 82),(R u112 Z2387 112),Z5058,(R (R Z7241 u74 74) u89 89)⟩,⟨(R u96 Z1458 96),Z2865,Z6066,Z7488⟩⟩,⟨⟨⟨Z267,(R (R Z7788 u54 54) u118 118),Z267,Z267⟩,Z1848,Z3328,Z6848⟩,⟨Z678,Z2170,Z3842,(R (R Z7132 u54 54) u118 118)⟩,⟨Z1167,(R u112 Z2478 112),Z5184,(R Z7261 u74 74)⟩,⟨(R u32 Z1533 32),(R Z2970 u50 50),(R Z6198 u74 74),(R (R Z7636 u85 85) u89 89)⟩⟩,⟨⟨⟨(R Z351 u67 67),(R (R Z7845 u54 54) u118 118),(R Z351 u67 67),(R Z351 u67 67)⟩,Z1923,Z3465,(R Z6902 u74 74)⟩,⟨(R u112 (R u96 Z813 96) 112),(R u112 Z2273 112),Z4536,(R Z7193 u74 74)⟩,⟨(R u96 Z1232 96),(R u113 (R u82 Z2558 82) 113),Z5368,(R Z7279 u74 74)⟩,⟨(R u96 Z1603 96),Z3054,(R (R (R Z6514 u54 54) u89 89) u118 118),(R (R (R Z7673 u54 54) u85 85) u118 118)⟩⟩,⟨⟨(R u9 Z460 9),Z2019,Z3639,(R (R (R Z6987 u54 54) u89 89) u118 118)⟩,⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z2333,Z4805,(R Z7224 u74 74)⟩,⟨(R u75 Z1394 75),(R u113 Z2719 113),Z5767,(R Z7436 u89 89)⟩,⟨(R u96 Z1653 96),Z3151,Z6746,(R Z7703 u89 89)⟩⟩⟩,⟨⟨⟨⟨(R (R Z189 u66 66) u67 67),(R Z7727 u89 89),(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,(R (R (R Z1789 u3 3) u33 33) u51 51),Z3261,(R (R (R Z6824 u54 54) u85 85) u118 118)⟩,⟨(R u9 Z630 9),Z2110,Z3767,Z7078⟩,⟨(R (R Z1067 u5 5) u17 17),(R u112 Z2429 112),Z5071,(R (R Z7245 u74 74) u89 89)⟩,⟨Z1484,(R Z2892 u118 118),(R Z6126 u89 89),(R Z7581 u89 89)⟩⟩,⟨⟨⟨Z300,Z7806,Z300,Z300⟩,Z1865,Z3339,Z6855⟩,⟨Z724,Z2217,Z3861,Z7149⟩,⟨Z1193,(R u112 Z2485 112),Z5260,(R Z7266 u74 74)⟩,⟨(R u96 Z1548 96),Z2988,(R Z6306 u89 89),(R (R Z7641 u85 85) u89 89)⟩⟩,⟨⟨Z378,Z1955,Z3519,(R Z6907 u74 74)⟩,⟨(R u82 Z920 82),(R u112 Z2280 112),Z4754,(R (R (R Z7197 u54 54) u74 74) u118 118)⟩,⟨(R u96 Z1242 96),Z2672,Z5543,(R (R (R Z7284 u54 54) u74 74) u118 118)⟩,⟨(R u96 Z1608 96),Z3101,Z6570,(R Z7687 u85 85)⟩⟩,⟨⟨(R u75 (R (R Z559 u67 67) u73 73) 75),Z2027,Z3645,(R Z7038 u74 74)⟩,⟨(R (R (R Z988 u67 67) u81 81) u115 115),Z2341,Z4849,(R (R Z7228 u74 74) u85 85)⟩,⟨(R u32 Z1419 32),Z2796,(R Z5962 u74 74),(R Z7442 u89 89)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z3156 u121 121),(R Z6754 u74 74),(R (R (R Z7707 u54 54) u89 89) u118 118)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z225 65),Z7746,(R u65 Z225 65),(R u65 Z225 65)⟩,(R (R Z1817 u67 67) u115 115),(R u48 (R u32 Z3283 32) 48),(R Z6830 u89 89)⟩,⟨Z659,Z2136,Z3794,(R Z7119 u89 89)⟩,⟨(R (R Z1121 u18 18) u54 54),(R u112 Z2433 112),Z5107,(R Z7249 u74 74)⟩,⟨Z1508,(R u49 Z2902 49),Z6146,(R Z7587 u89 89)⟩⟩,⟨⟨⟨Z320,Z7817,Z320,Z320⟩,Z1869,Z3388,Z6860⟩,⟨(R Z747 u11 11),(R u75 Z2230 75),Z3868,(R (R Z7164 u54 54) u118 118)⟩,⟨(R Z1198 u85 85),(R u113 Z2507 113),Z5266,(R Z7270 u74 74)⟩,⟨(R u96 Z1558 96),(R Z3025 u51 51),(R Z6466 u85 85),(R Z7648 u85 85)⟩⟩,⟨⟨Z404,(R Z1974 u118 118),Z3533,(R (R (R Z6912 u54 54) u74 74) u118 118)⟩,⟨(R u82 (R (R Z930 u66 66) u81 81) 82),Z2295,Z4763,(R Z7201 u74 74)⟩,⟨(R u9 Z1270 9),Z2681,Z5727,(R Z7292 u74 74)⟩,⟨(R u96 Z1643 96),Z3108,Z6606,(R Z7691 u89 89)⟩⟩,⟨⟨(R u75 (R (R Z564 u67 67) u73 73) 75),(R u48 Z2048 48),Z3663,(R Z7043 u74 74)⟩,⟨(R u82 Z1016 82),(R u48 Z2361 48),Z4868,(R (R (R (R Z7233 u54 54) u74 74) u85 85) u118 118)⟩,⟨(R u96 Z1440 96),Z2821,Z5994,Z7458⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),(R Z3182 u54 54),(R Z6758 u74 74),(R Z7711 u89 89)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73) u81 81),(R (R (R Z7718 u54 54) u89 89) u118 118),(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73) u81 81),(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73) u81 81)⟩,(R Z1761 u66 66),Z3222,(R Z6781 u85 85)⟩,⟨(R Z617 u74 74),(R u112 Z2065 112),Z3758,(R Z7049 u74 74)⟩,⟨(R u82 Z1027 82),(R u112 Z2378 112),Z4971,(R (R Z7238 u74 74) u89 89)⟩,⟨(R u96 Z1451 96),(R Z2838 u115 115),(R Z6034 u74 74),(R (R Z7482 u54 54) u118 118)⟩⟩,⟨⟨⟨(R Z244 u85 85),Z7779,(R Z244 u85 85),(R Z244 u85 85)⟩,Z1834,(R u112 (R u96 Z3310 96) 112),(R Z6835 u89 89)⟩,⟨(R Z670 u73 73),Z2164,Z3829,(R Z7124 u89 89)⟩,⟨Z1160,(R u112 Z2474 112),Z5146,(R Z7257 u74 74)⟩,⟨(R (R Z1518 u85 85) u89 89),(R u49 Z2911 49),(R (R Z6186 u74 74) u85 85),(R (R Z7633 u85 85) u89 89)⟩⟩,⟨⟨⟨Z336,Z7831,Z336,Z336⟩,Z1918,Z3434,Z6878⟩,⟨(R u48 (R u32 Z793 32) 48),(R u48 Z2260 48),Z3885,(R (R Z7190 u74 74) u85 85)⟩,⟨(R u32 Z1218 32),(R u113 (R u82 Z2552 82) 113),Z5304,(R Z7276 u74 74)⟩,⟨(R u32 Z1580 32),(R (R Z3047 u115 115) u121 121),(R Z6502 u89 89),(R (R (R Z7668 u54 54) u85 85) u118 118)⟩⟩,⟨⟨(R u9 (R u1 Z423 1) 9),Z1996,Z3620,(R Z6975 u85 85)⟩,⟨Z936,Z2327,Z4779,(R Z7220 u74 74)⟩,⟨(R (R Z1356 u74 74) u89 89),(R u49 Z2699 49),Z5746,(R (R (R Z7429 u54 54) u85 85) u118 118)⟩,⟨(R u96 Z1649 96),Z3133,Z6724,(R (R (R Z7700 u54 54) u89 89) u118 118)⟩⟩⟩,⟨⟨⟨⟨(R (R Z164 u2 2) u3 3),(R (R (R Z7724 u54 54) u89 89) u118 118),(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,(R (R Z1786 u33 33) u51 51),Z3250,(R (R Z6818 u85 85) u89 89)⟩,⟨(R u9 Z624 9),(R u112 Z2074 112),Z3763,(R Z7071 u89 89)⟩,⟨(R u82 Z1031 82),(R u48 Z2410 48),Z5062,(R (R Z7242 u74 74) u89 89)⟩,⟨Z1476,Z2873,Z6070,(R (R (R Z7573 u54 54) u85 85) u118 118)⟩⟩,⟨⟨⟨Z283,(R (R Z7790 u54 54) u118 118),Z283,Z283⟩,Z1856,Z3333,Z6849⟩,⟨Z679,(R Z2185 u74 74),Z3854,Z7135⟩,⟨Z1181,(R u112 Z2480 112),Z5185,(R Z7263 u74 74)⟩,⟨(R u32 Z1535 32),Z2984,(R Z6202 u74 74),(R (R (R (R Z7638 u54 54) u85 85) u89 89) u118 118)⟩⟩,⟨⟨⟨(R Z352 u67 67),(R (R Z7846 u54 54) u118 118),(R Z352 u67 67),(R Z352 u67 67)⟩,Z1924,Z3500,(R Z6904 u74 74)⟩,⟨(R u112 (R u96 Z819 96) 112),(R u112 Z2274 112),Z4560,(R Z7194 u74 74)⟩,⟨(R u96 Z1235 96),Z2628,Z5373,(R Z7281 u74 74)⟩,⟨(R u96 Z1604 96),Z3075,(R (R (R Z6516 u54 54) u89 89) u118 118),(R (R (R Z7678 u54 54) u85 85) u118 118)⟩⟩,⟨⟨Z472,Z2024,Z3641,(R Z6989 u89 89)⟩,⟨Z967,Z2338,Z4816,(R Z7225 u74 74)⟩,⟨(R u75 Z1403 75),(R u113 Z2724 113),Z5951,(R Z7438 u89 89)⟩,⟨(R u96 Z1655 96),(R Z3152 u121 121),(R Z6749 u74 74),(R Z7704 u89 89)⟩⟩⟩,⟨⟨⟨⟨(R (R Z190 u66 66) u67 67),(R Z7730 u89 89),(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,(R (R (R Z1791 u3 3) u33 33) u51 51),Z3262,(R Z6825 u85 85)⟩,⟨(R u9 Z631 9),(R (R Z2133 u73 73) u121 121),Z3769,(R Z7096 u89 89)⟩,⟨(R (R Z1068 u5 5) u17 17),(R u112 Z2430 112),Z5072,(R (R Z7246 u74 74) u89 89)⟩,⟨Z1485,(R u49 Z2895 49),Z6130,(R (R (R Z7583 u54 54) u89 89) u118 118)⟩⟩,⟨⟨⟨Z308,(R (R Z7811 u54 54) u118 118),Z308,Z308⟩,Z1866,Z3359,Z6856⟩,⟨Z738,(R u75 Z2219 75),Z3862,Z7150⟩,⟨Z1194,(R u112 Z2487 112),Z5263,(R (R (R Z7267 u54 54) u74 74) u118 118)⟩,⟨(R u96 Z1549 96),(R Z2994 u121 121),(R (R Z6330 u54 54) u118 118),(R (R Z7642 u85 85) u89 89)⟩⟩,⟨⟨Z379,Z1963,Z3521,(R Z6908 u74 74)⟩,⟨(R u82 Z922 82),(R u112 Z2281 112),Z4757,(R Z7198 u74 74)⟩,⟨(R u96 Z1244 96),Z2674,Z5603,(R (R (R Z7285 u54 54) u74 74) u118 118)⟩,⟨(R u32 Z1629 32),Z3103,Z6578,(R Z7688 u89 89)⟩⟩,⟨⟨(R u75 (R (R Z560 u67 67) u73 73) 75),Z2028,Z3649,(R Z7040 u74 74)⟩,⟨Z989,Z2342,Z4854,(R (R Z7229 u74 74) u85 85)⟩,⟨(R u32 Z1425 32),Z2797,(R Z5982 u85 85),(R Z7443 u89 89)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z3157 u121 121),(R Z6755 u74 74),(R Z7708 u89 89)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z227 65),(R (R Z7759 u54 54) u118 118),(R u65 Z227 65),(R u65 Z227 65)⟩,Z1818,(R u48 (R u32 Z3284 32) 48),(R Z6831 u89 89)⟩,⟨(R Z665 u73 73),Z2144,Z3799,(R Z7120 u89 89)⟩,⟨(R u82 Z1133 82),(R u112 Z2434 112),Z5140,(R Z7250 u74 74)⟩,⟨(R (R Z1513 u85 85) u89 89),(R u49 Z2904 49),(R (R Z6150 u54 54) u118 118),(R (R Z7613 u54 54) u118 118)⟩⟩,⟨⟨⟨(R (R Z321 u3 3) u5 5),(R (R Z7823 u54 54) u118 118),(R (R Z321 u3 3) u5 5),(R (R Z321 u3 3) u5 5)⟩,Z1871,Z3390,Z6861⟩,⟨(R u75 Z761 75),(R u75 Z2231 75),Z3874,(R (R Z7165 u54 54) u118 118)⟩,⟨(R Z1200 u85 85),(R u113 Z2509 113),Z5267,(R Z7271 u74 74)⟩,⟨(R u96 Z1559 96),Z3031,(R Z6470 u85 85),(R (R (R Z7655 u54 54) u85 85) u118 118)⟩⟩,⟨⟨Z405,Z1977,Z3613,(R Z6913 u74 74)⟩,⟨(R u82 (R Z931 u81 81) 82),Z2305,Z4769,(R (R Z7215 u74 74) u85 85)⟩,⟨(R u9 Z1273 9),(R u49 Z2692 49),Z5733,(R (R Z7418 u54 54) u118 118)⟩,⟨(R u96 Z1644 96),Z3109,(R (R Z6674 u54 54) u118 118),(R (R (R Z7692 u54 54) u89 89) u118 118)⟩⟩,⟨⟨(R Z588 u11 11),(R u48 Z2050 48),Z3665,(R Z7044 u74 74)⟩,⟨(R u82 Z1017 82),(R u48 Z2364 48),Z4910,(R (R Z7234 u74 74) u85 85)⟩,⟨(R u96 Z1444 96),Z2822,Z5998,Z7460⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),(R Z3205 u118 118),(R (R (R Z6759 u54 54) u74 74) u118 118),(R (R (R Z7713 u54 54) u89 89) u118 118)⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z141,(R Z7720 u89 89),Z141,Z141⟩,(R Z1762 u66 66),Z3234,(R Z6782 u89 89)⟩,⟨(R u9 Z619 9),(R u112 Z2067 112),Z3759,(R Z7050 u74 74)⟩,⟨(R u82 Z1028 82),(R u112 Z2385 112),Z5007,(R (R Z7239 u74 74) u89 89)⟩,⟨(R u96 Z1456 96),(R Z2839 u115 115),Z6062,Z7486⟩⟩,⟨⟨⟨Z262,Z7781,Z262,Z262⟩,Z1845,Z3320,(R Z6837 u89 89)⟩,⟨Z676,Z2165,Z3831,(R Z7125 u89 89)⟩,⟨Z1161,(R u112 Z2476 112),Z5147,(R Z7258 u74 74)⟩,⟨(R u32 Z1521 32),(R u49 Z2913 49),(R (R Z6188 u74 74) u85 85),(R (R Z7634 u85 85) u89 89)⟩⟩,⟨⟨⟨(R Z347 u67 67),Z7832,(R Z347 u67 67),(R Z347 u67 67)⟩,Z1920,Z3437,Z6879⟩,⟨(R u48 (R u32 Z796 32) 48),(R u48 Z2261 48),Z3886,(R (R Z7191 u74 74) u89 89)⟩,⟨(R u32 Z1221 32),(R u113 Z2556 113),Z5305,(R Z7277 u74 74)⟩,⟨(R u32 Z1582 32),(R (R Z3049 u115 115) u121 121),(R Z6503 u89 89),(R Z7670 u85 85)⟩⟩,⟨⟨(R u9 (R u1 Z424 1) 9),Z2015,Z3632,(R Z6983 u89 89)⟩,⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z2328,Z4799,(R (R (R Z7222 u54 54) u74 74) u118 118)⟩,⟨Z1360,(R u49 Z2700 49),Z5753,(R Z7433 u85 85)⟩,⟨(R u96 Z1650 96),Z3134,(R Z6731 u74 74),(R Z7701 u89 89)⟩⟩⟩,⟨⟨⟨⟨Z187,(R (R (R Z7725 u54 54) u89 89) u118 118),Z187,Z187⟩,(R (R Z1787 u3 3) u33 33),Z3251,(R Z6819 u85 85)⟩,⟨(R u9 Z625 9),(R u112 Z2076 112),Z3764,Z7072⟩,⟨Z1040,(R u48 Z2411 48),Z5065,(R (R (R (R Z7243 u54 54) u74 74) u89 89) u118 118)⟩,⟨Z1482,(R Z2890 u118 118),(R Z6102 u74 74),(R Z7579 u89 89)⟩⟩,⟨⟨⟨(R Z295 u66 66),(R (R Z7798 u54 54) u118 118),(R Z295 u66 66),(R Z295 u66 66)⟩,Z1857,Z3335,Z6853⟩,⟨Z706,(R Z2188 u74 74),Z3855,(R (R Z7140 u54 54) u118 118)⟩,⟨Z1184,(R u112 Z2481 112),Z5186,(R Z7264 u74 74)⟩,⟨(R u96 Z1546 96),Z2985,(R Z6206 u74 74),(R (R Z7639 u85 85) u89 89)⟩⟩,⟨⟨⟨Z354,Z7852,Z354,Z354⟩,Z1931,Z3505,(R (R Z6905 u74 74) u85 85)⟩,⟨(R u112 (R u96 Z822 96) 112),(R u112 Z2275 112),Z4576,(R Z7195 u74 74)⟩,⟨(R u96 Z1236 96),(R (R Z2652 u50 50) u51 51),Z5459,(R Z7282 u74 74)⟩,⟨(R u96 Z1605 96),Z3077,Z6534,(R (R (R Z7681 u54 54) u85 85) u118 118)⟩⟩,⟨⟨(R u75 Z548 75),Z2025,Z3642,(R Z6991 u89 89)⟩,⟨(R (R (R Z985 u67 67) u81 81) u115 115),Z2339,Z4817,(R Z7226 u74 74)⟩,⟨(R u75 Z1406 75),(R (R Z2731 u85 85) u118 118),Z5954,(R (R (R Z7439 u54 54) u89 89) u118 118)⟩,⟨(R u96 Z1658 96),(R Z3153 u121 121),(R (R Z6752 u74 74) u85 85),(R Z7705 u89 89)⟩⟩⟩,⟨⟨⟨⟨(R (R Z191 u66 66) u67 67),(R Z7731 u89 89),(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,(R (R Z1814 u67 67) u115 115),(R u48 (R u32 Z3274 32) 48),(R Z6826 u85 85)⟩,⟨Z634,(R (R Z2134 u73 73) u121 121),Z3771,(R (R Z7107 u85 85) u89 89)⟩,⟨Z1095,(R u112 Z2431 112),Z5092,(R (R Z7247 u74 74) u89 89)⟩,⟨Z1486,(R u49 Z2898 49),Z6134,(R Z7585 u89 89)⟩⟩,⟨⟨⟨Z309,Z7815,Z309,Z309⟩,Z1867,Z3384,Z6857⟩,⟨Z739,(R u75 Z2228 75),Z3863,(R (R Z7153 u54 54) u118 118)⟩,⟨(R Z1195 u85 85),(R u49 Z2499 49),Z5264,(R Z7268 u74 74)⟩,⟨(R u96 Z1556 96),(R Z2996 u121 121),(R (R Z6450 u85 85) u89 89),(R Z7645 u85 85)⟩⟩,⟨⟨Z400,(R Z1971 u118 118),Z3524,(R Z6909 u74 74)⟩,⟨(R u82 Z924 82),(R u112 Z2286 112),Z4758,(R Z7199 u74 74)⟩,⟨(R u96 Z1245 96),(R Z2676 u115 115),Z5658,(R (R (R Z7286 u54 54) u74 74) u118 118)⟩,⟨(R u32 Z1631 32),Z3104,(R (R Z6582 u54 54) u118 118),(R Z7689 u89 89)⟩⟩,⟨⟨(R u75 (R Z561 u73 73) 75),Z2029,Z3651,(R (R Z7041 u74 74) u85 85)⟩,⟨Z997,Z2343,Z4859,(R (R Z7230 u74 74) u85 85)⟩,⟨(R u32 Z1430 32),(R Z2810 u51 51),(R Z5986 u89 89),(R (R Z7448 u54 54) u118 118)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z3165,(R Z6756 u74 74),(R Z7709 u89 89)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z231 65),(R (R Z7761 u54 54) u118 118),(R u65 Z231 65),(R u65 Z231 65)⟩,Z1821,(R u112 (R u96 Z3300 96) 112),(R Z6832 u89 89)⟩,⟨(R Z666 u73 73),Z2145,Z3820,(R Z7121 u89 89)⟩,⟨(R u82 Z1138 82),(R u112 Z2437 112),Z5143,(R (R (R Z7252 u54 54) u74 74) u118 118)⟩,⟨(R (R Z1514 u85 85) u89 89),(R u49 Z2907 49),Z6154,(R (R Z7623 u54 54) u118 118)⟩⟩,⟨⟨⟨(R (R Z323 u3 3) u5 5),(R (R Z7824 u54 54) u118 118),(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,(R (R Z1894 u5 5) u33 33),Z3394,(R (R Z6864 u54 54) u118 118)⟩,⟨Z774,(R u75 Z2235 75),Z3875,Z7167⟩,⟨(R u32 Z1209 32),(R (R (R u113 (R Z2521 u81 81) 113) u115 115) u121 121),Z5268,(R Z7272 u74 74)⟩,⟨(R u96 Z1560 96),Z3032,(R (R (R Z6474 u54 54) u85 85) u118 118),(R Z7659 u85 85)⟩⟩,⟨⟨(R u9 (R u1 Z411 1) 9),Z1989,Z3615,(R Z6916 u74 74)⟩,⟨(R u82 (R (R Z932 u66 66) u81 81) 82),Z2311,Z4773,(R (R Z7216 u74 74) u89 89)⟩,⟨Z1307,(R u49 Z2693 49),Z5743,(R (R Z7423 u85 85) u89 89)⟩,⟨(R u96 Z1645 96),Z3115,(R Z6714 u74 74),(R Z7697 u89 89)⟩⟩,⟨⟨(R Z590 u11 11),(R u112 Z2058 112),Z3668,(R Z7045 u74 74)⟩,⟨(R u82 Z1018 82),(R u112 Z2375 112),Z4916,(R (R Z7235 u74 74) u85 85)⟩,⟨(R u96 Z1445 96),Z2823,Z6006,(R (R Z7469 u54 54) u118 118)⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),(R Z3208 u118 118),(R Z6761 u74 74),(R Z7714 u89 89)⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z158,(R Z7721 u89 89),Z158,Z158⟩,(R Z1763 u66 66),Z3235,Z6791⟩,⟨Z621,(R u112 Z2070 112),Z3760,(R Z7051 u74 74)⟩,⟨(R u82 Z1029 82),(R u112 Z2386 112),Z5012,(R (R Z7240 u74 74) u89 89)⟩,⟨(R u96 Z1457 96),(R Z2864 u54 54),Z6064,Z7487⟩⟩,⟨⟨⟨Z263,(R (R Z7787 u54 54) u118 118),Z263,Z263⟩,Z1847,Z3326,(R Z6838 u89 89)⟩,⟨Z677,Z2167,Z3832,(R Z7126 u89 89)⟩,⟨Z1164,(R u112 Z2477 112),Z5183,(R (R (R Z7260 u54 54) u74 74) u118 118)⟩,⟨(R u32 Z1531 32),Z2946,(R (R Z6190 u74 74) u89 89),(R (R Z7635 u85 85) u89 89)⟩⟩,⟨⟨⟨(R Z348 u67 67),(R (R Z7833 u54 54) u118 118),(R Z348 u67 67),(R Z348 u67 67)⟩,Z1922,Z3439,(R Z6884 u74 74)⟩,⟨(R u48 (R u32 Z797 32) 48),(R u112 Z2269 112),Z4384,(R Z7192 u74 74)⟩,⟨(R u96 Z1229 96),(R u113 (R u82 Z2557 82) 113),Z5306,(R (R (R Z7278 u54 54) u74 74) u118 118)⟩,⟨(R u96 Z1599 96),(R (R Z3051 u115 115) u121 121),(R Z6510 u89 89),(R Z7672 u85 85)⟩⟩,⟨⟨(R u9 (R u1 Z426 1) 9),Z2016,Z3633,(R Z6985 u89 89)⟩,⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z2332,Z4803,(R Z7223 u74 74)⟩,⟨Z1375,(R u113 Z2718 113),Z5764,(R Z7435 u89 89)⟩,⟨(R u96 Z1652 96),Z3145,(R Z6737 u89 89),(R Z7702 u89 89)⟩⟩⟩,⟨⟨⟨⟨(R (R Z188 u66 66) u67 67),(R (R (R Z7726 u54 54) u89 89) u118 118),(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,(R (R (R Z1788 u3 3) u33 33) u51 51),Z3260,(R Z6822 u85 85)⟩,⟨Z628,(R u9 Z2090 9),Z3765,Z7076⟩,⟨(R (R Z1065 u5 5) u17 17),(R u112 Z2428 112),Z5068,(R (R Z7244 u74 74) u89 89)⟩,⟨Z1483,Z2891,(R Z6122 u85 85),(R Z7580 u89 89)⟩⟩,⟨⟨⟨(R Z299 u66 66),Z7802,(R Z299 u66 66),(R Z299 u66 66)⟩,Z1859,Z3337,Z6854⟩,⟨(R Z723 u74 74),Z2189,Z3860,Z7142⟩,⟨Z1192,(R u112 Z2483 112),Z5225,(R Z7265 u74 74)⟩,⟨(R u96 Z1547 96),Z2986,(R (R (R Z6216 u54 54) u74 74) u118 118),(R (R Z7640 u85 85) u89 89)⟩⟩,⟨⟨Z377,Z1951,Z3506,(R (R Z6906 u74 74) u89 89)⟩,⟨(R u112 (R u96 Z823 96) 112),(R u112 Z2279 112),Z4751,(R Z7196 u74 74)⟩,⟨(R u96 Z1238 96),Z2669,Z5537,(R (R (R Z7283 u54 54) u74 74) u118 118)⟩,⟨(R u96 Z1606 96),Z3080,Z6546,(R Z7686 u85 85)⟩⟩,⟨⟨(R u75 Z557 75),Z2026,Z3644,(R (R Z7017 u54 54) u118 118)⟩,⟨(R (R (R Z986 u67 67) u81 81) u115 115),Z2340,Z4818,(R (R (R Z7227 u74 74) u85 85) u89 89)⟩,⟨(R Z1408 u89 89),Z2787,Z5958,(R Z7441 u89 89)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z3154 u121 121),(R (R Z6753 u74 74) u89 89),(R Z7706 u89 89)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z221 65),(R Z7732 u89 89),(R u65 Z221 65),(R u65 Z221 65)⟩,(R (R Z1815 u67 67) u115 115),(R u48 (R u32 Z3280 32) 48),(R Z6829 u89 89)⟩,⟨(R u9 Z637 9),(R (R Z2135 u73 73) u121 121),Z3773,(R Z7118 u89 89)⟩,⟨Z1103,(R u112 Z2432 112),Z5104,(R Z7248 u74 74)⟩,⟨Z1502,(R u49 Z2901 49),Z6138,(R Z7586 u89 89)⟩⟩,⟨⟨⟨Z310,Z7816,Z310,Z310⟩,Z1868,Z3385,(R (R Z6858 u54 54) u118 118)⟩,⟨Z740,Z2229,Z3866,Z7157⟩,⟨(R Z1197 u85 85),(R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51),Z5265,(R Z7269 u74 74)⟩,⟨(R u96 Z1557 96),Z2999,(R Z6458 u85 85),(R (R (R Z7647 u54 54) u85 85) u118 118)⟩⟩,⟨⟨Z403,Z1972,Z3525,(R Z6910 u74 74)⟩,⟨(R u82 Z927 82),(R u112 Z2287 112),Z4760,(R Z7200 u74 74)⟩,⟨(R u9 Z1266 9),(R Z2678 u115 115),Z5712,(R Z7291 u74 74)⟩,⟨(R u32 Z1642 32),Z3105,Z6602,(R Z7690 u89 89)⟩⟩,⟨⟨(R u75 (R (R Z562 u67 67) u73 73) 75),(R u48 Z2039 48),Z3661,(R (R Z7042 u74 74) u89 89)⟩,⟨Z999,Z2345,Z4860,(R (R Z7231 u74 74) u85 85)⟩,⟨(R u32 Z1432 32),(R Z2813 u51 51),Z5990,(R (R Z7456 u54 54) u118 118)⟩,⟨Z1712,Z3181,(R Z6757 u74 74),(R Z7710 u89 89)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z233 65),(R (R Z7762 u54 54) u118 118),(R u65 Z233 65),(R u65 Z233 65)⟩,Z1822,(R u112 (R u96 Z3306 96) 112),(R Z6833 u89 89)⟩,⟨(R Z667 u73 73),Z2146,Z3821,(R Z7122 u89 89)⟩,⟨(R (R Z1145 u85 85) u118 118),(R u48 Z2471 48),Z5144,(R Z7255 u74 74)⟩,⟨(R Z1516 u85 85),(R u49 Z2908 49),Z6162,(R (R Z7625 u54 54) u118 118)⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u5 5),(R (R Z7825 u54 54) u118 118),(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,(R (R Z1896 u5 5) u33 33),Z3397,Z6867⟩,⟨Z777,Z2236,Z3880,Z7168⟩,⟨(R u32 Z1212 32),(R u113 Z2550 113),Z5269,(R (R (R Z7273 u54 54) u74 74) u118 118)⟩,⟨Z1570,Z3044,(R Z6498 u89 89),(R Z7660 u85 85)⟩⟩,⟨⟨(R u9 (R u1 Z414 1) 9),Z1990,Z3618,(R Z6935 u89 89)⟩,⟨(R u82 (R (R Z933 u66 66) u81 81) 82),Z2312,Z4774,(R Z7217 u74 74)⟩,⟨(R u82 Z1348 82),(R u49 Z2694 49),Z5744,(R Z7424 u85 85)⟩,⟨(R u96 Z1646 96),Z3118,(R Z6720 u89 89),(R Z7698 u89 89)⟩⟩,⟨⟨Z591,(R u112 Z2061 112),Z3670,(R Z7046 u74 74)⟩,⟨(R u82 Z1019 82),(R u112 Z2376 112),Z4926,(R (R Z7236 u74 74) u85 85)⟩,⟨(R u96 Z1446 96),(R Z2834 u115 115),(R (R Z6010 u54 54) u118 118),Z7478⟩,⟨Z1749,(R Z3210 u118 118),(R Z6762 u74 74),(R Z7715 u89 89)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p14483 ok14483)
