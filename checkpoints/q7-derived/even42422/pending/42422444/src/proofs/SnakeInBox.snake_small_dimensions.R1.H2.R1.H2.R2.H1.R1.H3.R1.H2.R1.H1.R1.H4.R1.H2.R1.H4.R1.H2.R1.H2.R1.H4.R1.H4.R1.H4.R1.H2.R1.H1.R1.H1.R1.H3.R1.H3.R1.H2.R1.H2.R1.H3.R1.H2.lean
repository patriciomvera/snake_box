import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1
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
private def s20503 : Store4 := (node (node (node (node (node (node (lf 1204363) (lf 9297978767246163886132) (lf 1204363) (lf 1204363)) (node (lf 12416639145) (lf 1071972168693039186) (lf 12416639145) (lf 12416639145)) (node (lf 67626072694859) (lf 97861098684442) (lf 67626072694859) (lf 67626072694859)) (lf 3359055)) (node (node (lf 1220755) (lf 9298276008120105762874) (lf 1220755) (lf 1220755)) (node (lf 1564861) (lf 91267250044936) (lf 1564861) (lf 1564861)) (node (lf 106390194915959185433296928) (lf 1125997771565334578) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 9371765723749927010320)) (node (node (lf 10551816850933027127310) (lf 141300800765960) (lf 10551816850933027127310) (lf 10551816850933027127310)) (node (lf 5436448843) (lf 801717707270930444) (lf 5436448843) (lf 5436448843)) (node (lf 68177573347380) (lf 1126010965705261130) (lf 68177573347380) (lf 68177573347380)) (lf 9371756723147742019612)) (node (node (lf 3288702993) (lf 801732003941990438) (lf 3288702993) (lf 3288702993)) (node (lf 120410953392339) (lf 891790798524825614) (lf 120410953392339) (lf 120410953392339)) (lf 115457138711701987074490430) (lf 8855256902879259574312))) (node (node (node (lf 111060205011083) (lf 9298113875234985246772) (lf 111060205011083) (lf 111060205011083)) (node (lf 8254873627) (lf 1157562559697469558) (lf 8254873627) (lf 8254873627)) (node (lf 1126021967399051466) (lf 1071965570347876378) (lf 1126021967399051466) (lf 1126021967399051466)) (lf 3457393)) (node (node (lf 117108525703317) (lf 9372081006510169096264) (lf 117108525703317) (lf 117108525703317)) (node (lf 46734412161093) (lf 137447141310472) (lf 46734412161093) (lf 46734412161093)) (node (lf 66528037642313) (lf 909835981346619460) (lf 66528037642313) (lf 66528037642313)) (lf 9150666003643397701648)) (node (node (lf 1482925) (lf 1157555955514064908) (lf 1482925) (lf 1482925)) (node (lf 61028331806795) (lf 7748542315054057996300) (lf 61028331806795) (lf 61028331806795)) (lf 136356019486902) (lf 9371864809538799108124)) (node (node (lf 3892756531) (lf 891810593559330866) (lf 3892756531) (lf 3892756531)) (node (lf 102762974726248130400518164) (lf 1125977980356427790) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 2105585) (lf 9371864816135868874792))) (node (node (node (lf 112711552966797) (lf 9150539923744552026166) (lf 112711552966797) (lf 112711552966797)) (node (lf 8389107757) (lf 801718802353078280) (lf 8389107757) (lf 8389107757)) (node (lf 14832804045) (lf 801732000116785190) (lf 14832804045) (lf 14832804045)) (lf 3383707)) (node (node (lf 100066162573458) (lf 9372026966613175435342) (lf 100066162573458) (lf 100066162573458)) (node (lf 1646665) (lf 130849669234696) (lf 1646665) (lf 1646665)) (node (lf 1957999) (lf 1126015363751493700) (lf 1957999) (lf 1957999)) (lf 9371864807339775852568)) (node (node (lf 12416524455) (lf 141296774578190) (lf 12416524455) (lf 12416524455)) (node (lf 131405532717255) (lf 7748299121773691174926) (lf 131405532717255) (lf 131405532717255)) (lf 68727731871803) (lf 8043564129339985739806)) (node (node (lf 12148170901) (lf 10805379140) (lf 12148170901) (lf 12148170901)) (node (lf 14430134471) (lf 7305712375291212873748) (lf 14430134471) (lf 14430134471)) (lf 3490073) (lf 9150404810258172526636))) (node (node (node (lf 927828394321764490) (lf 9150503897146556252218) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 4228309039) (lf 1071938082556772360) (lf 4228309039) (lf 4228309039)) (node (lf 4649007398023202455582) (lf 909818391979180070) (lf 4649007398023202455582) (lf 4649007398023202455582)) (lf 7526983229984559317008)) (node (node (lf 31887850700827) (lf 9372081028500401651824) (lf 31887850700827) (lf 31887850700827)) (node (lf 1663051) (lf 76970377560076) (lf 1663051) (lf 1663051)) (node (lf 1144046262788145326) (lf 9076743949046417866822) (lf 1144046262788145326) (lf 1144046262788145326)) (lf 9297870667660967264284)) (node (node (lf 4228243495) (lf 17247535130) (lf 4228243495) (lf 4228243495)) (node (lf 14027448525) (lf 7305712371992677990414) (lf 14027448525) (lf 14027448525)) (lf 8389566557) (lf 9371783745845017919518)) (node (node (lf 12282388647) (lf 1157555959406379078) (lf 12282388647) (lf 12282388647)) (node (lf 16711885015) (lf 891794097865015316) (lf 16711885015) (lf 16711885015)) (lf 3424565) (lf 8855401020266358947884)))) (node (node (node (node (lf 581641) (lf 9297996781644673400884) (lf 581641) (lf 581641)) (node (lf 12416524441) (lf 130852689133672) (lf 12416524441) (lf 12416524441)) (node (lf 104576584825608357357961242) (lf 97864319909914) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3424597)) (node (node (lf 1728659) (lf 9150512912042392404040) (lf 1728659) (lf 1728659)) (node (lf 2105535) (lf 909824986230177800) (lf 2105535) (lf 2105535)) (node (lf 2105567) (lf 8781541989675883348018) (lf 2105567) (lf 2105567)) (lf 8043618164838932889616)) (node (node (lf 1318945) (lf 141303216979976) (lf 1318945) (lf 1318945)) (node (lf 5167996941) (lf 945832893065232396) (lf 5167996941) (lf 5167996941)) (node (lf 66528440148023) (lf 1108000964973854802) (lf 66528440148023) (lf 66528440148023)) (lf 7600896313666168111132)) (node (node (lf 11879702701) (lf 909818394999078950) (lf 11879702701) (lf 11879702701)) (node (lf 119861130453138) (lf 9224263827654508593166) (lf 119861130453138) (lf 119861130453138)) (lf 140204578824383) (lf 8043618178033072422952))) (node (node (node (lf 42334217707533) (lf 9372026952319524274228) (lf 42334217707533) (lf 42334217707533)) (node (lf 104466222637234) (lf 747674506507681800) (lf 104466222637234) (lf 104466222637234)) (node (lf 8389369947) (lf 111057654333466) (lf 8389369947) (lf 8389369947)) (lf 3424633)) (node (node (lf 954848893111279762) (lf 9371900864724097204300) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 5637767237) (lf 1107994367903711240) (lf 5637767237) (lf 5637767237)) (node (lf 65978214719560) (lf 108859436351556) (lf 65978214719560) (lf 65978214719560)) (lf 5829873772398985314328)) (node (node (lf 3691372583) (lf 747686058359308302) (lf 3691372583) (lf 3691372583)) (node (lf 43435743043599) (lf 8781596011980690964492) (lf 43435743043599) (lf 43435743043599)) (lf 66528440393833) (lf 8855419025868775440412)) (node (node (lf 100067639189650) (lf 1157555958064201778) (lf 100067639189650) (lf 100067639189650)) (node (lf 990910679573217428) (lf 891794094777647124) (lf 990910679573217428) (lf 990910679573217428)) (lf 3514795) (lf 8855401018067335692328))) (node (node (node (lf 918828892453707914) (lf 9150666024534118629430) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 12685107357) (lf 945833992576417800) (lf 12685107357) (lf 12685107357)) (node (lf 16980353181) (lf 945847186716393510) (lf 16980353181) (lf 16980353181)) (lf 3539327)) (node (node (lf 117659959279762) (lf 9298239993616737894484) (lf 117659959279762) (lf 117659959279762)) (node (lf 57729259986953) (lf 7305550241306580729868) (lf 57729259986953) (lf 57729259986953)) (node (lf 69826438094895) (lf 137447141605444) (lf 69826438094895) (lf 69826438094895)) (lf 6346391615862070296604)) (node (node (lf 376876) (lf 81368424128532) (lf 376876) (lf 376876)) (node (lf 131405532684431) (lf 891790796242763790) (lf 131405532684431) (lf 131405532684431)) (lf 68177976049722) (lf 9297969747952281223198)) (node (node (lf 31339772796967) (lf 10805477444) (lf 31339772796967) (lf 31339772796967)) (node (lf 9076798002144061571270) (lf 8781451901190661357588) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3440925) (lf 8043618180232095678508))) (node (node (node (lf 9346855575561) (lf 9371873833230728282170) (lf 9346855575561) (lf 9346855575561)) (node (lf 8523341855) (lf 108856348983304) (lf 8523341855) (lf 8523341855)) (node (lf 14967070879) (lf 9224317884044176670758) (lf 14967070879) (lf 14967070879)) (lf 9297870661063897497616)) (node (node (lf 15944730714125) (lf 17247928353) (lf 15944730714125) (lf 15944730714125)) (node (lf 6040420427) (lf 76973598785548) (lf 6040420427) (lf 6040420427)) (node (lf 7584161841) (lf 1107994367903989830) (lf 7584161841) (lf 7584161841)) (lf 8043537106642709839900)) (node (node (lf 7449468943) (lf 141300532297754) (lf 7449468943) (lf 7449468943)) (node (lf 16174948557) (lf 8781451897892126474254) (lf 16174948557) (lf 16174948557)) (lf 140754468946108) (lf 9371864810638310735902)) (node (node (lf 16577388711) (lf 1157560357452955718) (lf 16577388711) (lf 16577388711)) (node (lf 14564368537) (lf 909808496374530068) (lf 14564368537) (lf 14564368537)) (lf 3522871) (lf 9298276000423524368428)))) (node (node (node (node (lf 1677860873) (lf 9150503893848021368884) (lf 1677860873) (lf 1677860873)) (node (lf 4094124059) (lf 137449758998632) (lf 4094124059) (lf 4094124059)) (node (lf 138003542139083) (lf 6979878938) (lf 138003542139083) (lf 138003542139083)) (lf 3375457)) (node (node (lf 46731190542357) (lf 9150539933640156676168) (lf 46731190542357) (lf 46731190542357)) (node (lf 2105533) (lf 1107983372787269640) (lf 2105533) (lf 2105533)) (node (lf 2105565) (lf 7748542335944778924082) (lf 2105565) (lf 2105565)) (lf 9371783738148436525072)) (node (node (lf 270353) (lf 141303753916424) (lf 270353) (lf 270353)) (node (lf 121509793849485) (lf 1107962482066489356) (lf 121509793849485) (lf 121509793849485)) (lf 65978684325942) (lf 9150422815860589019164)) (node (node (lf 16174686381) (lf 1157555957258895398) (lf 16174686381) (lf 16174686381)) (node (lf 64327672045651) (lf 945833994053369870) (lf 64327672045651) (lf 64327672045651)) (lf 2105473) (lf 7822320299542938452008))) (node (node (node (lf 95117487743115) (lf 8855274924974350483510) (lf 95117487743115) (lf 95117487743115)) (node (lf 137451571470514) (lf 909804095508938760) (lf 137451571470514) (lf 137451571470514)) (node (lf 6241820701) (lf 115456506216474) (lf 6241820701) (lf 6241820701)) (lf 3375485)) (node (node (lf 12282175635) (lf 9372026965513663807564) (lf 12282175635) (lf 12282175635)) (node (lf 5839069255) (lf 111058459639816) (lf 5839069255) (lf 5839069255)) (node (lf 8389533773) (lf 1071967769371164740) (lf 8389533773) (lf 8389533773)) (lf 7822131139562495524888)) (node (node (lf 12215189671) (lf 1157533965415399438) (lf 12215189671) (lf 12215189671)) (node (lf 100949364644900102929465414) (lf 76973599424524) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 113643749955258445145505848) (lf 9372026939125384740892)) (node (node (lf 64325255864371) (lf 108862456250436) (lf 64325255864371) (lf 64325255864371)) (node (lf 65427317907539) (lf 1071938082556821524) (lf 65427317907539) (lf 65427317907539)) (lf 3408145) (lf 9372062974519473537064))) (node (node (node (lf 3154255887) (lf 9372080996614564446262) (lf 3154255887) (lf 3154255887)) (node (lf 16980091061) (lf 1125977980355592200) (lf 16980091061) (lf 16980091061)) (node (lf 8523604059) (lf 7453376409769309945894) (lf 8523604059) (lf 8523604059)) (lf 7379400270195359711248)) (node (node (lf 10330573028833030774792) (lf 8855419057754612645974) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 57729259970569) (lf 666609715228344332) (lf 57729259970569) (lf 57729259970569)) (node (lf 69276682272814) (lf 1126035154961088580) (lf 69276682272814) (lf 69276682272814)) (lf 7379409283991684235292)) (node (node (lf 401453) (lf 141297177133076) (lf 401453) (lf 401453)) (node (lf 8781650092566125265038) (lf 747675608032788494) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 139654890217690) (lf 9297978755151535980574)) (node (node (lf 65425170161715) (lf 141304022384708) (lf 65425170161715) (lf 65425170161715)) (node (lf 5973401625) (lf 945837291111743508) (lf 5973401625) (lf 5973401625)) (lf 3359007) (lf 7527172396562072010796))) (node (node (node (lf 82209907429036952849072140) (lf 8855401027962940342330) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 17114325175) (lf 7784841224) (lf 17114325175) (lf 17114325175)) (node (lf 17114587343) (lf 1125991174495961126) (lf 17114587343) (lf 17114587343)) (lf 9150359758868735950864)) (node (node (lf 103914386137229) (lf 88520618311688) (lf 103914386137229) (lf 103914386137229)) (node (lf 120410282221707) (lf 7305658327697637818380) (lf 120410282221707) (lf 120410282221707)) (node (lf 140753663295664) (lf 1126008766682005574) (lf 140753663295664) (lf 140753663295664)) (lf 7527046286976412385308)) (node (node (lf 131403384938639) (lf 17247830042) (lf 131403384938639) (lf 131403384938639)) (node (lf 16174948497) (lf 945833992576860174) (lf 16174948497) (lf 16174948497)) (lf 69827243729007) (lf 9150566932148176764958)) (node (node (lf 3825655833) (lf 141300801011786) (lf 3825655833) (lf 3825655833)) (node (lf 1794139) (lf 81371645935636) (lf 1794139) (lf 1794139)) (lf 3375425) (lf 8855274920576303972398)))) (node (node (node (node (lf 40134926082057) (lf 8855364995867386429492) (lf 40134926082057) (lf 40134926082057)) (node (lf 8254906427) (lf 1126030759531855982) (lf 8254906427) (lf 8254906427)) (node (lf 138003407855819) (lf 137447141310490) (lf 138003407855819) (lf 138003407855819)) (lf 3490145)) (node (node (lf 46182978256917) (lf 9298239987019668127816) (lf 46182978256917) (lf 46182978256917)) (node (lf 1450145) (lf 6979878920) (lf 1450145) (lf 1450145)) (node (lf 1777825) (lf 945853785262669874) (lf 1777825) (lf 1777825)) (lf 9371864802941729341456)) (node (node (lf 1319057) (lf 1157533965281181708) (lf 1319057) (lf 1319057)) (node (lf 990906280989769868) (lf 891789699013197836) (lf 990906280989769868) (lf 990906280989769868)) (lf 136905775308983) (lf 8043681221830785957916)) (node (node (lf 1466419) (lf 97861098684449) (lf 1466419) (lf 1466419)) (node (lf 48933972254741) (lf 9224317870850037137422) (lf 48933972254741) (lf 48933972254741)) (lf 1056881) (lf 9371846801737359360040))) (node (node (node (lf 112711552835723) (lf 9150503894947532996662) (lf 112711552835723) (lf 112711552835723)) (node (lf 4094124077) (lf 1125976880843948040) (lf 4094124077) (lf 4094124077)) (node (lf 14832853205) (lf 7785480218) (lf 14832853205) (lf 14832853205)) (lf 3473789)) (node (node (lf 14429905049) (lf 9150539936938691559502) (lf 14429905049) (lf 14429905049)) (node (lf 117661570236615) (lf 1071972167417741320) (lf 117661570236615) (lf 117661570236615)) (node (lf 8322416716) (lf 115455700910148) (lf 8322416716) (lf 8322416716)) (lf 9371765728147973521432)) (node (node (lf 57728185999369) (lf 1157540562485264398) (lf 57728185999369) (lf 57728185999369)) (node (lf 131405666967755) (lf 666610811921399822) (lf 131405666967755) (lf 131405666967755)) (lf 140754200232120) (lf 6862963501421172195358)) (node (node (lf 11363716799950966136852) (lf 115454224400417) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 14564384979) (lf 7453232284685629177876) (lf 14564384979) (lf 14564384979)) (lf 3522833) (lf 7822230229749414133804))) (node (node (node (lf 43433863667727) (lf 9298059835337991585850) (lf 43433863667727) (lf 43433863667727)) (node (lf 4228341815) (lf 891794094777597960) (lf 4228341815) (lf 4228341815)) (node (lf 6376054815) (lf 891803993469665318) (lf 6376054815) (lf 6376054815)) (lf 6346391609265000529936)) (node (node (lf 32437673631771) (lf 9372026973210245202010) (lf 32437673631771) (lf 32437673631771)) (node (lf 13960290502) (lf 666609718449569804) (lf 13960290502) (lf 13960290502)) (node (lf 140203773255855) (lf 9224281872839343685702) (lf 140203773255855) (lf 140203773255855)) (lf 7895918118056491204636)) (node (node (lf 103365905588364) (lf 97867339808794) (lf 103365905588364) (lf 103365905588364)) (node (lf 7583965263) (lf 747675610448707598) (lf 7583965263) (lf 7583965263)) (lf 139654822838458) (lf 8043618172535514284062)) (node (node (lf 11437512784544570728486) (lf 945864782056669254) (lf 11437512784544570728486) (lf 11437512784544570728486)) (node (lf 5973286937) (lf 1125981278890917908) (lf 5973286937) (lf 5973286937)) (lf 3424553) (lf 9298077842039919706156))) (node (node (node (lf 792721505079378060) (lf 9371927876426256826426) (lf 792721505079378060) (lf 792721505079378060)) (node (lf 516153) (lf 891803990382395400) (lf 516153) (lf 516153)) (node (lf 778329) (lf 97863514751026) (lf 778329) (lf 778329)) (lf 8855247882485865283600)) (node (node (lf 990895282853224588) (lf 10805084168) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 113263389532298) (lf 801717704049704972) (lf 113263389532298) (lf 113263389532298)) (node (lf 68727329169461) (lf 9076743951245441122378) (lf 68727329169461) (lf 68727329169461)) (lf 8043564128240474112028)) (node (node (lf 1450033) (lf 17247928346) (lf 1450033) (lf 1450033)) (node (lf 49483795300435) (lf 1107963581578117134) (lf 49483795300435) (lf 49483795300435)) (lf 69826975227999) (lf 9372026940224896368670)) (node (node (lf 3825541145) (lf 1157562556744679498) (lf 3825541145) (lf 3825541145)) (node (lf 52232909905995) (lf 891803990382395418) (lf 52232909905995) (lf 52232909905995)) (lf 3506497) (lf 8855337970971087274030))))) (node (node (node (node (node (lf 1196170) (lf 9371765743541136310324) (lf 1196170) (lf 1196170)) (node (lf 12416639129) (lf 1157555960211685458) (lf 12416639129) (lf 12416639129)) (node (lf 50033349713947) (lf 891810587452260378) (lf 50033349713947) (lf 50033349713947)) (lf 3457359)) (node (node (lf 12013707411) (lf 8855355999663247949896) (lf 12013707411) (lf 12013707411)) (node (lf 1564857) (lf 1125991174495322120) (lf 1564857) (lf 1564857)) (node (lf 1827037) (lf 7453376416366379712562) (lf 1827037) (lf 1827037)) (lf 7379535378184181071888)) (node (node (lf 10551960982613844549658) (lf 115459526115336) (lf 10551960982613844549658) (lf 10551960982613844549658)) (node (lf 5167996997) (lf 9224173754562449391628) (lf 5167996997) (lf 5167996997)) (node (lf 2023543) (lf 1071972167417921618) (lf 2023543) (lf 2023543)) (lf 6863008536317934354460)) (node (node (lf 7583703085) (lf 91264028819489) (lf 7583703085) (lf 7583703085)) (node (lf 119861130461395) (lf 8781541969884674048014) (lf 119861130461395) (lf 119861130461395)) (lf 140204578889967) (lf 9150404808059149271080))) (node (node (node (lf 1155085) (lf 9298122882434240004148) (lf 1155085) (lf 1155085)) (node (lf 94905178124558541550665754) (lf 639588113840177160) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1810525) (lf 108859436351514) (lf 1810525) (lf 1810525)) (lf 3482023)) (node (node (lf 117110136316053) (lf 8855365009061525962828) (lf 117110136316053) (lf 117110136316053)) (node (lf 46184589230149) (lf 909835981346619400) (lf 46184589230149) (lf 46184589230149)) (node (lf 66528037642281) (lf 945864778902454340) (lf 66528037642281) (lf 66528037642281)) (lf 9372026932528314974224)) (node (node (lf 12081004712) (lf 725160913396727822) (lf 12081004712) (lf 12081004712)) (node (lf 44535523139599) (lf 909804097522712588) (lf 44535523139599) (lf 44535523139599)) (lf 1144050661371592886) (lf 8043708243428550230044)) (node (node (lf 102816619602099) (lf 1157533967831318578) (lf 102816619602099) (lf 102816619602099)) (node (lf 121510330785941) (lf 747678904554307604) (lf 121510330785941) (lf 121510330785941)) (lf 3416479) (lf 8855364989270316662824))) (node (node (node (lf 774704907479523466) (lf 9298113876334496874550) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 8389107741) (lf 78069889089544) (lf 8389107741) (lf 8389107741)) (node (lf 16980353237) (lf 9076599816266155704358) (lf 16980353237) (lf 16980353237)) (lf 3408255)) (node (node (lf 117658348617874) (lf 9298276019115222040654) (lf 117658348617874) (lf 117658348617874)) (node (lf 48933166964805) (lf 137447141703688) (lf 48933166964805) (lf 48933166964805)) (node (lf 69826572574799) (lf 130849266532420) (lf 69826572574799) (lf 69826572574799)) (lf 9372026936926361485336)) (node (node (lf 101166882300070) (lf 1157562552718147598) (lf 101166882300070) (lf 101166882300070)) (node (lf 113813078204559) (lf 666610817961197582) (lf 113813078204559) (lf 113813078204559)) (lf 69827243499579) (lf 7822230222052832739358)) (node (node (lf 12685058197) (lf 17247830084) (lf 12685058197) (lf 12685058197)) (node (lf 16577650899) (lf 7453286327881157722132) (lf 16577650899) (lf 16577650899)) (lf 3522841) (lf 9371765739143089799212))) (node (node (node (lf 927837190414786698) (lf 9298077849736501100602) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 4228309023) (lf 81371645247496) (lf 4228309023) (lf 4228309023)) (node (lf 14967070935) (lf 945847188192903206) (lf 14967070935) (lf 14967070935)) (lf 7600770206279531741200)) (node (node (lf 49481915793435) (lf 9372081032898448162936) (lf 49481915793435) (lf 49481915793435)) (node (lf 50033081294923) (lf 891789696731136012) (lf 50033081294923) (lf 50033081294923)) (node (lf 139654017433774) (lf 9224317901636362715206) (lf 139654017433774) (lf 139654017433774)) (lf 9371657643955939688476)) (node (node (lf 3154436111) (lf 108856349040666) (lf 3154436111) (lf 3154436111)) (node (lf 14027448521) (lf 7453286324582622838798) (lf 14027448521) (lf 14027448521)) (lf 8389566525) (lf 7600959365160463040542)) (node (node (lf 135801968418983) (lf 108859436351521) (lf 135801968418983) (lf 135801968418983)) (node (lf 14564384921) (lf 9224263830953043476500) (lf 14564384921) (lf 14564384921)) (lf 3506485) (lf 9150548925446248644652)))) (node (node (node (node (lf 319503) (lf 8855337974269622157364) (lf 319503) (lf 319503)) (node (lf 16711622825) (lf 141303216980072) (lf 16711622825) (lf 16711622825)) (node (lf 104576584825608357357895706) (lf 108856349327386) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3359063)) (node (node (lf 14161436819) (lf 9371873840927309676616) (lf 14161436819) (lf 14161436819)) (node (lf 1548473) (lf 945853783786012680) (lf 1548473) (lf 1548473)) (node (lf 1826977) (lf 891810590539431986) (lf 1826977) (lf 1826977)) (lf 8855274904083629555728)) (node (node (lf 270367) (lf 10805477384) (lf 270367) (lf 270367)) (node (lf 5436448837) (lf 76972793823244) (lf 5436448837) (lf 5436448837)) (lf 69826975031351) (lf 7896044218846057807900)) (node (node (lf 11879702697) (lf 1157536166049300518) (lf 11879702697) (lf 11879702697)) (node (lf 1744981) (lf 7748542316153569624078) (lf 1744981) (lf 1744981)) (lf 9445881521099733975230) (lf 8855274917277769089064))) (node (node (node (lf 42334217805837) (lf 9298276004821570879540) (lf 42334217805837) (lf 42334217805837)) (node (lf 1126004373065261234) (lf 801717702841434120) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 6241869853) (lf 111058459639834) (lf 6241869853) (lf 6241869853)) (lf 3449251)) (node (node (lf 954862087250813074) (lf 8855401037858544992332) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 1630279) (lf 1126008766681628680) (lf 1630279) (lf 1630279)) (node (lf 65978214719528) (lf 1107994367903711300) (lf 65978214719528) (lf 65978214719528)) (lf 6862891440528599253016)) (node (node (lf 29689901285415) (lf 1157516373229092878) (lf 29689901285415) (lf 29689901285415)) (node (lf 61029271330891) (lf 945832895347048460) (lf 61029271330891) (lf 61029271330891)) (lf 66528440295513) (lf 9150566931048665137180)) (node (node (lf 102266662445202) (lf 1157560356110778418) (lf 102266662445202) (lf 102266662445202)) (node (lf 120960776315028) (lf 909808493555564564) (lf 120960776315028) (lf 120960776315028)) (lf 3547567) (lf 9150548923247225389096))) (node (node (node (lf 918828892453732493) (lf 9372026953419035902006) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 16980091067) (lf 78072305008648) (lf 16980091067) (lf 16980091067)) (node (lf 1826911) (lf 91266444984358) (lf 1826911) (lf 1826911)) (lf 9297843639466133225488)) (node (node (lf 48932092846101) (lf 9372026969911710318676) (lf 48932092846101) (lf 48932092846101)) (node (lf 44535120437257) (lf 7748272099076415275020) (lf 44535120437257) (lf 44535120437257)) (node (lf 69276749652046) (lf 130849669234756) (lf 69276749652046) (lf 69276749652046)) (lf 6420178592157042720796)) (node (node (lf 475180) (lf 141297176838164) (lf 475180) (lf 475180)) (node (lf 8781650092566125297862) (lf 945833992576516110) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 69277487677498) (lf 7527091324072197799966)) (node (node (lf 65424767508531) (lf 17247928388) (lf 65424767508531) (lf 65424767508531)) (node (lf 1777753) (lf 801722105317441556) (lf 1777753) (lf 1777753)) (lf 3473693) (lf 8855274919476792344620))) (node (node (node (lf 26939175854093) (lf 8855392020763685584954) (lf 26939175854093) (lf 26939175854093)) (node (lf 12819325111) (lf 111055640674312) (lf 12819325111) (lf 12819325111)) (node (lf 14967038159) (lf 1071947978162110502) (lf 14967038159) (lf 14967038159)) (lf 6715389541134645952528)) (node (node (lf 85837127663781805736280084) (lf 88520081375240) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 6040436811) (lf 1125976880844062732) (lf 6040436811) (lf 6040436811)) (node (lf 111225898279995991730552880) (lf 9076870049835984470086) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (lf 6715389547731715719196)) (node (node (lf 131403519221927) (lf 111061479538714) (lf 131403519221927) (lf 131403519221927)) (node (lf 14027432081) (lf 801718806782558222) (lf 14027432081) (lf 14027432081)) (lf 1153060609606779068) (lf 8043708244528061857822)) (node (node (lf 9076653869361651925158) (lf 1126008769299300422) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 16711885001) (lf 945837292588253204) (lf 16711885001) (lf 16711885001)) (lf 3359035) (lf 9372080991117006307372)))) (node (node (node (node (lf 4899086345) (lf 9298077846437966217268) (lf 4899086345) (lf 4899086345)) (node (lf 67624059232283) (lf 141304022384744) (lf 67624059232283) (lf 67624059232283)) (node (lf 122610245066955) (lf 130849266237466) (lf 122610245066955) (lf 122610245066955)) (lf 3408225)) (node (node (lf 46732801155093) (lf 9298113886230101524552) (lf 46732801155093) (lf 46732801155093)) (node (lf 1515697) (lf 108856349327368) (lf 1515697) (lf 1515697)) (node (lf 1810593) (lf 909824988243640370) (lf 1810593) (lf 1810593)) (lf 7527172381168909221904)) (node (node (lf 1319071) (lf 88520081489932) (lf 1319071) (lf 1319071)) (node (lf 120960239378634) (lf 1125976880844406796) (lf 120960239378634) (lf 120960239378634)) (lf 69277219209270) (lf 9297996768450533867548)) (node (node (lf 11879653521) (lf 91270270582822) (lf 11879653521) (lf 11879653521)) (node (lf 64327135158341) (lf 8781596013080202592270) (lf 64327135158341) (lf 64327135158341)) (lf 1056895) (lf 7896107275837910876200))) (node (node (node (lf 112709673787531) (lf 8855337975369133785142) (lf 112709673787531) (lf 112709673787531)) (node (lf 137451705688242) (lf 945832893064773640) (lf 137451705688242) (lf 137451705688242)) (node (lf 8389369933) (lf 1108000964973576218) (lf 8389369933) (lf 8389369933)) (lf 3391869)) (node (node (lf 14429659283) (lf 9298276018015710412876) (lf 14429659283) (lf 14429659283)) (node (lf 5839118407) (lf 1107996566926999560) (lf 5839118407) (lf 5839118407)) (node (lf 8389533741) (lf 111058459639876) (lf 8389533741) (lf 8389533741)) (lf 8043492068447412797464)) (node (node (lf 12215238823) (lf 909815644944941070) (lf 12215238823) (lf 12215238823)) (node (lf 100948774286038799349235726) (lf 1125976880844701708) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 113643749955257345633878072) (lf 9372080982320913285148)) (node (node (lf 64325524299827) (lf 108860308766788) (lf 64325524299827) (lf 64325524299827)) (node (lf 65426781003847) (lf 81371645296660) (lf 65426781003847) (lf 65426781003847)) (lf 3440913) (lf 9372080988917983051816))) (node (node (node (lf 25840603766799) (lf 7527172404258653405242) (lf 25840603766799) (lf 25840603766799)) (node (lf 12684992669) (lf 81365605449736) (lf 12684992669) (lf 12684992669)) (node (lf 6376087583) (lf 7748524314949199642662) (lf 6376087583) (lf 6376087583)) (lf 7822122127965194256400)) (node (node (lf 84628054252200188107194376) (lf 9150666042126304673878) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 99135164195684672269221896) (lf 7748299120674179547148) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 140203907735759) (lf 7748542346939895201862) (lf 140203907735759) (lf 140203907735759)) (lf 7526983236581629083676)) (node (node (lf 499757) (lf 141297177231380) (lf 499757) (lf 499757)) (node (lf 1712209) (lf 7305658328797149446158) (lf 1712209) (lf 1712209)) (lf 139654890217658) (lf 9371765731446508404766)) (node (node (lf 65424633258023) (lf 1157536168196784198) (lf 65424633258023) (lf 65424633258023)) (node (lf 5973385289) (lf 81370840334356) (lf 5973385289) (lf 5973385289)) (lf 3408159) (lf 7896107278036934131756))) (node (node (node (lf 82209907429036952849072136) (lf 8855419042361449857082) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 12819226783) (lf 135247849275400) (lf 12819226783) (lf 12819226783)) (node (lf 14966972575) (lf 891810587452407858) (lf 14966972575) (lf 14966972575)) (lf 9297933711458680799248)) (node (node (lf 121508719730837) (lf 141297176444936) (lf 121508719730837) (lf 121508719730837)) (node (lf 120410416439435) (lf 7748380185467472363532) (lf 120410416439435) (lf 120410416439435)) (node (lf 68727597867093) (lf 945866979402203210) (lf 68727597867093) (lf 68727597867093)) (lf 8043555121041219354652)) (node (node (lf 855780697969049742) (lf 141303216979994) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 8855378520966094717072) (lf 78072305451022) (lf 8855378520966094717072) (lf 8855378520966094717072)) (lf 69827243728959) (lf 9298140884738121613342)) (node (node (lf 8120639543) (lf 1157555959674814538) (lf 8120639543) (lf 8120639543)) (node (lf 51133398278219) (lf 1071938082960162836) (lf 51133398278219) (lf 51133398278219)) (lf 3408193) (lf 9297996778346138517550)))) (node (node (node (node (lf 9597722763) (lf 9150512901047276126260) (lf 9597722763) (lf 9597722763)) (node (lf 67624193450011) (lf 1157562559160598638) (lf 67624193450011) (lf 67624193450011)) (node (lf 9224371956933029675210) (lf 909835981346619418) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3514795)) (node (node (lf 86321931657363) (lf 9372026963314640552008) (lf 86321931657363) (lf 86321931657363)) (node (lf 2105521) (lf 130849266237448) (lf 2105521) (lf 2105521)) (node (lf 2105553) (lf 8781596032871411892274) (lf 2105553) (lf 2105553)) (lf 9150539902853831098384)) (node (node (lf 12148121769) (lf 945844441829752844) (lf 12148121769) (lf 12148121769)) (node (lf 120960038027404) (lf 8781541968785162420236) (lf 120960038027404) (lf 120960038027404)) (lf 140204310192311) (lf 7822338307344378200092)) (node (node (lf 32439284441139) (lf 97867339956274) (lf 32439284441139) (lf 32439284441139)) (node (lf 64327672045637) (lf 1071934784022577166) (lf 64327672045637) (lf 64327672045637)) (lf 2105599) (lf 8855355982071061905448))) (node (node (node (lf 95118293082253) (lf 9371864823832450269238) (lf 95118293082253) (lf 95118293082253)) (node (lf 4094124061) (lf 666610811518697480) (lf 4094124061) (lf 4094124061)) (node (lf 14832853197) (lf 130849669234714) (lf 14832853197) (lf 14832853197)) (lf 3506557)) (node (node (lf 12282224787) (lf 9298113889528636407886) (lf 12282224787) (lf 12282224787)) (node (lf 13826064583) (lf 115456506216456) (lf 13826064583) (lf 13826064583)) (node (lf 8322416684) (lf 1071972167417741380) (lf 8322416684) (lf 8322416684)) (lf 7822257240352062128152)) (node (node (lf 10920724719606218145800) (lf 141296774479886) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 131405666967751) (lf 6567707501054132387854) (lf 131405666967751) (lf 131405666967751)) (lf 2056315) (lf 7527046288075924013086)) (node (node (lf 12416622771) (lf 115459526115396) (lf 12416622771) (lf 12416622771)) (node (lf 14564384967) (lf 7748380189865518874644) (lf 14564384967) (lf 14564384967)) (lf 3408153) (lf 9150395803058917769260))) (node (node (node (lf 113811198713999) (lf 7600977394952135344186) (lf 113811198713999) (lf 113811198713999)) (node (lf 4228341807) (lf 909808493555515400) (lf 4228341807) (lf 4228341807)) (node (lf 8523604047) (lf 9224263840848648126502) (lf 8523604047) (lf 8523604047)) (lf 6715326490739862650896)) (node (node (lf 50029859676187) (lf 9372081016405773746266) (lf 50029859676187) (lf 50029859676187)) (node (lf 14497161414) (lf 9224038646573628030988) (lf 14497161414) (lf 14497161414)) (node (lf 139654084813006) (lf 945864780378947654) (lf 139654084813006) (lf 139654084813006)) (lf 8043492070646436053020)) (node (node (lf 1433647) (lf 141299189956634) (lf 1433647) (lf 1433647)) (node (lf 5436465169) (lf 747675611254013966) (lf 5436465169) (lf 5436465169)) (lf 2072701) (lf 8855274911780210950174)) (node (node (lf 12416639143) (lf 1157540566243360838) (lf 12416639143) (lf 12416639143)) (node (lf 8120901657) (lf 7453376399873705295892) (lf 8120901657) (lf 8120901657)) (lf 3457321) (lf 9371864818334892130348))) (node (node (node (lf 7674638256168252850316) (lf 9150666026733141884986) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 516145) (lf 909818389160312840) (lf 516145) (lf 516145)) (node (lf 778321) (lf 1071954575231582258) (lf 778321) (lf 778321)) (lf 9297969740255699828752)) (node (node (lf 34636696870927) (lf 17247535112) (lf 34636696870927) (lf 34636696870927)) (node (lf 119860459298954) (lf 7305712370893166362636) (lf 119860459298954) (lf 119860459298954)) (node (lf 68177774944340) (lf 9224317903835385970762) (lf 68177774944340) (lf 68177774944340)) (lf 6862999529118679597084)) (node (node (lf 3288719405) (lf 141303753916442) (lf 3288719405) (lf 3288719405)) (node (lf 5772050515) (lf 1125977980356034574) (lf 5772050515) (lf 5772050515)) (lf 69826975227967) (lf 9298275992726942973982)) (node (node (lf 8120639529) (lf 115459526295634) (lf 8120639529) (lf 8120639529)) (node (lf 67626341195859) (lf 91266444738586) (lf 67626341195859) (lf 67626341195859)) (lf 3522881) (lf 9150485876150976970798))))) (node (node (node (node (node (lf 122889) (lf 8043618184630142189620) (lf 122889) (lf 122889)) (node (lf 12416622761) (lf 141301337981010) (lf 12416622761) (lf 12416622761)) (node (lf 67626072694811) (lf 945853783786012698) (lf 67626072694811) (lf 67626072694811)) (lf 3490127)) (node (node (lf 14161191059) (lf 9298077857433082495048) (lf 14161191059) (lf 14161191059)) (node (lf 1564849) (lf 97861098684424) (lf 1564849) (lf 1564849)) (node (lf 1827033) (lf 7748524321546269409330) (lf 1827033) (lf 1827033)) (lf 7600896307069098344464)) (node (node (lf 10551960982613844549646) (lf 10805379080) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 42336231399437) (lf 891789696731480076) (lf 42336231399437) (lf 42336231399437)) (node (lf 69827109511255) (lf 115456506396754) (lf 69827109511255) (lf 69827109511255)) (lf 9371765730346996776988)) (node (node (lf 3288670225) (lf 891803996489564198) (lf 3288670225) (lf 3288670225)) (node (lf 117661972979858) (lf 891790799330131982) (lf 117661972979858) (lf 117661972979858)) (lf 140204578889951) (lf 9371765736944066543656))) (node (node (node (lf 24740957921293) (lf 9150666023434607001652) (lf 24740957921293) (lf 24740957921293)) (node (lf 138001394393267) (lf 666609712007053320) (lf 138001394393267) (lf 138001394393267)) (node (lf 6241869909) (lf 1126008766681628698) (lf 6241869909) (lf 6241869909)) (lf 3506545)) (node (node (lf 117110136348821) (lf 8855392030659290234956) (lf 117110136348821) (lf 117110136348821)) (node (lf 5100863557) (lf 945864778902454280) (lf 5100863557) (lf 5100863557)) (node (lf 62129453998121) (lf 108858631045188) (lf 62129453998121) (lf 62129453998121)) (lf 9298275985030361579536)) (node (node (lf 1368103) (lf 88520215707662) (lf 1368103) (lf 1368103)) (node (lf 52232104534087) (lf 909804098328018956) (lf 52232104534087) (lf 52232104534087)) (lf 139654554370230) (lf 8043735265026314502172)) (node (node (lf 100617462112403) (lf 945853783786012705) (lf 100617462112403) (lf 100617462112403)) (node (lf 120960776315090) (lf 801722100888059924) (lf 120960776315090) (lf 120960776315090)) (lf 3449251) (lf 9150512894450206359592))) (node (node (node (lf 918820095555379338) (lf 9371900852629469298742) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 12685107381) (lf 891790796242665480) (lf 12685107381) (lf 12685107381)) (node (lf 14832803997) (lf 891803990382641190) (lf 14832803997) (lf 14832803997)) (lf 3441023)) (node (node (lf 117659959230610) (lf 9372081009808703979598) (lf 117659959230610) (lf 117659959230610)) (node (lf 57729259987013) (lf 6124958620587021942796) (lf 57729259987013) (lf 57729259987013)) (node (lf 69826572574767) (lf 7785480260) (lf 69826572574767) (lf 69826572574767)) (lf 9372080980121890029592)) (node (node (lf 3959808045) (lf 88520618360852) (lf 3959808045) (lf 3959808045)) (node (lf 131406606491851) (lf 9224038647673139658766) (lf 131406606491851) (lf 131406606491851)) (lf 69277555056730) (lf 8043591150937750011934)) (node (node (lf 846777897163571348) (lf 130852689133636) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 14967038151) (lf 7748434233061047418900) (lf 14967038151) (lf 14967038151)) (lf 3375389) (lf 7527109346167288709164))) (node (node (node (lf 927837191354318991) (lf 8855364999165921312826) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 4228243487) (lf 97859890528264) (lf 4228243487) (lf 4228243487)) (node (lf 14967070927) (lf 8781596026274342125606) (lf 14967070927) (lf 14967070927)) (lf 8043492064049366286352)) (node (node (lf 49481915809819) (lf 88520216551438) (lf 49481915809819) (lf 49481915809819)) (node (lf 49483258363979) (lf 945832893064888332) (lf 49483258363979) (lf 49483258363979)) (node (lf 1974385) (lf 1071965570348154950) (lf 1974385) (lf 1974385)) (lf 6346436651858344083484)) (node (node (lf 7449468967) (lf 108862456250394) (lf 7449468967) (lf 7449468967)) (node (lf 16174948559) (lf 7748434229762512535566) (lf 16174948559) (lf 16174948559)) (lf 114852675792889672658288700) (lf 9150485867354883948574)) (node (node (lf 16577388723) (lf 108862456627270) (lf 16577388723) (lf 16577388723)) (node (lf 14564368585) (lf 7748542319452104507412) (lf 14564368585) (lf 14564368585)) (lf 3359031) (lf 9298140892434703007788)))) (node (node (node (node (lf 581647) (lf 9298059832039456702516) (lf 581647) (lf 581647)) (node (lf 16711622809) (lf 17247928424) (lf 16711622809) (lf 16711622809)) (node (lf 121510733439179) (lf 111055641018394) (lf 121510733439179) (lf 121510733439179)) (lf 3391835)) (node (node (lf 1220629) (lf 7896161336625625464904) (lf 1220629) (lf 1220629)) (node (lf 1548465) (lf 97863514603528) (lf 1548465) (lf 1548465)) (node (lf 1810649) (lf 9076689894855773044786) (lf 1810649) (lf 1810649)) (lf 9150422809263519252496)) (node (node (lf 270365) (lf 17247928328) (lf 270365) (lf 270365)) (node (lf 5167947789) (lf 1071933684510654476) (lf 5167947789) (lf 5167947789)) (lf 69277286588502) (lf 8043618171436002656284)) (node (node (lf 16174686383) (lf 945847192018108454) (lf 16174686383) (lf 16174686383)) (node (lf 48933972369477) (lf 909805197839646734) (lf 48933972369477) (lf 48933972369477)) (lf 9445881521099197104318) (lf 9150422822457658785832))) (node (node (node (lf 41784394776589) (lf 9372080995515052818484) (lf 41784394776589) (lf 41784394776589)) (node (lf 1126004373065261234) (lf 76970377445384) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 6241820749) (lf 115455700910106) (lf 6241820749) (lf 6241820749)) (lf 3506553)) (node (node (lf 954862087519248530) (lf 9150666036628746534988) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 47834058006599) (lf 945866977925742600) (lf 47834058006599) (lf 47834058006599)) (node (lf 61579698176040) (lf 1126008766681628740) (lf 61579698176040) (lf 61579698176040)) (lf 8043483061248158040088)) (node (node (lf 100617059377319) (lf 801729253887852558) (lf 100617059377319) (lf 100617059377319)) (node (lf 61028197556239) (lf 9076743917160580661260) (lf 61028197556239) (lf 61028197556239)) (lf 66528440295481) (lf 9298140883638609985564)) (node (node (lf 102266796662930) (lf 1157562555134066738) (lf 102266796662930) (lf 102266796662930)) (node (lf 1761367) (lf 945837291111399444) (lf 1761367) (lf 1761367)) (lf 3383707) (lf 9298239969427482083368))) (node (node (node (lf 1171471) (lf 9298276005921082507318) (lf 1171471) (lf 1171471)) (node (lf 12685058221) (lf 78073110315016) (lf 12685058221) (lf 12685058221)) (node (lf 6376087639) (lf 1071947978161815590) (lf 6376087639) (lf 6376087639)) (lf 5829873768000938803216)) (node (node (lf 10330573015638421438472) (lf 9298276022413756923988) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 57730333745221) (lf 639588119879991308) (lf 57730333745221) (lf 57730333745221)) (node (lf 69276749652014) (lf 1126030756914511940) (lf 69276749652014) (lf 69276749652014)) (lf 6641539521041959993372)) (node (node (lf 475182) (lf 891801246838079508) (lf 475182) (lf 475182)) (node (lf 8191291231262545068174) (lf 78072305106958) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 140204713140443) (lf 7822239229252087496734)) (node (node (lf 65424767508519) (lf 135250735710276) (lf 65424767508519) (lf 65424767508519)) (node (lf 5973401673) (lf 891794094777991188) (lf 5973401673) (lf 5973401673)) (lf 3490077) (lf 9150422824656682041388))) (node (node (node (lf 44531361898509) (lf 9150539925943575281722) (lf 44531361898509) (lf 44531361898509)) (node (lf 12819325103) (lf 115454224056328) (lf 12819325103) (lf 12819325103)) (node (lf 17114587351) (lf 91267250585638) (lf 17114587351) (lf 17114587351)) (lf 6862963493724590800912)) (node (node (lf 85837127663781805736280076) (lf 141296639508488) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 120410416455883) (lf 6567788564747913576460) (lf 120410416455883) (lf 120410416455883)) (node (lf 132507191877809) (lf 9224444002425929318470) (lf 132507191877809) (lf 132507191877809)) (lf 6862963500321660567580)) (node (node (lf 105015105872015) (lf 141300800765978) (lf 105015105872015) (lf 105015105872015)) (node (lf 16174948553) (lf 891790796243107854) (lf 16174948553) (lf 16174948553)) (lf 140754468700348) (lf 8043744273325080887326)) (node (node (lf 3825655861) (lf 1157562556476244038) (lf 3825655861) (lf 3825655861)) (node (lf 14564270233) (lf 8781596016378737475604) (lf 14564270233) (lf 14564270233)) (lf 3391803) (lf 7600896323561772761134)))) (node (node (node (node (lf 22541666230281) (lf 9371864822732938641460) (lf 22541666230281) (lf 22541666230281)) (node (lf 4228341811) (lf 141303217029230) (lf 4228341811) (lf 4228341811)) (node (lf 138003676356819) (lf 7785185306) (lf 138003676356819) (lf 138003676356819)) (lf 3440993)) (node (node (lf 46732801187861) (lf 8855401035659521736776) (lf 46732801187861) (lf 46732801187861)) (node (lf 1515681) (lf 111055641018376) (lf 1515681) (lf 1515681)) (node (lf 1777873) (lf 8781560004074392862770) (lf 1777873) (lf 1777873)) (lf 7600959357463881646096)) (node (node (lf 1319069) (lf 88520081833996) (lf 1319069) (lf 1319069)) (node (lf 990906280989769868) (lf 7453376395475658784780) (lf 990906280989769868) (lf 990906280989769868)) (lf 140204444672215) (lf 9371783744745506291740)) (node (node (lf 16174686377) (lf 141298385190950) (lf 16174686377) (lf 16174686377)) (node (lf 46734814781461) (lf 945833994858676238) (lf 46734814781461) (lf 46734814781461)) (lf 1056893) (lf 8855337967672552390696))) (node (node (node (lf 95118293049483) (lf 9150485880549023481910) (lf 95118293049483) (lf 95118293049483)) (node (lf 1548349) (lf 76972793364488) (lf 1548349) (lf 1548349)) (node (lf 6241755165) (lf 1126015363751493658) (lf 6241755165) (lf 6241755165)) (lf 3416479)) (node (node (lf 12282224793) (lf 9372062994310682837068) (lf 12282224793) (lf 12282224793)) (node (lf 47284235075655) (lf 1126010965704917000) (lf 47284235075655) (lf 47284235075655)) (node (lf 7583932461) (lf 1107996566926999620) (lf 7583932461) (lf 7583932461)) (lf 9297870665461944008728)) (node (node (lf 1384489) (lf 1157536164438687758) (lf 1384489) (lf 1384489)) (node (lf 100949364644900102929432590) (lf 1107962482066882572) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 140754200477912) (lf 6862945487022662680606)) (node (node (lf 64324987412501) (lf 141300532297796) (lf 64324987412501) (lf 64324987412501)) (node (lf 12617996333166656897094) (lf 747678906567671828) (lf 12617996333166656897094) (lf 12617996333166656897094)) (lf 3457297) (lf 7527082324569524437036))) (node (node (node (lf 43432789811215) (lf 8855337977568157040698) (lf 43432789811215) (lf 43432789811215)) (node (lf 16980091037) (lf 801722100888010760) (lf 16980091037) (lf 16980091037)) (node (lf 6376054863) (lf 891803992664358950) (lf 6376054863) (lf 6376054863)) (lf 8043483056850111528976)) (node (node (lf 14563877013) (lf 9372026971011221946454) (lf 14563877013) (lf 14563877013)) (node (lf 118761216090310) (lf 666609717644263436) (lf 118761216090310) (lf 118761216090310)) (node (lf 140203907735727) (lf 8781560015069509140550) (lf 140203907735727) (lf 140203907735727)) (lf 7600770212876601507868)) (node (node (lf 368653) (lf 1157560354097512468) (lf 368653) (lf 368653)) (node (lf 5436465229) (lf 7453232281387094294542) (lf 5436465229) (lf 5436465229)) (lf 1144052860663316666) (lf 7527109338470707314718)) (node (node (lf 65425170161703) (lf 945864778902454305) (lf 65425170161703) (lf 65425170161703)) (node (lf 8120901717) (lf 81371645640724) (lf 8120901717) (lf 8120901717)) (lf 3490079) (lf 8043699245025388494892))) (node (node (node (lf 82209907429036952849055752) (lf 9150566947541339553850) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 17114325167) (lf 137447140966408) (lf 17114325167) (lf 17114325167)) (node (lf 17114587295) (lf 909824986230325298) (lf 17114587295) (lf 17114587295)) (lf 7379481334988652527632)) (node (node (lf 990879889489035404) (lf 91270269943816) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 119860593524939) (lf 747674510937079820) (lf 119860593524939) (lf 119860593524939)) (node (lf 68727597867061) (lf 8781596046065551425610) (lf 68727597867061) (lf 68727597867061)) (lf 9297933718055750565916)) (node (node (lf 1071961176731410598) (lf 7784898586) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 1728595) (lf 1071934784022282254) (lf 1728595) (lf 1728595)) (lf 69827243663455) (lf 9371927861033094037534)) (node (node (lf 3825639449) (lf 141300801110090) (lf 3825639449) (lf 3825639449)) (node (lf 51133398278171) (lf 801731996492808218) (lf 51133398278171) (lf 51133398278171)) (lf 3440961) (lf 9371783754641110941742)))) (node (node (node (node (lf 13624254603) (lf 9298086853637220974644) (lf 13624254603) (lf 13624254603)) (node (lf 3959840795) (lf 141303753916532) (lf 3959840795) (lf 3959840795)) (node (lf 999920078253867210) (lf 945864778902454298) (lf 999920078253867210) (lf 999920078253867210)) (lf 3539297)) (node (node (lf 117108257235091) (lf 9298276015816687157320) (lf 117108257235091) (lf 117108257235091)) (node (lf 2105505) (lf 7785185288) (lf 2105505) (lf 2105505)) (node (lf 1712289) (lf 945853786067976242) (lf 1712289) (lf 1712289)) (lf 9298113855443775946768)) (node (node (lf 1417385) (lf 1157540562351046668) (lf 1417385) (lf 1417385)) (node (lf 120960239378572) (lf 891789699818504204) (lf 120960239378572) (lf 120960239378572)) (lf 139654621749462) (lf 8043699236229295472668)) (node (node (lf 3624304691) (lf 97865192472626) (lf 3624304691) (lf 3624304691)) (node (lf 64327135043605) (lf 1125977980356329486) (lf 64327135043605) (lf 64327135043605)) (lf 2105597) (lf 9150503887250951602216))) (node (node (node (lf 112710479126669) (lf 8855364996966898057270) (lf 112710479126669) (lf 112710479126669)) (node (lf 8389107771) (lf 78067070517256) (lf 8389107771) (lf 8389107771)) (node (lf 16980353243) (lf 801731997700866086) (lf 16980353243) (lf 16980353243)) (lf 3539325)) (node (node (lf 14429905043) (lf 9150666037728258162766) (lf 14429905043) (lf 14429905043)) (node (lf 14362935495) (lf 1108000964973576200) (lf 14362935495) (lf 14362935495)) (node (lf 7516815404) (lf 115456506216516) (lf 7516815404) (lf 7516815404)) (lf 8043618169236979400728)) (node (node (lf 10920940896786848227336) (lf 1157555955648282638) (lf 10920940896786848227336) (lf 10920940896786848227336)) (node (lf 131405666967695) (lf 666610814739972110) (lf 131405666967695) (lf 131405666967695)) (lf 69827377979483) (lf 8043555122140730982430)) (node (node (lf 12685058227) (lf 115457378631748) (lf 12685058227) (lf 12685058227)) (node (lf 14967038163) (lf 747678909788897300) (lf 14967038163) (lf 14967038163)) (lf 3424537) (lf 9297969755648862617644))) (node (node (node (lf 113810124955787) (lf 8043699252721969889338) (lf 113810124955787) (lf 113810124955787)) (node (lf 4228341791) (lf 945837291111350280) (lf 4228341791) (lf 4228341791)) (node (lf 6375989279) (lf 7748542329347709157414) (lf 6375989279) (lf 6375989279)) (lf 6862900443329807499280)) (node (node (lf 50031738724379) (lf 9298276037806919712880) (lf 50031738724379) (lf 50031738724379)) (node (lf 118761216090310) (lf 747674506507796492) (lf 118761216090310) (lf 118761216090310)) (node (lf 139654084812974) (lf 8781596043866528170054) (lf 139654084812974) (lf 139654084812974)) (lf 8855148809891132719132)) (node (node (lf 3288719399) (lf 4563673114) (lf 3288719399) (lf 3288719399)) (node (lf 5436416017) (lf 9224119712466432475150) (lf 5436416017) (lf 5436416017)) (lf 8389615733) (lf 9150422816960100646942)) (node (node (lf 105015642841255) (lf 108862456528966) (lf 105015642841255) (lf 105015642841255)) (node (lf 14564384981) (lf 7748524305053594992660) (lf 14564384981) (lf 14564384981)) (lf 3375413) (lf 9150539918246993887276))) (node (node (node (lf 936845490254913678) (lf 9298239979323086733370) (lf 936845490254913678) (lf 936845490254913678)) (node (lf 1056831) (lf 945847186716147720) (lf 1056831) (lf 1056831)) (node (lf 778273) (lf 97864320057394) (lf 778273) (lf 778273)) (lf 7600878292670588829712)) (node (node (lf 52228882915343) (lf 108862456250376) (lf 52228882915343) (lf 52228882915343)) (node (lf 119860593516682) (lf 7748434228663000907788) (lf 119860593516682) (lf 119860593516682)) (node (lf 68177774944308) (lf 111058459885642) (lf 68177774944308) (lf 68177774944308)) (lf 7822230220953321111580)) (node (node (lf 3288719377) (lf 137449758998554) (lf 3288719377) (lf 3288719377)) (node (lf 6040485971) (lf 7453376396575170412558) (lf 6040485971) (lf 6040485971)) (lf 115457138711704186634616894) (lf 9372080983420424912926)) (node (node (lf 8120639513) (lf 141301337882706) (lf 8120639513) (lf 8120639513)) (node (lf 52232909905947) (lf 91267250044954) (lf 52232909905947) (lf 52232909905947)) (lf 3547567) (lf 9371846805035894243374))))) (node (node (node (node (node (lf 319497) (lf 8855274923874838855732) (lf 319497) (lf 319497)) (node (lf 16711622837) (lf 1157562557281550418) (lf 16711622837) (lf 16711622837)) (node (lf 67626072629275) (lf 97863514603546) (lf 67626072629275) (lf 67626072629275)) (lf 3391829)) (node (node (lf 1466515) (lf 8855365006862502707272) (lf 1466515) (lf 1466515)) (node (lf 1564833) (lf 891810587452260360) (lf 1564833) (lf 1564833)) (node (lf 1827025) (lf 891810589734125618) (lf 1827025) (lf 1827025)) (lf 7822257235954015617040)) (node (node (lf 999903581619609742) (lf 17247830024) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 6241755211) (lf 909804095509397516) (lf 6241755211) (lf 6241755211)) (node (lf 69827109511223) (lf 1126015363751673938) (lf 69827109511223) (lf 69827109511223)) (lf 7379535384781250838556)) (node (node (lf 7583703057) (lf 891803994342080550) (lf 7583703057) (lf 7583703057)) (node (lf 119860996235410) (lf 9076689875064563744782) (lf 119860996235410) (lf 119860996235410)) (lf 140204578824415) (lf 7379535391378320605224))) (node (node (node (lf 42333143965709) (lf 9298239976024551850036) (lf 42333143965709) (lf 42333143965709)) (node (lf 138001528610995) (lf 76967558873096) (lf 138001528610995) (lf 138001528610995)) (node (lf 6241869901) (lf 945866977925742618) (lf 6241869901) (lf 6241869901)) (lf 3408249)) (node (node (lf 810733705035423890) (lf 9298113888429124780108) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 5637734469) (lf 108859436351496) (lf 5637734469) (lf 5637734469)) (node (lf 66527500509225) (lf 1071965570347876420) (lf 66527500509225) (lf 66527500509225)) (lf 9372080975723843518480)) (node (node (lf 30239724216359) (lf 141296773840910) (lf 30239724216359) (lf 30239724216359)) (node (lf 61028197556295) (lf 945832894541742092) (lf 61028197556295) (lf 61028197556295)) (lf 2039929) (lf 9298113862040845713436)) (node (node (lf 102816619585683) (lf 141299190399026) (lf 102816619585683) (lf 102816619585683)) (node (lf 990910679573217428) (lf 81368424071188) (lf 990910679573217428) (lf 990910679573217428)) (lf 3482023) (lf 9298113868637915480104))) (node (node (node (lf 918828891648401546) (lf 8855401025763917086774) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 12685107373) (lf 909805195020582920) (lf 12685107373) (lf 12685107373)) (node (lf 14832738461) (lf 909818389160558630) (lf 14832738461) (lf 14832738461)) (lf 3506559)) (node (node (lf 117659959279768) (lf 9150666041026793046100) (lf 117659959279768) (lf 117659959279768)) (node (lf 40136939708425) (lf 6567680478356856487948) (lf 40136939708425) (lf 40136939708425)) (node (lf 62129856700463) (lf 135247849914436) (lf 62129856700463) (lf 62129856700463)) (lf 6198817663272125448220)) (node (node (lf 3892690988) (lf 747686058761961492) (lf 3892690988) (lf 3892690988)) (node (lf 131405532717199) (lf 78069889187854) (lf 131405532717199) (lf 131405532717199)) (lf 69277555056698) (lf 8855247890182446678046)) (node (node (lf 1499191) (lf 141303216980036) (lf 1499191) (lf 1499191)) (node (lf 16577650887) (lf 801722104512135188) (lf 16577650887) (lf 16577650887)) (lf 3391773) (lf 7600896322462261133356))) (node (node (node (lf 927837191354310794) (lf 9298086856935755857978) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 8523341871) (lf 4563615752) (lf 8523341871) (lf 8523341871)) (node (lf 17114587355) (lf 945847188998209574) (lf 17114587355) (lf 17114587355)) (lf 9150296708473952649232)) (node (node (lf 1286173) (lf 10805583898) (lf 1286173) (lf 1286173)) (node (lf 5235114059) (lf 76972793479180) (lf 5235114059) (lf 5235114059)) (node (lf 7584211049) (lf 108859436630086) (lf 7584211049) (lf 7584211049)) (lf 6862945485923151052828)) (node (node (lf 7449600047) (lf 108860308766746) (lf 7449600047) (lf 7449600047)) (node (lf 14027432137) (lf 801718805977251854) (lf 14027432137) (lf 14027432137)) (lf 140754468946140) (lf 8043699237328807100446)) (node (node (lf 12819292327) (lf 141300532674630) (lf 12819292327) (lf 12819292327)) (node (lf 16711885013) (lf 909808495569223700) (lf 16711885013) (lf 16711885013)) (lf 3424567) (lf 9372026947921477763116)))) (node (node (node (node (lf 581671) (lf 8855355988668131672116) (lf 581671) (lf 581671)) (node (lf 1531963) (lf 141303753916520) (lf 1531963) (lf 1531963)) (node (lf 138003542139091) (lf 115454224400410) (lf 138003542139091) (lf 138003542139091)) (lf 3539291)) (node (node (lf 29139004497941) (lf 8855392028460266979400) (lf 29139004497941) (lf 29139004497941)) (node (lf 1548449) (lf 97864319909896) (lf 1548449) (lf 1548449)) (node (lf 1810641) (lf 9224263847445717893170) (lf 1810641) (lf 1810641)) (lf 9297996761853464100880)) (node (node (lf 270361) (lf 135250735710216) (lf 270361) (lf 270361)) (node (lf 114912724082829) (lf 76973599129612) (lf 114912724082829) (lf 114912724082829)) (lf 69277286588470) (lf 8855274910680699322396)) (node (node (lf 11879686289) (lf 1157540564095877158) (lf 11879686289) (lf 11879686289)) (node (lf 64327403610195) (lf 9224281842053018107918) (lf 64327403610195) (lf 64327403610195)) (lf 9445881518900173848766) (lf 7600959370658021179432))) (node (node (node (lf 41784394874893) (lf 8043618185729653817398) (lf 41784394874893) (lf 41784394874893)) (node (lf 137451705696443) (lf 891789696731021320) (lf 137451705696443) (lf 137451705696443)) (node (lf 8389369941) (lf 1071972167417741338) (lf 8389369941) (lf 8389369941)) (lf 3539321)) (node (node (lf 10671562899) (lf 9298239989218691383372) (lf 10671562899) (lf 10671562899)) (node (lf 5302198343) (lf 111057654333448) (lf 5302198343) (lf 5302198343)) (node (lf 65977744687144) (lf 945866977925742660) (lf 65977744687144) (lf 65977744687144)) (lf 6862900447727854010392)) (node (node (lf 11678318759) (lf 891801246435426318) (lf 11678318759) (lf 11678318759)) (node (lf 61028197523471) (lf 1071933684510949388) (lf 61028197523471) (lf 61028197523471)) (lf 113643749955258445950812216) (lf 9371927859933582409756)) (node (node (lf 1482805) (lf 108856349327393) (lf 1482805) (lf 1482805)) (node (lf 65426915254355) (lf 81370839990292) (lf 65426915254355) (lf 65426915254355)) (lf 3375377) (lf 9372026945722454507560))) (node (node (node (lf 2080514063) (lf 9372062982216054931510) (lf 2080514063) (lf 2080514063)) (node (lf 12685058205) (lf 1107963581577674760) (lf 12685058205) (lf 12685058205)) (node (lf 6376087631) (lf 91267250290726) (lf 6376087631) (lf 6376087631)) (lf 6862891436130552741904)) (node (node (lf 10330573028833030774804) (lf 9372081013107238862932) (lf 10330573028833030774804) (lf 10330573028833030774804)) (node (lf 48933166948361) (lf 6567707499954620760076) (lf 48933166948361) (lf 48933166948361)) (node (lf 61580100878382) (lf 135247850012740) (lf 61580100878382) (lf 61580100878382)) (lf 6862900449926877265948)) (node (node (lf 1417261) (lf 1157540562887917588) (lf 1417261) (lf 1417261)) (node (lf 8781650092566125297806) (lf 78073110413326) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 140204578660539) (lf 8043600158137004769310)) (node (node (lf 34638307680295) (lf 141303753916484) (lf 34638307680295) (lf 34638307680295)) (node (lf 8120901719) (lf 909808493555908628) (lf 8120901719) (lf 8120901719)) (lf 3522845) (lf 9297996777246626889772))) (node (node (node (lf 44531361898505) (lf 9298113878533520130106) (lf 44531361898505) (lf 44531361898505)) (node (lf 12819292319) (lf 6979534856) (lf 12819292319) (lf 12819292319)) (node (lf 14967038111) (lf 1107976775718043686) (lf 14967038111) (lf 14967038111)) (lf 7379472327789397770256)) (node (node (lf 85837127663781805736230924) (lf 88520215609352) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 113813212455051) (lf 747674508521160716) (lf 113813212455051) (lf 113813212455051)) (node (lf 1153054011731607728) (lf 1107994367904088134) (lf 1153054011731607728) (lf 1153054011731607728)) (lf 7379472334386467536924)) (node (node (lf 131404458746023) (lf 6979592218) (lf 131404458746023) (lf 131404458746023)) (node (lf 14027399313) (lf 909805195021025294) (lf 14027399313) (lf 14027399313)) (lf 2089087) (lf 8855419026968287068190)) (node (node (lf 3825655849) (lf 1157540566511796298) (lf 3825655849) (lf 3825655849)) (node (lf 16711884953) (lf 9076743921558627172372) (lf 16711884953) (lf 16711884953)) (lf 3506491) (lf 8043618181331607306286)))) (node (node (node (node (lf 40133852274697) (lf 7822347327737772490804) (lf 40133852274697) (lf 40133852274697)) (node (lf 4228341787) (lf 1157560360137310318) (lf 4228341787) (lf 4228341787)) (node (lf 138003676356811) (lf 135247849619482) (lf 138003676356811) (lf 138003676356811)) (lf 3473761)) (node (node (lf 46182978224149) (lf 9150548940839411433544) (lf 46182978224149) (lf 46182978224149)) (node (lf 2105529) (lf 115454224400392) (lf 2105529) (lf 2105529)) (node (lf 2105561) (lf 909824989048946738) (lf 2105561) (lf 2105561)) (lf 9150485859658302554128)) (node (node (lf 1319065) (lf 141296639967244) (lf 1319065) (lf 1319065)) (node (lf 114362968260748) (lf 7748524300655548481548) (lf 114362968260748) (lf 114362968260748)) (lf 140204444672183) (lf 7527172387765978988572)) (node (node (lf 16174686353) (lf 1125991177113255974) (lf 16174686353) (lf 16174686353)) (node (lf 64327135158293) (lf 9076743918260092289038) (lf 64327135158293) (lf 64327135158293)) (lf 1056889) (lf 9298059825442386935848))) (node (node (node (lf 112710479093899) (lf 9371846809433940754486) (lf 112710479093899) (lf 112710479093899)) (node (lf 4094124085) (lf 76973598670856) (lf 4094124085) (lf 4094124085)) (node (lf 8389369885) (lf 130849266532378) (lf 8389369885) (lf 8389369885)) (lf 3441021)) (node (node (lf 14429708441) (lf 9372081008709192351820) (lf 14429708441) (lf 14429708441)) (node (lf 118211393167559) (lf 115455700910088) (lf 118211393167559) (lf 118211393167559)) (node (lf 8389238829) (lf 1126010965704917060) (lf 8389238829) (lf 8389238829)) (lf 7527046284777389129752)) (node (node (lf 57727112241161) (lf 945844441963970574) (lf 57727112241161) (lf 57727112241161)) (node (lf 114912858300615) (lf 1125976880844800012) (lf 114912858300615) (lf 114912858300615)) (lf 1153058410315055288) (lf 8043537107742221467678)) (node (node (lf 11363464596172608782356) (lf 141300800766020) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 119311441748167) (lf 7305658332095684329492) (lf 119311441748167) (lf 119311441748167)) (lf 3490065) (lf 7600869300864496861228))) (node (node (node (lf 43433863553039) (lf 9150485882748046737466) (lf 43433863553039) (lf 43433863553039)) (node (lf 9298010295745849426076) (lf 81368424022024) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 8523604055) (lf 8781541983078813581350) (lf 8523604055) (lf 8523604055)) (lf 9297861653864642740240)) (node (node (lf 972878685320454292) (lf 9298239996915272777818) (lf 972878685320454292) (lf 972878685320454292)) (node (lf 118761216090310) (lf 8781316788803793485836) (lf 118761216090310) (lf 118761216090310)) (node (lf 132507191861423) (lf 909835984165224518) (lf 132507191861423) (lf 132507191861423)) (lf 7822131141761518780444)) (node (node (lf 12684992653) (lf 141298384551962) (lf 12684992653) (lf 12684992653)) (node (lf 5436465225) (lf 7748380186566983991310) (lf 5436465225) (lf 5436465225)) (lf 138555311210682) (lf 7600896314765679738910)) (node (node (lf 11437260579666835947558) (lf 945864784204152902) (lf 11437260579666835947558) (lf 11437260579666835947558)) (node (lf 8120901705) (lf 1107966880113000468) (lf 8120901705) (lf 8120901705)) (lf 3522847) (lf 9150503889449974857772))) (node (node (node (lf 97316511015053) (lf 9298140900131284402234) (lf 97316511015053) (lf 97316511015053)) (node (lf 17114325151) (lf 91264028819464) (lf 17114325151) (lf 17114325151)) (node (lf 778333) (lf 945853783786160178) (lf 778333) (lf 778333)) (lf 7822230214356251344912)) (node (node (lf 990895282853224596) (lf 97867339808776) (lf 990895282853224596) (lf 990895282853224596)) (node (lf 981897982156300426) (lf 747674511742386188) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 66528305913909) (lf 945866980207509578) (lf 66528305913909) (lf 66528305913909)) (lf 6862972507520915324956)) (node (node (lf 1071961176731410574) (lf 10805477402) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 50033618231379) (lf 78073110757390) (lf 50033618231379) (lf 50033618231379)) (lf 69827243663423) (lf 9298239963929923944478)) (node (node (lf 8120639541) (lf 1157560357721391178) (lf 8120639541) (lf 8120639541)) (node (lf 67626206978075) (lf 91264028819482) (lf 67626206978075) (lf 67626206978075)) (lf 3473729) (lf 7600959373956556062766)))) (node (node (node (node (lf 13624270987) (lf 8855392017465150701620) (lf 13624270987) (lf 13624270987)) (node (lf 8254873651) (lf 141304022384756) (lf 8254873651) (lf 8254873651)) (node (lf 1126021967399051474) (lf 108858631045146) (lf 1126021967399051474) (lf 1126021967399051474)) (lf 3375473)) (node (node (lf 117108525670547) (lf 9372062992111659581512) (lf 117108525670547) (lf 117108525670547)) (node (lf 9445588753034933305504) (lf 135247849619464) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 9445732885817342951584) (lf 1071954575231877170) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 9298140877041540218896)) (node (node (lf 1482921) (lf 141296640262156) (lf 1482921) (lf 1482921)) (node (lf 1695823) (lf 9224263826554996965388) (lf 1695823) (lf 1695823)) (lf 139654621749430) (lf 9298077833243826683932)) (node (node (lf 3892740147) (lf 141299190104114) (lf 3892740147) (lf 3892740147)) (node (lf 102762974726248130400632852) (lf 1071934784425279502) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 2105593) (lf 9298077839840896450600))) (node (node (node (lf 112711552868493) (lf 9298086854736732602422) (lf 112711552868493) (lf 112711552868493)) (node (lf 8389107765) (lf 747675606019325960) (lf 8389107765) (lf 8389107765)) (node (lf 14832853149) (lf 7305712385186817523750) (lf 14832853149) (lf 14832853149)) (lf 3359103)) (node (node (lf 14429905055) (lf 9298239990318203011150) (lf 14429905055) (lf 14429905055)) (node (lf 14362984647) (lf 1126015363751493640) (lf 14362984647) (lf 14362984647)) (node (lf 8322121772) (lf 1108000964973576260) (lf 8322121772) (lf 8322121772)) (lf 8855274908481676066840)) (node (node (lf 11879653543) (lf 88520216444942) (lf 11879653543) (lf 11879653543)) (node (lf 122609439695047) (lf 7305577264003856629774) (lf 122609439695047) (lf 122609439695047)) (lf 69827377979451) (lf 7379481342685233922078)) (node (node (lf 103915996995733) (lf 141301337702468) (lf 103915996995733) (lf 103915996995733)) (node (lf 135804116164807) (lf 801722102096216084) (lf 135804116164807) (lf 135804116164807)) (lf 3473689) (lf 7600878308063751618604))) (node (node (node (lf 783713206245908618) (lf 8855355991966666555450) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 8523341883) (lf 81370839941128) (lf 8523341883) (lf 8523341883)) (node (lf 8523603999) (lf 909818391173873702) (lf 8523603999) (lf 8523603999)) (lf 7379409277394614468624)) (node (node (lf 50031738740763) (lf 9372063014101892137072) (lf 50031738740763) (lf 50031738740763)) (node (lf 14497218761) (lf 801717702841548812) (lf 14497218761) (lf 14497218761)) (node (lf 131957436039342) (lf 945864781184254022) (lf 131957436039342) (lf 131957436039342)) (lf 9150296715071022415900)) (node (node (lf 7449485359) (lf 8657600538) (lf 7449485359) (lf 7449485359)) (node (lf 7583965201) (lf 801718803561332750) (lf 7583965201) (lf 7583965201)) (lf 68727732084797) (lf 9297996769550045495326)) (node (node (lf 12819292339) (lf 141300532576326) (lf 12819292339) (lf 12819292339)) (node (lf 14564384969) (lf 891794097059708948) (lf 14564384969) (lf 14564384969)) (lf 3391797) (lf 9298113870836938735660))) (node (node (node (lf 936845490254913676) (lf 9372026955618059157562) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 96718788214909369626001440) (lf 91266444738568) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 1056857) (lf 1107983372787417138) (lf 1056857) (lf 1056857)) (lf 9150404794865009737744)) (node (node (lf 52231030431771) (lf 141300532297736) (lf 52231030431771) (lf 52231030431771)) (node (lf 1679437) (lf 801717706465624076) (lf 1679437) (lf 1679437)) (node (lf 65978550091828) (lf 1126010965705162826) (lf 65978550091828) (lf 65978550091828)) (lf 8043591149838238384156)) (node (node (lf 3288703017) (lf 141304022384666) (lf 3288703017) (lf 3288703017)) (node (lf 6040502355) (lf 7748524301755060109326) (lf 6040502355) (lf 6040502355)) (lf 115457138711704186097745982) (lf 7379517376979811090472)) (node (node (lf 12416639157) (lf 1071972167417741345) (lf 12416639157) (lf 12416639157)) (node (lf 67626341195803) (lf 1125991174495322138) (lf 67626341195803) (lf 67626341195803)) (lf 3457353) (lf 9372026949020989390894))))))
set_option maxRecDepth 524288 in
private def p20503 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x238412184370b22124424482910512036c06c88d910fe1084114853b13a606642b281d70c62179632085e4909f16742cd85a111c2090c21b829d1ae21de42cf88df0b2212442448291051225e44a080db01b203ec46c887f084208a429d89d3033215944ca863103c216b401f85e503e6075a425c59b0b420a746b887790b3a23842cf88df092e12442448297052213cc27a88cb10520ea40e2884b01920e240f081a3084221fc4e980d912ad212e2cd85a1053a35c43bc849b09120e041e088d9069a036c460892712da0ca44b4409b89220a74148809b01ed177e2ce859b0b42238401b80350bbe00ea03dc5a10b36126c248829d05360a4418a82f1003e0bbc46c807b01f235c446086a30e621de402a80db124d170630d85c0908b0b144e783b3137d20ee00f8002906f277c4f8832714151e860f4851e8e43090c07745ff8bfe1e82380c5a10b361c0425087208e0316842cd8701113520563e18610900712042dac5bd0c5618522d3c5a70b691f6e2d5860e8f8719042e8460992aa18223d0c9b513860b2447d4799838e144a360c3ad06f51a6615882a68bff17fc16886988d0316842ce859b0d021b04470478588020dfa3b4c07f0d451c8625387ae8e0b273c18189f68e03128c3cc46c1896a1faa340c5a10b361a0234cc2c713bd00662d0859f0b36237c36187af1136129c00c89068d0312c42efc4b70fcd16e60f48522814b16ac2dc403b8b36167445b85a111621c04090859f0b3622d42d088b100761e84251859d116e205427a8a0c80771ae42cd859f116a167445b8491053a0a4401d84f509e62054454811b0bbe029407b45df89360a7414d804b0092006c03e403b8d72008c2cf859b116a167445b849b092e0a7414d82970bbe1a6403e801b00761c8402484370486046c40a81f70b92023434045c9821a172201dc6b90b36167445b85a1116200ec38045df8b36167445b85a111621c142d0859b11620d7c0c381110d72008c2cf88b50b3a22dc2c88497053a0a5c40a823f03ee1e1436080d7011a06e42ef85a30b6217cc038827f009a166c14e8d710ed203ec4bc47858b36124414e82910f0a023404780f70e411e162cf859b116a0f6c0fb859d116e08fc08881b90bbe168c6bf470582361c0625987da8d730a4414d859b0b4222c42ce88b7096605643ed4681811e035c36046298b8e18d42dd45ff91fe23ec1628906813b188c2ff404181260244380403f8b4216742cd8851109634fc2cd85a1109616744288d830b36167c42780410d7207f40878d85106e0f5c2d0884b013a18a401f8681030e200c6c046298936124418e409d8b36010435c8d85106e005c6be8680808302742cd88450922126c2cd859d10a216844258d85106e12c441d831d0046167c42784a109661f0c01f80410d021c143c286288ea7007400146298b3a166c4288243086e1684425835f030e04442cf884f0b220a7427983d50a66189c31485a30b4a171c2d9861501da01c424080fd009a35c43a94d858936125c16f48038b6616942de80d08f0b07ec0fb87850236200a01cc03900053606011803f0d0204446c0409d8b361684425859d10a2126c24b8491053a0a5c06b809d096612c400187c3107600e418e4d83896220ea6c0c35f00e935fe2dd80ce8c6718d43194d7d89360a7414d803f00fd255631586368b8716ac2e1495192aa14a44a8422d85220a244e9822c9af727b41938a1a9af30c141744d7787820afa6bac14f029135ce21f80f8847335cc11e82390de935ce37682410e253586244859b1ac135c61448489020d35be2408581046e184248bc115087e245a6b6c385083935ae0c48158922f119424f44f18b420db42784915922a245c14f4d698b4213c26b3c2ed069935962f9827e9ac7139c267476385da0c6239fc76300ae015439f47638ec6014c3fb463f8c7e09fa6b0c4dd06a1357e11b85c49abb16ac30e4d598b4a18a20dbc259036d181e31a86068c3316a430c84808c7f17c411bc6410c7d06de11b81ed033609fc6ac81b69ab718d42ef4d598bbe18d42f941dd844e07740d645c981de06e42e485e18c5617826abc36705bd35562c484dc987b087461e4d538382029a6a8c1dd053d353e22083aa9a97090c6a54d4d8b0614922f5c6410bd516062c985809a97165421b827f01de17cc3c6c6350b8d18862cc84eb04fe188431185f68f1716542cc84ba8c17190430546018c8218023c3c5a10b3e1e343c384a10f15351e0b1814c9a3b16842cf8d4693a7003c68e859d0b3615441f881250b420a6c14484db09ba0c7c0b9834706920bac4e94d498b42167c25284a71091351e25284a711a5351604480029a8716842cd84da9a3b16742cd8d1d0aa134fe25987c29a3b16742cd83f11a3a154c69f8a031a83271c69d8a149a7f083c6864d3d85fe0aa269dc39306f934e604081c49a6f0eb41bf4d3589ea067a699c4f906f934c610e8d209a5f05940a44d2d87260aa2695c081000534a62ce859b05220a24693c2290aa5349650e8393139d34762ce859b083234742a94d2381d20262690c1d30341347e0da819e80c7006c0314d1d841e34344f983f105d20c0c4e34d1b86060ba21dfc59f0b360efc28e4d19843a068268bc08b0359345619384ce9a27021c0014d1181d200ba687c01b000534360b2814c9a17126c24b82b705a9) (ReplayFast.packedGroup 6 0xa3c146836b007a01fa020c1fd07b612042da80ce806b00d402d801b003e126c248829b0522010202dc003010203dc2ce859b0b3e238c14b829112a6016c46784f7105a021c0e240f78b3a166c14e8497052e023406b86c500b6233c04885cd0e65016e24b849101120ea201ac59d0b36167c4718019053a126c24884890536016c03e86a7006a02040018d851142128449d8069123e03dc00e85ad13f900d601a890d0b3a166c2cf88e300320a6c14b8907094614a43d9891102860f1c2dc413b83f604f207bc035057a0f0401a405b8b3a166c14e849b0536016c03e86a680b700d42ce859b053a125c14b80d70d8a03dc47980150f66254c2ce859b0b3e238c24b849105360a5c148813b0286016c0e2882d09ee233c1df83a881ef16742cd829d052e125c06b86c50922173439980910b9100d624d849705ba00d42cd859d09360a6c14e807d0d4e167c47180191142128449d890700d2247a01ac59d0b360a742448289006a041c3be4035806a168c2ce859b09360a6c14e807d0d4e1684244834d118a015449a8931064e136c49e40358b3a166c01a873309360a6c14e807d0d4e166c2ce829d052e125c06b86c50936124416b83ab1142233c00b809111e500d607b8035000503de04080f6806b166c2ce8019006a00dc3f584b5116d03de14e8491052203da2e6c29d09220a4404680f68b930eac46745c78c4a16de30d85b68b8b061c1af80708b77006c6a245ad93e210744b8840311b5168e00e8d2a88b30f0406143cf8c7602be30d85cc80df01bc397871501be1b8a037c06f0ec2036c43c409b92e6139c4b8407b80f6088410e89ac80f725fc10f895a80df037406c8774806708840a54019892200cc148829d0b36168400c80f90e6101060ac83190b5100fe27a81f70371006601f85a30936171c24b804105be166c2d0829d052e125c04680d70d86023c414849b053600cc03f86a311360064037811b004a1f9a020c59b0b42126c14d829d006601fc351859d11c210dc08684910e42009c020406f8b36168424d829b053a00cc03f86a30b3a23841218437021a125c14b80ef11da023400b80d70d85010618e86b8807f166c2d0810d0066167c46f849b092e0a7414d85bb007e1b0c1ed81fd01a201fc351801705be226a01fc0330b36168424d829d05361da42cd859f0b42237c2d688d5079e184c2e9859d11c210dc08680330b22010413c81f3007e02d43bc845909020414037806d11d90106313859b0b420104414859f11be16b446a83cf013617cc2ce88e1048604342c88291051209fc03d80af0a5e142401f80b50ef2097443f81a30451026e2d0859b013516b62cd85a1008220a42f9859d11c2090c08680330b3e237c2c8849b053a0a6c05b80b90ef200fc0f9826304fe01fc351809b830a06043d7811b0fcd01ee24b829d052e035a020c59b0b42167c46f85bb00821b0c24b829d052e01ec04680d680f7166c2cf85a111be16ec02086c3092e0a7414b80d70136166c2d0803309360a7414d808100fe1a8c01386b900f6000a04dc59b0b3e168446f81f70b3a238427a8243086e1722020c1f7021a0f6c04780ce806716742cd85a111c2167c46f802301361b0c08783db03fa00cc41485ad09220a7414880f70bbe34aa019c04100661714689859b0b42124414e82910036007407b884f0e61171601980410b3616842ce88e10b3e237c24b8491053a0a4427988cb0752022c0018d0f003a03dc42587308b4b25c4294897a827725444a9405b8b3e166c0f1851e80830704019c0330b42166c020849b0b4a125c16e812f02621ebc01981250b36167c2d088df01361b0c0fe83db021e016c3518015030a034409d85bf0b7b188c2ed405b89360a7414d807d00b6343c05e82be8b4b026c00c40418b36168402087790066167c46f809b0d8607f41ed810f0b3a23842c885c5011a046c3f382410102033c06085bd025a16943ff85f504ca05ec13f45c5852e0a440e245238c5616f202dc49b053a0a6c02d807c8083148c02080028b5b1cc421b808f0e4218a406745ab8bea09fa291c29d003635c2020c59b0b420102019c59b0b4200cc00180418136010436140338b42166c14e829b0512006c29181731ae21ffc3bc80530d4600cc01885a98d0200ea020c59d0b361684470859f11be125c248829d052e0a440408087011207141d480f71052232c02084f512a5148e2ce859b0b422384248848905220a2400d801d1256274c1178421128621fc2a088d8845b043c0698075016716f431585b28137026c2d0859b000616a400d801d0bbe1cc442780af8b3a166c2d088e10b3e237c27984f51196028c414409b8b42166c2ce88e10b3e237c2c880af013602cc05880870ef21cc446a803f0a460f3c28481f304c625ec4d580d91a6a21fc297822d03b318bc0ec85ab0bd116a601185a10b361244244829d05360a441448003003600742ef8d710e621de44258641007e02e446a84590b52036c06c88d910fe108411489d303c205cc49587ff09ba05a44c845a98b3a166c2d088e1048610dc086859105220a2407685c50b9a16b42d485d10c76040c2b2825d0a7608bc43f46418b3a166c2d088e1048610dc086859109221224131864101da17142e685ad0b52174431d81030aca114c29d842111b11906131859b0b3e168446f81f30b3a)) (q (ReplayFast.packedGroup 6 0xc042fd86150a5a027425484ab02720b4a49ec2e7098e12f22eac5d504fd180e19a86030c2924ee0028a76926b100c5fb493187e20ba2495c55b097122d61d988b5194d249e1f9861b18262486181886385ce0c7c3ffc2bb058218aa1f9c3ad057e0c7c17582e7080607461818c1282072384081861b119e056c0b8814903a20c8c2948c23001a2d3a191c51111aa071c09a813083a3233c0ad814d041e05240a9815102e2186c32185970a5214ac2968975169e305418182e905ce0fe41f983230bf621a410a8c0882070ecc1d783b10ffe040c174840306ee0aa46054103860e0c0c65489b31816100c175837d072e2f34040810318e607844314103843a0684072814d03a2040a48fc2d114d1244629484fe8fff0eb415e82bf05820c7c17582e708060ddc18187ff18292386470891f19ca0ecc488491f91c224441d682bf063e0bac2018c369223186c61b4907860634b2112c2250355238647088ff0766186c4678171001a2d3247fcca5183e23ee18188f388060ba2470c8e1063e0afc1d688e291db06d40ce48e38c3630e41bd83931821238617382eb0606237e2018c1091b705ac09f812e91b306bc09147b18f62143246ac50d095615bc27284b511a71fec26d48cf826604bc0e385130ade138c26e88cb86ca232a321c511038e04c409a84af09560b0425a87fb057517b628985110b26097c29682230bd617b42f8864308fa15fa465c1951ad12316181839505511e662b787989183143c3d8c4ab0ade1ec245bc1c7026522d6181882d055122c630d883385d60eb441948a987e2155a450c171025d227e15d82c105491f6e0a482e7097a056c3ed489b872e0dea44bc15b0291222e0e3814d1113056c099488785820c7c15d47ad829212f40ad87ac90f3083c434c08703c206b2427c30305cd212e09a815b025d18d631a884f1096186c5fa837b0c362ff429483970a222e8c0e3808310c707040d4485787260dea425c3b310ae0ba4201884b17f1215e1d9830310963112427c84f10a3186c428837a89d313a40a884bc90a32ff41c98bf6909f0ecc1d783b110962fe44c38403043a0ba417580e5029a0c1c132810290970eb415e82bf05820c7c17582e708060ddc3ff8bfc908f0b0415d48358a1a12a42b784e509b520ce18f82be905b0ddc174482986060aa240ac155061212fa3ffc52909f612c425447fb863e0b9a31acc6b0c6a186c5fd4635875a0ecc62a82bf069218d45ac47f789f2067a397c30905cd18d60028a7e8c570c0c15246238ade143230ec0870359186e201837e821f0fc43f2405b8216016a020c10f0081185e0868d4a8bfb1cbc00c403f847e00fa299c5970a6514c62cb853081db043407640eb821a03aa077c10d01dd15f62c9857c8aff164c2bf452f8b2e14ba03ac11100e901c6088807081a7043c06940cd821e0332067c10f019d034608780d08acb16542b245cf8bfa173a302c61b0c09175630d85d48c07188c30145e78c56179a306c6350c1917b631a85ec8903187424046158c2e1202309c6150901184630984808bf31844240427f8bf209fa2fbc5f704fd0406085810080e704440394105821604121b5c46506d50b6e2cd82da8b8b04442e247eb822a35ca03fc11900fd01e608c807880fb046403e40f5822a03d207cc11501f113be2d084ee81af045c06b456d8b3a15b229cc59f0a71163e2cd858e8a6f167c29b45358b3e14d2083c113020d16362cd858c8b17166c2c5456b8b3a15aa2b4c59d0ad1159e2ce85668fcf137c15c84e5058212a22ecc62b0bb11f962ad85568fb7139418f84de8bf709fc2408d5d0bf517c62f8827e8f6709fc2fe85fa8f63139426e47af895a1eb627284de8f570d2415f47a988020baa3d2c30313691e1e2cf859b0a3e071c3c347a388060baa3c9c55107e20baa3c7c00d12791e1e0d0862706fd1a562cf859b0d291e0e2ae8a0c8d2b079428f450b8a161a523c0c49b092e0b523bfc4e713c11de629485108d4716843518779094e128c44347798b42167c45e84a51111142e285866c8d8716742cd84190aa1142e28586c28e031c0450b46a38b42167c35147318b3e1cc43c3477593be283c1d989fc8ecb0a4414489d3045d19b62cf866d0ee91c064f083b3140519b62cf87011a3a19b234bc7650ff6014c34b47758e02225c25187928ed3124424484208ec30fc41bf47338aba1522275c5a10b3613aa398c4a310ad1cbe2d0859f11a6141c42347018b421c02390c1e101911c560ad814c89c30c7c0ad84e08c8316842cf859d0c811c063d48d1d11291a562cf859b00321c0434a84a5113d1b8e2e485a10b36219426288688d8b071c0d046c38b42167c3618d491066128c41a46c38b42167c3c0878309421dfa35cc53d05d51a8e3d187a509421e3a34ac59f0b361c043d846818ae21342336c4a10f55190646e87ad094e2262313c5430a8200d22fac221029917ce18189608bd31f1437680270cd9177e29e87ce8bb712cc43145d7858a0a922e8c155124117363e4853f0fc9172626484c7003116e64b98221143516d602a80570e8116b620382e889d71fdc44584c5110d102639f869485b7119c2c742d985b2125416d436b86c2359a16bc3670876127a14ec59909d506ee0dd829e827b022c1c4410382160d5402c80f789022054082405b820610243ed85d6807b) (ReplayFast.packedGroup 6 0x143427982a284cf04bc467812b075a35c415e41d5893e0e8c0e2412b89be365415d410f89c613742ac85530676103c6b4828d0ad9040e081810f0256340a0e6c24d03120a7a095c10f020632ec6cf8ab8821f043c0818267029205340a88153041e108c09a812b0016003c0e381d503a607343d78303109e0ba4152831f089e0b041ab82bb066a27544ec860504fd108e081810f04ce05341078149029e048c21181af14fe0c0c17483f10aae156c3f38967001e337a3f3c00f19b51ebe30e8c768847054c0a8814f024617bc2b787af0606213c174831f07e2113c15f82bb0aae0eb4160855b04a215b42868513054612e4211859703e6071c0ea81d30c3a0f541ac89a50bf51ebe65c8cbd0a5235241d6850c89fb2b4c1ce8b2a821f040c133810f026a052427e87e7115222d44278d9f154a1ebc194817114dd22d64548ca30f5e3684194817116e122a66328cda8fcf17ac1fc8cbd1b3e2aea2f5c921197113f66318c490606213c18f84fd0bae314a27ec2bf18ce0eb446a410f8206099c0a4814d029e083c09181af021e236c097813102e205bc0e381ff09fa17bc2b785eb0a1e14a465e8b9519be18d6194884e8bdf15642a9843d1ae517ae2b784d91b0513f665c89fb13fa0c0c14f82e904a222a2087cc6318ce3124294830309fa043c17443f992c214a41d68d4887e7247448d829e83a305bc6aa410384ce040c2f58149001e05343f3815307e6186c0e882e905ce0fc41fc800b0bdd17ae31a89270fce23846a58927116a186c60942238a5212ba081c223001e040a274c007150d088e08182670a7613a40a4814d029e05440a9820f0be20ba41f8840311b204d409581d503a6073411185eb12c523666058123035e155c2ad8c23072614022f8c14f060612dc25a8ca5195214a425584fd0bdb04d446c44e984ce040c29d8149029a05440a9820f001617b409a812b038e07540e981cd09d20b9c174831f08060aec11182c10c3a17ac152899d133217c2274c303096a13a415d82c10c3a12b463c45ed82a617b417382e9063e0fc41fc8403057e0eb42f7c20f0a7615642ab856f0ab6144c25c81d503a60d6411183350c0a17ba2f6c15302a2053c18184b709d20afc1d685ed11b236ba2f6c61b041e14ec0cc8db30bda071c30e4db38c3630426d7cdaf1b63074c0ce4daf98fa31e44b3c52909f9258e4b189670be1235629488d49b5b0da46b44dab8926127408a8119062601126d4c1550291369e1e480c29b4b0c241818af89b470e4c5de41bd837a0892081c1030c6936661f183c89b27002453b4a01909e0bac2018c0a93ff364c180c2e908062fe2133c26702b60c046cc89ff001e319450087af919e04bc09a87af1b43213c6cdc009152d27fe66d89ff194536666818cdd1a9632ea3d7c31f055a1eba632ccb91aba2ada537cb911a962dc2500cc491a96318a4ffcd9f154925ce0038a8a905b001c552430186021f9c1d9861b186e352c60947e7984223ec6534301820618d40b183010c36003c3014799858e29ba301c8ff1816367c534430187660ebc1d888ff0f32100c17482eb060e0c0c18089af1366180a3cccc0b123e0c0c41682a28c470d9415d41d18c360742274c31f06920bac2018b4684cf3664311826718ca001c55c42679b32188c5008d0313fe099c1818cba84cf056c09981c7025e04d429d82e905ce13a4227831f05760afc16083ad095e1e64289852d02a6099c31fc63f0afd188e0ad8da1024a058c6cd897317222e544278529063e1f9c27183ad0c4536866d08303109e0c7c15d82bf09be138c16083ad09ca15bc151850d119e12e42798c669b43312465c8d45197936666cc89269b3f0b443154d99820618d40b1815b1b32249a6cecc1307e6186a6cccd9b1b320c0c427831f05760ba4160840305460e4c5a74d9b86920aec15f84df07be0db416f4d99968e22c620188b09b2f0eb415f4d95832a13c26c9c303188936461f8837c9b1f001453c4d8d873a20a26c5c155005936261bd8d8785820eb415e4d8585ce12d4267457986060aac273895709560b041eb82bb013a0c7c2bc84ca89930c7c2648d83857e0eb42894d818a56211c2544d7f8582255a4bac97517f533961818ce48887110c2b64d7d8aae154c13882da849715642a8824b0ad935ce128856c9ae30c7c19d82b705d60b7c1f883e50705359e04581aa9abb0b1c3154d4b858a18aa6a4c2bf057a0c7c16082e7096a12a26a2c529118304bc0998135038e230269fc56f038e143a69ac21d1a3d34760aa83090fb5344e181808919cb0ba4620c3f118130e1c1c582a897eb156c2b78550974702241c243a3810a0e8c1c348358a5220d23d6c31f0f5929fe0078ca2935b002453e49ab81120e1a20ac40f082a127a4cac0890711261e00d8d1292ff30f45fb4975843a31024b9cc4902c62dc2321c2ab0606256c0af86430a5602724b0c5290c85256e0a4814b02b6083c09981c70a2615bc26484c512b60baa3ccc2e90292052c25f83f102b6083c2ad81330f3215524adc3f10aaa156c25d495789ce12b24aac40306f9254e27384cd05d2053425c856f07e2083c2ad855492a312e426689418ab615bc2aa42d382d205220afc3f906560baa04ec4e70272057c0a88153060e02720afc1670af6133209cc4e70296052425d84bd04b6057c219823d013b))) (q (q (ReplayFast.packedGroup 6 0x20c5d741dd860630444ae895f0c85072e0ad812f026604d40e384c905ce12d418182eb0996100c2c98c1112ba15e209cc06302be05240a5878b127a083c18181cb03ba0c9c17188ff135e04e41bf41dd85d6100c4348c008397018c0a4893d0606256c1d682bf057a0c7c16082eb03ba237a0b0c063039605840a2814d1b0a087419388ff18160c0c4a941618396052c10e81608397018c0af838302a2054c0a2814d1b0a083c10a821d063e0c8415f83ad06f60dfc21283f105c625444a98599098630444b78513071a072c2fd438380c605240a5895b02b624f410e83ad025e0c0c15e81351afe30421b2c00914590586031814912b624f41d98303181505160ad814502c10c06031830100c605940a48d85064e0d942f8895311fd0d960b281491b0a0c7c15f83ad11c60dfc171895286030e0c18f832706ca0ebc2f88300875f0afc1d688508707213c49a82ea86cb057c0a4878b127a0c0c171898318960cf61bf83af01390cee16082bc864708f4133c5650c6635920eec4e7095214142654139875e04e20eac32d02d207466c28148805b00b400982a483770554017410382aa052a031c10300c505863628132821f07046b3410386060ba408180891881018e031810302c205340a5815b02aa06ec4e289c718f62c34045810f0006313400d816316e906ee0a6815b182634c40d088b7189905860b080630206083c0dd8c7b0116359c0d68ccb035e071c294851109fe0eb41c583848377018c10e8c1282c3018c5048a0b0206330c18182e907e230dc0b0814d0296056c0aa8b2f0376327c045810f000631ac00d8163173506ee69881a1116e31aa0b0c21d0f5e327a087c12f0266050409f808b037a3542031c0630206043c0a4814d02c205240a6820f037634740ee8303109e0ba418f83f10ab2155c2b7855b09720744045889f001e07520eecb0f116a022c001801b00162dda0ddc14f0a5206ec1f882e9096a12dc25585ed12cd058610781610606213c174831f07e215642ab856f0ab612e444f81d10376022c2eb81d59916087461141bb8a5206ea0e8c389070e0eb41c5850d09420a8a0b0c20f02c2022c0de8d171ace07fc2f7859b0b1207542948c4f1392236c14f4161841e22d4294816103760fc417582e912fe12d42f88323055a12a20ddc5590aae15bc2ad850d09f60eb41c5838282c30fe4454410f821e018c0818149029a34740a8820f02c20c0c42782e907e2113c2ab855b09720d6414e861f0c02003c005833482c3002c302410f80c6040c0878303109e05341748d1d041e0fc42ab81bb011606f40b041bb863e0c0c10785570ab612e427284df03760ca44ba817116ce08745a641bb8606083c2ab855b097e053c0dd8aff043a2b9a0ddc975037605c446d820f06060b840e885590aa6103c2ad856d0972095427284db067601f4189804a83a313643ff41bb990e087460f410f8206018c62588db029a3044087816f0b12074427183651ad1043e4e189c1041e087463c808b037a06ec6b340638206043c03141d5811615bc287850d038e0eb468b854f0711058622183868257003c639410f83aa05740b0815b021e0c0c42787db05d20c7c0a7815307e2113c26f84e50972165421487e7063e137c2728135025612ac256852d0a5614a4162835713c617ea087c1d502c634740ad81dd0116000c08781270036003c5824127801e2db2087c1d502c6056c1338b770a52043c107814b1a920eb43d881270a21077668e81dd084614a419e856f0a1e074c2dd8af8867b138c26e831f067a0bac6b483f1050a0a341148558884730546988c7c84cf0d246bb41dd96be34c45a341d582b6075404581dd0606213c174831f07e2138c1c483870ade0eb41c588cf0a1a0a8c29482c1058a0aec62c41dd83aa022c00181bd1a3a056c133842311b604bc460814103ba14a448a801b16ed108e577801b16a1099e0ea815b001a099c46c8d451951099e1338c4f0a52043c1078422821f043c69f8d1683ab34740ad81d50cc22354181884f0fb60ba418f814f07e2138c26f858909ca12e42ad855704520a3412282491ad2048c1b48371026a012c25682c51239235646a88e115de16ec5a8466182b60754026891b0606213c174831f00b2015c1f884e309be161c2c484e50972156c2ab810704520a346b4836906e2198248ecb1d1a8a2bc248dc8d511b2238609988c1038e14a40d08c7c91b3003462248d592fe230429488b5982a087463e41d584ce22a4181884f0fb60ba418f814f07e2350c27184df057e0aec0958587076e13c41b68123051a0a4c14c81d49153313c2948bf7187a108e0a583c11a91018e081806302b6058c68e8423029e1814181884f05d20c7c1f884e309be162427284b90ab6155c3f381951ad20da41b887af045209240258aff1a622b9a3f3c55b0aae056c27185890246091411487af81163022302cb0b16e6006c60880031a62022c63c44239a3a1f6c1818b0b0b762dca031c10302b6108c68e8063025e04cc467811f075a18140a287af0116359c1c483f10a9e0bac18f84e28f5f071c3d7830305d20fc44ca47af834231e2302c14b0fb6083c1818d6700ef31e410e8c1080c7312c62a8af5109e0ca418f8b5909be018c1b880771ad1108e1338c4b18da0c0c427831f09c6137c15f82bb0ade13941d682c10972) (ReplayFast.packedGroup 6 0xb144464151806a225c25985a10912125c02d866101de0f2425b88ab003216742cd85fd025a054426d834705da1544468800d0a7a250a0a8c09b052e0a442e8801d0246000c0d28d38806b016c2ce849b092e124401a89c305aa0e942dc85ff112503be2cf859b0f4100d62d0859b01de054426d84dd063e1984072805b0936125c24883a505aa17fc01a859f0b3a166c44e88930fb6128c69287650f2d0546072809b00b6167424d84970922271c1d282d5142a1b141c9889281df16842ce849b092e0b542ff889881cb016c04d8a030c0a276c2cd85a10e62136a04dc05b013603bc0d380ef00b6039427389fc81cb026c077805b0a760394248848905360a5c148828909720bfc0aa83f3003a107c17d40ef813603940ee80ef09ce12e41c8859b0b3e14741d68787003215dc2ba805b0b3a167c2d088dd092e12441d288c902a2054c15089cb133e13dc2bc81c1104d0a8621683d50b220e4c18582a111d217ec0fd84ac8723077404d80ef09ce00642b8805b0b42167424b8491074a349446441dd813603bc27380190ae2157450e84e7003214f40ee40ef8136167c2cd80ef0ae2283c28e83ad0f0e1a544d340e5813603bc02d809b01ca27f427384bb034f157450240e581ca069c04d81dd0a7a12fa0eec59b0b3e34dc28e41a78136166c2cf80e50a3a0eb417f87610a76167414d829105120bec00e822f02b2173431385de81cb026c07281670ae228742ae8a0f09ce12ea0b3c019096200d2072c0e50ae203be00c803509ce1e0a072c301141d026e02d859d0b36026c2a880ef01ca2882077c59b0b3e14741d6809b00b6166c2ce8551140e274442b8a1e81cb281c2d0859f092e12444e883a5143e284c1c984e70a52231a04dc513091a0fc402d859d0b361244244841f0aa6274c04d898f041e016c0a6815b02d224e400f8133034e000a04dc20f0722083c26080e512e2026c4bc85a503ba12a409a82c10b3a167c2d088dd06fe34cc1d688250346142a072c37f029a0df40a580e501c60ec40b481670862054c0aa81050ba61e340778395072e272a1c8c97b143a283c273801901ca038c1be814b04d2117c1cb839102a605542be8d5f01dd144e02d859d0b36124424482910512349c20f448d87e2016c2cf859b0a3a0eb4115837f140d0bbe00f806684571a546944137810e1c8203dc1690299016e361829b05220a24044805b1a8635dc117813700f620ec0bb822b0f1e2782115c6e30a2504de02d8089107604da02dc0890d860dd42d0859d09361244244829105121a8c1e0848d0456000c00f801d05de0bcc03d8d61020e35ac07c85a900b601ec1488289045616842ce85db10fa21cc68587a50a7a12aa02dc7c50f9e1bb43e487390866114429e80db04d2016a2edc07b05220a24115859d096a176a3d2c07b05220a2411585a10b3a215442c84b110a51dfe16f82bc8d4702241c482f3000508b600b822c891b12343618291051208bc6b3448d8112125c24881c10756000c1798386826f1b0c14d82910512350c6bb8177045e359c6a1849b092e047c16a85ff091a04da2e4c4c10936124424482e106961a8c19383130f4a1722351c4c105c2126c244834b09ce16842cf859d117e22f427a88190f02047c35145c98b4216743bf89e1115e228c2ae85c912a635ea3fcc0811a1d1fb62d0859d110612cc44247e786060a8a3d8c15b02ca1ec23edc50505691ec6097898a89c30c0c0a482eb09c217244e347af93f20c0c4e845f38be625b22f5c5eb09c316842cd814909c20baa3cac2d112011e4e10f814c8f2316742cd87928af315e44df839712951e2e2d0859f11221e44251888e8ecb04b428f4731868e003449c46c594160b144f046618b42166c14d828902ea05cc1a384da8c8714a4286461f87820e22302c5a10b360d0426d45f185fe0a922f7c49709220e041d2437987260de205fc0bf00cd17b66c384ae8bd7189c0a545b993fa0e4c506457987260e744a745138a261fb2296c3c7057d144e2d0859b0a261fd2295c3c70579144e26187f08a230b7c15d44eb942615c450744c9817e019209bca0b0b4204bc4c8813713a61d943ca85b90e6112ae4f689d1058a284a246c5a10b3613ac2e487f909861ff2221c21f034104de4848a0b026e2642212c4d90b1d108e246848507d20f8c6b6440f887210821fcc107075f020441d438d81060e0e0e081aa84e709cc083433d8412035a195c3e507ba0ae2180c4e709790b8e2b784ca842b31640048a8083bb14a425541cb800e2a5a0b0cc4502bf001c549409d80c604e40b0809d0606213c193815f12a6072a0afc84f064e072c6cf815f1549072e2f58cda813b05840318139197226f44dc84e70396133c4a9831f064e0cac04e8d811945072e4dc89bd0396328c1938da08397056c099812f038e04d4264857905cd0586031813903aa058418181cb12a605240a68c2d1722055410e8b27130e32620b0ccb91892058427381651a29072e0b28c631b3e29f20b0ccb9137a26e462484e702ca133c4a9832b013a14ac2558137152d057e264815b116d04e618080630272057c17382e9064e100c301415f86060584181815f064e0b8c47f89af13660cf20b0ca0105d6100c0048a668273058409c815500c607540e58d85063e0afc1d6861b03ba254c5738c11169a301c00d88c50006)) (q (ReplayFast.packedGroup 6 0x16460298265020915ee0fe852e8af3002c6c74577880a0df22bac3e507ba0af22b4c01f06860be229ac4f10c4635a2292c2bb057e0f7c16f451f868e0be228ec3e10a69144e0f381328a1715a42b68483087a163c2ac43298a160ca4196832f19050ca664a83291911142e5b48b61064e2d8a238c27508e109c6138858a89c7136c0c6c4e3031a35a2282c2bb057e0a6e231829a89d70c1415244e188de09ca261c40106f912ae16882a4895305c409944a7990e0b1c63c431b878e031218bc31b091e0c5a252c51f0a4a0f8429c449f8bce16aa24dc2c7054911c62388424841308240604497858a0a9a248c54f05c90a6e1ef829a891b0e74153403b8226045c01d4489822a045c0418d52887700240078a7a88370f742358290882b160c28e43f389ba138c465812e877f106417d43b1803e0bea1c8c3e10a6d0c8604483c307090c2e105853885db07dc27a852e85cb11b4138851b0b150b5e1f7820d01ad00ae16b8027005619ba16bc6ef00521942150c3ef0a71073621d8441070d006600c81cc853f006420a429b80320b5a14bc019122d0a4600c849e8467006414f423184620a04119428987e20c7c17e426787e21cca120c0350ee508ae06d871283f71fcc3fa853d0fdd07761ce8500834f0e5c1be41a588be09a42fd417f875a226a0b3c71d0ece036442e41538f8a1bc406c873a82a31b2439e80dd0e71051e1c0841c826f0154173409f896212cc3da405b80b6207a024c14b096e152201ac87701b21cb200cc035009200642cd85a10b3a027c2a989f909ba056c0a6822112d9027e2cd820f0b42006438a84dc8093012401a859b0b42006426d831f0f221ebc04f859d02ce1ae409b88d7096a17aa09bc035080e17ca04fc0350ed1016e25987b88093166c2d088d30033125c00c849b05bd00ee0f080c0803300d401d89f3003204d44db89f109ce1e54256403b803200d424d84910626047c0248a0b141a270c18181530076069409b81468093006408f849b006a1244189811d02fe01244e38303034a027c250805a813f167c2ce88b309661f5a024c17f0032047c24d803509220c4c08e85a10b3e167424b848905360a5c148828909ce172415d834f034a0c0c1848151122a209c46e801b09ee000c02488c9013e0eaa0d2c5a10b3e167445788ad09ea203a0bfc49b006a12441898a150b42272c48684e706060b44441414782fe13aa077cd590c25039642382a681370e4c1534019806a026c00c89f109ce03944f889f5136e16842cf859d0936125c24888dd0c8214a416a89f7077e27bc1d283931191039601a89b70936124418989f513e2139c072859d0b3612dc2ae89f90aa6083c3d8814681cb16842cf80e5115a1e6c27984a70545006624d803509220c4c04d85a10b3e16742cd8019141a270c181803b02a604dc5078571142615440bf88af115a03bc28285ef115505fe2cd859d0aa20fc426182e482a700d441b82e6826f166c2cf851d075a270c1df89fd0b720dea00cc0350b42167c2ce84910912139c00c8303139617240a888dd0a521c141df8137137e274420d840111ad054618189cb006a16742cd84b70aba1ebc2a883f109c104de2cd859d0aa20fc42cf851d077e0eb41bf89be8033139c00c849b006a124418985a10b3e166c2c8849701ca22b43cd81fb094e220c16a813711d2054445283d5085e054c50e852f0a3a18b468588a308b60c8430c415383f615c42bd8301048205fc133415193960e2c15141378b42167c4568497092214a407784f3074a0efc15189ce813700d42cf859d0b36126c24889f31416026c50b851d0626271c50a830301ca157450d85510aa617bc10780ef0966052a077c5a10b3e22b427988a481cb16842cf859d115e1e7c25188b28137282c01a89f30b42167c2ce849b0922271c1898303142a14a4459879d115a12cc25287d70546048427c881080b71fb43e84035806a039404d805b0b3a166c24b849105220a2408e83a501de05442a8855304560fc41148d410b42166c24b84890512181426d84dd068e0f243308107026d03be248805b091214ec20f80ee82a3126c24b8a1b13a2287c509860507260b54255878a81df124401a849700b60e9408e80e50136126c07781510c0a0b544da89e713be0e4c2ff878a82a316842cf859d138e285450583930aba232446684a30f4d03be2488035092e016c1d2811d01ca026c2d0859b09360aac16a80ef09ba271c50a8a0b0d8a0e4c3c540ef892e126c01a829105360aac16a80e502b2007417d82ff023a016c244866101de0f240a8855d143a28341d9866c82a300d40a784be806b00d4302809b01ca05444e388571429054601a849b092e0eb43bf4035813616842cd803513c213740ad81490b42166c04d89e109ba016c33080ef13d203942cf849709220a4414481551232007400189b5074a279c4ef8969010e0e4c294822913460874436403581ca026c2d0859f0b36054426e80350a3a1a5469483ad13521e1c50d4035813616842cd815109ba016c01a849709120f2438081530b3e1f8c2d087e114161e0425087d282a7168424d849709660b544e386c51129054601a80e500b6168424d849709221984077889702a20ecc25982d5074a34943ba8845111d0546244849700b6198407783c901ca126c248815105aa273c1d28d25141e) (q (ReplayFast.packedGroup 6 0x179c089827b04d203ec132826300de1bdc381852f09ae1c3c328835f002202ca00ac015093a0a643208117002a1af413e887501a6045438681190d12044c3ac8109051e124c0208034819f17040674041830e0f6c0fe8243008203fc07e827f0b6e170410d4041848610dc1af818707b607f42fd848101f602942e280e90081034e00a849d0532166432040358ada00d200ac1050232044c08481150482059c06c823b0cca005423c847f07a20f6c3b6877101a604ec037818503f20fdc3d941f98932044c0fc830b0e6d061624c82950c9215f428185368277126414a85150a6d034e089811504b2097c3a784d700dd0056089816701b20464332823b048204140848115042e1cdc00a818503f209e403783ff0ede16641af831304b21d3c26b87710946034c03a85b30bb204ea069c1f9030a005407480d30b7e16f409d431383f2061400a827f062616dc22f43ff8232044c3328109093a0a6427784d30a5e1dac032874106b616d412d88e50ba909e612081f90232044c06c8665030a005411d8109093a0a642c9825f06261ecc13f80e90c9216dc03a847b06be15fc3b784c109dd085e089816701b204643328241020a042408a828f09260ffc10b827903e207f43a7877103f61dbc1af84d700de145c28185190eda115c2be86470c3215b42c0451789320a5429b44d789320a5428b8536842f085c26b452f893a0a6426a84ee89af059c06c81190226199426b83f7830e0fda26bc16701b2044c24c84d706161dc226bc16701b2044c08483ff047607ec3b787b30c7a0a3c249856d02ce08ec06c8105022604542c087730aca13d4259874502360542258c0d308bf03a403a43ff822616641fbc1fb0edd059e08a828f0926059c2b6872c862700540c285a501a5059e08981150db60974120823d04fa1cac2ad81fd07b60fdc2aa8595022a046432a848b0212127414c82871ad21ca40c3835f0f6609fc31785b70b82059c29886210a0613042c741678ab6155408a8299093a35a439484a10e3218f431781190caa0d7c1ed81fd0b2a044c36d8105021212c40b383130aca120427984f501fa171469180ce86270f6c24c848b093a124c14385610af6140c2c78313063a0b5400e834105f90fde2ca81150232195408986db020a122c084849d05320a1c1fb858b00de117c1ff8d690e52061c273863e87ff044c08a86db08be165408c865502120ffc394818706be1ecc2fd862f0ac214ca1ffc113022a1b6c22f859502321954084849d053213bc260857f0c8a191c3248d590f6614cc0be85610df2186426b835b0e450fde28181050b2a045408c86550212127414c8d6914221ca40c384a309661ecc37486f30c5e0bb408d86fe827b022c0d6851b027909f624c82950a71084e24c82950a6e044c08b827c820b122c0898287022e14ec082858b042609f628b8515018d084e0828493051e14ec2b58113022a084c13e80df01ba1504370427d8a76122c143858b0a06163408c81150ca209f41fb85f701b6193c1af835b0e1e134c38443f78bce0f6c0fe8493051e14ec2b5822b0b2a0ffc1fb81190212045424e82990c3218b46b4852f0abe17ec31180db0c9e061c38746238232044c32e81870eb509f6249828f0a7615ac11585e709160a1c2c6858b0a06188c13e4651822604543ae80db0e2108ae08981150455188e08c81150bee036c132864f0dee0d7c26a870e8bef0464089865d06be0d6c3ad84d30ead179e0898115022e1aac06d86ae84fb09e413e83ff07ee04241ed86190c5a179a109c53b09160a1c082858b0a06124c147856b0232044c084849d0532045c6b4865104261d6434488770d7a21d44398595048607f41ed81870bee02942e187b301f6086e2e280e9019d084e08c81130212084c10d824101b21dc43b986650c461dba328c1190212045408b870d0e5a1cac32a86ad0e52084c10d86238b2a07f41ed81870f6617de31785e78aba14ba2c0c0d9086e1dca120c113022a045c35980d90d5903be2cb81fd07b603bc298410589260a3c29d856b0232044c08a849d053201bc12086230d1204142c081870c81160608a870d09260a3c29d856b10ee10dc12181130eb2117c13485930212127414c85e70f6619242c085030bee19066b488728bef042408b86bd02321a2424c829506be17ec1ed853710e9179e08b86bd093207f40fa88750bce20120fdc49d053235a2082c493051e14ec2b58113022a01bc12086230e1a21dc121875908be09a408c86890b26127414c84c109de21cc262818706be07ec08b86bd02321a24089875902120a64143817502ee0134082882f025a1e2400a81f90bab01cc2d385f6820b07c42ea81048c4f0f1c0f480c68483044c08a85430a7e0902311c113022a14f4115c22b0ebd18164b58309122517fe04381a88bfb0ecc44d45f38d820afa2f7c5df0efd17ae0b484ce8bcf081c29c45df857a0d8c15f45db871602b22e9c395054d106e23a858a839b0d840e6838908360e1a2e8c17500bd173608c8115008917262c184da8b73046408980608b570464089834300c111660898117011211622d4c55d097d169629185aa8b43090c2b241a3834603022cfc2d1058a23f2102c20503fe04c20a3c43908c6051a0b6c16d04511676149828b03fe0564091459b830e0d7c14e40b383fa0f6c06880b300e5) (ReplayFast.packedGroup 6 0x42c07d42b78012292209ec30f027904de07f813684fb09ac13e42a1876e15d41c2429d843a0a6e44581a08413076c104813084fb09b4099427b891e12541d542798b061542134c089070a0e2421c83aa84cb10f42b3425f858e0b14525425b843a067a120c1e10bfd010e02181a6847f160c08d422b801e08aa11ec08b035108e60038a48846f0d0415f422b800e291210dc01d06720c3c17c4217858a088a109c009147d0626360818883f7141417e41cd88320efc0e682fc83f310e414841f196b606960038a4c83130cec1534185875a071c0b3c5270a4105461a0852c8237007408d82fa827b0c44148413b86820aec15f82f905360bf209bcb41073a2e5208dc311049504261f182b8820b364417e40ff87260e545a140fd86fa010e15483f1008503ee2c981a481df08042ce40df886e168206ec00d0af1036e044861e8077021c01d40d384ea1092065c01f0b5502ce13b841a815f0834150409187da0cf2037c2d1054d01ae0f4813280af06240b940418a560d4201ac80301a100561a382fc80230a3c00a80110232124c077856b12fa00d402080570a8214f434840578d1e150c3534041802225f4249828f0ad6122c143858b002a004408a84990232124c08b89770aba195c347864b043e2564244813d128a0ea4048869c806b00444be8493051e15ac00a811900ae1a7a00ac011002a00d4020896b0086007c036404385fe0bea020c2ff0232045417086050096053c022801b00d6249201ac1150022005408c8035029e055448980af008500d60088015093a124c020803512d60c6409b806f124901b60278924806b004403689250292007c08c8113006901b600a806b80a60522020c011022a00544738109051e0a6408b80b31226056437886b70faa1f14215845304ba08ec020896b01a614ec1d8840b124a183c306806b00da173c3d98611019603aa069c28f092615ac4be85410fb101061738041029102ce2e680af80360074492813712d5029620082e880df006c3fd85b8802b0a3c249856d0aae00444be801500af15744bb4015822600444be8493051e15ac02b801511ce1dcc3af842b0a8608ec3be806f0432044c08c8669030e042413f80af01da009401384be80df045c08986b503e207f43a884d70ef501060ad811902260c7c0204057853212740898493051e015c2b5801112fa35a43ad876f0a821dda02bc7e5093a0a646b4805680830194020405789260a3c089856d0eed00d60ad805e802b04540898015006a1b82020c057124900d6249828f0ad9005608981150db61b3c008855b0a82155c4be401189320a5408c8113021204541478493022e041400a803501be0374354864d03f61b742cc835f008202cc260801100de156412f856b0afe1b8411b84290bf20f6c29c86de802302cc2608041022a005401a80df0232044c06e864d03f61b741af859902120a3c24980d30022166c312861908520292008c015006a037c06e80d30166010408a8119022619340fd86dd06be166424c829502120a3c24980110a06160c2b586e1085212cc30981511ab214e436f84a305da1b1c08d86cc8023034c08a8119022619341af81870b32045c3548499052a14dc36f81fd01b6045408c81130c9a045c00886a881b7045408c81130c9a045c3548109093a124c06885bf0a46169c3098075084e008c18e86d28167045400a803501be044c06e81fb0dba041414784930ada03f405940d3822a044c08b86a907a20f6c36c813b0dbd010600a81150226122c1478493050e114403780fb022a005401a80dd01be044c1478493008208f4052c56d0dc1010601a801501be0374089811508a201bc22786d509b21b2c12d84c1022e1aa422686d902761b7c0fe81190c9a07ec36e835f030e0414084862109421b4415b80ef05ca27ac099800f132d00d608c8113093a0a6401a865d01a607ec00a85e704fa19441ed81090226045401a86cf0856010406d806f08a2029206dc49d053235a40898035008200542f3827d0ca20f6c08a86cf0856042406d80a5890207f408c865d0c4600442e180a50961036e00a827d0ca2044c08a8035020a0a3c249844f0eae036c3ad80ef0ad6284411584b30946054408e873481df0a3c24980ee81fb122c1478493050e03ee2c680ef8ada155a06dc49d0532134c2774041822600d424e82990b320102069c35f008335a43ad4035851e124c2b68035022a005406d81fb0e1e010408280b38aaa28642738a10806b046408a801501b6193c0fd870f06be044c020806f0b2600d422985e7020a126414a8109051e124c260857f0c8e15642b5822b085218641ed85390ca1010608a801501b6127414c80411ad21c3a020c0150226045c02080b301a61942059c119022a036c32786f706be166422985e702120f6c05985f90f861642020c035002a036c24582870082163c28182130ca202cc00a85e707b607f408c811501b6193c1af81870b3200d42298109051e124c07785fb09461b9c2b6822b047208fc08d86fa81a7135c09d80c68083046408a80db0c9e0d7c2cc84530bce042426084d90e12015405980410ca204ec38583d101ed01061ed8040816704541478493085215b4389404182320454327835f030e166424c8109093a18642fc86250c020a7419a84a105560b7438340358232045400a80db0c9e))))) (q (q (q (ReplayFast.packedGroup 6 0x10c0408097175203f45f0849717b60c641fb40fd810202245ee4043820a025c07e8145072a000461188c50086306a0a2c089183903f60438105028a025c0448c85072a00044aa80fd190505160a2808907fe041404b821d1a3e337a11dc00b170907f60058b7c828b022404b8105028a041404b8d3519ad05166c688c519bd03b61e387aa812f025c00080ed028a34ac0438ba4828b025c076833b06a200046958087092e0a241cc40ed83f6021c044809701da05144908c90828b025c2d0831f0b020d045b285a5193503b6171808b09a5025e0008d2b076e025c0a28bb307260c2c41484b0812f07ec04b4099878e148204bc3b70ad615ec0da839d1a3e026404b82cd055201bc27f8501047610dc0fe830d01a218a407643b7924210ac2c085ab0b2215841db857d872606221dbc21d076e0a742be45918b5610ac2c8821d0ac201ec2dc45ab8b6a087468f8089053a16aa2dac21d034204a40a6442b885608740a681a102b6071c09481330b6910ae0fd8d35085516e604480011a562fb22c8c089010216422dac081177116ae0fd8c668b4b05a46b145a180020afc15d82f907be355a2cec88712ad0e6659d858117850b361668399054d16465f2858116811636186815506011606000818486172ecc1c98baf000215845d884e706fa0fc417e831f068617ac59c428997960e4c5e38001120e2f0c2b08bc902d20df41448d6283230c2c20b8411032115fe10e8d0c86170bf418582fa8afb0534686816916b515e60058b42830b032c0c24561800208fe1a0813b093a14920fdc3951b12174a05fc0010f5605c42548349017d06162b4834303f504160c2823f020a13c60438560820b04140c2823f094612b420184d7010e069c63e44d7810e02045df423f810e0614082823f09e2352c171423f830a041426b88c5020a0614649823f192d135e26b890706a115860448c7689e3022464844d781022f0a256c0871801128e0438c748677022426b4185830a0cec2ac84af1a6a022465e44278b92063427684f0830b061419d8105181a12b410e8d1f19650616159833b094630541cb81b5034e109c2fe837b09fe0674200818519a1109e0da8397034e109c68f4559811202045e844af8112303a256c081179d128e0408ba688ff00345b7433b8676087423f82c509460f6c0cf814f035e048c09a84ad095e12d427b82a2894711fc16284a30ba600240448aba894711fc0828d4b0ab111fe19d821d08fe347c23f810519fa23140448d0488ff0cec25181050ac2125c044847e8ac302045f344a38676041467e88fb09450cee08285790afa0e744148561067630a22bec57918720b142e9857b811230c22bcc105028a12c46a58907187115ae0448c2c8ac30224613455f855e0a922acc08117d112c60408baa89472fc40428d04892f0e4c4aa442b811233da1e8c2c7155d0516044855e820b02241e88105085600240a28105092e2c221e8c10507a2128c23d84d28947158408284b10ac2041423f43d18ac204140a28b27058a0f442ac808d094515860828cbd1a0a051423d8b2a89af020426b455f81022eb22acc089010e2bf21e8c08901022b4a082c087028a0f440828af90002020463e8bbf180205540d380e907e20bec17f802e8aa3160c2ac442582b636a21e8c3d1084a14f6004849782aa052c10e8a66884b05145878081084a34d457043d1892e14640aa830d0296175c10e83d0892f020424b452f843a040a295c30d055114661ca85178d320dea285c17107e5125e24b82c5028a0a9c277c39507262b6224bc14500022cc41c9808100862b5223dc30d0bad08fe1c98496828b0224277808908f608fc607821d001e052c0a68145189111ee044847b09df08fc00480871515135e0438bc489a7021c64c447b811211ec11f847f09630b1404084a3894608740048d1f14b9128e2468bac88ff30b410e80811a3e2faa23dc23f186208740d0800f038e05344448c6688f3050c091442b810e31da19ac00f13590b8e0448c98847f021c0408105000208fc2158bbf18f631f46008c7909ce0e5c0d3857707e2320417e82e3066910ae212842b072e06d40d385fd1a3e0dec0ce850109fe0fc410783ad038e156c2ae852708bf155c2908cd08857332c60a821d1a1a05340a58145189d08fe0438081020a10ac5df8c7d18020e5c2bb8c81034e0dec1f883b3047e31fa215c081020a109422f8d35072e347c0d3837b043e0fc41d9842b1831117e60a821d029a052c0a28c4f08a7001c54e4425974e08740a6814b028a1092228c00d001e2d42215c23f182d109e10783f10fca1402171c31f05c510960078bb48837306410e8c808817162c1f94105820a0ffe1ca83f7800203f21a8c081010e2f2a082c3f7020a0d421fbc081001a0fdc162809b063e2d0c1a38bf31ac6255c0ad8135025e003c5de43f780020fdc1c9837d07e20bec17f849b14bd0fde0408bf087b708740a543d181022eba1dfc2c515190ede0408bf2820b0e4c082435180120204531433f8012290a19ec1e902610cee1ca8496866f0b1c246418d8b0606342e4433585f6154417f892a86330e4c1ca8be0820b0004082431387e2069a188c50b1af90c3e1cb8954832f11942074191803a04f4148833705f1011e0c88197008d0c2e19f813c85cb039c07142b38806186c15982ea81f7) (ReplayFast.packedGroup 6 0x1f2c12a887d007e0a4625b885e851f013402a8287820e1d6a067c0a10d7d00fe01f84851aad00fe1b384470492095443e824f100e01841e583ed07d60f9435f887b10d607d4049803f019e178a119c361052d082e1a484c90f55080e0aa88150a82052a0fcc3e10189073654282c5150d068e0d18a85077e2a1a0d1c4a7032f0b241688c728323163c083417f878602ca0bbc3cf01d505d60ba8b03043a2baa0bac221043e2b7a0b6c18700e505661468293038900ae06180c907d200aa09ec1e902770f1c15e85ef07d6148208cc4e70999045e1c28197071104561ee83c8822730d410f8c0481b70d8c1b685c880b306b40d4827d048a017a00cc0db07820162008c011003103660088190819700440e640a9802204f204ac0110275023e008850480db004414f406180220a4202fc0110465016600882bf08ca177c1c282a103f1013e0f481310a42082c1f38538802b007c00a403b818600ae10180d6804b007c28f4011805600441478287004a00ec1144025804a016414a829908f20a3c0158011050e08a4012834f0226045c0d14025804a00ec036802b00220464089828f05320a1c00f805f00c20d1c0ba803b02d900ae08c811305320a1c012803b009e00ac012803b00db01b4307892880db002c309404f8916124c20e804f08b21224007804f804a00ec22c898500761442012c025009e266c03680251342010c04a80d9001e2602036c025009e17e4065892d000a23da027c02508b2268400488f6804b009402784590112044c08b80c1038e34644b24025809e0224001849d0932116416a806d05ba124c004851b0036016418a802511d501b602780891076146a015c01f00c2181402f40258232045401587170d2600943e8404f809e01b405480d9092101b60278105009e056403680a90226045c06081e9001e023c2e24159809e02a406c800f13250366089811703d2041406040a9809e0aac08280958932122c08981171b4d013e0bb8115022e013c04080a9011f0e2c08981170d82030a027c199009e2534478800502b2248a036c113022e05fc061404f83320a3c14a81c5092612641d481770232044c027896512ee06d41cb86770e8617e4065806c809f124c24c83a902ee0664089828f050e045c1a581b513ca013c04780950d62036411486ba809f06d424984990752066414782870756013c1f88530809f045408986d70232194c24584930e4a1074065804f127d0eae1ca89c8869706641478295038a124c24c83a906960e541cb89c88697044c08a86fd0e8603640cf417793ae066430f8159819617e2090c30902aa16a202cc12102ee016408e88a080b31024245849d069a05dc02c828f09260a643118159031a0eaa0bbc12100b21024245849d069610ac14c828702ee01aa215c11902260a3c14c862900c1102609080590226045c313405980b20a3c14c86290812048402c84590bf910262fc803b02410166090803b00b10b76215840880b317e42e8848b093a11641a6805908b2126424e82dd0856002430640598932127416e892f00b2102620489b08ba3056c6ba451b801a00244774491801e2632090c12109222614288c00911e91246090800f0913001c47e442b8812270416488f8875717ac2ff434f811210aa090c11902260a3c14c828702b2048400d862f0ba10486147829902b236ac1438057051e0a640ac8511000218f43128489093212742498121069e0eac2f782df1ad206a40d582bb09ba0c7c28d8491070e213c4e68139137518f6147829902b22624311801b001624ca312c48b051e124c14386248c5f0464089834900c11446143848b051e124c114801108b210721a7c49909161274311801b069e1442314c01b02b118961178421002117e624584930bf1188e14782991b560562215c48b051e124c1438087085517e620e85f8885708a4215461f9206001449b4613800e23ba307c005001623d202cc11902260162306c499052a14e408c811311de2414487890b0a521a5a302c34702e917fe008828f050e08ba2cfc043107510262cf8905058e277202cc73f081219d402c865e8813046408984088bfb122c08c8113093a017c0308171069517e614782870a6308a400841d983b214c2063c3e9018d17de098818b026517ce1f183e9070917c60c9807e8bd70074210458f84de0312289c5131836163c66945138a26338c2038c1c8a27100c2008c24889311242b640b18162000a0c7c18f0326048a0b7c16f0a25179e2f385eb0806101465b45eb9982101c65745e79832303c2008c0c8bb3022c1c345d58baa31246278397176917562ea8da3177517561ce839518cd0eee1dd80d70181173e15d83c88b9b0e5429545c5822e0454054894682130fb408445c182ca2e7a09dc01d027516fe0ca85348b7b001c55145b981ce06bc05645ab86860aea0c2c01f030916462008d1a8b1f101466c457b832601f22b5c0071481134e5cb8005157912c60b18b9284ef09dc2c7442b883a00421ffc40110661e121fbc00b16890ede2008d3a87330014541437f843e0a6a04bc089012d0d461528349108d0c661a18d968617002c5d042f7872615da171c3950be50b361a182bb057e0b041d6837f07e217c417b428980162e2a103ca7d000a2d5a00cc205003105161a4817109bd03f61038390812f021c6484043820a)) (q (ReplayFast.packedGroup 6 0x8745d343a980162cf21d3c04309ad0e8609e8bb4873f00145bb407780860e7c0438076873f010c040808717a631e40cf81b519890e462788d1f0ab10c861c8832116a10e460b1816918990e1e206806086bb14a42f6877884870eec064407d821601f20ebc43d0ad9073612c81d6832f065c0e64177848605da009c35d002506fe04181be84ef11d413b436f86de15ea1b1ca8f16d601a458041d78336075a1b0c2c7058a00a21a7c30d1b150d2e235846d09b50cce2c184a48647003c5f0432182ca2dd218ac3df06de0182176c051072e0e7463b42df82aa34ba16ec21d029905de06f843702ed00ae015838484db13a461f422984da064c11442d7801e3132100c42f04010b5620c82f4855b007c11f42a186120c0214fc1690f250a6627384b8852f0c142af82e6852b010c65d40e7805e0aa407385da85230a4414a842f08621c7a14ac2910e3610dc4534291885a10cc21a8726850f164c6b7417d953629841ce8ac080a32f145e58393177d004e009817d00a201ca112c08903c2089213ec2c5091900660448018844b06a41128d16848b212c6b14225848a09f42fb8286837f06fc112428f803e032a143c20500bd0a0e04480a884ff02240fa425d8ab6160c13c855307e2083c3fb837c84a711141d2424183820902119c1c300bd08b6619809d184d0836234827284031594304839e81b3007406c404d86de01320fac01d019506560da8db083270a04146817283030c340aa84be82ff010c687416d861a126a0a1c18b02e60a0c0a14147832601e208ac5830b92138c2768dac81f70af406180d505bd03d660d801d15c5034e06982c50f31034e48f8c1e81a3137c03a84da819f0c3415240b1858a02c2066c47b146502c61688aa4809f0f0c0278320815310641c34093832a080402f407f8b06137203ec59504ba0c8a03ac2750b1501c6142858a8053166c2e3802880a7061c2508620809b0a2c14683ed00fe035c3fc807c80830204056403f88d2041a01ec10b06b6015422e80f6806f0fbc1068536806b14541c8402986be05b200bc25504a6092443e87cb002e1a2c25b803d10bd005e124803f10aa094c3e58037004600a442f8447002e0f4c1ec886b0d7e028407a40178492094c3e580370052217c2238023002e121c18e40178516092401f8855009a21ac00b8281049e201c12a887d006e008c12987cb0052217c0298447030200d403a886510f601041478092802f005c03883e90d7d024e439886b06ba01cc2d785b30c0235641768503015221c41c081150556024a03ac2810492094c12a824f100e00fc42a803700461f2c014885f088e0134435887d00a600d4432818100820a3c1ae828b07ce01c403985af0c0201d443880a9855a024e174833280eb0a04124825304aa093c403803f10aa00dc01187cb0052217c223804d10d621f4029803510ca06040208873051e0d7414583e700e201cc2d9852307020e9c04680a1019a1afa038c017019e03ea020c35d0222165421484810b860104038887b051614e2038c5950c3218ec3168235050207dc27a82ed0bf6159428185730a76162c43f404180e221aa01ac35d022221f42ca836100c20fa435f81f5002e010443984290069014e223844b00a621941b0806107ba21c4226804110e5014e225845508ba113c438875b10e603d41fc8146809b08d4124825510fa00fc42a82530f9600dc014885f088e093c4038053011a013401181810502111c1ae831d052a004c03940538492094c3e580370052217c223802301e901061b08762806f092401f885506ba094c3e581810222095443e8595049e201c11a80410b6216dc2d3863300ea00dc435842f09f218542b284b7089614ec42f8447015221941b0806100a61afc1f18871089a115c2a540538126014a054c44b08aa117422d844f10e21d6c43f887302fe107a03ac235079a0f6443886bf017202dc418875b03da098c13f407187d21afc00b81f501a100de2228071008216cc29185a7049200fc42a835d04a61f2c088825510fa1654127880701ea02c430a844b096e217c01b807501a6018422580a906c2219422a844f10e2051c43940b1888a01c407a80410b66148c2d7860b049200fc42a825510fa093c4038477085210cc439885f006e01d4069823310ca02c41ba838110e20ab41da40fb802e035c35f40d387d21afc00b80d0816311141d3407583da07d441880b10d7d014e1ae805280e30104124803f10aa0d7412987cb0302095443e824f100e08d404680f3009a21ac05086bf07b2014e0fa822c809b16c430386330b4e0d74088859507a610bc27c839f0c2a15941ba844b0a760fec20f88728083092412987cb04aa21f4020829905210106124824f100e095443e829710f607dc01f885507ae0d7412987cb030201d400b86bf00e2013414582350502035c24a848507d221ac2178287009a21541ae805500a603ec43287f110fe034c26c80408533111c124824f100e095443e829710f613d40fb803f10aa0f5c1ae82530f96060403a80170d7e01c4088859505020234050886b085e0a5414c844b0c32184431686070a660b441d0429981aa018214ac04d05290a5e124803f10aa0d7412987cb030201d400b86bf00e2013412a887d05020b5c07880f3096e217c18e8295890e0d84083886500aa1d6a01fc2530492) (q (ReplayFast.packedGroup 6 0x19ac33981f300f900f637686eb0d921bd437281ef00f900e60b58209046500460088056806f0d0415d83670a49005e1a0803705020a341458039015602b4084824904aa03cc00b82bb011e0d9c2aa858700c1005e1a08109055a0bd420b82bb046e01841b680db09be136c05c8173002e04c201bc03700730d0419580d900720b5417a8439074900e615d836708820c7201bc341015602b408480d901f21fac22382f4806b0d2c11b4031827e050402f4017807a00e413a82db02e20834026803d006e09d416d84d502e213042a784670a9a04b400081a90a76062c02f823508e2049406080c9074200d415582bb011e024404680ad023a14941ad80f106a60b8400b805300b600c440e405b80da1594217805a80db18c430080c70f6e12cc40c40538e92027c3a3401786b208d402981f7037217746ad85e10c02179431b806d016e005c06a81cd0ea21d2c3a6842d0ac903563af875b09661ce200bc235018e03540e68263002e061c6b240d58f7e20fc259883c816f02dc063867d039a1a12063c45d066102de32e81cd0cb501b6085811108fa0cc4331405380da199c085805280db0d8c036819b0f8220e425a884880db005c43084b50f99014e338867f0d1a1a840c181b6807b09d416d8171000204b401e403784ea0b6c0b88001025a00dc01ec03d041a10e406383a4807b0e0413b80c8806f04b4000803704ea0b6c26a854f0a9a062c02f8235024a00e401e8053009b04b4000846708e209d416d817106de0132029c35900da02dc27c886d1082231c029869a816f0d6442688dd11021a94029c1ed00a501b627b84f503ee1a7443788431192014e0e68111030e096424f404d857607e201ec12d000200dc238854d063600c401c827505b613540b88467041a0e84047811d032a016c2798825096a204201cc27505b613540b8854f0a9a00040c5805f08e204b41c283b90152006413b806d0182035c16c803906e6051c07880ac80730c5c078803904ad00c613a82db02e213541ab854d06b213042a78001025a2084413882b101220040f98259007a09dc3a4810b0032062c02f823505b2203425080530c4219ec0c181470f7a00c4001403d825a062c13a805f0002153416d8171100207642a7880904b20f5426a882708ce11c405b80d5041a03241d087490b9e023c02688130cf610b401e41d9841a030205bc801024a024415d880d0742128405b81d90a12208a0fcc20d074100de29b803703f10e860608d9901910d6e05680f308390d662cc85950b2e23721abc35906ae0d6c405836f0cf1031e1ee80c686370c6c40b881b09e6207218dc3a1063622e21d0c4f709f2230a18dc4f5117509de23a827702e209ca129c007150904662b8811883cb079409d40af8156029c2ba825281330c6c0578098872308dc1e08b27075a2c2c42b8b30868b0e4c28b41d983e60762196c5950b2e13ea189c30510c501660f080588573336c65180b1000218ac66982b910762dfa15cc00515490a66552800516fd0816294850e80b317dc0008059040a06a214ac2c1063e0ae211fc34500c106560ca823f0fba13e43f4423f89ee13d43ef41958f7a1eec27987b8820b002c5c840bf826604c40ad81350b3a358a05ec007157501de12a84488003022403b80bf076a002c05e804317ee010c05e8105188a00040ca8c4d047e311c45880bd017e0ed40218298817b0f2418980bd052a0a7402184af032a010c09e8c13182e0d0460687a902723062189c0bf076a010c08282fd800a2a4a14ac31f017b010c14a82fd05760afc160813d017a305c09881350446305214cc00b189106560218195011202fc1da8245800a2a5a0cac0bf076a01dc2d28195048a02fc1da8043063e0cb42d08c0c832b065414ac29d0791096e0038a9e832b0f241df804304b60654627425b91da010c0e38397036a069c1bd83f1075a067c28084ff041e156c2a085270a12117a122c043020a021c1dd8245188a15fc17e4245810e0eec14e82fc832b02fc00583b4817f0efc1e480bf0086041465481b504b60bf205fc195008602240408087074201dc1d580bf053a303c60a8397048902fe0448195017e0a640218d9d052906560ca8043062602246244313832a010c5fb819500860a6408288b1188906560448313032a010c65e8043095e08741c84313832a0ea217dc16503a1065617d8043095a0bf40218081182a0e840da819511da0e5c27f8c17038e149c04c42fd8086041460542fb8532010c08284031162020465481a707410a6617d82990b02010c60682fd19620c4c2bf8c4686270a642c08043053a303217ec2990b02010c60682fb017e311c69880ed19690bee02182990b02128a14cc043020a00046508ca9194a302c1e583bb074e020c1d08299194e0c4c00a429989ce069c1f8840505f60bf465682ff063e0a645fa84ca8797010c0828c0b077e34d465443c9810e0eea1dac08700862d1c02183bb16ee08741da8d1f07410efe04083a08777010c1d58b5f000a2a121dac0011a5509161bd83ad057a0afc160831f048a255a1d5c3a900860414639858118ea010c45884ac8543055415043a9808613c21d3c043020a31cc0458ca28743010c0828bcd074e2f5c1d08043174e010c2ac8043020a2f344588bcf0b020ea21d3c04307562ed41d3829d174d0eae02183a71a42) (ReplayFast.packedGroup 6 0x116026804512e5013602e804d013e07040df838d041e089c02181a90016031468780ef1a1a053402f815b031e082c003857d15810316003857d1499027e0268045013e010c0a1883b000e23ec544405d809a003c021800b000e000c5538a45120e006c00f811a809b05e402e80c5010607041c6820f001601340a58d0f11620554570404d968e2554026861a818b011412940778016049a02ec045020a0174041838d1076343c1078103160d01761d78c74808b011403b892100b901de0e5807702220312084c39310ae0eb408441118086343c00385b5001628f2084c84f052a1f9a076c09d14e50316022805d00ee0c4c00388b1144d01de03b805d008a22c404cc09d182d01de02e8045020a03b4296831f0f460bec609405d808a020402e883b00ee054c00580071a6228f202ec08100060544048821d00ba34840c6405d8a5a0f1c02e80fa80ef020441d83c7049602640c880fa808f20ec0824045801e01140af804719c234c460e4047808e074c6988d21041e307c61183930a5234ec10284fb07e22502023ccef19d20e4c0378aa8808b003c02381110b0604240af81650036031466983031a360b9c1f8831f04f204542e484e300ee0112062c109018a339c66b8d9f154d05960b28cd31a3a2c5a0b2c11b018a347458e40c587260312088c111001e011c0bf815e8223003c02381110b3e329c16f8b048223003c08882f50236059418285b505520e4c61141659632059458d411b99ae083458a4111994a328465382a11609011e0078199024a07f41148583032605cc00e821b0236044403f80471ad108a6007800b170615fc5a4419380162e145bf8b6d041a2b220b2c30302ca254a023c36b008d05ce0c9822902e508ee6508063195507f60fe800f0476002c5bf890716d907f600781fc82a7002c0a942f982ca12c217accdd05be2c5a125c483082e161412542ef803216f2176c019011103f600780fc850b0a145c442bf90762942110c46f057d0226005822a80e332746488c05044201c43994035811200d2172c55d0e660ba4175854504320c1c192828684bb0e2c16d40c586f609741d680c485c710040d342db843a038c2dc819e85ab0c342d442d380122902156cb93173e125c5ba42ab80122932151c00d00122942149c00914750a460218752850b00145554281800a2a3a13bc00516f909d60028aac84df0bf45b6425b800a2a8a12cc571043e15742a340bb817620ea12accf919ee0d74679424999a60274670423f80122a1205dc17109520d1c05d82ee84730b141e8423785fe0ec211ac34305c508ce044883a841b0e4c295420982aa0b4a03ec15500f9081e2ae84ba83f315740aa80690ce507de3fd852c83db0e5c0f641f3861202920f7c4011af107b60da891082531e4c094844283d7001c55041d9860a16b20ebc1d70d02358c66341d79ac633220c8c0b503210746099812f038e04d41ae41cd86fe2a8207dc5df010203ea07bc10b01ed06ee1cc8b5c8373001c52b41b7801e20b20cdc0071559014602882ed072a32720cac00f0b7906360038ab28317001c558418382722a7a0bcc00f02bd05de0038a94808b0dc402241738b0615440eb855282d70e545f340c5818a10520a9c007149d05460058007148d051e1ca839317d10516044828e8287002c2b5412d8112032a026c38b06ee0132088c21b03190426012834702290416003800b148503f60058b7e81f3002c11c40e9800a2d2206dc39500dd03660a285bf114103560048a7081470c1405140c7864e0742062c52709f503061d98784816f0c9c0b2814d05d6150c26840ad860a0aa2055c00714e9028e15482e907160fc42ec409f800e299204ac0c109c20312048cc0d012230ac1c98c2900de29aa048ca6b0122002460d4091984e024415e85ef07ca2e8a048c3c1184d023e0068a3e80fb087c0a54075843e351a038c401080e3012036c19101850186137803e80b70bd402bc339047d00ee01d80c880a7014c10e8221191d014e601821f1849013617280ac806b0f0c498838880230d0400882bb02a20afc1e2803506da138c0388534806b00441a084df09b600d403a403d88260e1a019c1550065005e00b84e28073106c01bc221043e300200bc0750b16137c1428dac80230d0415d823707be158400880170152353c16a401786820aec2138237075a02542b08011002e0aec1608039006e014c0dd82a500ae03a4026803c80af304441a8c1480a7014c587889b15a1014e27782a2809b20d45e9403d854a2f5201cc039054a2f5c44d8cce80732cb465f8bef004e342201bc2a5197a20d465c4027873a14aa00bc341057608dc1ef83ad012a158400882ad05fe0bd41f88417082201841b680db09b615bc00b8391004e2cac3218b2c804f009c58883791669009e3218b0f09de0dea00bc30d002e2a7454c8643153d005e1868017000a2de200bc0170c860e7a00bc00516e5004600b81c1068200dc15682f905760bd42088417046e0f7c030836d09b6162426f801705aa036c270854f0a9a004401c8173052605e400e81930fd6050c2b780fd075a0c541f881af011a14ec0f580c101460a44013803d040e0de449d8b50807b00f41bc825b1b62094a01ec4d30c860412013c02715d22c0457b8d311669009e0aa803d0bd20134013815302ee1f62026c6710cb2)))) (q (q (ReplayFast.packedGroup 6 0x245414075950200145ad407189de13f202ecbcd17be367c52c40078002001c3a9807080a3087c60c4045875a059a003c071000e05440bf817680170004687400780ea0114028805d001e041407c80070b6a002c07f818914d101760008d0f00e1014603a805d008a094c028882880eb0064038800100ed01c603a805d812601c403f8045015601fc038805d0126025c003800b01060e5411a82a9061a288a041ca9b05be28b203fc071016e0174041807f008a021c5e88bed1a1a010c10781bd0152027a043c07f0126001c07c8a97157615a41ce8d3c80e3001c022800f02f201c4043807680bb024c008805c813f0c440d64093808a02b403f8093013e051c153837b05820eb415e8194815b024c0bb409f99ee33cc5f2809f195d024e05c80450126001c05640b980fe020c05b8007013a2af205bc07f016e001c00081e5001e05e403b8aa7041a28ba05bc1e5036d02b65318a53092e295a049c007012502a611381df0c39024e041807f001e024c07681e514d1024e47d830f153902160048a568107021404180a901260114055c0070156295c531834307260392055c00b000e28ea049c08301520214049800b000e2a8411a8a5081270214041800b000e024c0828a4d05ee28f202ec08700b902a6043805d010502160418085012f021c3a9408581060214008807f000e28cc16f8ab88127021c41d408580fe06da041c0970126020c0218d0f010a01140a3837d00162e3c2028090812f02140418cb3008a01fc04b8bce810b024c04180450152010c68780850af202140218d0f008a0edc1fb40858086343c1ca808509860c2a042c3951a76130c04240938156062c04180ad0afa024a056c1770157020c02280a9118a02ac022800714c502ae1c980ad09862b6a054c083015201140dc40a988a60b8c0f540938106011404980a9028e02ac5ed82a7058e296a055c083012602a403f80ab19ae144c69d40ab8152146404140a980fe020c0498045179e32cc04bc5e7034d024e0228093118a025a049c04501262f34022894917b22f54054838f080202dc05287a906aa1e141d982e48153130c5ec409381260e5c03f85e706f9025e19183b7001e2f8a049c00f1951020e03f80450106001c52e40838106024c03f8199012e343c1444093812601fc6c680bc813f0e740378aac812701fc0e54089873a0a9c0588ab719b60cdc65c4085880602aa041c07f033601fc0038a331576048455f40818612031203fc00f000e01fc0408045003201c60388a2e8103006404580779a1e022203ac00700ea2a140038075008a295c54e88ed001e071c0e98a9302762a7a03ac007008a01d400c8077144a28dc519839d031101de022800700ea011400c800b0a560b7c186813706a205f203ac071145e289451b827d146901c60078a59004e2a9a023c30d095501160238071021e070411e826b008a049403a8077045d01d6022804700e2043c0e0823d04d60494077822f051a091c23c407180ea011c00c812b00e2011c11987f900ea0064022800f191e2bec64181d9180501d602380450032001c0078129155501c61768046809b02e405a80fa808f013403880750106011a03ac075009a020c040807080eb01c402680750afa020c41d8011008a024c0058ba10bea2d3a03ac071009a020c02ec83b01110136038804d00ba0ebc63b8045198201d45b8405d809a01c4046805d00e2013402280431076002c0948b98810320ec07c404d809a02040238070809b01c402680431076050a026c07100861d4c0228043107601341c9808500162e7403782be810b0e4c03a807d144601bc566404d834a01d40264077851a0a2c0e1808480e301140928077000201c40e081a9035609ac117828d051602160ab847880e3011403b8085013e008c04680a900e2087c2218793000e29b40e781c902ba101c07186170a9102a66608d071b3e2afa04fcc9119f601d43fc8b8a810b027c05480450b220212054c09f008a00042f3803902960ba425b85491902179c60c825d06f9027e0228077013e340464b80750ff22e3204fc04500ee027c1c980a90aee0242054c39319fe01bc55a409f808a31d465b80750ff22dba042c907009901de022808500ee0c0c04f80a9164e367c51940a9814a2cdc59983930fce0b140848b1e813f011404f80a9018b080c17440a99a0e352c1898ce2813f0294022800f05520c4c1c98cf080ef01dc5908b2516460e4c0378a3080ef011403b8cfb19ee055416a4077808a01dc000820d02aa0c3403e80e70382325a042c045010a027c6608cbd02422c2204fc001008a027c5878b1308021ccc174820f043e0e0c6d2409f808a07cc664815506120a8417387ad199902160008045160e32dc081820f043e0e0c63a4077841a3402026c007158501160228085009a02a41c5828f03ea006403b800f001614ac5644077808a0134042828f003201da049c1630b810136007804d008a0214672807f8032057a026c045001e0bba022c07f008a0e34107804d012600440c2809e812701fc0228083009a20ec07e407f809a011404181c1071a083c06281a9044e06fc03f800b029a052c0ad814f0246024c26f80070692292203fc14d0296056c0a781230126003c03f8248818b343467a8c2f0016040c1568d0f1651027e17c814c80bb002c19d883b16c9) (ReplayFast.packedGroup 6 0x640d182a7026d005e00b836901a100d6007816f081500be00680dc805300a408f813080530894007811f1142071c0d78029008e003400c8005033a2a1a014c00f044a047c00188a1005207fc0e2824f04a209340e38159035e09c401b802f09c6136c1b88dad00960674024402f863e00bc4ca83ad006900be18f801907e20184179802b075a00ba024c04900262b3c5808337145501265428af918fa02b40fc8c80806f00640ce8c8b178231cc1ce808a806b0ad400680bc805f0bac0a88239056900a624283bd04d1006e0328067003617c2007c00f003200a40178037006a321c00c8c8909ce002c0958169009209fc19484ce8093002c09581690032323c08c804f191900de014800f003200d46398afb191216346434035844a00be0148007001e006409d8c5518ae139c01a85bb0032001c62b8139025603940ea807b0106083c13f80ff1ace043c2ae81af03ba2eda014c00f003200dc014800b024a01cc024802f163601f4676407380322c642978c1e809300640058049160a01cc58a80779b3e28ba039c019001605141bf8b1e8093139c00c8155054201f425e830d195a051465040378052003c00c800718aa315c62284e70b7600d657880fb02aa12f2014c00f0052001c01780ab02d20b74055816903aa36a40488033803203d4096402f801e006462b804f19d6018c66a827f184214bc58d4029801e00640148ced06fe001c62b4029801e00a400c829f16da2e0403e8ac9020a2df46cf8a4480530064142400f8066057c0078033005e00a40278035015a02e45bd825916f100d60b4832f03ad00ce01780290066002c01a803718f22be46408155028a31d46d28300806f00a4019802f001600dc10e8049028a00e2024cc1115c20a8404840378016040c1b240358066002c014803515f200dc081403586fe003a019c225001f00a40078d92805f00a40178c7b00662c34005809280670b5c081820f03c2345a017c00d16ea002c586852f182500a601780290032002c0068110805f00a40098009146900a60178029002600246a58a31058a059c15385d7071626ac1f88175009228e2017c029002600241128007145100a62dd800d00fd004e0aa830d006600a429582a5097e0e6c1ce85631b1600bc07585cb0b4e004a019c30d02aa00bc295802903020c3401982a501be18e42d3834f0027004c6d4403382aa0c346c584bd020614fc2a08219061a0a94161816d06be061c2ca8431021a36a4006807306c216bc2d384c70f86185408082b108c100a618682a9006a00a40198375061a05540a584bf054a08441618d11040100a6004830d02aa14ac2eb84bf054a13cc6c58da9097a00341588029098a143201ac009006a013c297810310f22a4201ac00f006601dc01a815d02bd00d60438305006a14bc6214087800e021c051808e810f00cc003808682cf05140af41658a5605d20b1c0d309d602420b0c2c7058a28d2043c2e102ba021a0afc00d01550576047814500ed054e14e809082a311fc65041439b2604ee00c81608273006413640ad815a2d7a09bcc81040e31f2095c019015a2d8202fc1db03ce017a058c0b11462173455640b1918a28cc55b84eb062602c2090c12104d104a65778d5d145102be004800b1451000600080ae824f000416d402b800200aa036c00100d9025600080948077000401d41238002090a08bc001022d048600085f28237000421140c38002030a064c0010191029e00080a6800700040014115854a001416085ab0059044603f8b8081f70c34578407780ee03ec6344109800220ea07dcbff00022a0c07d808f000a20ec016410580021d4a07fc0011a1e001c0dd40fd8032095207dc8b10566316a07ccc0311e6320a077c473044103b66438afb18e6320c0cb84ea81cf2ac41898a36819732a46528bcd194607b4655408b991632344888c8680ef006403b4083800e023a03ac08b003e032c00c8af118b600cc5fc40438086023c03a859f189d010e0218a810106002462c801918ce04e40fb8c6e81070c0c6274043808603946334043810600b463880e7011e313c02181ef1a1e2bda073c083005a007c6958c7106ea17542bb8bfc81cb006410a408f811e311c072839318c1039662f806f14f5023e62e8019011d038e002802c818b001c53e40bd84be02f4521402d96a200b45aa830305ce0a9418f82c1055e0aec5a9402d96a228fc1488ac5061a0554016407f818a001c03f80dd81560dfc15140c585a602b605c80ad018a08f40e080dd04be0024153839d1475037619f80ac818b03140f0807e815b031403f80b9011602ac00c8b6d17122e0406e81c703c62e1c3bc83ad015a099c1c440dd8172006411e81c1148a2cfc1ce806e818b006411540bd858e0b245b940b983e202de5bb82ab170a00645ca80b7169e0a741208b6a816f03fc0c440ad841e359c68b81af038e259c29f820480ff006403f40ab800e006403f80478002011c0fa8001015600245218ce5148d02ae00c8b6d19ca2df2023c019015604bc09a806b015a29145b68ac9008e2e02056c009149e29345258217148502ae0ad8019015302ac00480a8815736a451140a99b522b22018c8db02de017c0ed816f006204c204fc00904ed025e00c80dc812700345ba408f88763142043c009011d020e0028a8080ff084c5a9407798b6)) (q (ReplayFast.packedGroup 6 0x324c64b839300de2a22009c0030026168c00d806b003e168c14e8003012230cc04e81130535006e00180130b46056c010800b029a0a740898b4b012218d400d822c8043000c00985a3003f32640018c91060612ac5454001800604bc099804d027e017c0e180008027000c009812f027e04cc02f81c3003e00540268000803f002400bc003019a2ada009c15b1b52000c0ad8afd05ba000c572400f800e004c120800f004a005a007c017003e003c14d821d00520024010801480530874028400f801e060c0e6401f801e0cf409e806b03d2050400a815b06fe002455080c706662a6a00bc003048231dc001829b043a303a009c003000e003c0098017002a007c5b880d9001632ec58482a11971007e0018244802f000c6cd4013800e003c00b8003010a005400983ff013a2f6200bc007003e005c00788b107fe3064010c003027a0264007401f801e008400a83ff027a007a010c029001e00ac03581e902b6008406383ad15360dfc6a68aa08057003c0c18a9f01822a82014c059004b2a140018059001e0024002801516be04f40058c7f1b4a02740528c808043226c54e401f83062a82007c059001e31d463e8c79020a2be46d4815b00d631fc0e8823f0029006e09e8014801f054c0078015020a14f414e8ae0801f04f414e8c15182e30440e8815b1b5204145704007801e006c04180070086000c003810515de055462481490042007c53b8d2b00122ed400a83191135008619084510041006e0018007001e31246c9801511622fda007c007001e010c1c983450035003e01280290056000c003808f0626003c579402b80060312014c00300510096001802500530cd400a40258006001c53e8007000a00b42b482ff022900860088014803b0b1c00a401b83120052006c00d0029006600f82cc802f002400ac015002e00645828077163100660aa83090102040c6d4872f102a12f4174820f02b624f418f855b09ca0fc426f855719d900560018017002a334c58a8ca1041a335a00bc003002e002c14c4017802a005c551800b013d005e00c8059002d006600c88c5000602346398ca901960e5c47681b51136071c02284fe8033005400c801b00ba0074605840312aa0e2c093401d91f6180a00dcc73060603e200cc01704822f345f084971751005e001800718a600544ff808e802b0054534810901d1005600a80170036000c66f800700862a9c12080188037005c00a80070036007402c8a78803b34ec1f880051a5a0bfc02c83b10059006e001800718a609040448bdc802f005c00a8003003632145438d3b000a0fc4696823716c1006e00182b9043a067c0d881b305ba068413083db02f6001c00d829d14f1006e1c9832d1a760fd41fe800501360b3c16580f70bf60434070401999ce036c5f04017954e042400280b8802b04241374013827a2f5a007c00b01c5000e0038003001e025c016400f800e003c00a85bb043a004a00ac0030b7600640a58155015e2bc2009c00300322b745fb801317f1003e0018143001e000c00b808f004a16ec00a840d063a0da417f834702ba006426f815b003601d461f401b8006175c2fa8bfa802f000c00785bb002e34745774017802e000c00c801b01462bc200dc003002604a200bc00315da004c09c4003809e089400c8003003600740d18017054a059c00483031511005e1128017003a00640d18c7d18f22be463f8da91096088a00ec00f0006005c00d8019003a002414e800d015602ec0b18a26803b006c004829d14cd006e00180170036089400e8021003200a4076852f162900a6112801905060a741c581a3054d0086010801900662c52010c019061a034c152401d80322c14639852f1815006e00182e11a26006a00bc0170006002c023827f0032096c00780190016011c260800500c62aa200dc00f0982006411d40178006002c00680468007006c112800f006205bc001802900560ef42c589ab002e00741188021091e09ec2b380368043003c00c834d09c5005e01583bd006a006c4d58225001e05bc2c583b9005200c41458019002e09ec06b84e3069a012404a81c70342014c01c801302e9005e01583bd077200a4001801b07460084007805b00ae005a015c01b132900a600d8995001e05c41de8034803700a4017800f000600ec00d802102e200ac05983f2803700ec014802f007a003c099812f0062070c0018021003603cc21084670a15006e0538041016a103c08b8487003500f6007803b000600bc0b8802080770894132802f005208c4005800f006205bc01f80c3023600ec01bc157038603c412b4029844a09940078463006e000c2f58231087e00c40ab8257038600a201bc003005e118c007816f0b16142c010402f801e00dc1c0851d081a104c05d8265009205bc1dc88db000604142c5810700ae00f4178807906a600bc1128231001e130400c80530342071c098811d0096018402a829d16910186346868f0cba1a1c34883d50a0e10bc085845d04c60a1a02ac0550e721d7c25b875480971f1c42d84b710cd012600c82d9044a08c400780bb0346236c082803500f2056c024805302562a1c57d80690d05012600c800d015100de11282310826003c05d826517460e2c018816f00da000c082858b020e048417984db0192070c05084e5038e095c0a780370342059401c4037844a) (q (ReplayFast.packedGroup 4 0x18ac5c54015800609d4009c013000207ec02c8b3b053a2ce2009c00103c207ec0028016801b00240078007000204c40a0800b0266048c07782728017000400a800d017a000c00a82a7056e0e541494009800e003c00980090266056c6d4801d003600641688009026204d4254800b0002174c4ab8ad6803b000c00d80090952002c00e80bf16510066001801b001212a400c80bf157100660058001031200641ca8a5b0626289200dc00300362adc00081fb14bd006e0058001003e008400f8001062600640b5801a804307ec56a401f800600045f5800b164e009c6824013801e001c00a80010012002c009801d884a04ca004c02103d2071c004401b854e062400e401794aa0a745294009826a002c000801b0212007c00a8009052e005c1a28ab080430004005812f084a006e00180710026006c00a857d030a20a4590401f862603f40a381888037000c0388a3700de2cc2009c00300e2058415340018482007c0098001053a008400a857d004a0424008801a804b039c00280b701b230ec5748091054230e200fc0130002168c14e8091003e0054010c34501a9007e2be8c391b3e29c200dc0b91876082457440018026006c0848105003e056c00081a301360a0405c401f821236a45158005158d006e009801b11f629946cf8c068037) (ReplayFast.packedGroup 2 0x7001e00240058007001e002400680030026000400b8019002a008c0aa830d000a297455b8301157200440584019800629241688b90802b004c00b82c10032041415d831f109e005200cc00314660b4459340178006004c06780170c56005408280051465005e0018acb020a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20503 : (runProg 6 (evenMask 217) (s20503,get4 s20503 0) p20503).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1.H2 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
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
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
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
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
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
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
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
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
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
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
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
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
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
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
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
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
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
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3224 := (m.upC 62 0 [60, 58, 30] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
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
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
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
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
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
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6193 := (m.poolC false [9, 33] [15] 0 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6309 := (m.poolC false [12, 33] [15] 0 0 (by decide))
  have Z6311 := (m.poolC false [12, 33] [63] 0 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6313 := (m.poolC false [12, 34] [15] 0 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6315 := (m.poolC false [12, 34] [63] 0 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6325 := (m.poolC false [12, 51] [15] 0 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6337 := (m.poolC false [12, 57] [15] 0 0 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 33] [15] 0 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6415 := (m.poolC false [18, 34] [63] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6493 := (m.poolC false [24, 33] [15] 0 0 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6495 := (m.poolC false [24, 33] [63] 0 0 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6505 := (m.poolC false [24, 40] [15] 0 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [63] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 40] [63] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [15] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [15] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 40] [15] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 40] [63] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6589 := (m.poolC false [34, 57] [15] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6637 := (m.poolC false [40, 54] [15] 0 0 (by decide))
  have Z6639 := (m.poolC false [40, 54] [63] 0 0 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [15] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  intro h3 h9 h21 h50 h51 h54 h57 h66 h68 h75 h77 h82 h85 h114 h115 h118
  have u3 := posOk (f:=f) (i:=3) ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mpr h3)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u3 (R u1 Z3 1) 3)
  have u5 := (R u3 (R u1 Z8 1) 3)
  have u17 := (R u3 (R u1 Z10 1) 3)
  have u33 := (R u3 (R u1 Z11 1) 3)
  have u67 := (R u3 Z88 3)
  have u11 := (R u75 Z512 75)
  have u18 := (R u82 Z883 82)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u117 := (R u114 (R u113 Z2507 113) 114)
  have u121 := (R u114 (R u113 Z2508 113) 114)
  have u97 := (R u114 (R u113 Z2509 113) 114)
  have u81 := (R u114 (R u113 Z2510 113) 114)
  have u116 := (R u114 (R u113 (R u82 Z2552 82) 113) 114)
  have u122 := (R u114 (R u113 (R u82 Z2557 82) 113) 114)
  have u98 := (R u114 (R u113 (R u82 Z2558 82) 113) 114)
  have u53 := (R u54 (R u49 (R u21 Z2688 21) 49) 54)
  have u177 := (R (R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u53 53) u57 57)
  have u193 := (R u177 Z3765 177)
  have u195 := (R u177 Z3767 177)
  have u197 := (R u177 Z3769 177)
  have u199 := (R u177 Z3771 177)
  have u200 := (R u199 Z3823 199)
  have u186 := (R Z3847 u200 200)
  have u198 := (R u197 Z3854 197)
  have u187 := (R Z3855 u200 200)
  have u194 := (R u193 Z3866 193)
  have u196 := (R u195 Z3868 195)
  have u189 := (R Z3869 u198 198)
  have u134 := (R Z3372 u194 194)
  have u138 := (R Z3412 u194 194)
  have u141 := (R Z3445 u198 198)
  have u147 := (R Z3500 u196 196)
  have u149 := (R Z3521 u198 198)
  have u153 := (R Z3559 u200 200)
  have u162 := (R Z3632 u194 194)
  have u163 := (R Z3644 u196 196)
  have u165 := (R Z3665 u198 198)
  have u169 := (R Z3703 u200 200)
  have u175 := (R Z3752 u196 196)
  have u180 := (R Z3793 u194 194)
  have u182 := (R Z3810 u194 194)
  have u183 := (R Z3820 u196 196)
  have good : Claims4 f s20503 := ⟨⟨⟨⟨⟨⟨(R u65 Z28 65),Z5596,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u96 Z1444 96),Z6639,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2312,(R (R Z7434 u77 77) u98 98),Z2312,Z2312⟩,Z3680⟩,⟨⟨(R u75 (R u65 Z434 65) 75),Z5750,(R u75 (R u65 Z434 65) 75),(R u75 (R u65 Z434 65) 75)⟩,⟨(R u96 Z1643 96),(R (R Z6815 u68 68) u122 122),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2471 48),(R Z7696 u98 98),(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z4848⟩,⟨⟨(R Z745 u11 11),(R Z6000 u68 68),(R Z745 u11 11),(R Z745 u11 11)⟩,⟨(R u54 Z1927 54),(R Z6989 u122 122),(R u54 Z1927 54),(R u54 Z1927 54)⟩,⟨(R (R (R Z2971 u50 50) u57 57) u186 186),(R Z7816 u122 122),(R (R (R Z2971 u50 50) u57 57) u186 186),(R (R (R Z2971 u50 50) u57 57) u186 186)⟩,Z5126⟩,⟨⟨(R u32 Z1215 32),Z6406,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2110,(R Z7139 u116 116),Z2110,Z2110⟩,Z3236,Z5359⟩⟩,⟨⟨⟨(R (R Z244 u77 77) u85 85),Z5636,(R (R Z244 u77 77) u85 85),(R (R Z244 u77 77) u85 85)⟩,⟨(R u21 Z1486 21),Z6712,(R u21 Z1486 21),(R u21 Z1486 21)⟩,⟨(R Z2345 u77 77),(R Z7457 u77 77),(R Z2345 u77 77),(R Z2345 u77 77)⟩,Z3829⟩,⟨⟨Z498,Z5788,Z498,Z498⟩,⟨Z1723,(R (R Z6847 u68 68) u98 98),Z1723,Z1723⟩,⟨Z2645,(R Z7733 u98 98),Z2645,Z2645⟩,Z4898⟩,⟨⟨(R u114 (R u82 Z927 82) 114),Z6088,(R u114 (R u82 Z927 82) 114),(R u114 (R u82 Z927 82) 114)⟩,⟨Z1980,Z7009,Z1980,Z1980⟩,(R (R Z3049 u115 115) u121 121),Z5164⟩,⟨⟨(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153),Z6498,(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153)⟩,⟨Z2162,(R Z7171 u122 122),Z2162,Z2162⟩,(R u112 (R u96 Z3310 96) 112),Z5389⟩⟩,⟨⟨⟨Z293,Z5690,Z293,Z293⟩,⟨(R u32 Z1534 32),(R Z6737 u68 68),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u112 Z2385 112),(R Z7582 u116 116),(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3881⟩,⟨⟨(R u75 (R Z559 u67 67) 75),Z5834,(R u75 (R Z559 u67 67) 75),(R u75 (R Z559 u67 67) 75)⟩,⟨Z1818,(R (R Z6878 u68 68) u122 122),Z1818,Z1818⟩,⟨Z2787,(R Z7753 u98 98),Z2787,Z2787⟩,Z5028⟩,⟨⟨(R u82 Z1017 82),(R Z6160 u122 122),(R u82 Z1017 82),(R u82 Z1017 82)⟩,⟨Z2015,Z7046,Z2015,Z2015⟩,Z3115,Z5230⟩,⟨⟨(R u82 Z1341 82),(R (R Z6546 u98 98) u116 116),(R u82 Z1341 82),(R u82 Z1341 82)⟩,⟨(R u75 Z2230 75),Z7239,(R u75 Z2230 75),(R u75 Z2230 75)⟩,Z3437,Z5451⟩⟩,⟨⟨⟨(R Z348 u67 67),Z5722,(R Z348 u67 67),(R Z348 u67 67)⟩,⟨(R u32 Z1577 32),(R Z6760 u68 68),(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R Z2427 u175 175),(R Z7609 u122 122),(R Z2427 u175 175),(R Z2427 u175 175)⟩,Z4775⟩,⟨⟨(R (R (R Z639 u5 5) u9 9) u141 141),Z5871,(R (R (R Z639 u5 5) u9 9) u141 141),(R (R (R Z639 u5 5) u9 9) u141 141)⟩,⟨Z1871,(R (R Z6936 u77 77) u98 98),Z1871,Z1871⟩,⟨(R Z2838 u115 115),Z7780,(R Z2838 u115 115),(R Z2838 u115 115)⟩,Z5071⟩,⟨⟨(R u21 Z1159 21),(R (R Z6312 u77 77) u98 98),(R u21 Z1159 21),(R u21 Z1159 21)⟩,⟨(R u112 Z2058 112),Z7119,(R u112 Z2058 112),(R u112 Z2058 112)⟩,(R u54 Z3175 54),Z5267⟩,⟨⟨(R u75 Z1400 75),Z6588,(R u75 Z1400 75),(R u75 Z1400 75)⟩,⟨(R u112 Z2274 112),(R Z7262 u122 122),(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3566,Z5495⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z92 1) 3),Z5606,(R u3 (R u1 Z92 1) 3),(R u3 (R u1 Z92 1) 3)⟩,⟨(R u96 Z1456 96),(R Z6658 u116 116),(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2318,(R (R Z7441 u77 77) u122 122),Z2318,Z2318⟩,Z3710⟩,⟨⟨(R u75 (R u65 Z447 65) 75),Z5765,(R u75 (R u65 Z447 65) 75),(R u75 (R u65 Z447 65) 75)⟩,⟨(R u96 Z1647 96),(R Z6831 u68 68),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2475 112),Z7701,(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z4854⟩,⟨⟨Z777,(R Z6016 u68 68),Z777,Z777⟩,⟨(R u54 Z1934 54),(R Z6994 u98 98),(R u54 Z1934 54),(R u54 Z1934 54)⟩,⟨Z3009,(R Z7830 u122 122),Z3009,Z3009⟩,Z5140⟩,⟨⟨(R u96 Z1229 96),Z6418,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R (R Z2135 u97 97) u121 121),Z7144,(R (R Z2135 u97 97) u121 121),(R (R Z2135 u97 97) u121 121)⟩,Z3252,Z5368⟩⟩,⟨⟨⟨Z263,Z5649,Z263,Z263⟩,⟨(R (R Z1513 u77 77) u85 85),(R Z6718 u68 68),(R (R Z1513 u77 77) u85 85),(R (R Z1513 u77 77) u85 85)⟩,⟨(R u48 Z2351 48),(R (R Z7462 u77 77) u116 116),(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3860⟩,⟨⟨(R Z507 u66 66),Z5801,(R Z507 u66 66),(R Z507 u66 66)⟩,⟨(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162),(R Z6854 u68 68),(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162)⟩,⟨(R (R (R Z2649 u50 50) u51 51) u180 180),(R (R Z7738 u98 98) u122 122),(R (R (R Z2649 u50 50) u51 51) u180 180),(R (R (R Z2649 u50 50) u51 51) u180 180)⟩,Z4904⟩,⟨⟨(R u3 Z953 3),Z6118,(R u3 Z953 3),(R u3 Z953 3)⟩,⟨Z1990,Z7018,Z1990,Z1990⟩,Z3054,Z5183⟩,⟨⟨(R (R Z1304 u81 81) u121 121),Z6520,(R (R Z1304 u81 81) u121 121),(R (R Z1304 u81 81) u121 121)⟩,⟨(R Z2185 u122 122),(R Z7193 u77 77),(R Z2185 u122 122),(R Z2185 u122 122)⟩,Z3337,Z5404⟩⟩,⟨⟨⟨(R Z298 u66 66),Z5702,(R Z298 u66 66),(R Z298 u66 66)⟩,⟨(R u96 Z1548 96),(R Z6741 u68 68),(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2390 112),(R Z7590 u98 98),(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3886⟩,⟨⟨(R u75 (R Z564 u67 67) 75),Z5848,(R u75 (R Z564 u67 67) 75),(R u75 (R Z564 u67 67) 75)⟩,⟨Z1828,Z6892,Z1828,Z1828⟩,⟨Z2807,(R (R Z7758 u98 98) u116 116),Z2807,Z2807⟩,Z5058⟩,⟨⟨(R (R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53) u149 149),(R Z6193 u98 98),(R (R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53) u149 149),(R (R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53) u149 149)⟩,⟨Z2022,(R Z7073 u77 77),Z2022,Z2022⟩,(R (R (R Z3130 u53 53) u57 57) u189 189),Z5245⟩,⟨⟨Z1362,(R (R Z6558 u98 98) u122 122),Z1362,Z1362⟩,⟨Z2236,Z7244,Z2236,Z2236⟩,Z3454,Z5459⟩⟩,⟨⟨⟨Z354,Z5731,Z354,Z354⟩,⟨(R u32 Z1582 32),(R (R Z6784 u68 68) u77 77),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2431 112),Z7617,(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z4782⟩,⟨⟨Z676,(R Z5942 u122 122),Z676,Z676⟩,⟨(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165),(R (R Z6943 u77 77) u122 122),(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165)⟩,⟨(R u54 Z2853 54),(R Z7785 u116 116),(R u54 Z2853 54),(R u54 Z2853 54)⟩,Z5083⟩,⟨⟨(R u21 Z1164 21),(R Z6316 u77 77),(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R u112 Z2070 112),Z7124,(R u112 Z2070 112),(R u112 Z2070 112)⟩,(R (R Z3206 u118 118) u122 122),Z5284⟩,⟨⟨(R u75 Z1406 75),Z6596,(R u75 Z1406 75),(R u75 Z1406 75)⟩,⟨(R u112 Z2281 112),(R Z7269 u122 122),(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3579,Z5506⟩⟩⟩,⟨⟨⟨⟨(R u3 Z146 3),Z5622,(R u3 Z146 3),(R u3 Z146 3)⟩,⟨(R u21 Z1474 21),(R Z6670 u116 116),(R u21 Z1474 21),(R u21 Z1474 21)⟩,⟨Z2329,(R (R (R Z7447 u77 77) u98 98) u116 116),Z2329,Z2329⟩,Z3758⟩,⟨⟨Z472,Z5771,Z472,Z472⟩,⟨(R u96 Z1651 96),(R Z6837 u68 68),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2479 112),Z7705,(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z4858⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R Z6024 u68 68),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1959,(R Z6999 u98 98),Z1959,Z1959⟩,(R (R (R Z3023 u51 51) u57 57) u187 187),Z5145⟩,⟨⟨(R u96 Z1242 96),Z6436,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2142,(R Z7152 u116 116),Z2142,Z2142⟩,Z3264,Z5375⟩⟩,⟨⟨⟨Z276,Z5659,Z276,Z276⟩,⟨(R (R Z1517 u77 77) u85 85),(R Z6723 u68 68),(R (R Z1517 u77 77) u85 85),(R (R Z1517 u77 77) u85 85)⟩,⟨(R u48 Z2361 48),(R (R Z7471 u77 77) u122 122),(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3873⟩,⟨⟨(R u75 Z541 75),Z5813,(R u75 Z541 75),(R u75 Z541 75)⟩,⟨(R u3 Z1774 3),(R (R Z6860 u68 68) u122 122),(R u3 Z1774 3),(R u3 Z1774 3)⟩,⟨(R u54 Z2748 54),(R Z7744 u98 98),(R u54 Z2748 54),(R u54 Z2748 54)⟩,Z4930⟩,⟨⟨(R (R (R Z986 u67 67) u81 81) u115 115),Z6136,(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨Z1998,(R (R Z7024 u116 116) u122 122),Z1998,Z1998⟩,Z3077,Z5189⟩,⟨⟨Z1311,(R Z6534 u98 98),Z1311,Z1311⟩,⟨Z2201,(R Z7198 u77 77),Z2201,Z2201⟩,Z3393,Z5416⟩⟩,⟨⟨⟨(R u3 Z306 3),Z5707,(R u3 Z306 3),(R u3 Z306 3)⟩,⟨(R u96 Z1558 96),(R Z6747 u68 68),(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2404 48),Z7597,(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z4758⟩,⟨⟨(R Z590 u11 11),Z5853,(R Z590 u11 11),(R Z590 u11 11)⟩,⟨Z1834,(R Z6907 u98 98),Z1834,Z1834⟩,⟨(R (R (R Z2813 u51 51) u53 53) u183 183),(R Z7768 u98 98),(R (R (R Z2813 u51 51) u53 53) u183 183),(R (R (R Z2813 u51 51) u53 53) u183 183)⟩,Z5063⟩,⟨⟨(R u54 (R u21 Z1099 21) 54),(R Z6212 u116 116),(R u54 (R u21 Z1099 21) 54),(R u54 (R u21 Z1099 21) 54)⟩,⟨Z2028,(R Z7097 u98 98),Z2028,Z2028⟩,(R (R Z3152 u117 117) u121 121),Z5256⟩,⟨⟨Z1373,(R Z6568 u98 98),Z1373,Z1373⟩,⟨(R u48 Z2249 48),(R Z7250 u98 98),(R u48 Z2249 48),(R u48 Z2249 48)⟩,Z3460,Z5464⟩⟩,⟨⟨⟨Z377,Z5739,Z377,Z377⟩,⟨(R u96 Z1605 96),(R (R (R Z6790 u68 68) u77 77) u122 122),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2435 112),(R Z7631 u122 122),(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z4810⟩,⟨⟨Z714,(R Z5962 u68 68),Z714,Z714⟩,⟨Z1906,Z6962,Z1906,Z1906⟩,⟨(R (R Z2892 u116 116) u118 118),(R Z7795 u122 122),(R (R Z2892 u116 116) u118 118),(R (R Z2892 u116 116) u118 118)⟩,Z5093⟩,⟨⟨Z1193,(R (R Z6328 u77 77) u116 116),Z1193,Z1193⟩,⟨(R u112 Z2076 112),(R Z7130 u98 98),(R u112 Z2076 112),(R u112 Z2076 112)⟩,Z3222,Z5304⟩,⟨⟨(R u32 Z1419 32),(R Z6608 u116 116),(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2295,(R (R Z7280 u116 116) u122 122),Z2295,Z2295⟩,Z3614,Z5538⟩⟩⟩,⟨⟨⟨⟨Z161,Z5628,Z161,Z161⟩,⟨(R u21 Z1481 21),Z6698,(R u21 Z1481 21),(R u21 Z1481 21)⟩,⟨Z2338,(R (R Z7452 u77 77) u98 98),Z2338,Z2338⟩,Z3762⟩,⟨⟨(R (R (R Z484 u2 2) u9 9) u138 138),Z5784,(R (R (R Z484 u2 2) u9 9) u138 138),(R (R (R Z484 u2 2) u9 9) u138 138)⟩,⟨(R u96 Z1655 96),(R (R (R Z6842 u68 68) u98 98) u116 116),(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2483 112),(R Z7712 u116 116),(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z4875⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z6068,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R Z1974 u118 118),(R Z7003 u116 116),(R Z1974 u118 118),(R Z1974 u118 118)⟩,Z3035,Z5152⟩,⟨⟨Z1254,(R Z6493 u98 98),Z1254,Z1254⟩,⟨Z2151,Z7157,Z2151,Z2151⟩,(R u48 (R u32 Z3284 32) 48),Z5381⟩⟩,⟨⟨⟨Z283,Z5677,Z283,Z283⟩,⟨(R u32 Z1521 32),(R Z6730 u68 68),(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u112 Z2375 112),(R (R (R Z7476 u77 77) u116 116) u122 122),(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3877⟩,⟨⟨(R u75 Z548 75),Z5820,(R u75 Z548 75),(R u75 Z548 75)⟩,⟨(R (R Z1812 u97 97) u115 115),(R Z6865 u68 68),(R (R Z1812 u97 97) u115 115),(R (R Z1812 u97 97) u115 115)⟩,⟨(R (R u54 (R (R Z2755 u50 50) u53 53) 54) u182 182),(R (R Z7748 u98 98) u116 116),(R (R u54 (R (R Z2755 u50 50) u53 53) 54) u182 182),(R (R u54 (R (R Z2755 u50 50) u53 53) 54) u182 182)⟩,Z5001⟩,⟨⟨Z1009,Z6144,Z1009,Z1009⟩,⟨Z2006,(R Z7038 u77 77),Z2006,Z2006⟩,(R (R Z3104 u116 116) u122 122),Z5211⟩,⟨⟨(R Z1333 u18 18),(R Z6541 u98 98),(R Z1333 u18 18),(R Z1333 u18 18)⟩,⟨(R u75 Z2219 75),Z7219,(R u75 Z2219 75),(R u75 Z2219 75)⟩,Z3399,Z5436⟩⟩,⟨⟨⟨Z320,Z5715,Z320,Z320⟩,⟨(R u32 Z1573 32),(R Z6755 u68 68),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2408 48),(R Z7602 u122 122),(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z4769⟩,⟨⟨Z621,Z5865,Z621,Z621⟩,⟨(R (R (R Z1867 u68 68) u98 98) u116 116),(R Z6914 u122 122),(R (R (R Z1867 u68 68) u98 98) u116 116),(R (R (R Z1867 u68 68) u98 98) u116 116)⟩,⟨Z2833,Z7775,Z2833,Z2833⟩,Z5067⟩,⟨⟨(R (R Z1145 u85 85) u118 118),(R Z6306 u77 77),(R (R Z1145 u85 85) u118 118),(R (R Z1145 u85 85) u118 118)⟩,⟨(R u48 Z2038 48),(R Z7101 u116 116),(R u48 Z2038 48),(R u48 Z2038 48)⟩,(R (R Z3157 u117 117) u121 121),Z5263⟩,⟨⟨(R Z1385 u11 11),Z6575,(R Z1385 u11 11),(R Z1385 u11 11)⟩,⟨(R u48 Z2260 48),(R Z7256 u98 98),(R u48 Z2260 48),(R u48 Z2260 48)⟩,Z3510,Z5479⟩⟩,⟨⟨⟨(R Z400 u68 68),Z5746,(R Z400 u68 68),(R Z400 u68 68)⟩,⟨(R u32 Z1628 32),(R Z6809 u68 68),(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2457 48),(R (R Z7691 u98 98) u116 116),(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z4834⟩,⟨⟨(R Z721 u77 77),(R (R Z5990 u68 68) u98 98),(R Z721 u77 77),(R Z721 u77 77)⟩,⟨(R (R Z1920 u97 97) u117 117),(R Z6982 u98 98),(R (R Z1920 u97 97) u117 117),(R (R Z1920 u97 97) u117 117)⟩,⟨Z2965,Z7801,Z2965,Z2965⟩,Z5110⟩,⟨⟨Z1201,(R (R Z6340 u77 77) u122 122),Z1201,Z1201⟩,⟨(R (R (R Z2105 u9 9) u33 33) u169 169),(R Z7135 u98 98),(R (R (R Z2105 u9 9) u33 33) u169 169),(R (R (R Z2105 u9 9) u33 33) u169 169)⟩,Z3228,Z5309⟩,⟨⟨(R u32 Z1430 32),Z6628,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2306,(R Z7414 u77 77),Z2306,Z2306⟩,Z3618,Z5547⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u81 81) u97 97),Z5597,(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u81 81) u97 97),(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u81 81) u97 97)⟩,⟨(R u96 Z1445 96),Z6640,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2313,(R Z7435 u77 77),Z2313,Z2313⟩,Z3684⟩,⟨⟨(R u65 Z440 65),Z5757,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u96 Z1644 96),(R Z6817 u68 68),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2472 112),Z7697,(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z4849⟩,⟨⟨(R Z747 u11 11),(R Z6002 u68 68),(R Z747 u11 11),(R Z747 u11 11)⟩,⟨(R u54 Z1930 54),Z6991,(R u54 Z1930 54),(R u54 Z1930 54)⟩,⟨Z2999,(R Z7819 u116 116),Z2999,Z2999⟩,Z5127⟩,⟨⟨(R u32 Z1216 32),(R Z6409 u98 98),(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R (R Z2130 u97 97) u121 121),Z7141,(R (R Z2130 u97 97) u121 121),(R (R Z2130 u97 97) u121 121)⟩,Z3248,Z5360⟩⟩,⟨⟨⟨Z247,Z5641,Z247,Z247⟩,⟨Z1489,(R Z6713 u68 68),Z1489,Z1489⟩,⟨Z2348,(R (R Z7458 u77 77) u122 122),Z2348,Z2348⟩,Z3830⟩,⟨⟨Z501,Z5792,Z501,Z501⟩,⟨(R (R (R Z1733 u33 33) u50 50) u162 162),(R Z6848 u68 68),(R (R (R Z1733 u33 33) u50 50) u162 162),(R (R (R Z1733 u33 33) u50 50) u162 162)⟩,⟨Z2646,(R Z7734 u98 98),Z2646,Z2646⟩,Z4900⟩,⟨⟨(R u82 (R (R Z930 u66 66) u81 81) 82),Z6102,(R u82 (R (R Z930 u66 66) u81 81) 82),(R u82 (R (R Z930 u66 66) u81 81) 82)⟩,⟨Z1981,(R Z7010 u116 116),Z1981,Z1981⟩,(R Z3050 u115 115),Z5167⟩,⟨⟨Z1281,Z6500,Z1281,Z1281⟩,⟨Z2169,(R Z7189 u77 77),Z2169,Z2169⟩,Z3331,Z5393⟩⟩,⟨⟨⟨(R Z294 u66 66),Z5691,(R Z294 u66 66),(R Z294 u66 66)⟩,⟨(R u32 Z1535 32),(R (R Z6738 u68 68) u98 98),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 Z2386 112),Z7586,(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3882⟩,⟨⟨(R u75 (R Z560 u67 67) 75),Z5835,(R u75 (R Z560 u67 67) 75),(R u75 (R Z560 u67 67) 75)⟩,⟨Z1820,(R (R Z6882 u68 68) u122 122),Z1820,Z1820⟩,⟨Z2795,(R (R Z7755 u98 98) u116 116),Z2795,Z2795⟩,Z5053⟩,⟨⟨(R (R Z1040 u68 68) u116 116),Z6168,(R (R Z1040 u68 68) u116 116),(R (R Z1040 u68 68) u116 116)⟩,⟨Z2016,(R Z7050 u122 122),Z2016,Z2016⟩,Z3121,Z5240⟩,⟨⟨(R u82 Z1350 82),(R (R Z6548 u98 98) u116 116),(R u82 Z1350 82),(R u82 Z1350 82)⟩,⟨(R u75 Z2231 75),Z7240,(R u75 Z2231 75),(R u75 Z2231 75)⟩,Z3439,Z5453⟩⟩,⟨⟨⟨(R Z349 u67 67),Z5723,(R Z349 u67 67),(R Z349 u67 67)⟩,⟨(R u32 Z1578 32),(R (R Z6761 u68 68) u122 122),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2428 112),(R Z7612 u116 116),(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z4776⟩,⟨⟨(R (R (R Z643 u5 5) u9 9) u141 141),Z5872,(R (R (R Z643 u5 5) u9 9) u141 141),(R (R (R Z643 u5 5) u9 9) u141 141)⟩,⟨Z1873,(R Z6937 u77 77),Z1873,Z1873⟩,⟨(R (R Z2839 u115 115) u117 117),Z7781,(R (R Z2839 u115 115) u117 117),(R (R Z2839 u115 115) u117 117)⟩,Z5072⟩,⟨⟨(R u21 Z1160 21),(R Z6313 u77 77),(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R u112 Z2061 112),Z7120,(R u112 Z2061 112),(R u112 Z2061 112)⟩,(R u54 Z3176 54),Z5269⟩,⟨⟨Z1401,(R Z6589 u122 122),Z1401,Z1401⟩,⟨(R u112 Z2275 112),Z7264,(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3569,Z5496⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z100 1) 3),Z5613,(R u3 (R u1 Z100 1) 3),(R u3 (R u1 Z100 1) 3)⟩,⟨(R u96 Z1457 96),(R Z6660 u116 116),(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2319,(R (R Z7444 u77 77) u98 98),Z2319,Z2319⟩,Z3716⟩,⟨⟨(R u65 Z452 65),Z5767,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u96 Z1648 96),(R Z6832 u68 68),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2476 112),(R Z7702 u122 122),(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z4855⟩,⟨⟨(R u48 (R u32 Z787 32) 48),(R (R Z6018 u68 68) u122 122),(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u54 Z1936 54),(R (R Z6995 u98 98) u116 116),(R u54 Z1936 54),(R u54 Z1936 54)⟩,Z3018,Z5142⟩,⟨⟨(R u96 Z1232 96),Z6420,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2136,Z7145,Z2136,Z2136⟩,Z3260,Z5369⟩⟩,⟨⟨⟨Z267,Z5650,Z267,Z267⟩,⟨(R Z1514 u85 85),(R Z6720 u68 68),(R Z1514 u85 85),(R Z1514 u85 85)⟩,⟨(R u48 Z2352 48),(R (R Z7465 u77 77) u122 122),(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3861⟩,⟨⟨(R Z509 u66 66),Z5803,(R Z509 u66 66),(R Z509 u66 66)⟩,⟨Z1765,(R Z6855 u68 68),Z1765,Z1765⟩,⟨(R (R (R Z2650 u50 50) u51 51) u180 180),(R Z7739 u98 98),(R (R (R Z2650 u50 50) u51 51) u180 180),(R (R (R Z2650 u50 50) u51 51) u180 180)⟩,Z4910⟩,⟨⟨(R (R (R Z958 u17 17) u51 51) u147 147),Z6120,(R (R (R Z958 u17 17) u51 51) u147 147),(R (R (R Z958 u17 17) u51 51) u147 147)⟩,⟨Z1991,(R Z7019 u122 122),Z1991,Z1991⟩,Z3060,Z5184⟩,⟨⟨(R (R Z1305 u81 81) u121 121),Z6528,(R (R Z1305 u81 81) u121 121),(R (R Z1305 u81 81) u121 121)⟩,⟨(R (R Z2188 u98 98) u122 122),(R Z7194 u77 77),(R (R Z2188 u98 98) u122 122),(R (R Z2188 u98 98) u122 122)⟩,Z3339,Z5405⟩⟩,⟨⟨⟨(R Z299 u66 66),Z5704,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨(R u96 Z1549 96),(R (R Z6742 u68 68) u116 116),(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2401,(R (R Z7591 u98 98) u116 116),Z2401,Z2401⟩,Z4749⟩,⟨⟨Z581,Z5849,Z581,Z581⟩,⟨Z1831,Z6894,Z1831,Z1831⟩,⟨(R (R (R Z2808 u51 51) u53 53) u183 183),(R (R Z7763 u98 98) u122 122),(R (R (R Z2808 u51 51) u53 53) u183 183),(R (R (R Z2808 u51 51) u53 53) u183 183)⟩,Z5059⟩,⟨⟨(R (R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53) u149 149),(R Z6196 u98 98),(R (R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53) u149 149),(R (R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53) u149 149)⟩,⟨Z2024,(R Z7075 u77 77),Z2024,Z2024⟩,(R (R (R Z3131 u53 53) u57 57) u189 189),Z5249⟩,⟨⟨Z1364,(R (R Z6560 u98 98) u122 122),Z1364,Z1364⟩,⟨Z2242,(R Z7245 u122 122),Z2242,Z2242⟩,Z3455,Z5460⟩⟩,⟨⟨⟨Z356,Z5734,Z356,Z356⟩,⟨(R u96 Z1599 96),(R (R Z6785 u68 68) u77 77),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2432 112),(R Z7619 u116 116),(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z4801⟩,⟨⟨Z694,(R Z5954 u68 68),Z694,Z694⟩,⟨(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165),(R Z6945 u77 77),(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165)⟩,⟨Z2865,Z7792,Z2865,Z2865⟩,Z5090⟩,⟨⟨Z1181,(R Z6318 u77 77),Z1181,Z1181⟩,⟨(R u112 Z2071 112),(R Z7125 u122 122),(R u112 Z2071 112),(R u112 Z2071 112)⟩,(R Z3208 u118 118),Z5287⟩,⟨⟨Z1408,Z6598,Z1408,Z1408⟩,⟨(R u112 Z2285 112),(R Z7272 u116 116),(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3589,Z5508⟩⟩⟩,⟨⟨⟨⟨(R u3 Z148 3),Z5623,(R u3 Z148 3),(R u3 Z148 3)⟩,⟨Z1476,(R Z6672 u116 116),Z1476,Z1476⟩,⟨Z2332,(R (R Z7449 u77 77) u98 98),Z2332,Z2332⟩,Z3759⟩,⟨⟨Z475,Z5772,Z475,Z475⟩,⟨(R u96 Z1652 96),(R (R Z6839 u68 68) u98 98),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2480 112),(R Z7706 u116 116),(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z4859⟩,⟨⟨(R u112 (R u96 Z813 96) 112),(R Z6042 u77 77),(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R (R Z1971 u98 98) u118 118),(R Z7000 u98 98),(R (R Z1971 u98 98) u118 118),(R (R Z1971 u98 98) u118 118)⟩,(R (R (R Z3025 u51 51) u57 57) u187 187),Z5146⟩,⟨⟨(R u96 Z1244 96),(R Z6438 u122 122),(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2144,Z7154,Z2144,Z2144⟩,(R u48 (R u32 Z3274 32) 48),Z5376⟩⟩,⟨⟨⟨Z277,Z5668,Z277,Z277⟩,⟨(R (R Z1518 u77 77) u85 85),(R Z6724 u68 68),(R (R Z1518 u77 77) u85 85),(R (R Z1518 u77 77) u85 85)⟩,⟨(R u48 Z2362 48),(R Z7472 u77 77),(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3874⟩,⟨⟨(R u75 Z542 75),Z5814,(R u75 Z542 75),(R u75 Z542 75)⟩,⟨(R u3 Z1783 3),(R Z6861 u68 68),(R u3 Z1783 3),(R u3 Z1783 3)⟩,⟨(R u54 Z2749 54),(R (R Z7745 u98 98) u122 122),(R u54 Z2749 54),(R u54 Z2749 54)⟩,Z4932⟩,⟨⟨(R (R (R Z988 u67 67) u81 81) u115 115),Z6138,(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨Z1999,(R Z7026 u116 116),Z1999,Z1999⟩,Z3078,Z5192⟩,⟨⟨Z1314,(R Z6535 u98 98),Z1314,Z1314⟩,⟨Z2203,(R (R Z7199 u77 77) u122 122),Z2203,Z2203⟩,Z3394,Z5417⟩⟩,⟨⟨⟨Z308,Z5708,Z308,Z308⟩,⟨(R u96 Z1559 96),(R (R Z6749 u68 68) u77 77),(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2405 48),Z7598,(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z4761⟩,⟨⟨Z591,Z5857,Z591,Z591⟩,⟨Z1840,Z6910,Z1840,Z1840⟩,⟨Z2821,Z7769,Z2821,Z2821⟩,Z5064⟩,⟨⟨(R u54 (R u21 Z1104 21) 54),(R Z6224 u122 122),(R u54 (R u21 Z1104 21) 54),(R u54 (R u21 Z1104 21) 54)⟩,⟨Z2030,Z7098,Z2030,Z2030⟩,(R (R Z3153 u117 117) u121 121),Z5257⟩,⟨⟨Z1375,Z6572,Z1375,Z1375⟩,⟨(R u48 Z2253 48),(R (R Z7251 u98 98) u116 116),(R u48 Z2253 48),(R u48 Z2253 48)⟩,Z3462,Z5467⟩⟩,⟨⟨⟨Z378,Z5743,Z378,Z378⟩,⟨(R u96 Z1606 96),(R (R Z6791 u68 68) u77 77),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2436 112),(R Z7688 u98 98),(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z4811⟩,⟨⟨Z716,(R Z5964 u68 68),Z716,Z716⟩,⟨Z1912,Z6964,Z1912,Z1912⟩,⟨Z2958,(R Z7797 u116 116),Z2958,Z2958⟩,Z5097⟩,⟨⟨(R Z1195 u85 85),(R Z6336 u77 77),(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z2079,(R (R Z7131 u98 98) u116 116),Z2079,Z2079⟩,Z3224,Z5305⟩,⟨⟨(R u32 Z1420 32),Z6616,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2300,(R Z7287 u122 122),Z2300,Z2300⟩,Z3615,Z5540⟩⟩⟩,⟨⟨⟨⟨(R u65 Z221 65),Z5629,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1482,Z6700,Z1482,Z1482⟩,⟨Z2342,(R Z7453 u77 77),Z2342,Z2342⟩,Z3763⟩,⟨⟨Z486,Z5785,Z486,Z486⟩,⟨(R u96 Z1656 96),(R (R Z6844 u68 68) u98 98),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2484 112),Z7714,(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z4886⟩,⟨⟨(R u82 Z920 82),Z6074,(R u82 Z920 82),(R u82 Z920 82)⟩,⟨(R (R Z1975 u98 98) u118 118),Z7005,(R (R Z1975 u98 98) u118 118),(R (R Z1975 u98 98) u118 118)⟩,Z3044,Z5158⟩,⟨⟨Z1255,(R Z6494 u98 98),Z1255,Z1255⟩,⟨Z2153,(R Z7159 u116 116),Z2153,Z2153⟩,(R u112 (R u96 Z3300 96) 112),Z5386⟩⟩,⟨⟨⟨Z287,Z5679,Z287,Z287⟩,⟨(R u32 Z1522 32),(R Z6731 u68 68),(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u112 Z2376 112),(R (R Z7483 u77 77) u122 122),(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3878⟩,⟨⟨(R u75 Z550 75),Z5821,(R u75 Z550 75),(R u75 Z550 75)⟩,⟨(R (R (R Z1814 u67 67) u97 97) u115 115),(R (R Z6866 u68 68) u122 122),(R (R (R Z1814 u67 67) u97 97) u115 115),(R (R (R Z1814 u67 67) u97 97) u115 115)⟩,⟨(R (R u54 (R (R Z2756 u50 50) u53 53) 54) u182 182),(R Z7750 u98 98),(R (R u54 (R (R Z2756 u50 50) u53 53) 54) u182 182),(R (R u54 (R (R Z2756 u50 50) u53 53) 54) u182 182)⟩,Z5005⟩,⟨⟨(R Z1010 u18 18),(R Z6148 u116 116),(R Z1010 u18 18),(R Z1010 u18 18)⟩,⟨Z2009,Z7042,Z2009,Z2009⟩,Z3105,Z5213⟩,⟨⟨(R u82 Z1335 82),(R Z6542 u98 98),(R u82 Z1335 82),(R u82 Z1335 82)⟩,⟨(R u75 Z2224 75),Z7220,(R u75 Z2224 75),(R u75 Z2224 75)⟩,Z3433,Z5440⟩⟩,⟨⟨⟨Z336,Z5717,Z336,Z336⟩,⟨(R u32 Z1574 32),(R Z6756 u68 68),(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2409 48),Z7604,(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z4772⟩,⟨⟨Z622,Z5868,Z622,Z622⟩,⟨(R (R (R Z1868 u68 68) u98 98) u116 116),Z6916,(R (R (R Z1868 u68 68) u98 98) u116 116),(R (R (R Z1868 u68 68) u98 98) u116 116)⟩,⟨(R (R Z2834 u115 115) u117 117),(R Z7776 u116 116),(R (R Z2834 u115 115) u117 117),(R (R Z2834 u115 115) u117 117)⟩,Z5068⟩,⟨⟨Z1148,(R Z6308 u77 77),Z1148,Z1148⟩,⟨(R u48 Z2039 48),(R Z7104 u122 122),(R u48 Z2039 48),(R u48 Z2039 48)⟩,Z3158,Z5264⟩,⟨⟨(R u75 Z1394 75),Z6576,(R u75 Z1394 75),(R u75 Z1394 75)⟩,⟨(R u48 Z2261 48),Z7257,(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3512,Z5480⟩⟩,⟨⟨⟨Z403,Z5747,Z403,Z403⟩,⟨(R u32 Z1629 32),(R Z6810 u68 68),(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2458 48),(R Z7693 u98 98),(R u48 Z2458 48),(R u48 Z2458 48)⟩,Z4836⟩,⟨⟨Z738,(R (R Z5992 u68 68) u98 98),Z738,Z738⟩,⟨(R (R Z1922 u97 97) u117 117),Z6983,(R (R Z1922 u97 97) u117 117),(R (R Z1922 u97 97) u117 117)⟩,⟨(R (R (R Z2967 u50 50) u57 57) u186 186),Z7802,(R (R (R Z2967 u50 50) u57 57) u186 186),(R (R (R Z2967 u50 50) u57 57) u186 186)⟩,Z5116⟩,⟨⟨(R u32 Z1203 32),(R Z6344 u77 77),(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169),(R Z7136 u98 98),(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169)⟩,Z3229,Z5310⟩,⟨⟨(R u32 Z1431 32),(R Z6630 u116 116),(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2307,(R (R Z7417 u77 77) u116 116),Z2307,Z2307⟩,Z3619,Z5548⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u3 (R u1 Z89 1) 3),Z5603,(R u3 (R u1 Z89 1) 3),(R u3 (R u1 Z89 1) 3)⟩,⟨(R u96 Z1450 96),(R Z6644 u122 122),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2314,(R Z7437 u77 77),Z2314,Z2314⟩,Z3686⟩,⟨⟨(R u65 Z441 65),Z5759,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u96 Z1645 96),(R (R Z6829 u68 68) u98 98),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2473 112),Z7698,(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z4851⟩,⟨⟨(R Z749 u11 11),(R (R Z6006 u68 68) u116 116),(R Z749 u11 11),(R Z749 u11 11)⟩,⟨Z1931,(R Z6992 u98 98),Z1931,Z1931⟩,⟨Z3005,(R (R Z7820 u116 116) u122 122),Z3005,Z3005⟩,Z5137⟩,⟨⟨(R u32 Z1218 32),Z6414,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R (R Z2133 u97 97) u121 121),(R Z7142 u122 122),(R (R Z2133 u97 97) u121 121),(R (R Z2133 u97 97) u121 121)⟩,Z3249,Z5362⟩⟩,⟨⟨⟨Z261,Z5647,Z261,Z261⟩,⟨Z1499,(R Z6714 u68 68),Z1499,Z1499⟩,⟨(R u48 Z2349 48),(R Z7460 u77 77),(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3831⟩,⟨⟨Z504,Z5798,Z504,Z504⟩,⟨(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162),(R Z6849 u68 68),(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162)⟩,⟨Z2647,(R (R Z7735 u98 98) u116 116),Z2647,Z2647⟩,Z4901⟩,⟨⟨Z936,(R Z6110 u77 77),Z936,Z936⟩,⟨Z1988,(R Z7013 u122 122),Z1988,Z1988⟩,(R (R Z3051 u115 115) u121 121),Z5173⟩,⟨⟨Z1283,Z6505,Z1283,Z1283⟩,⟨(R (R Z2183 u98 98) u122 122),(R Z7191 u77 77),(R (R Z2183 u98 98) u122 122),(R (R Z2183 u98 98) u122 122)⟩,Z3333,Z5394⟩⟩,⟨⟨⟨(R Z295 u66 66),Z5692,(R Z295 u66 66),(R Z295 u66 66)⟩,⟨(R u96 Z1546 96),(R Z6739 u68 68),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2387 112),(R Z7588 u98 98),(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3883⟩,⟨⟨(R u75 (R Z562 u67 67) 75),Z5837,(R u75 (R Z562 u67 67) 75),(R u75 (R Z562 u67 67) 75)⟩,⟨Z1821,Z6888,Z1821,Z1821⟩,⟨Z2796,(R (R (R Z7756 u98 98) u116 116) u122 122),Z2796,Z2796⟩,Z5056⟩,⟨⟨(R u21 Z1044 21),(R Z6174 u77 77),(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨Z2017,Z7052,Z2017,Z2017⟩,(R (R (R Z3126 u53 53) u57 57) u189 189),Z5242⟩,⟨⟨(R Z1356 u122 122),(R Z6554 u98 98),(R Z1356 u122 122),(R Z1356 u122 122)⟩,⟨(R u75 Z2233 75),Z7241,(R u75 Z2233 75),(R u75 Z2233 75)⟩,Z3451,Z5455⟩⟩,⟨⟨⟨(R Z351 u67 67),Z5728,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨(R u32 Z1580 32),(R (R Z6782 u68 68) u77 77),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2429 112),Z7614,(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z4779⟩,⟨⟨(R (R (R Z644 u5 5) u9 9) u141 141),Z5883,(R (R (R Z644 u5 5) u9 9) u141 141),(R (R (R Z644 u5 5) u9 9) u141 141)⟩,⟨(R (R (R Z1892 u33 33) u53 53) u165 165),(R Z6939 u77 77),(R (R (R Z1892 u33 33) u53 53) u165 165),(R (R (R Z1892 u33 33) u53 53) u165 165)⟩,⟨Z2840,(R Z7783 u116 116),Z2840,Z2840⟩,Z5073⟩,⟨⟨(R u21 Z1161 21),(R Z6314 u77 77),(R u21 Z1161 21),(R u21 Z1161 21)⟩,⟨(R u112 Z2064 112),Z7121,(R u112 Z2064 112),(R u112 Z2064 112)⟩,Z3181,Z5274⟩,⟨⟨(R u75 Z1402 75),(R Z6590 u122 122),(R u75 Z1402 75),(R u75 Z1402 75)⟩,⟨(R u112 Z2279 112),Z7265,(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3572,Z5501⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z101 1) 3),Z5615,(R u3 (R u1 Z101 1) 3),(R u3 (R u1 Z101 1) 3)⟩,⟨(R u96 Z1458 96),(R (R Z6664 u116 116) u122 122),(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2326,(R (R Z7445 u77 77) u98 98),Z2326,Z2326⟩,Z3735⟩,⟨⟨Z459,Z5768,Z459,Z459⟩,⟨(R u96 Z1649 96),(R (R Z6833 u68 68) u116 116),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2477 112),Z7703,(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z4856⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R (R Z6020 u68 68) u122 122),(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u54 Z1943 54),(R Z6997 u98 98),(R u54 Z1943 54),(R u54 Z1943 54)⟩,(R (R (R Z3020 u51 51) u57 57) u187 187),Z5143⟩,⟨⟨(R u96 Z1236 96),Z6422,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2138,(R Z7149 u122 122),Z2138,Z2138⟩,Z3261,Z5370⟩⟩,⟨⟨⟨(R (R (R Z270 u2 2) u5 5) u134 134),Z5652,(R (R (R Z270 u2 2) u5 5) u134 134),(R (R (R Z270 u2 2) u5 5) u134 134)⟩,⟨(R Z1515 u77 77),(R (R Z6721 u68 68) u98 98),(R Z1515 u77 77),(R Z1515 u77 77)⟩,⟨(R u48 Z2359 48),(R (R Z7468 u77 77) u116 116),(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z3863⟩,⟨⟨(R Z510 u66 66),Z5811,(R Z510 u66 66),(R Z510 u66 66)⟩,⟨Z1770,(R Z6856 u68 68),Z1770,Z1770⟩,⟨(R (R (R Z2651 u50 50) u51 51) u180 180),(R Z7740 u98 98),(R (R (R Z2651 u50 50) u51 51) u180 180),(R (R (R Z2651 u50 50) u51 51) u180 180)⟩,Z4916⟩,⟨⟨Z967,Z6126,Z967,Z967⟩,⟨Z1993,Z7020,Z1993,Z1993⟩,Z3061,Z5185⟩,⟨⟨(R (R Z1306 u81 81) u121 121),Z6532,(R (R Z1306 u81 81) u121 121),(R (R Z1306 u81 81) u121 121)⟩,⟨Z2189,(R Z7195 u77 77),Z2189,Z2189⟩,Z3341,Z5413⟩⟩,⟨⟨⟨Z300,Z5705,Z300,Z300⟩,⟨(R u96 Z1556 96),(R (R Z6745 u68 68) u122 122),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2402 48),(R Z7593 u98 98),(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z4751⟩,⟨⟨(R Z587 u11 11),Z5850,(R Z587 u11 11),(R Z587 u11 11)⟩,⟨Z1832,(R Z6895 u116 116),Z1832,Z1832⟩,⟨(R (R (R Z2809 u51 51) u53 53) u183 183),(R Z7765 u98 98),(R (R (R Z2809 u51 51) u53 53) u183 183),(R (R (R Z2809 u51 51) u53 53) u183 183)⟩,Z5060⟩,⟨⟨(R (R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53) u149 149),Z6198,(R (R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53) u149 149),(R (R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53) u149 149)⟩,⟨Z2025,(R (R Z7076 u77 77) u116 116),Z2025,Z2025⟩,Z3134,Z5251⟩,⟨⟨Z1369,(R Z6562 u98 98),Z1369,Z1369⟩,⟨(R u48 Z2247 48),(R Z7248 u98 98),(R u48 Z2247 48),(R u48 Z2247 48)⟩,Z3456,Z5461⟩⟩,⟨⟨⟨Z357,Z5735,Z357,Z357⟩,⟨(R u96 Z1600 96),(R (R Z6786 u68 68) u77 77),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2433 112),(R (R Z7620 u116 116) u122 122),(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z4802⟩,⟨⟨Z695,(R Z5956 u68 68),Z695,Z695⟩,⟨Z1899,Z6960,Z1899,Z1899⟩,⟨Z2876,Z7793,Z2876,Z2876⟩,Z5091⟩,⟨⟨Z1191,(R Z6320 u77 77),Z1191,Z1191⟩,⟨(R u112 Z2073 112),(R Z7128 u98 98),(R u112 Z2073 112),(R u112 Z2073 112)⟩,(R (R Z3210 u118 118) u122 122),Z5298⟩,⟨⟨(R u32 Z1414 32),Z6600,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u112 Z2286 112),Z7274,(R u112 Z2286 112),(R u112 Z2286 112)⟩,Z3591,Z5534⟩⟩⟩,⟨⟨⟨⟨Z158,Z5624,Z158,Z158⟩,⟨(R u21 Z1477 21),(R Z6692 u122 122),(R u21 Z1477 21),(R u21 Z1477 21)⟩,⟨Z2333,(R (R (R Z7450 u77 77) u98 98) u122 122),Z2333,Z2333⟩,Z3760⟩,⟨⟨Z478,Z5775,Z478,Z478⟩,⟨(R u96 Z1653 96),(R (R Z6840 u68 68) u98 98),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2481 112),Z7708,(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z4860⟩,⟨⟨(R u112 (R u96 Z819 96) 112),(R Z6062 u98 98),(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R Z1972 u98 98),Z7001,(R Z1972 u98 98),(R Z1972 u98 98)⟩,Z3031,Z5147⟩,⟨⟨(R u96 Z1245 96),(R Z6440 u122 122),(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2145,(R Z7155 u122 122),Z2145,Z2145⟩,(R u48 (R u32 Z3280 32) 48),Z5378⟩⟩,⟨⟨⟨Z281,Z5669,Z281,Z281⟩,⟨Z1519,(R (R Z6725 u68 68) u116 116),Z1519,Z1519⟩,⟨(R u48 Z2363 48),(R Z7473 u77 77),(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3875⟩,⟨⟨(R u75 Z544 75),Z5815,(R u75 Z544 75),(R u75 Z544 75)⟩,⟨(R (R (R Z1786 u33 33) u51 51) u163 163),(R Z6862 u68 68),(R (R (R Z1786 u33 33) u51 51) u163 163),(R (R (R Z1786 u33 33) u51 51) u163 163)⟩,⟨(R u54 Z2750 54),(R Z7746 u98 98),(R u54 Z2750 54),(R u54 Z2750 54)⟩,Z4935⟩,⟨⟨Z989,Z6140,Z989,Z989⟩,⟨Z2002,(R Z7034 u122 122),Z2002,Z2002⟩,(R (R Z3099 u116 116) u122 122),Z5197⟩,⟨⟨Z1317,(R Z6536 u98 98),Z1317,Z1317⟩,⟨(R Z2211 u11 11),(R Z7217 u98 98),(R Z2211 u11 11),(R Z2211 u11 11)⟩,Z3395,Z5434⟩⟩,⟨⟨⟨Z309,Z5713,Z309,Z309⟩,⟨(R u96 Z1561 96),(R Z6753 u68 68),(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2406 48),(R Z7599 u116 116),(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z4763⟩,⟨⟨(R u75 Z595 75),Z5859,(R u75 Z595 75),(R u75 Z595 75)⟩,⟨(R (R Z1865 u98 98) u116 116),(R Z6911 u116 116),(R (R Z1865 u98 98) u116 116),(R (R Z1865 u98 98) u116 116)⟩,⟨Z2822,Z7772,Z2822,Z2822⟩,Z5065⟩,⟨⟨(R u54 (R u21 Z1105 21) 54),Z6228,(R u54 (R u21 Z1105 21) 54),(R u54 (R u21 Z1105 21) 54)⟩,⟨(R u48 Z2032 48),Z7099,(R u48 Z2032 48),(R u48 Z2032 48)⟩,(R Z3155 u117 117),Z5259⟩,⟨⟨Z1378,Z6573,Z1378,Z1378⟩,⟨(R u48 Z2254 48),(R (R Z7254 u98 98) u122 122),(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3465,Z5476⟩⟩,⟨⟨⟨Z379,Z5744,Z379,Z379⟩,⟨(R u96 Z1607 96),(R (R Z6792 u68 68) u77 77),(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2437 112),(R Z7689 u98 98),(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z4816⟩,⟨⟨(R Z719 u77 77),(R Z5978 u68 68),(R Z719 u77 77),(R Z719 u77 77)⟩,⟨(R (R Z1918 u97 97) u117 117),(R Z6965 u116 116),(R (R Z1918 u97 97) u117 117),(R (R Z1918 u97 97) u117 117)⟩,⟨Z2959,Z7799,Z2959,Z2959⟩,Z5100⟩,⟨⟨(R Z1196 u85 85),(R (R Z6337 u77 77) u122 122),(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨Z2083,(R Z7133 u98 98),Z2083,Z2083⟩,Z3225,Z5306⟩,⟨⟨(R u32 Z1425 32),(R Z6620 u122 122),(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2302,(R Z7412 u77 77),Z2302,Z2302⟩,Z3616,Z5541⟩⟩⟩,⟨⟨⟨⟨(R u65 Z227 65),Z5630,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u21 Z1483 21),(R Z6704 u122 122),(R u21 Z1483 21),(R u21 Z1483 21)⟩,⟨(R Z2343 u77 77),(R Z7454 u77 77),(R Z2343 u77 77),(R Z2343 u77 77)⟩,Z3764⟩,⟨⟨Z489,Z5786,Z489,Z489⟩,⟨(R u96 Z1657 96),(R (R (R Z6845 u68 68) u98 98) u122 122),(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2485 112),(R Z7715 u122 122),(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z4887⟩,⟨⟨(R u114 (R u82 Z922 82) 114),Z6076,(R u114 (R u82 Z922 82) 114),(R u114 (R u82 Z922 82) 114)⟩,⟨(R (R Z1976 u98 98) u118 118),(R Z7006 u122 122),(R (R Z1976 u98 98) u118 118),(R (R Z1976 u98 98) u118 118)⟩,(R (R Z3046 u115 115) u121 121),Z5160⟩,⟨⟨(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153),(R Z6495 u98 98),(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153)⟩,⟨Z2156,(R Z7162 u116 116),Z2156,Z2156⟩,(R u112 (R u96 Z3306 96) 112),Z5387⟩⟩,⟨⟨⟨Z288,Z5683,Z288,Z288⟩,⟨(R u32 Z1523 32),(R (R Z6733 u68 68) u77 77),(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u112 Z2377 112),(R Z7578 u98 98),(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3879⟩,⟨⟨(R u75 Z554 75),Z5832,(R u75 Z554 75),(R u75 Z554 75)⟩,⟨(R (R (R Z1815 u67 67) u97 97) u115 115),(R Z6867 u68 68),(R (R (R Z1815 u67 67) u97 97) u115 115),(R (R (R Z1815 u67 67) u97 97) u115 115)⟩,⟨(R (R u54 (R (R Z2757 u50 50) u53 53) 54) u182 182),(R (R Z7751 u98 98) u122 122),(R (R u54 (R (R Z2757 u50 50) u53 53) 54) u182 182),(R (R u54 (R (R Z2757 u50 50) u53 53) 54) u182 182)⟩,Z5007⟩,⟨⟨(R Z1015 u18 18),Z6156,(R Z1015 u18 18),(R Z1015 u18 18)⟩,⟨Z2013,(R Z7043 u98 98),Z2013,Z2013⟩,Z3108,Z5217⟩,⟨⟨(R u82 Z1338 82),(R Z6543 u98 98),(R u82 Z1338 82),(R u82 Z1338 82)⟩,⟨(R u75 Z2228 75),(R Z7224 u122 122),(R u75 Z2228 75),(R u75 Z2228 75)⟩,Z3434,Z5441⟩⟩,⟨⟨⟨Z341,Z5720,Z341,Z341⟩,⟨(R u32 Z1575 32),(R Z6757 u68 68),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2410 48),Z7605,(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z4773⟩,⟨⟨Z628,Z5869,Z628,Z628⟩,⟨(R (R Z1869 u68 68) u116 116),(R Z6933 u77 77),(R (R Z1869 u68 68) u116 116),(R (R Z1869 u68 68) u116 116)⟩,⟨(R (R Z2835 u115 115) u117 117),Z7778,(R (R Z2835 u115 115) u117 117),(R (R Z2835 u115 115) u117 117)⟩,Z5069⟩,⟨⟨(R u21 Z1149 21),(R (R Z6309 u77 77) u98 98),(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨(R u48 Z2048 48),Z7106,(R u48 Z2048 48),(R u48 Z2048 48)⟩,(R u54 Z3163 54),Z5265⟩,⟨⟨Z1397,(R Z6578 u116 116),Z1397,Z1397⟩,⟨(R u112 Z2269 112),Z7258,(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3563,Z5491⟩⟩,⟨⟨⟨(R Z404 u68 68),Z5748,(R Z404 u68 68),(R Z404 u68 68)⟩,⟨(R u32 Z1631 32),(R Z6811 u68 68),(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R u48 Z2460 48),(R (R Z7694 u98 98) u122 122),(R u48 Z2460 48),(R u48 Z2460 48)⟩,Z4841⟩,⟨⟨Z739,(R Z5994 u68 68),Z739,Z739⟩,⟨(R (R Z1923 u97 97) u117 117),Z6985,(R (R Z1923 u97 97) u117 117),(R (R Z1923 u97 97) u117 117)⟩,⟨(R (R (R Z2968 u50 50) u57 57) u186 186),(R (R Z7805 u116 116) u122 122),(R (R (R Z2968 u50 50) u57 57) u186 186),(R (R (R Z2968 u50 50) u57 57) u186 186)⟩,Z5120⟩,⟨⟨(R u32 Z1209 32),(R Z6346 u77 77),(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169),Z7137,(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169)⟩,Z3234,Z5312⟩,⟨⟨(R u32 Z1432 32),(R Z6632 u116 116),(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2308,(R (R Z7420 u77 77) u122 122),Z2308,Z2308⟩,Z3620,Z5550⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u3 (R u1 Z91 1) 3),Z5604,(R u3 (R u1 Z91 1) 3),(R u3 (R u1 Z91 1) 3)⟩,⟨(R u96 Z1452 96),Z6652,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2315,(R (R Z7438 u77 77) u116 116),Z2315,Z2315⟩,Z3708⟩,⟨⟨(R u75 (R u65 Z446 65) 75),Z5764,(R u75 (R u65 Z446 65) 75),(R u75 (R u65 Z446 65) 75)⟩,⟨(R u96 Z1646 96),(R Z6830 u68 68),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2474 112),(R Z7699 u116 116),(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z4852⟩,⟨⟨(R Z774 u77 77),(R (R Z6008 u68 68) u116 116),(R Z774 u77 77),(R Z774 u77 77)⟩,⟨(R u54 Z1932 54),(R Z6993 u98 98),(R u54 Z1932 54),(R u54 Z1932 54)⟩,⟨Z3006,(R Z7822 u116 116),Z3006,Z3006⟩,Z5138⟩,⟨⟨(R u32 Z1221 32),Z6415,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R (R Z2134 u97 97) u121 121),Z7143,(R (R Z2134 u97 97) u121 121),(R (R Z2134 u97 97) u121 121)⟩,Z3251,Z5363⟩⟩,⟨⟨⟨Z262,Z5648,Z262,Z262⟩,⟨Z1505,(R (R Z6716 u68 68) u77 77),Z1505,Z1505⟩,⟨(R u48 Z2350 48),(R Z7461 u77 77),(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3859⟩,⟨⟨(R Z506 u66 66),Z5800,(R Z506 u66 66),(R Z506 u66 66)⟩,⟨(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162),(R (R Z6853 u68 68) u122 122),(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162)⟩,⟨Z2648,(R Z7737 u98 98),Z2648,Z2648⟩,Z4903⟩,⟨⟨Z941,(R Z6112 u77 77),Z941,Z941⟩,⟨Z1989,(R Z7016 u116 116),Z1989,Z1989⟩,Z3052,Z5176⟩,⟨⟨Z1292,(R Z6512 u116 116),Z1292,Z1292⟩,⟨(R Z2184 u98 98),(R (R Z7192 u77 77) u98 98),(R Z2184 u98 98),(R Z2184 u98 98)⟩,Z3335,Z5401⟩⟩,⟨⟨⟨(R Z296 u66 66),Z5694,(R Z296 u66 66),(R Z296 u66 66)⟩,⟨(R u96 Z1547 96),(R Z6740 u68 68),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2389 112),(R Z7589 u98 98),(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3885⟩,⟨⟨(R u75 (R Z563 u67 67) 75),Z5847,(R u75 (R Z563 u67 67) 75),(R u75 (R Z563 u67 67) 75)⟩,⟨Z1822,Z6890,Z1822,Z1822⟩,⟨Z2797,(R (R Z7757 u98 98) u116 116),Z2797,Z2797⟩,Z5057⟩,⟨⟨(R (R (R u21 (R Z1064 u17 17) 21) u53 53) u149 149),Z6182,(R (R (R u21 (R Z1064 u17 17) 21) u53 53) u149 149),(R (R (R u21 (R Z1064 u17 17) 21) u53 53) u149 149)⟩,⟨Z2019,(R (R Z7072 u77 77) u98 98),Z2019,Z2019⟩,(R (R (R Z3127 u53 53) u57 57) u189 189),Z5243⟩,⟨⟨Z1360,(R Z6556 u98 98),Z1360,Z1360⟩,⟨(R u75 Z2235 75),(R Z7242 u116 116),(R u75 Z2235 75),(R u75 Z2235 75)⟩,Z3452,Z5456⟩⟩,⟨⟨⟨(R Z352 u67 67),Z5730,(R Z352 u67 67),(R Z352 u67 67)⟩,⟨(R u32 Z1581 32),(R (R (R Z6783 u68 68) u77 77) u98 98),(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2430 112),(R Z7615 u122 122),(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z4781⟩,⟨⟨Z671,(R Z5895 u77 77),Z671,Z671⟩,⟨(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165),(R (R Z6940 u77 77) u116 116),(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165)⟩,⟨(R u54 Z2841 54),(R (R Z7784 u116 116) u122 122),(R u54 Z2841 54),(R u54 Z2841 54)⟩,Z5077⟩,⟨⟨(R u21 Z1163 21),(R Z6315 u77 77),(R u21 Z1163 21),(R u21 Z1163 21)⟩,⟨(R u112 Z2067 112),(R Z7122 u116 116),(R u112 Z2067 112),(R u112 Z2067 112)⟩,(R (R Z3205 u118 118) u122 122),Z5280⟩,⟨⟨(R u75 Z1403 75),(R Z6592 u122 122),(R u75 Z1403 75),(R u75 Z1403 75)⟩,⟨(R u112 Z2280 112),(R Z7266 u116 116),(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3575,Z5505⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z104 1) 3),Z5621,(R u3 (R u1 Z104 1) 3),(R u3 (R u1 Z104 1) 3)⟩,⟨Z1466,(R Z6668 u116 116),Z1466,Z1466⟩,⟨Z2327,(R (R Z7446 u77 77) u98 98),Z2327,Z2327⟩,Z3741⟩,⟨⟨Z471,Z5770,Z471,Z471⟩,⟨(R u96 Z1650 96),(R (R Z6836 u68 68) u122 122),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2478 112),Z7704,(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z4857⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R Z6022 u68 68),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1954,(R (R Z6998 u98 98) u122 122),Z1954,Z1954⟩,(R (R (R Z3021 u51 51) u57 57) u187 187),Z5144⟩,⟨⟨(R u96 Z1241 96),Z6424,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2139,Z7151,Z2139,Z2139⟩,Z3262,Z5374⟩⟩,⟨⟨⟨(R (R (R Z272 u2 2) u5 5) u134 134),Z5658,(R (R (R Z272 u2 2) u5 5) u134 134),(R (R (R Z272 u2 2) u5 5) u134 134)⟩,⟨(R (R Z1516 u77 77) u85 85),(R Z6722 u68 68),(R (R Z1516 u77 77) u85 85),(R (R Z1516 u77 77) u85 85)⟩,⟨(R u48 Z2360 48),(R Z7470 u77 77),(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3864⟩,⟨⟨(R u75 Z539 75),Z5812,(R u75 Z539 75),(R u75 Z539 75)⟩,⟨(R u3 Z1772 3),(R (R Z6857 u68 68) u116 116),(R u3 Z1772 3),(R u3 Z1772 3)⟩,⟨(R (R (R Z2652 u50 50) u51 51) u180 180),(R Z7741 u98 98),(R (R (R Z2652 u50 50) u51 51) u180 180),(R (R (R Z2652 u50 50) u51 51) u180 180)⟩,Z4926⟩,⟨⟨(R (R (R Z985 u67 67) u81 81) u115 115),Z6134,(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨Z1996,(R Z7023 u116 116),Z1996,Z1996⟩,Z3075,Z5186⟩,⟨⟨Z1307,(R Z6533 u98 98),Z1307,Z1307⟩,⟨Z2192,(R (R Z7196 u77 77) u116 116),Z2192,Z2192⟩,Z3392,Z5414⟩⟩,⟨⟨⟨(R u3 Z305 3),Z5706,(R u3 Z305 3),(R u3 Z305 3)⟩,⟨(R u96 Z1557 96),(R Z6746 u68 68),(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2403 48),(R (R Z7594 u98 98) u122 122),(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z4757⟩,⟨⟨(R Z588 u11 11),Z5852,(R Z588 u11 11),(R Z588 u11 11)⟩,⟨Z1833,Z6906,Z1833,Z1833⟩,⟨(R (R (R Z2810 u51 51) u53 53) u183 183),(R (R Z7766 u98 98) u122 122),(R (R (R Z2810 u51 51) u53 53) u183 183),(R (R (R Z2810 u51 51) u53 53) u183 183)⟩,Z5062⟩,⟨⟨Z1095,Z6208,Z1095,Z1095⟩,⟨Z2027,(R (R Z7079 u77 77) u122 122),Z2027,Z2027⟩,Z3147,Z5253⟩,⟨⟨Z1371,(R Z6564 u98 98),Z1371,Z1371⟩,⟨(R u48 Z2248 48),(R Z7249 u98 98),(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3458,Z5462⟩⟩,⟨⟨⟨Z360,Z5736,Z360,Z360⟩,⟨(R u96 Z1604 96),(R (R (R Z6787 u68 68) u77 77) u116 116),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2434 112),(R Z7630 u122 122),(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z4803⟩,⟨⟨Z697,(R Z5958 u68 68),Z697,Z697⟩,⟨Z1901,(R Z6961 u98 98),Z1901,Z1901⟩,⟨(R Z2890 u118 118),(R Z7794 u122 122),(R Z2890 u118 118),(R Z2890 u118 118)⟩,Z5092⟩,⟨⟨Z1192,(R (R Z6325 u77 77) u116 116),Z1192,Z1192⟩,⟨(R u112 Z2074 112),(R Z7129 u98 98),(R u112 Z2074 112),(R u112 Z2074 112)⟩,Z3211,Z5303⟩,⟨⟨(R u32 Z1418 32),Z6604,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u112 Z2287 112),Z7276,(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3595,Z5537⟩⟩⟩,⟨⟨⟨⟨Z159,Z5625,Z159,Z159⟩,⟨(R u21 Z1480 21),Z6696,(R u21 Z1480 21),(R u21 Z1480 21)⟩,⟨Z2335,(R (R Z7451 u77 77) u98 98),Z2335,Z2335⟩,Z3761⟩,⟨⟨(R (R (R Z483 u2 2) u9 9) u138 138),Z5776,(R (R (R Z483 u2 2) u9 9) u138 138),(R (R (R Z483 u2 2) u9 9) u138 138)⟩,⟨(R u96 Z1654 96),(R (R Z6841 u68 68) u98 98),(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2482 112),(R Z7709 u122 122),(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z4865⟩,⟨⟨(R u112 (R u96 Z822 96) 112),(R Z6064 u98 98),(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R (R Z1973 u98 98) u118 118),Z7002,(R (R Z1973 u98 98) u118 118),(R (R Z1973 u98 98) u118 118)⟩,Z3032,Z5148⟩,⟨⟨(R u96 Z1247 96),Z6446,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2146,Z7156,Z2146,Z2146⟩,(R u48 (R u32 Z3283 32) 48),Z5380⟩⟩,⟨⟨⟨Z282,Z5671,Z282,Z282⟩,⟨(R u32 Z1520 32),(R (R Z6728 u68 68) u122 122),(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u48 Z2364 48),(R (R Z7475 u77 77) u116 116),(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3876⟩,⟨⟨(R u75 Z545 75),Z5816,(R u75 Z545 75),(R u75 Z545 75)⟩,⟨Z1796,(R (R Z6863 u68 68) u116 116),Z1796,Z1796⟩,⟨(R u54 Z2754 54),(R Z7747 u98 98),(R u54 Z2754 54),(R u54 Z2754 54)⟩,Z4957⟩,⟨⟨Z999,Z6142,Z999,Z999⟩,⟨Z2004,(R Z7035 u122 122),Z2004,Z2004⟩,(R Z3101 u122 122),Z5203⟩,⟨⟨(R Z1328 u18 18),(R Z6540 u98 98),(R Z1328 u18 18),(R Z1328 u18 18)⟩,⟨Z2217,Z7218,Z2217,Z2217⟩,Z3397,Z5435⟩⟩,⟨⟨⟨Z310,Z5714,Z310,Z310⟩,⟨Z1570,(R (R Z6754 u68 68) u98 98),Z1570,Z1570⟩,⟨(R u48 Z2407 48),Z7601,(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z4766⟩,⟨⟨(R Z617 u68 68),Z5864,(R Z617 u68 68),(R Z617 u68 68)⟩,⟨(R (R Z1866 u68 68) u98 98),Z6913,(R (R Z1866 u68 68) u98 98),(R (R Z1866 u68 68) u98 98)⟩,⟨Z2823,(R Z7773 u122 122),Z2823,Z2823⟩,Z5066⟩,⟨⟨(R u82 Z1138 82),(R Z6300 u77 77),(R u82 Z1138 82),(R u82 Z1138 82)⟩,⟨(R u48 Z2035 48),Z7100,(R u48 Z2035 48),(R u48 Z2035 48)⟩,(R (R Z3156 u117 117) u121 121),Z5260⟩,⟨⟨(R Z1381 u11 11),Z6574,(R Z1381 u11 11),(R Z1381 u11 11)⟩,⟨(R u48 Z2259 48),(R Z7255 u98 98),(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3467,Z5478⟩⟩,⟨⟨⟨Z382,Z5745,Z382,Z382⟩,⟨(R u96 Z1608 96),(R (R Z6808 u68 68) u98 98),(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2456 48),(R Z7690 u98 98),(R u48 Z2456 48),(R u48 Z2456 48)⟩,Z4831⟩,⟨⟨(R Z720 u77 77),(R Z5986 u68 68),(R Z720 u77 77),(R Z720 u77 77)⟩,⟨(R Z1919 u97 97),(R Z6968 u122 122),(R Z1919 u97 97),(R Z1919 u97 97)⟩,⟨Z2962,(R Z7800 u122 122),Z2962,Z2962⟩,Z5104⟩,⟨⟨(R Z1198 u85 85),(R (R Z6338 u77 77) u122 122),(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨Z2084,(R (R Z7134 u98 98) u122 122),Z2084,Z2084⟩,Z3226,Z5308⟩,⟨⟨(R u32 Z1426 32),Z6624,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2305,(R (R Z7413 u77 77) u98 98),Z2305,Z2305⟩,Z3617,Z5543⟩⟩⟩,⟨⟨⟨⟨(R u65 Z233 65),Z5634,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u21 Z1484 21),(R Z6708 u122 122),(R u21 Z1484 21),(R u21 Z1484 21)⟩,⟨(R Z2344 u77 77),(R (R Z7455 u77 77) u116 116),(R Z2344 u77 77),(R Z2344 u77 77)⟩,Z3826⟩,⟨⟨Z492,Z5787,Z492,Z492⟩,⟨(R u96 Z1658 96),(R (R Z6846 u68 68) u98 98),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2487 112),(R Z7719 u116 116),(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z4896⟩,⟨⟨(R u114 (R u82 Z924 82) 114),(R Z6080 u116 116),(R u114 (R u82 Z924 82) 114),(R u114 (R u82 Z924 82) 114)⟩,⟨Z1977,Z7008,Z1977,Z1977⟩,(R (R Z3047 u115 115) u121 121),Z5163⟩,⟨⟨(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153),(R Z6496 u98 98),(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153)⟩,⟨Z2159,(R Z7167 u122 122),Z2159,Z2159⟩,(R u112 (R u96 Z3309 96) 112),Z5388⟩⟩,⟨⟨⟨Z289,Z5685,Z289,Z289⟩,⟨(R u32 Z1532 32),(R Z6735 u68 68),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u112 Z2378 112),Z7579,(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3880⟩,⟨⟨(R u75 Z557 75),Z5833,(R u75 Z557 75),(R u75 Z557 75)⟩,⟨(R (R (R Z1817 u67 67) u97 97) u115 115),(R Z6868 u68 68),(R (R (R Z1817 u67 67) u97 97) u115 115),(R (R (R Z1817 u67 67) u97 97) u115 115)⟩,⟨(R (R u54 (R (R Z2759 u50 50) u53 53) 54) u182 182),(R Z7752 u98 98),(R (R u54 (R (R Z2759 u50 50) u53 53) 54) u182 182),(R (R u54 (R (R Z2759 u50 50) u53 53) 54) u182 182)⟩,Z5008⟩,⟨⟨(R u82 Z1016 82),(R Z6158 u122 122),(R u82 Z1016 82),(R u82 Z1016 82)⟩,⟨Z2014,Z7044,Z2014,Z2014⟩,Z3109,Z5225⟩,⟨⟨Z1339,(R Z6544 u98 98),Z1339,Z1339⟩,⟨Z2229,(R Z7238 u98 98),Z2229,Z2229⟩,Z3436,Z5446⟩⟩,⟨⟨⟨(R Z347 u67 67),Z5721,(R Z347 u67 67),(R Z347 u67 67)⟩,⟨(R u32 Z1576 32),(R (R Z6758 u68 68) u116 116),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2411 48),(R Z7606 u116 116),(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z4774⟩,⟨⟨Z634,Z5870,Z634,Z634⟩,⟨(R (R (R Z1870 u68 68) u98 98) u116 116),(R Z6935 u77 77),(R (R (R Z1870 u68 68) u98 98) u116 116),(R (R (R Z1870 u68 68) u98 98) u116 116)⟩,⟨(R (R Z2836 u115 115) u117 117),(R Z7779 u122 122),(R (R Z2836 u115 115) u117 117),(R (R Z2836 u115 115) u117 117)⟩,Z5070⟩,⟨⟨(R u21 Z1152 21),(R (R Z6311 u77 77) u98 98),(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨(R u48 Z2050 48),(R Z7118 u98 98),(R u48 Z2050 48),(R u48 Z2050 48)⟩,Z3165,Z5266⟩,⟨⟨(R u75 Z1398 75),(R Z6580 u116 116),(R u75 Z1398 75),(R u75 Z1398 75)⟩,⟨(R u112 Z2273 112),(R Z7259 u116 116),(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3564,Z5492⟩⟩,⟨⟨⟨(R Z405 u68 68),Z5749,(R Z405 u68 68),(R Z405 u68 68)⟩,⟨(R u32 Z1642 32),(R (R Z6812 u68 68) u116 116),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2466 48),(R Z7695 u98 98),(R u48 Z2466 48),(R u48 Z2466 48)⟩,Z4846⟩,⟨⟨Z740,(R Z5996 u68 68),Z740,Z740⟩,⟨Z1924,(R Z6986 u116 116),Z1924,Z1924⟩,⟨(R (R (R Z2970 u50 50) u57 57) u186 186),(R Z7807 u116 116),(R (R (R Z2970 u50 50) u57 57) u186 186),(R (R (R Z2970 u50 50) u57 57) u186 186)⟩,Z5122⟩,⟨⟨(R u32 Z1212 32),(R Z6348 u77 77),(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169),Z7138,(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169)⟩,Z3235,Z5353⟩,⟨⟨(R u96 Z1440 96),Z6637,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2311,(R Z7422 u77 77),Z2311,Z2311⟩,Z3656,Z5583⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20503 ok20503)
