import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1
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
private def s27499 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 3473785) (lf 548869) (lf 548869)) (node (lf 16443154597) (lf 8855148809891132719132) (lf 16443154597) (lf 16443154597)) (node (lf 8120901717) (lf 9298140900131284402234) (lf 8120901717) (lf 8120901717)) (node (lf 9372063017957968363734) (lf 180238) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 47830836387863) (lf 1144006672785104936) (lf 47830836387863) (lf 47830836387863)) (node (lf 1548349) (lf 6862972508620426952734) (lf 1548349) (lf 1548349)) (node (lf 14832804045) (lf 141298250317838) (lf 14832804045) (lf 14832804045)) (node (lf 69826975227999) (lf 1071967769371164694) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 1318945) (lf 7600761199080276983824) (lf 1318945) (lf 1318945)) (node (lf 614467) (lf 9150404808059149271080) (lf 614467) (lf 614467)) (node (lf 16577847527) (lf 141301337702438) (lf 16577847527) (lf 16577847527)) (node (lf 3440925) (lf 137450899849266) (lf 3440925) (lf 3440925))) (node (node (lf 846773498580074636) (lf 7379481339386699038744) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 5436465229) (lf 7600959373956556062766) (lf 5436465229) (lf 5436465229)) (node (lf 62129856946281) (lf 141303216980076) (lf 62129856946281) (lf 62129856946281)) (lf 3359055))) (node (node (node (lf 24740957921293) (lf 3383707) (lf 24740957921293) (lf 24740957921293)) (node (lf 1107989974287311026) (lf 7379481341585722294300) (lf 1107989974287311026) (lf 1107989974287311026)) (node (lf 67626206978075) (lf 8855401037858544992332) (lf 67626206978075) (lf 67626206978075)) (node (lf 136905775456473) (lf 311310) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 50031738724379) (lf 1080959575597277230) (lf 50031738724379) (lf 50031738724379)) (node (lf 12685058205) (lf 8855274911780210950174) (lf 12685058205) (lf 12685058205)) (node (lf 14967070935) (lf 141304022384654) (lf 14967070935) (lf 14967070935)) (node (lf 1056889) (lf 115459056353306) (lf 1056889) (lf 1056889))) (node (node (lf 1315079681447600132) (lf 9371864802941729341456) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 12101532535098593320968) (lf 9371864816135868874792) (lf 12101532535098593320968) (lf 12101532535098593320968)) (node (lf 128108474212521) (lf 1157559256599134258) (lf 128108474212521) (lf 128108474212521)) (node (lf 3424553) (lf 127557442535506) (lf 3424553) (lf 3424553))) (node (node (lf 15973466287) (lf 7822239225953552613400) (lf 15973466287) (lf 15973466287)) (node (lf 14027432081) (lf 9150548926545760272430) (lf 14027432081) (lf 14027432081)) (node (lf 16443662547) (lf 1476509704) (lf 16443662547) (lf 16443662547)) (lf 3359067))) (node (node (node (lf 25840603766799) (lf 1134986279256612880) (lf 25840603766799) (lf 25840603766799)) (node (lf 12416639129) (lf 9150422815860589019164) (lf 12416639129) (lf 12416639129)) (node (lf 121510733373595) (lf 9372026969911710318676) (lf 121510733373595) (lf 121510733373595)) (node (lf 139105067032763) (lf 16778215438) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 33537051025421) (lf 1080966172667043898) (lf 33537051025421) (lf 33537051025421)) (node (lf 12819325111) (lf 8043744273325080887326) (lf 12819325111) (lf 12819325111)) (node (lf 729121) (lf 738675003700289562) (lf 729121) (lf 729121)) (node (lf 3350935) (lf 115459727441956) (lf 3350935) (lf 3350935))) (node (node (lf 57727112241189) (lf 6862900447727854010392) (lf 57727112241189) (lf 57727112241189)) (node (lf 128656686547147) (lf 7379535393577343860780) (lf 128656686547147) (lf 128656686547147)) (node (lf 62129722466349) (lf 15972810785) (lf 62129722466349) (lf 62129722466349)) (node (lf 3277107) (lf 137455329034356) (lf 3277107) (lf 3277107))) (node (node (lf 16174686381) (lf 9150485864056349065240) (lf 16174686381) (lf 16174686381)) (node (lf 64327672045651) (lf 9150666023434607001652) (lf 64327672045651) (lf 64327672045651)) (node (lf 136905641320629) (lf 945853783786012680) (lf 136905641320629) (lf 136905641320629)) (lf 3260771))) (node (node (node (lf 114910844559501) (lf 837756396606275614) (lf 114910844559501) (lf 114910844559501)) (node (lf 8254873651) (lf 6641584558137745408030) (lf 8254873651) (lf 8254873651)) (node (lf 9224371956382669815962) (lf 17247092744) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 68727732019261) (lf 1125990074983677974) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 52228882915351) (lf 981902372551442499) (lf 52228882915351) (lf 52228882915351)) (node (lf 1564861) (lf 7895990182247599030312) (lf 1564861) (lf 1564861)) (node (lf 9445732885817342951584) (lf 11007172644) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3522833) (lf 13556596774) (lf 3522833) (lf 3522833))) (node (node (lf 19998916654) (lf 7600815246673852039192) (lf 19998916654) (lf 19998916654)) (node (lf 120960239378572) (lf 9372080991117006307372) (lf 120960239378572) (lf 120960239378572)) (node (lf 132507192090799) (lf 1157555959674814538) (lf 132507192090799) (lf 132507192090799)) (lf 3547567)) (node (node (lf 133053390684339) (lf 9298140881439586730008) (lf 133053390684339) (lf 133053390684339)) (node (lf 12618104422856315822162) (lf 9372026953419035902006) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 2023543) (lf 9076536751577721241612) (lf 2023543) (lf 2023543)) (lf 3441009)))) (node (node (node (node (lf 2483134469) (lf 3219847) (lf 2483134469) (lf 2483134469)) (node (lf 65424767508519) (lf 6420223628153316507676) (lf 65424767508519) (lf 65424767508519)) (node (lf 8120901657) (lf 9298276008120105762874) (lf 8120901657) (lf 8120901657)) (node (lf 9372063017957162926262) (lf 135247849242638) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 1252047977422454807) (lf 981879282807103532) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 8389107771) (lf 7379508364282998194206) (lf 8389107771) (lf 8389107771)) (node (lf 14832738461) (lf 2105358) (lf 14832738461) (lf 14832738461)) (node (lf 115457138711704186097745982) (lf 1098993765584617494) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 270353) (lf 7526983229984559317008) (lf 270353) (lf 270353)) (node (lf 1695945) (lf 7822257249148155150376) (lf 1695945) (lf 1695945)) (node (lf 66528037642313) (lf 141303619682342) (lf 66528037642313) (lf 66528037642313)) (node (lf 3408159) (lf 8781560004074392862770) (lf 3408159) (lf 3408159))) (node (node (lf 3154436111) (lf 8043564126041450856472) (lf 3154436111) (lf 3154436111)) (node (lf 5436448841) (lf 8855337970971087274030) (lf 5436448841) (lf 5436448841)) (node (lf 111225898279995991730552880) (lf 137449758998636) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (lf 3195219))) (node (node (node (lf 42334217674757) (lf 3506559) (lf 42334217674757) (lf 42334217674757)) (node (lf 1515577) (lf 6862999529118679597084) (lf 1515577) (lf 1515577)) (node (lf 67626341195803) (lf 9298239989218691383372) (lf 67626341195803) (lf 67626341195803)) (node (lf 9445854497302006923448) (lf 11945787406) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 1270064576834273307) (lf 819754092724666420) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 16980091037) (lf 7527172388865490616350) (lf 16980091037) (lf 16980091037)) (node (lf 14967038159) (lf 141300800765974) (lf 14967038159) (lf 14967038159)) (node (lf 2105593) (lf 134150754304026) (lf 2105593) (lf 2105593))) (node (node (lf 98967590600869) (lf 6198808653873847435288) (lf 98967590600869) (lf 98967590600869)) (node (lf 1663051) (lf 8043744278822639026216) (lf 1663051) (lf 1663051)) (node (lf 136904835670185) (lf 13557309514) (lf 136904835670185) (lf 136904835670185)) (node (lf 3195179) (lf 135254024044626) (lf 3195179) (lf 3195179))) (node (node (lf 3288703017) (lf 9297978751853001097240) (lf 3288703017) (lf 3288703017)) (node (lf 1728595) (lf 9371927869829187059758) (lf 1728595) (lf 1728595)) (node (lf 16577880243) (lf 180232) (lf 16577880243) (lf 16577880243)) (lf 3539291))) (node (node (node (lf 1215997190170869775) (lf 711654507528044572) (lf 1215997190170869775) (lf 1215997190170869775)) (node (lf 16711622837) (lf 9371846795140289593372) (lf 16711622837) (lf 16711622837)) (node (lf 138003676356811) (lf 9372062999808240975958) (lf 138003676356811) (lf 138003676356811)) (node (lf 138005018534075) (lf 1108016358136594446) (lf 138005018534075) (lf 138005018534075))) (node (node (lf 85837127663781805736280076) (lf 927851479636181059) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 12819292335) (lf 9298140884738121613342) (lf 12819292335) (lf 12819292335)) (node (lf 1827025) (lf 1157522971104264218) (lf 1827025) (lf 1827025)) (node (lf 3514795) (lf 134151425392676) (lf 3514795) (lf 3514795))) (node (node (lf 89464347826477860678565896) (lf 7822131139562495524888) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 59928551710733) (lf 7822320301741961707564) (lf 59928551710733) (lf 59928551710733)) (node (lf 1639371844329504812) (lf 17248977012) (lf 1639371844329504812) (lf 1639371844329504812)) (node (lf 3424565) (lf 8781695129655400267858) (lf 3424565) (lf 3424565))) (node (node (lf 1466419) (lf 9371864807339775852568) (lf 1466419) (lf 1466419)) (node (lf 14564368595) (lf 9297996782744185028662) (lf 14564368595) (lf 14564368595)) (node (lf 139104933028021) (lf 884744) (lf 139104933028021) (lf 139104933028021)) (lf 3342697))) (node (node (node (lf 114361021759633) (lf 963857187447791646) (lf 114361021759633) (lf 114361021759633)) (node (lf 103916399648923) (lf 7527028273677414498334) (lf 103916399648923) (lf 103916399648923)) (node (lf 8389369947) (lf 141302814277640) (lf 8389369947) (lf 8389369947)) (node (lf 114852675792889672658288700) (lf 11945787414) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 34636696838159) (lf 1135026961187029059) (lf 34636696838159) (lf 34636696838159)) (node (lf 2105535) (lf 6715425583125804515368) (lf 2105535) (lf 2105535)) (node (lf 1990885) (lf 1157552658589745188) (lf 1990885) (lf 1990885)) (node (lf 3408153) (lf 15972810790) (lf 3408153) (lf 3408153))) (node (node (lf 7315234853) (lf 8855193843688383250456) (lf 7315234853) (lf 7315234853)) (node (lf 61028197556239) (lf 7896026214343152943150) (lf 61028197556239) (lf 61028197556239)) (node (lf 132507191861423) (lf 1157552661676752978) (lf 132507191861423) (lf 132507191861423)) (lf 3490121)) (node (node (lf 64324987412517) (lf 6198817663272125448220) (lf 64324987412517) (lf 64324987412517)) (node (lf 135804250415315) (lf 7822320309438543102010) (lf 135804250415315) (lf 135804250415315)) (node (lf 69826975031351) (lf 9076599801972504543244) (lf 69826975031351) (lf 69826975031351)) (lf 3539313)))) (node (node (node (node (lf 22541666164741) (lf 3342715) (lf 22541666164741) (lf 22541666164741)) (node (lf 65424633258007) (lf 8043537106642709839900) (lf 65424633258007) (lf 65424633258007)) (node (lf 14564384921) (lf 9150548940839411433544) (lf 14564384921) (lf 14564384921)) (node (lf 66528440393817) (lf 1071941381091704846) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 48929945346057) (lf 819750794189783086) (lf 48929945346057) (lf 48929945346057)) (node (lf 4094009373) (lf 8043600158137004769310) (lf 4094009373) (lf 4094009373)) (node (lf 6376087631) (lf 10805411854) (lf 6376087631) (lf 6376087631)) (node (lf 140204310388927) (lf 90170288537626) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 1319057) (lf 6862963493724590800912) (lf 1319057) (lf 1319057)) (node (lf 15503909071) (lf 7600959370658021179432) (lf 15503909071) (lf 15503909071)) (node (lf 1621361844068098120) (lf 11946696754) (lf 1621361844068098120) (lf 1621361844068098120)) (node (lf 3227941) (lf 9076743938051301589042) (lf 3227941) (lf 3227941))) (node (node (lf 7449468943) (lf 6715425574329711493144) (lf 7449468943) (lf 7449468943)) (node (lf 5436416017) (lf 9298077843139431333934) (lf 5436416017) (lf 5436416017)) (node (lf 132507191877809) (lf 1126030759531855982) (lf 132507191877809) (lf 132507191877809)) (lf 3342675))) (node (node (node (lf 112710479126669) (lf 756683906732064784) (lf 112710479126669) (lf 112710479126669)) (node (lf 8120639543) (lf 9371765730346996776988) (lf 8120639543) (lf 8120639543)) (node (lf 67626072629275) (lf 9372081008709192351820) (lf 67626072629275) (lf 67626072629275)) (node (lf 69827377979451) (lf 1107983372787269646) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 120409073885339) (lf 981884780365242422) (lf 120409073885339) (lf 120409073885339)) (node (lf 4228341791) (lf 8043681222930297585694) (lf 4228341791) (lf 4228341791)) (node (lf 14966972575) (lf 17247862806) (lf 14966972575) (lf 14966972575)) (node (lf 3219847) (lf 11006165028) (lf 3219847) (lf 3219847))) (node (node (lf 125356406571173) (lf 7526974227183351070744) (lf 125356406571173) (lf 125356406571173)) (node (lf 1486237360156401730) (lf 9372026945722454507560) (lf 1486237360156401730) (lf 1486237360156401730)) (node (lf 9150666052579047833768) (lf 14094180434) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3326251) (lf 15972810860) (lf 3326251) (lf 3326251))) (node (node (lf 7583703081) (lf 7896044216647034552344) (lf 7583703081) (lf 7583703081)) (node (lf 1522266157846519874) (lf 9372080992216517935150) (lf 1522266157846519874) (lf 1522266157846519874)) (node (lf 9224480056519836713138) (lf 945846087204503560) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 3440993))) (node (node (node (lf 1187857) (lf 963856087936163868) (lf 1187857) (lf 1187857)) (node (lf 1531963) (lf 8043735265026314502172) (lf 1531963) (lf 1531963)) (node (lf 120410684874907) (lf 9372026973210245202010) (lf 120410684874907) (lf 120410684874907)) (node (lf 9372081034555501002938) (lf 10334978070) (lf 9372081034555501002938) (lf 9372081034555501002938))) (node (node (lf 14832345243) (lf 1144024264971190339) (lf 14832345243) (lf 14832345243)) (node (lf 17114325167) (lf 9372080983420424912926) (lf 17114325167) (lf 17114325167)) (node (lf 1810641) (lf 1157552657918656538) (lf 1810641) (lf 1810641)) (node (lf 3293453) (lf 8781559996377811468324) (lf 3293453) (lf 3293453))) (node (node (lf 127555161366692) (lf 9150296712871999160344) (lf 127555161366692) (lf 127555161366692)) (node (lf 12249124504285802504204) (lf 9371864818334892130348) (lf 12249124504285802504204) (lf 12249124504285802504204)) (node (lf 69826572574767) (lf 16778272890) (lf 69826572574767) (lf 69826572574767)) (lf 3506491)) (node (node (lf 168229171789875) (lf 8855364980474223640600) (lf 168229171789875) (lf 168229171789875)) (node (lf 16443449557) (lf 8855337975369133785142) (lf 16443449557) (lf 16443449557)) (node (lf 139104664461493) (lf 16778215432) (lf 139104664461493) (lf 139104664461493)) (lf 3162479))) (node (node (node (lf 14295670937) (lf 1134993975838007326) (lf 14295670937) (lf 14295670937)) (node (lf 138001528610995) (lf 9150341752166807830558) (lf 138001528610995) (lf 138001528610995)) (node (lf 6241820701) (lf 141296639721484) (lf 6241820701) (lf 6241820701)) (node (lf 1153060609606975708) (lf 14093533206) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 86441664369572614550798350) (lf 1144046255204073539) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 2105533) (lf 7896017203845363302440) (lf 2105533) (lf 2105533)) (node (lf 133056612319460) (lf 1157560355171254308) (lf 133056612319460) (lf 133056612319460)) (node (lf 3522841) (lf 115455969345574) (lf 3522841) (lf 3522841))) (node (node (lf 90673421238059478307602444) (lf 6420241640352802766872) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 131405666967755) (lf 7600896323561772761134) (lf 131405666967755) (lf 131405666967755)) (node (lf 140203773255855) (lf 1157560358258262098) (lf 140203773255855) (lf 140203773255855)) (lf 3260747)) (node (node (lf 12416622771) (lf 6715326497336932417564) (lf 12416622771) (lf 12416622771)) (node (lf 16577716439) (lf 8043699252721969889338) (lf 16577716439) (lf 16577716439)) (node (lf 136905775538391) (lf 130851279847436) (lf 136905775538391) (lf 136905775538391)) (lf 3211639)))) (node (node (node (node (lf 40134926016521) (lf 3473789) (lf 40134926016521) (lf 40134926016521)) (node (lf 93696104730989123407855638) (lf 7527046286976412385308) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 16711885001) (lf 9372081006510169096264) (lf 16711885001) (lf 16711885001)) (node (lf 113643749955258445145505848) (lf 909817289648668686) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 118759605141657) (lf 927837185984978990) (lf 118759605141657) (lf 118759605141657)) (node (lf 12685107373) (lf 7600896314765679738910) (lf 12685107373) (lf 12685107373)) (node (lf 6376054815) (lf 141303619682318) (lf 6376054815) (lf 6376054815)) (node (lf 9445881518900173848766) (lf 10335076378) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 29140078338053) (lf 9371765723749927010320) (lf 29140078338053) (lf 29140078338053)) (node (lf 1646665) (lf 9150485872852442087464) (lf 1646665) (lf 1646665)) (node (lf 128108608430249) (lf 1044932980890206258) (lf 128108608430249) (lf 128108608430249)) (node (lf 3227943) (lf 130855440597066) (lf 3227943) (lf 3227943))) (node (node (lf 130854635831471) (lf 6863008534118911098904) (lf 130854635831471) (lf 130854635831471)) (node (lf 16174948559) (lf 9298086850338686091310) (lf 16174948559) (lf 16174948559)) (node (lf 9445818464106941382832) (lf 1157562559563251828) (lf 9445818464106941382832) (lf 9445818464106941382832)) (lf 3359063))) (node (node (node (lf 112160656195725) (lf 918813493921603600) (lf 112160656195725) (lf 112160656195725)) (node (lf 8120639529) (lf 7822257242551085383708) (lf 8120639529) (lf 8120639529)) (node (lf 121510733439179) (lf 9150666037728258162766) (lf 121510733439179) (lf 121510733439179)) (node (lf 1702429936633724986) (lf 884750) (lf 1702429936633724986) (lf 1702429936633724986))) (node (node (lf 981886983952629915) (lf 918836583665786938) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 8523341879) (lf 8043699237328807100446) (lf 8523341879) (lf 8523341879)) (node (lf 761945) (lf 141303619682326) (lf 761945) (lf 761945)) (node (lf 3285391) (lf 7453286336677250744356) (lf 3285391) (lf 3285391))) (node (node (lf 161631833489447) (lf 6346391613663047041048) (lf 161631833489447) (lf 161631833489447)) (node (lf 129207314784459) (lf 8855220876281263800364) (lf 129207314784459) (lf 129207314784459)) (node (lf 16846250187) (lf 17248878696) (lf 16846250187) (lf 16846250187)) (node (lf 3359023) (lf 134156391448686) (lf 3359023) (lf 3359023))) (node (node (lf 11879702673) (lf 7822320290746845429784) (lf 11879702673) (lf 11879702673)) (node (lf 133055538430163) (lf 7822320306140008218676) (lf 133055538430163) (lf 133055538430163)) (node (lf 66528305913909) (lf 130849265991688) (lf 66528305913909) (lf 66528305913909)) (lf 3539297))) (node (node (node (lf 44533509398537) (lf 774706001822973982) (lf 44533509398537) (lf 44533509398537)) (node (lf 4228341811) (lf 9298140883638609985564) (lf 4228341811) (lf 4228341811)) (node (lf 8191345281055680184474) (lf 9372081032898448162936) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 2072701) (lf 801730896981164054) (lf 2072701) (lf 2072701))) (node (node (lf 8117414157133615939724) (lf 1080977167783411779) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1056831) (lf 6641611585233067819048) (lf 1056831) (lf 1056831)) (node (lf 2105561) (lf 1157560354500165658) (lf 2105561) (lf 2105561)) (node (lf 3408145) (lf 9224443983734231646244) (lf 3408145) (lf 3408145))) (node (node (lf 3959808045) (lf 6641584554839210524696) (lf 3959808045) (lf 3959808045)) (node (lf 990906280989769868) (lf 8855419034664868462636) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 1648379043718479918) (lf 1044946175029739594) (lf 1648379043718479918) (lf 1648379043718479918)) (lf 3440961)) (node (node (lf 133603213615283) (lf 7896161310237346398232) (lf 133603213615283) (lf 133603213615283)) (node (lf 65427317907539) (lf 9150512902146787754038) (lf 65427317907539) (lf 65427317907539)) (node (lf 9298276040563618513076) (lf 9395421196) (lf 9298276040563618513076) (lf 9298276040563618513076)) (lf 3309935))) (node (node (node (lf 14228553880) (lf 927833887450095656) (lf 14228553880) (lf 14228553880)) (node (lf 9224227824150620029082) (lf 8043555122140730982430) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 14832853205) (lf 1157555955514064908) (lf 14832853205) (lf 14832853205)) (node (lf 1153060609204125884) (lf 16375513110) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 122056529404058) (lf 7526956208386795044880) (lf 122056529404058) (lf 122056529404058)) (node (lf 1450145) (lf 7822239234749645635624) (lf 1450145) (lf 1450145)) (node (lf 134155989721252) (lf 1318950) (lf 134155989721252) (lf 134155989721252)) (node (lf 3293467) (lf 11946262578) (lf 3293467) (lf 3293467))) (node (node (lf 103365905588388) (lf 7600833261072361553944) (lf 103365905588388) (lf 103365905588388)) (node (lf 131406606491851) (lf 9150422825756193669166) (lf 131406606491851) (lf 131406606491851)) (node (lf 9372026984762365821102) (lf 1157559260223012968) (lf 9372026984762365821102) (lf 9372026984762365821102)) (lf 3391821)) (node (node (lf 134702322573477) (lf 7600770212876601507868) (lf 134702322573477) (lf 134702322573477)) (node (lf 5973401673) (lf 8043735281518988918842) (lf 5973401673) (lf 5973401673)) (node (lf 140204310421719) (lf 84664140349454) (lf 140204310421719) (lf 140204310421719)) (lf 3375481))))) (node (node (node (node (node (lf 17314627588) (lf 3506553) (lf 17314627588) (lf 17314627588)) (node (lf 9002857885867424759972) (lf 9150296715071022415900) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 5973385241) (lf 9371927876426256826426) (lf 5973385241) (lf 5973385241)) (node (lf 9372063017957968363702) (lf 115454224023566) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 47832447000599) (lf 783720897659125804) (lf 47832447000599) (lf 47832447000599)) (node (lf 4094124085) (lf 7379481342685233922078) (lf 4094124085) (lf 4094124085)) (node (lf 16980353237) (lf 17247289358) (lf 16980353237) (lf 16980353237)) (node (lf 69826975227967) (lf 1107996566926999574) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 270367) (lf 8043483056850111528976) (lf 270367) (lf 270367)) (node (lf 680003) (lf 9371765736944066543656) (lf 680003) (lf 680003)) (node (lf 1958119) (lf 141302814277670) (lf 1958119) (lf 1958119)) (node (lf 3473693) (lf 7748542335944778924082) (lf 3473693) (lf 3473693))) (node (node (lf 1433647) (lf 7600842268271616311320) (lf 1433647) (lf 1433647)) (node (lf 5436465225) (lf 7822320302841473335342) (lf 5436465225) (lf 5436465225)) (node (lf 62129856946257) (lf 141303619682412) (lf 62129856946257) (lf 62129856946257)) (lf 3457359))) (node (node (node (lf 42333143965709) (lf 3408255) (lf 42333143965709) (lf 42333143965709)) (node (lf 135252279746738) (lf 7527055294175667142684) (lf 135252279746738) (lf 135252279746738)) (node (lf 52232909905995) (lf 8855419052257054507084) (lf 52232909905995) (lf 52232909905995)) (node (lf 136905641238745) (lf 111055640772622) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 50031738740763) (lf 1116988373153112110) (lf 50031738740763) (lf 50031738740763)) (node (lf 16980091061) (lf 9150422816960100646942) (lf 16980091061) (lf 16980091061)) (node (lf 14967070927) (lf 141297579147286) (lf 14967070927) (lf 14967070927)) (node (lf 1056881) (lf 127553684439066) (lf 1056881) (lf 1056881))) (node (node (lf 99517413531813) (lf 9372026932528314974224) (lf 99517413531813) (lf 99517413531813)) (node (lf 15638077641) (lf 7822347321140702724136) (lf 15638077641) (lf 15638077641)) (node (lf 136905372803273) (lf 1157560356110778418) (lf 136905372803273) (lf 136905372803273)) (node (lf 3457321) (lf 14093746258) (lf 3457321) (lf 3457321))) (node (node (lf 3288719401) (lf 7896026202248525037592) (lf 3288719401) (lf 3288719401)) (node (lf 16174948553) (lf 9371909855430677545006) (lf 16174948553) (lf 16174948553)) (node (lf 16443662515) (lf 114696) (lf 16443662515) (lf 16443662515)) (lf 3391835))) (node (node (node (lf 43432789811215) (lf 1143993478645571600) (lf 43432789811215) (lf 43432789811215)) (node (lf 16711622839) (lf 9297996768450533867548) (lf 16711622839) (lf 16711622839)) (node (lf 138003542139035) (lf 9150666042126304673878) (lf 138003542139035) (lf 138003542139035)) (node (lf 140204578857179) (lf 945866977925742606) (lf 140204578857179) (lf 140204578857179))) (node (node (lf 51129237069837) (lf 1116994970222878778) (lf 51129237069837) (lf 51129237069837)) (node (lf 12819325103) (lf 9371909846634584522782) (lf 12819325103) (lf 12819325103)) (node (lf 106390194915959185433296928) (lf 1157515274522755098) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3416479) (lf 127554355527716) (lf 3416479) (lf 3416479))) (node (node (lf 57728185999399) (lf 7379409281792660979736) (lf 57728185999399) (lf 57728185999399)) (node (lf 128657491853515) (lf 7527109346167288709164) (lf 128657491853515) (lf 128657491853515)) (node (lf 68726792233005) (lf 15973228654) (lf 68726792233005) (lf 68726792233005)) (node (lf 3309875) (lf 137455463252086) (lf 3309875) (lf 3309875))) (node (node (lf 11879653521) (lf 9298059816646293913624) (lf 11879653521) (lf 11879653521)) (node (lf 1531274456747122770) (lf 9372026952319524274228) (lf 1531274456747122770) (lf 1531274456747122770)) (node (lf 139104664576213) (lf 1071954575231434760) (lf 139104664576213) (lf 139104664576213)) (lf 3309923))) (node (node (node (lf 96767761850508) (lf 918821190502998046) (lf 96767761850508) (lf 96767761850508)) (node (lf 67623924949019) (lf 6715371534432717832222) (lf 67623924949019) (lf 67623924949019)) (node (lf 1810525) (lf 141298250317832) (lf 1810525) (lf 1810525)) (node (lf 68727329366109) (lf 311318) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 34636696870927) (lf 1135024762163740739) (lf 34636696870927) (lf 34636696870927)) (node (lf 1564857) (lf 8855220874082240544808) (lf 1564857) (lf 1564857)) (node (lf 2900034) (lf 17248321572) (lf 2900034) (lf 2900034)) (node (lf 3211543) (lf 14093533222) (lf 3211543) (lf 3211543))) (node (node (lf 1417261) (lf 7822176175558769311768) (lf 1417261) (lf 1417261)) (node (lf 1695823) (lf 7379508373079091216430) (lf 1695823) (lf 1695823)) (node (lf 140203907735783) (lf 1157559258209747018) (lf 140203907735783) (lf 140203907735783)) (lf 3375433)) (node (node (lf 133053390700723) (lf 9372026936926361485336) (lf 133053390700723) (lf 133053390700723)) (node (lf 12617996333166656897046) (lf 9298276005921082507318) (lf 12617996333166656897046) (lf 12617996333166656897046)) (node (lf 69827109511255) (lf 9395552268) (lf 69827109511255) (lf 69827109511255)) (lf 3457393)))) (node (node (node (node (lf 13745036271621) (lf 3244411) (lf 13745036271621) (lf 13745036271621)) (node (lf 34638307680279) (lf 6862945485923151052828) (lf 34638307680279) (lf 34638307680279)) (node (lf 14564384981) (lf 9372062984415078187066) (lf 14564384981) (lf 14564384981)) (node (lf 9372058511608756486326) (lf 84664945688590) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 1252047979033067543) (lf 1080958476085649452) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 4094074925) (lf 8043591150937750011934) (lf 4094074925) (lf 4094074925)) (node (lf 16980353181) (lf 141300800765966) (lf 16980353181) (lf 16980353181)) (node (lf 115457138711701987074490430) (lf 1108000964973576214) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 1319071) (lf 8043492064049366286352) (lf 1319071) (lf 1319071)) (node (lf 15503909065) (lf 7896044225443127574568) (lf 15503909065) (lf 15503909065)) (node (lf 66528037642281) (lf 141303753916454) (lf 66528037642281) (lf 66528037642281)) (node (lf 3490079) (lf 9076707909254282559538) (lf 3490079) (lf 3490079))) (node (node (lf 7449468967) (lf 9150368770466037219352) (lf 7449468967) (lf 7449468967)) (node (lf 7583965261) (lf 9150485876150976970798) (lf 7583965261) (lf 7583965261)) (node (lf 111225898279994892218925104) (lf 141304022384748) (lf 111225898279994892218925104) (lf 111225898279994892218925104)) (lf 3227987))) (node (node (node (lf 42334217805837) (lf 3539327) (lf 42334217805837) (lf 42334217805837)) (node (lf 3825655861) (lf 8043591149838238384156) (lf 3825655861) (lf 3825655861)) (node (lf 67626072694859) (lf 9372026965513663807564) (lf 67626072694859) (lf 67626072694859)) (node (lf 9445854496202495295672) (lf 909824986230177806) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 1270064576834289691) (lf 837769590745808950) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 1564735) (lf 7600959365160463040542) (lf 1564735) (lf 1564735)) (node (lf 17114587351) (lf 127554154201110) (lf 17114587351) (lf 17114587351)) (node (lf 2105585) (lf 135250265948186) (lf 2105585) (lf 2105585))) (node (node (lf 1026919682631073957) (lf 6420169582758764707864) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 50033081294923) (lf 8855401018067335692328) (lf 50033081294923) (lf 50033081294923)) (node (lf 9150666052579048063176) (lf 13557047370) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3244331) (lf 137453047332946) (lf 3244331) (lf 3244331))) (node (node (lf 3288702993) (lf 9371765728147973521432) (lf 3288702993) (lf 3288702993)) (node (lf 50033618231379) (lf 9150666020136072118318) (lf 50033618231379) (lf 50033618231379)) (node (lf 16846315731) (lf 801725399422943240) (lf 16846315731) (lf 16846315731)) (lf 3318163))) (node (node (node (lf 1216014782356914191) (lf 783712101566103580) (lf 1216014782356914191) (lf 1216014782356914191)) (node (lf 12416524441) (lf 8043699236229295472668) (lf 12416524441) (lf 12416524441)) (node (lf 122610245001371) (lf 9372081014206750490710) (lf 122610245001371) (lf 122610245001371)) (node (lf 138004481663163) (lf 1126030756914511886) (lf 138004481663163) (lf 138004481663163))) (node (node (lf 10478164998020239958028) (lf 981894675969933379) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 12819292319) (lf 9371927861033094037534) (lf 12819292319) (lf 12819292319)) (node (lf 2105567) (lf 10805788698) (lf 2105567) (lf 2105567)) (node (lf 3547567) (lf 135250937036836) (lf 3547567) (lf 3547567))) (node (node (lf 128104984289445) (lf 7895918115857467949080) (lf 128104984289445) (lf 128104984289445)) (node (lf 59929625468941) (lf 7896107278036934131756) (lf 59929625468941) (lf 59929625468941)) (node (lf 1639378441399271468) (lf 17248993398) (lf 1639378441399271468) (lf 1639378441399271468)) (node (lf 3359031) (lf 9076843034835289964626) (lf 3359031) (lf 3359031))) (node (node (lf 32439284441139) (lf 7822347312344609701912) (lf 32439284441139) (lf 32439284441139)) (node (lf 134705007206611) (lf 7822320307239519846454) (lf 134705007206611) (lf 134705007206611)) (node (lf 136905641205973) (lf 15972810760) (lf 136905641205973) (lf 136905641205973)) (lf 3178861))) (node (node (node (lf 936845490254913676) (lf 981871586225709086) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 138001394393267) (lf 7822176178857304195102) (lf 138001394393267) (lf 138001394393267)) (node (lf 6241869853) (lf 17247862792) (lf 6241869853) (lf 6241869853)) (node (lf 114852675792889672121417788) (lf 909824986230177814) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 52228882882575) (lf 1144034160575987779) (lf 52228882882575) (lf 52228882882575)) (node (lf 1548473) (lf 7379508369780556333096) (lf 1548473) (lf 1548473)) (node (lf 1925351) (lf 141298250907684) (lf 1925351) (lf 1925351)) (node (lf 3424537) (lf 16375513126) (lf 3424537) (lf 3424537))) (node (node (lf 7315365933) (lf 9150341748868272947224) (lf 7315365933) (lf 7315365933)) (node (lf 12322920488879407095882) (lf 8855256906177794457646) (lf 12322920488879407095882) (lf 12322920488879407095882)) (node (lf 140203773485231) (lf 141301337915474) (lf 140203773485231) (lf 140203773485231)) (lf 3539273)) (node (node (lf 11363464596172608782372) (lf 6346391615862070296604) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 16577667287) (lf 7896107285733515526202) (lf 16577667287) (lf 16577667287)) (node (lf 1684415537923154006) (lf 111060070252556) (lf 1684415537923154006) (lf 1684415537923154006)) (lf 3178869)))) (node (node (node (node (lf 40134925950981) (lf 3375485) (lf 40134925950981) (lf 40134925950981)) (node (lf 65425170161703) (lf 9371702679952213475356) (lf 65425170161703) (lf 65425170161703)) (node (lf 14564368585) (lf 8855419050058031251528) (lf 14564368585) (lf 14564368585)) (node (lf 66528440393785) (lf 1125984577425457166) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 10330573028833030774806) (lf 837765192699297838) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 8389107757) (lf 9371765731446508404766) (lf 8389107757) (lf 8389107757)) (node (lf 8523604059) (lf 17247862798) (lf 8523604059) (lf 8523604059)) (node (lf 9445881521099734106334) (lf 7453223280784909303834) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 1351717) (lf 7600833256674315042832) (lf 1351717) (lf 1351717)) (node (lf 1761487) (lf 7822320299542938452008) (lf 1761487) (lf 1761487)) (node (lf 1621361844068098088) (lf 17248436274) (lf 1621361844068098088) (lf 1621361844068098088)) (node (lf 3309861) (lf 115462277578826) (lf 3309861) (lf 3309861))) (node (node (lf 61026049777679) (lf 7379508360984463310872) (lf 61026049777679) (lf 61026049777679)) (node (lf 7583965201) (lf 9371864819434403758126) (lf 7583965201) (lf 7583965201)) (node (lf 1153054011731804368) (lf 1157562559160598638) (lf 1153054011731804368) (lf 1153054011731804368)) (lf 3391829))) (node (node (node (lf 112711552868493) (lf 783705504496336912) (lf 112711552868493) (lf 112711552868493)) (node (lf 3825639449) (lf 7379535384781250838556) (lf 3825639449) (lf 3825639449)) (node (lf 104576584825608357357961290) (lf 8855392031758801862734) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 68727731871803) (lf 13556596750) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 120409073901723) (lf 1080963973643788342) (lf 120409073901723) (lf 120409073901723)) (node (lf 8523341883) (lf 9150485867354883948574) (lf 8523341883) (lf 8523341883)) (node (lf 17114587295) (lf 130852689133590) (lf 17114587295) (lf 17114587295)) (node (lf 3227907) (lf 909817289648685092) (lf 3227907) (lf 3227907))) (node (node (lf 30239724216359) (lf 7600761203478323494936) (lf 30239724216359) (lf 30239724216359)) (node (lf 1486237360290619458) (lf 9372062974519473537064) (lf 1486237360290619458) (lf 1486237360290619458)) (node (lf 9150666052578913616040) (lf 14093918290) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3440941) (lf 16375513196) (lf 3440941) (lf 3440941))) (node (node (lf 7583703057) (lf 8043618169236979400728) (lf 7583703057) (lf 7583703057)) (node (lf 120410953392339) (lf 7379517383576880857140) (lf 120410953392339) (lf 120410953392339)) (node (lf 2007157) (lf 311304) (lf 2007157) (lf 2007157)) (lf 3473761))) (node (node (node (lf 9346855575561) (lf 981870486714081308) (lf 9346855575561) (lf 9346855575561)) (node (lf 33539064487963) (lf 8043744272225569259548) (lf 33539064487963) (lf 33539064487963)) (node (lf 138003407855771) (lf 9298276037806919712880) (lf 138003407855771) (lf 138003407855771)) (node (lf 9372081034554964132026) (lf 1071941381091704854) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 121506572230797) (lf 1080976068271767619) (lf 121506572230797) (lf 121506572230797)) (node (lf 17114325151) (lf 6420241649148895789096) (lf 17114325151) (lf 17114325151)) (node (lf 2105565) (lf 141297579819034) (lf 2105565) (lf 2105565)) (node (lf 3211535) (lf 9076707901557701165092) (lf 3211535) (lf 3211535))) (node (node (lf 127555698237604) (lf 9297870665461944008728) (lf 127555698237604) (lf 127555698237604)) (node (lf 114912724082829) (lf 8855364991469339918380) (lf 114912724082829) (lf 114912724082829)) (node (lf 62129856700463) (lf 17249026170) (lf 62129856700463) (lf 62129856700463)) (lf 3350935)) (node (node (lf 168229171806259) (lf 9150512885654113337368) (lf 168229171806259) (lf 168229171806259)) (node (lf 1098999269854716114) (lf 9150485880549023481910) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 139104664330421) (lf 1044950569250865160) (lf 139104664330421) (lf 139104664330421)) (lf 3211631))) (node (node (node (lf 14295670941) (lf 1144001175226966046) (lf 14295670941) (lf 14295670941)) (node (lf 138001260109979) (lf 6862963501421172195358) (lf 138001260109979) (lf 138001260109979)) (node (lf 8389369933) (lf 10805673996) (lf 8389369933) (lf 8389369933)) (node (lf 1153060609606975676) (lf 15570108438) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 86441664369572614550765582) (lf 1135043453861691459) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 1515697) (lf 8043591156435308150824) (lf 1515697) (lf 1515697)) (node (lf 16443580645) (lf 97859890626593) (lf 16443580645) (lf 16443580645)) (node (lf 3195163) (lf 111062620389426) (lf 3195163) (lf 3195163))) (node (node (lf 97318390243469) (lf 6862963498122637312024) (lf 97318390243469) (lf 97318390243469)) (node (lf 16040730831) (lf 7896044228741662457902) (lf 16040730831) (lf 16040730831)) (node (lf 9372026984762366017742) (lf 1157562557281550418) (lf 9372026984762366017742) (lf 9372026984762366017742)) (lf 3293515)) (node (node (lf 103915996995749) (lf 6862900449926877265948) (lf 103915996995749) (lf 103915996995749)) (node (lf 1108007568621101266) (lf 8043708259921224646714) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 140204444672215) (lf 134149814779916) (lf 140204444672215) (lf 140204444672215)) (lf 3252619)))) (node (node (node (node (lf 40134926082057) (lf 3506557) (lf 40134926082057) (lf 40134926082057)) (node (lf 135802102669491) (lf 8043555121041219354652) (lf 135802102669491) (lf 135802102669491)) (node (lf 14564270233) (lf 8855365009061525962828) (lf 14564270233) (lf 14564270233)) (node (lf 113643749955257345633878072) (lf 1071946878649925646) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 1269787) (lf 954858784151855150) (lf 1269787) (lf 1269787)) (node (lf 12685107357) (lf 7822257243650597011486) (lf 12685107357) (lf 12685107357)) (node (lf 8523604047) (lf 135250735710222) (lf 8523604047) (lf 8523604047)) (node (lf 2105473) (lf 1107970178647638042) (lf 2105473) (lf 2105473))) (node (node (lf 1315079681447624741) (lf 8043618164838932889616) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 57729796874249) (lf 9298059825442386935848) (lf 57729796874249) (lf 57729796874249)) (node (lf 136905372803301) (lf 1157552659529269298) (lf 136905372803301) (lf 136905372803301)) (node (lf 3260711) (lf 134153975529546) (lf 3260711) (lf 3260711))) (node (node (lf 15973351599) (lf 7379517368183718068248) (lf 15973351599) (lf 15973351599)) (node (lf 14027448465) (lf 9371873826633658515502) (lf 14027448465) (lf 14027448465)) (node (lf 1153054011328954544) (lf 1126035157578367094) (lf 1153054011328954544) (lf 1153054011328954544)) (lf 3424599))) (node (node (node (lf 112161729937549) (lf 927820693310562320) (lf 112161729937549) (lf 112161729937549)) (node (lf 8120639513) (lf 7896044218846057807900) (lf 8120639513) (lf 8120639513)) (node (lf 138003542139091) (lf 9298239990318203011150) (lf 138003542139091) (lf 138003542139091)) (node (lf 140204713140459) (lf 15972810766) (lf 140204713140459) (lf 140204713140459))) (node (node (lf 119859250954395) (lf 927843783054745658) (lf 119859250954395) (lf 119859250954395)) (node (lf 4228243487) (lf 9371864810638310735902) (lf 4228243487) (lf 4228243487)) (node (lf 761937) (lf 141303753916438) (lf 761937) (lf 761937)) (node (lf 3293443) (lf 9076599815166644076580) (lf 3293443) (lf 3293443))) (node (node (lf 161631833538599) (lf 6420178589958019465240) (lf 161631833538599) (lf 161631833538599)) (node (lf 129207314800843) (lf 9297942734051098345516) (lf 129207314800843) (lf 129207314800843)) (node (lf 137454927306954) (lf 884769) (lf 137454927306954) (lf 137454927306954)) (node (lf 3506479) (lf 135255903092846) (lf 3506479) (lf 3506479))) (node (node (lf 16174686383) (lf 7896107267041817853976) (lf 16174686383) (lf 16174686383)) (node (lf 133055538446547) (lf 7896107282434980642868) (lf 133055538446547) (lf 133055538446547)) (node (lf 68727329169461) (lf 137447141064712) (lf 68727329169461) (lf 68727329169461)) (lf 3162467))) (node (node (node (lf 82209907429036952849072140) (lf 783713201077731358) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 4228341787) (lf 9371927859933582409756) (lf 4228341787) (lf 4228341787)) (node (lf 9224371956933029675162) (lf 10805583886) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 68727732084845) (lf 11006148630) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 1302559) (lf 1135020364117164099) (lf 1302559) (lf 1302559)) (node (lf 499761) (lf 6715398561528040243240) (lf 499761) (lf 499761)) (node (lf 1777825) (lf 1125988427864424474) (lf 1777825) (lf 1777825)) (node (lf 3440913) (lf 9224480012531250675748) (lf 3440913) (lf 3440913))) (node (node (lf 163831125229612) (lf 6715371531134182948888) (lf 163831125229612) (lf 163831125229612)) (node (lf 114362968260748) (lf 9298140892434703007788) (lf 114362968260748) (lf 114362968260748)) (node (lf 1648386740299874350) (lf 1157552661139882058) (lf 1648386740299874350) (lf 1648386740299874350)) (lf 3473729)) (node (node (lf 133603213631667) (lf 8043744270026546003992) (lf 133603213631667) (lf 133603213631667)) (node (lf 52232641470487) (lf 9371900852629469298742) (lf 52232641470487) (lf 52232641470487)) (node (lf 9298276040563618382004) (lf 84671790792716) (lf 9298276040563618382004) (lf 9298276040563618382004)) (lf 3342703))) (node (node (node (lf 14228553884) (lf 981877083783847976) (lf 14228553884) (lf 14228553884)) (node (lf 1126004373065261210) (lf 9297933719155262193694) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 14832853197) (lf 1107974028415385612) (lf 14832853197) (lf 14832853197)) (node (lf 2089087) (lf 16509747222) (lf 2089087) (lf 2089087))) (node (node (lf 999903581619609754) (lf 5829873768000938803216) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 2105521) (lf 7896026211044618059816) (lf 2105521) (lf 2105521)) (node (lf 16040927463) (lf 1056806) (lf 16040927463) (lf 16040927463)) (node (lf 3326235) (lf 130853829984306) (lf 3326235) (lf 3326235))) (node (node (lf 96768634421388) (lf 6641611576436974796824) (lf 96768634421388) (lf 96768634421388)) (node (lf 16040845519) (lf 9297996778346138517550) (lf 16040845519) (lf 16040845519)) (node (lf 9372026984762097385646) (lf 1157560359734657128) (lf 9372026984762097385646) (lf 9372026984762097385646)) (lf 3457357)) (node (node (lf 16443154611) (lf 7822131141761518780444) (lf 16443154611) (lf 16443154611)) (node (lf 8120901719) (lf 8043744288718243676218) (lf 8120901719) (lf 8120901719)) (node (lf 140204310323415) (lf 90162369576974) (lf 140204310323415) (lf 140204310323415)) (lf 3408249))))) (node (node (node (node (node (lf 872488965) (lf 3539321) (lf 872488965) (lf 872488965)) (node (lf 1499191) (lf 9297870667660967264284) (lf 1499191) (lf 1499191)) (node (lf 8120901705) (lf 9150666026733141884986) (lf 8120901705) (lf 8120901705)) (node (lf 9372063017957968232630) (lf 127550328324110) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 47832447049751) (lf 900814488306475052) (lf 47832447049751) (lf 47832447049751)) (node (lf 4094124077) (lf 8043564129339985739806) (lf 4094124077) (lf 4094124077)) (node (lf 14832803997) (lf 141299189956622) (lf 14832803997) (lf 14832803997)) (node (lf 115457138711704186634747966) (lf 1126010965704917014) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 270365) (lf 6346391609265000529936) (lf 270365) (lf 270365)) (node (lf 14430101705) (lf 7379535391378320605224) (lf 14430101705) (lf 14430101705)) (node (lf 2023655) (lf 17247862822) (lf 2023655) (lf 2023655)) (node (lf 3490077) (lf 8560199075189475590194) (lf 3490077) (lf 3490077))) (node (node (lf 3288719399) (lf 7822203197156533583896) (lf 3288719399) (lf 3288719399)) (node (lf 7583965263) (lf 7896107279136445759534) (lf 7583965263) (lf 7583965263)) (node (lf 62129722695761) (lf 135250735710316) (lf 62129722695761) (lf 62129722695761)) (lf 3490127))) (node (node (node (lf 42334217707533) (lf 3441023) (lf 42334217707533) (lf 42334217707533)) (node (lf 135252682408119) (lf 7600842270470639566876) (lf 135252682408119) (lf 135252682408119)) (node (lf 52232909905947) (lf 9298140910026889052236) (lf 52232909905947) (lf 52232909905947)) (node (lf 9445854497302812360920) (lf 135247849373710) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 1270046982769180699) (lf 1135002771931029550) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 12684992669) (lf 9297996769550045495326) (lf 12684992669) (lf 12684992669)) (node (lf 17114587355) (lf 17247289366) (lf 17114587355) (lf 17114587355)) (node (lf 2105599) (lf 10335649818) (lf 2105599) (lf 2105599))) (node (node (lf 125906229469349) (lf 9372080975723843518480) (lf 125906229469349) (lf 125906229469349)) (node (lf 15638143177) (lf 9150512894450206359592) (lf 15638143177) (lf 15638143177)) (node (lf 136905372803241) (lf 1157562555134066738) (lf 136905372803241) (lf 136905372803241)) (node (lf 3522857) (lf 130855977467986) (lf 3522857) (lf 3522857))) (node (node (lf 3288719377) (lf 8043600154838469885976) (lf 3288719377) (lf 3288719377)) (node (lf 14027399313) (lf 8855419035764380090414) (lf 14027399313) (lf 14027399313)) (node (lf 16846348531) (lf 115454223958024) (lf 16846348531) (lf 16846348531)) (lf 3440987))) (node (node (node (lf 43433863553039) (lf 783709902542848024) (lf 43433863553039) (lf 43433863553039)) (node (lf 12416622761) (lf 9371783744745506291740) (lf 12416622761) (lf 12416622761)) (node (lf 122610245066955) (lf 9372026971011221946454) (lf 122610245066955) (lf 122610245066955)) (node (lf 140204578791643) (lf 115455969345550) (lf 140204578791643) (lf 140204578791643))) (node (node (lf 10478020867438799962124) (lf 1135009369000796218) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 12819325087) (lf 8855419026968287068190) (lf 12819325087) (lf 12819325087)) (node (lf 1827037) (lf 84664945745946) (lf 1827037) (lf 1827037)) (node (lf 3449251) (lf 11006738468) (lf 3449251) (lf 3449251))) (node (node (lf 57727112241161) (lf 7526983234382605828120) (lf 57727112241161) (lf 57727112241161)) (node (lf 128657491869899) (lf 8043618180232095678508) (lf 128657491869899) (lf 128657491869899)) (node (lf 1639378441600868428) (lf 17248927854) (lf 1639378441600868428) (lf 1639378441600868428)) (node (lf 3326259) (lf 9224317903835385970762) (lf 3326259) (lf 3326259))) (node (node (lf 16174686377) (lf 9371846792941266337816) (lf 16174686377) (lf 16174686377)) (node (lf 12544308438262711230546) (lf 7379535399074901999670) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 139104664576181) (lf 13556596744) (lf 139104664576181) (lf 139104664576181)) (lf 3342691))) (node (node (node (lf 114359947894924) (lf 927828389891956766) (lf 114359947894924) (lf 114359947894924)) (node (lf 8254873627) (lf 6862945487022662680606) (lf 8254873627) (lf 8254873627)) (node (lf 6241869909) (lf 17247289352) (lf 6241869909) (lf 6241869909)) (node (lf 68727329366077) (lf 111055640772630) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 52228882915343) (lf 1080983764853276739) (lf 52228882915343) (lf 52228882915343)) (node (lf 1564849) (lf 9150368779262130241576) (lf 1564849) (lf 1564849)) (node (lf 1892581) (lf 1157536165915082788) (lf 1892581) (lf 1892581)) (node (lf 3277079) (lf 15570108454) (lf 3277079) (lf 3277079))) (node (node (lf 7315267629) (lf 7895963151853741735960) (lf 7315267629) (lf 7315267629)) (node (lf 61028331806735) (lf 6863008546213539004462) (lf 61028331806735) (lf 61028331806735)) (node (lf 140203907735759) (lf 1157560357721391178) (lf 140203907735759) (lf 140203907735759)) (lf 3408201)) (node (node (lf 1482805) (lf 9372062965723380514840) (lf 1482805) (lf 1482805)) (node (lf 103367511432038939215151126) (lf 9372062982216054931510) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 69827109511223) (lf 1107962482066243596) (lf 69827109511223) (lf 69827109511223)) (lf 3482023)))) (node (node (node (node (lf 22541129293829) (lf 3277179) (lf 22541129293829) (lf 22541129293829)) (node (lf 30239992635415) (lf 7379454319987958022172) (lf 30239992635415) (lf 30239992635415)) (node (lf 14564384969) (lf 9150539933640156676168) (lf 14564384969) (lf 14564384969)) (node (lf 2039929) (lf 801725399422943246) (lf 2039929) (lf 2039929))) (node (node (lf 1252047979033116695) (lf 1135001672419401772) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 4094074909) (lf 6863008537417445982238) (lf 4094074909) (lf 4094074909)) (node (lf 1826911) (lf 141301337702414) (lf 1826911) (lf 1826911)) (node (lf 140204578889967) (lf 1126015363751493654) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 1319069) (lf 6346436645261274316816) (lf 1319069) (lf 1319069)) (node (lf 1761481) (lf 8043618178033072422952) (lf 1761481) (lf 1761481)) (node (lf 62129453998121) (lf 137449758998566) (lf 62129453998121) (lf 62129453998121)) (node (lf 3522847) (lf 8560235103986494619698) (lf 3522847) (lf 3522847))) (node (node (lf 4228243471) (lf 9297942723055982067736) (lf 4228243471) (lf 4228243471)) (node (lf 5436448785) (lf 9298059828740921819182) (lf 5436448785) (lf 5436448785)) (node (lf 132507192074449) (lf 1157559260625666158) (lf 132507192074449) (lf 132507192074449)) (lf 3277139))) (node (node (node (lf 9887797121270329483268) (lf 684626312694005776) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 3825655849) (lf 6863008536317934354460) (lf 3825655849) (lf 3825655849)) (node (lf 50033349713947) (lf 9298276018015710412876) (lf 50033349713947) (lf 50033349713947)) (node (lf 2056315) (lf 945853783786012686) (lf 2056315) (lf 2056315))) (node (node (lf 102815008792731) (lf 927841584031490102) (lf 102815008792731) (lf 102815008792731)) (node (lf 4228341815) (lf 7822320294045380313118) (lf 4228341815) (lf 4228341815)) (node (lf 14967038111) (lf 141302814277654) (lf 14967038111) (lf 14967038111)) (node (lf 3162371) (lf 137449289236506) (lf 3162371) (lf 3162371))) (node (node (lf 125355869667493) (lf 6862891440528599253016) (lf 125355869667493) (lf 125355869667493)) (node (lf 12175256455500821782594) (lf 9150548923247225389096) (lf 12175256455500821782594) (lf 12175256455500821782594)) (node (lf 9150666052579048063144) (lf 17248632906) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3260715) (lf 135255500439656) (lf 3260715) (lf 3260715))) (node (node (lf 7583703085) (lf 7379535382582227583000) (lf 7583703085) (lf 7583703085)) (node (lf 1522263958689046594) (lf 9298239972726016966702) (lf 1522263958689046594) (lf 1522263958689046594)) (node (lf 16846315699) (lf 10334978056) (lf 16846315699) (lf 16846315699)) (lf 3375457))) (node (node (node (lf 1216014783430656015) (lf 819740898585133084) (lf 1216014783430656015) (lf 1216014783430656015)) (node (lf 16711622825) (lf 9371864809538799108124) (lf 16711622825) (lf 16711622825)) (node (lf 138003676356763) (lf 9150666044325327929434) (lf 138003676356763) (lf 138003676356763)) (node (lf 9372081034555501134042) (lf 84664945688598) (lf 9372081034555501134042) (lf 9372081034555501134042))) (node (node (lf 10537361549) (lf 1080973869248479299) (lf 10537361549) (lf 10537361549)) (node (lf 17114325175) (lf 9298239963929923944478) (lf 17114325175) (lf 17114325175)) (node (lf 1826977) (lf 1157536165243994138) (lf 1826977) (lf 1826977)) (node (lf 3383707) (lf 137449960325156) (lf 3383707) (lf 3383707))) (node (node (lf 101166882300068) (lf 8043492068447412797464) (lf 101166882300068) (lf 101166882300068)) (node (lf 12249124504285802504266) (lf 9150485875051465343020) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 1957999) (lf 16778215457) (lf 1957999) (lf 1957999)) (lf 3359035)) (node (node (lf 1378133375436881971) (lf 7896134288639582126104) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 14832804051) (lf 7896107283534492270646) (lf 14832804051) (lf 14832804051)) (node (lf 136905641074869) (lf 16375513096) (lf 136905641074869) (lf 136905641074869)) (lf 3195245))) (node (node (node (lf 12147990681) (lf 1080950779504255006) (lf 12147990681) (lf 12147990681)) (node (lf 138001394393243) (lf 7895963155152276619294) (lf 138001394393243) (lf 138001394393243)) (node (lf 6241820749) (lf 137449758998536) (lf 6241820749) (lf 6241820749)) (node (lf 114852675792886373586534460) (lf 945853783786012694) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 52231030431767) (lf 1117024657037197379) (lf 52231030431767) (lf 52231030431767)) (node (lf 1548465) (lf 7600869298665473605672) (lf 1548465) (lf 1548465)) (node (lf 1990887) (lf 1157555957124677668) (lf 1990887) (lf 1990887)) (node (lf 3473689) (lf 16509747238) (lf 3473689) (lf 3473689))) (node (node (lf 7315234829) (lf 9297915701458217795608) (lf 7315234829) (lf 7315234829)) (node (lf 12322920488879407095822) (lf 9150404811357684154414) (lf 12322920488879407095822) (lf 12322920488879407095822)) (node (lf 140203773452495) (lf 1157555960211685458) (lf 140203773452495) (lf 140203773452495)) (lf 3195211)) (node (node (lf 11363716799950966136868) (lf 6420178592157042720796) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 14967038163) (lf 8043681238323460374586) (lf 14967038163) (lf 14967038163)) (node (lf 1684412239320891446) (lf 115458116829196) (lf 1684412239320891446) (lf 1684412239320891446)) (lf 3277173)))) (node (node (node (node (lf 22541666230281) (lf 3391869) (lf 22541666230281) (lf 22541666230281)) (node (lf 65425170161687) (lf 6862963500321660567580) (lf 65425170161687) (lf 65425170161687)) (node (lf 16711885013) (lf 9372026963314640552008) (lf 16711885013) (lf 16711885013)) (node (lf 113643749955258445950943320) (lf 90162503909390) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 84628054252200188107210760) (lf 900815587818102830) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 8389107741) (lf 7379535385880762466334) (lf 8389107741) (lf 8389107741)) (node (lf 6376087583) (lf 141303216979982) (lf 6376087583) (lf 6376087583)) (node (lf 9445881521099733975230) (lf 7748371185964799000602) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 24741763391493) (lf 7527055287578597376016) (lf 24741763391493) (lf 24741763391493)) (node (lf 1892567) (lf 7896107275837910876200) (lf 1892567) (lf 1892567)) (node (lf 1621361843598065704) (lf 1157536166854606898) (lf 1621361843598065704) (lf 1621361843598065704)) (node (lf 3162407) (lf 127556905664586) (lf 3162407) (lf 3162407))) (node (node (lf 91277957943850287122137102) (lf 7600869289869380583448) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 14027448525) (lf 8855364992568851546158) (lf 14027448525) (lf 14027448525)) (node (lf 1153054011731804336) (lf 1157560360539963508) (lf 1153054011731804336) (lf 1153054011731804336)) (lf 3424597))) (node (node (node (lf 112711552966797) (lf 819734301515366416) (lf 112711552966797) (lf 112711552966797)) (node (lf 8120639541) (lf 7527109337371195686940) (lf 8120639541) (lf 8120639541)) (node (lf 104576584825608357357961242) (lf 8855419053356566134862) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 69827243499579) (lf 14093533198) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 102265185861787) (lf 1116992771199623222) (lf 102265185861787) (lf 102265185861787)) (node (lf 4228309039) (lf 9298059819944828796958) (lf 4228309039) (lf 4228309039)) (node (lf 778329) (lf 141303216979990) (lf 778329) (lf 778329)) (node (lf 3252619) (lf 1071946878649942052) (lf 3252619) (lf 3252619))) (node (node (lf 1324087980348211239) (lf 8043483061248158040088) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 120410416455883) (lf 7527055302971760164908) (lf 120410416455883) (lf 120410416455883)) (node (lf 16846282987) (lf 17248698450) (lf 16846282987) (lf 16846282987)) (node (lf 3457325) (lf 16509747308) (lf 3457325) (lf 3457325))) (node (node (lf 11879702701) (lf 7527172385566955733016) (lf 11879702701) (lf 11879702701)) (node (lf 119861130461395) (lf 9371765743541136310324) (lf 119861130461395) (lf 119861130461395)) (node (lf 68727597867093) (lf 115454224154632) (lf 68727597867093) (lf 68727597867093)) (lf 3490145))) (node (node (node (lf 26939175854089) (lf 1116978477548462108) (lf 26939175854089) (lf 26939175854089)) (node (lf 4094124059) (lf 8855419025868775440412) (lf 4094124059) (lf 4094124059)) (node (lf 138003407790235) (lf 9372063014101892137072) (lf 138003407790235) (lf 138003407790235)) (node (lf 9298289549712696230074) (lf 1107970178647539734) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 12684861581) (lf 1144026463994478659) (lf 12684861581) (lf 12684861581)) (node (lf 516153) (lf 7379472340983537303592) (lf 516153) (lf 516153)) (node (lf 1810593) (lf 1157555956453589018) (lf 1810593) (lf 1810593)) (node (lf 3244303) (lf 9224281854147646013476) (lf 3244303) (lf 3244303))) (node (node (lf 127555698294953) (lf 9371657641756916432920) (lf 127555698294953) (lf 127555698294953)) (node (lf 121509793849485) (lf 9298086849239174463532) (lf 121509793849485) (lf 121509793849485)) (node (lf 69826438094895) (lf 945866983227408458) (lf 69826438094895) (lf 69826438094895)) (lf 3375425)) (node (node (lf 102816619602099) (lf 9298086838244058185752) (lf 102816619602099) (lf 102816619602099)) (node (lf 1761367) (lf 9371846809433940754486) (lf 1761367) (lf 1761367)) (node (lf 134705544077493) (lf 115455969345544) (lf 134705544077493) (lf 134705544077493)) (lf 3244399))) (node (node (node (lf 12080873624) (lf 774711499381112872) (lf 12080873624) (lf 12080873624)) (node (lf 855787295844221082) (lf 7379472335485979164702) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 6241755165) (lf 17248124940) (lf 6241755165) (lf 6241755165)) (node (lf 9445872513900345000124) (lf 884758) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 122608365592731) (lf 1144052852273938499) (lf 122608365592731) (lf 122608365592731)) (node (lf 1515681) (lf 7379517376979811090472) (lf 1515681) (lf 1515681)) (node (lf 15638241445) (lf 141299189956646) (lf 15638241445) (lf 15638241445)) (node (lf 3244315) (lf 115460666966066) (lf 3244315) (lf 3244315))) (node (node (lf 103915460010125) (lf 7379472332187444281368) (lf 103915460010125) (lf 103915460010125)) (node (lf 14966972619) (lf 8043618181331607306286) (lf 14966972619) (lf 14966972619)) (node (lf 9372026984762366017710) (lf 141302814310504) (lf 9372026984762366017710) (lf 9372026984762366017710)) (lf 3342667)) (node (node (lf 12685058227) (lf 7379409283991684235292) (lf 12685058227) (lf 12685058227)) (node (lf 1777753) (lf 8855364999165921312826) (lf 1777753) (lf 1777753)) (node (lf 140204444672183) (lf 135249326424076) (lf 140204444672183) (lf 140204444672183)) (lf 3277175)))) (node (node (node (node (lf 9740205152083120300036) (lf 3539325) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 104465954169010) (lf 9297933718055750565916) (lf 104465954169010) (lf 104465954169010)) (node (lf 16711884953) (lf 8855392030659290234956) (lf 16711884953) (lf 16711884953)) (node (lf 136905775554793) (lf 1125990074983677966) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 32437673631771) (lf 963865983540813870) (lf 32437673631771) (lf 32437673631771)) (node (lf 16980091067) (lf 7896044219945569435678) (lf 16980091067) (lf 16980091067)) (node (lf 6375989279) (lf 141303753916430) (lf 6375989279) (lf 6375989279)) (node (lf 1056895) (lf 97866870046746) (lf 1056895) (lf 1056895))) (node (node (lf 1315075283132653572) (lf 9371783738148436525072) (lf 1315075283132653572) (lf 1315075283132653572)) (node (lf 1477237858288402505) (lf 9371846801737359360040) (lf 1477237858288402505) (lf 1477237858288402505)) (node (lf 132506789388489) (lf 141299190431794) (lf 132506789388489) (lf 132506789388489)) (node (lf 3309863) (lf 135253487173706) (lf 3309863) (lf 3309863))) (node (node (lf 130854635831471) (lf 7527091320773662916632) (lf 130854635831471) (lf 130854635831471)) (node (lf 14027432137) (lf 9371900848231422787630) (lf 14027432137) (lf 14027432137)) (node (lf 16577896691) (lf 1157562559697469558) (lf 16577896691) (lf 16577896691)) (lf 3473751))) (node (node (node (lf 112161730035853) (lf 981863889644314640) (lf 112161730035853) (lf 112161730035853)) (node (lf 12416639157) (lf 8043618171436002656284) (lf 12416639157) (lf 12416639157)) (node (lf 121510733439131) (lf 9372026966613175435342) (lf 121510733439131) (lf 121510733439131)) (node (lf 140204713140443) (lf 16375513102) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 119859250970779) (lf 954865381221621818) (lf 119859250970779) (lf 119859250970779)) (node (lf 8523341871) (lf 8043708244528061857822) (lf 8523341871) (lf 8523341871)) (node (lf 1056861) (lf 137449758998550) (lf 1056861) (lf 1056861)) (node (lf 3318163) (lf 9224173767756588924964) (lf 3318163) (lf 3318163))) (node (node (lf 1384489) (lf 6641539518842936737816) (lf 1384489) (lf 1384489)) (node (lf 1053962173398221003) (lf 9371729710346070769708) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 68727060930637) (lf 1319020) (lf 68727060930637) (lf 68727060930637)) (node (lf 3195187) (lf 137454926381166) (lf 3195187) (lf 3195187))) (node (node (lf 11879686313) (lf 8043681219631762702360) (lf 11879686313) (lf 11879686313)) (node (lf 1744981) (lf 8043681235024925491252) (lf 1744981) (lf 1744981)) (node (lf 1675407239156768820) (lf 11945787400) (lf 1675407239156768820) (lf 1675407239156768820)) (lf 3195235))) (node (node (node (lf 82209907429036952849072136) (lf 810734798842003486) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 67624193450011) (lf 9372026939125384740892) (lf 67624193450011) (lf 67624193450011)) (node (lf 9224371956933029609626) (lf 141302814277665) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 68727732084797) (lf 909817289648668694) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 17044242358287) (lf 1144027563506122819) (lf 17044242358287) (lf 17044242358287)) (node (lf 466993) (lf 7379481348182792060968) (lf 466993) (lf 466993)) (node (lf 2105553) (lf 1157562553523453978) (lf 2105553) (lf 2105553)) (node (lf 3457297) (lf 11945787430) (lf 3457297) (lf 3457297))) (node (node (lf 19998818348) (lf 6862945483724127797272) (lf 19998818348) (lf 19998818348)) (node (lf 990906280989769868) (lf 9298239971626505338924) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 140203907735787) (lf 111061479817290) (lf 140203907735787) (lf 140203907735787)) (lf 3506497)) (node (node (lf 102266796671155) (lf 9150548914451132366872) (lf 102266796671155) (lf 102266796671155)) (node (lf 65426781003799) (lf 9371909859828724056118) (lf 65426781003799) (lf 65426781003799)) (node (lf 9298262528114529304756) (lf 90169349013516) (lf 9298262528114529304756) (lf 9298262528114529304756)) (lf 3375473))) (node (node (node (lf 116560313417880) (lf 1080956277062393896) (lf 116560313417880) (lf 116560313417880)) (node (lf 1126003273486450842) (lf 9371720695450234617886) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 16980353243) (lf 1157560353560641548) (lf 16980353243) (lf 16980353243)) (node (lf 69827243729007) (lf 16778215446) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 999903581619609754) (lf 6420169578360718196752) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 2105505) (lf 8043600163634562908200) (lf 2105505) (lf 2105505)) (node (lf 16577798375) (lf 2105382) (lf 16577798375) (lf 16577798375)) (node (lf 3375389) (lf 134152364916786) (lf 3375389) (lf 3375389))) (node (node (lf 103365905588364) (lf 6715398552731947221016) (lf 103365905588364) (lf 103365905588364)) (node (lf 1071978771065200842) (lf 9371783754641110941742) (lf 1071978771065200842) (lf 1071978771065200842)) (node (lf 9372022478413690945710) (lf 1126027460996972648) (lf 9372022478413690945710) (lf 9372022478413690945710)) (lf 3490125)) (node (node (lf 12416622757) (lf 7895918118056491204636) (lf 12416622757) (lf 12416622757)) (node (lf 5973401625) (lf 8855419042361449857082) (lf 5973401625) (lf 5973401625)) (node (lf 140204310323383) (lf 2550317070) (lf 140204310323383) (lf 140204310323383)) (lf 3424633))))) (node (node (node (node (node (lf 2483101701) (lf 3187075) (lf 2483101701) (lf 2483101701)) (node (lf 31339772796951) (lf 9371657643955939688476) (lf 31339772796951) (lf 31339772796951)) (node (lf 5973286937) (lf 9298239979323086733370) (lf 5973286937) (lf 5973286937)) (node (lf 9150697582724241866934) (lf 134148203397134) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1252030385236410391) (lf 927836086473351212) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 4094124061) (lf 6862999530218191224862) (lf 4094124061) (lf 4094124061)) (node (lf 16980353229) (lf 1318926) (lf 16980353229) (lf 16980353229)) (node (lf 115457138711704186634616894) (lf 1044950569250865174) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 270361) (lf 6862900443329807499280) (lf 270361) (lf 270361)) (node (lf 15503843529) (lf 7600896320263237877800) (lf 15503843529) (lf 15503843529)) (node (lf 1908841) (lf 141303216980006) (lf 1908841) (lf 1908841)) (node (lf 3359007) (lf 909824988512075826) (lf 3359007) (lf 3359007))) (node (node (lf 4228243495) (lf 7895990173451506008088) (lf 4228243495) (lf 4228243495)) (node (lf 5436465169) (lf 8043681231726390607918) (lf 5436465169) (lf 5436465169)) (node (lf 111225898279995991998988336) (lf 141303753916524) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (lf 3539279))) (node (node (node (lf 24740957888517) (lf 3473791) (lf 24740957888517) (lf 24740957888517)) (node (lf 135252682399922) (lf 8043564128240474112028) (lf 135252682399922) (lf 135252682399922)) (node (lf 52232909840411) (lf 9150666036628746534988) (lf 52232909840411) (lf 52232909840411)) (node (lf 9445854497302812229816) (lf 137447141064718) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 1270064574955225115) (lf 1144009971319988270) (lf 1270064574955225115) (lf 1270064574955225115)) (node (lf 16980091053) (lf 9371783745845017919518) (lf 16980091053) (lf 16980091053)) (node (lf 14967070879) (lf 1318934) (lf 14967070879) (lf 14967070879)) (node (lf 2105597) (lf 130852219371546) (lf 2105597) (lf 2105597))) (node (node (lf 125906229502117) (lf 5829873772398985314328) (lf 125906229502117) (lf 125906229502117)) (node (lf 127557846040777) (lf 7896161319033439420456) (lf 127557846040777) (lf 127557846040777)) (node (lf 132506789159081) (lf 13556596769) (lf 132506789159081) (lf 132506789159081)) (node (lf 3162411) (lf 134154512400466) (lf 3162411) (lf 3162411))) (node (node (lf 7583703087) (lf 9150404799263056248856) (lf 7583703087) (lf 7583703087)) (node (lf 16174948497) (lf 9298140893534214635566) (lf 16174948497) (lf 16174948497)) (node (lf 16577880275) (lf 127550328258568) (lf 16577880275) (lf 16577880275)) (lf 3490139))) (node (node (node (lf 43433863667727) (lf 1080947480969371672) (lf 43433863667727) (lf 43433863667727)) (node (lf 12416622745) (lf 8043681221830785957916) (lf 12416622745) (lf 12416622745)) (node (lf 122610245066907) (lf 9298276023513268551766) (lf 122610245066907) (lf 122610245066907)) (node (lf 140204578660539) (lf 1071972167417741326) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 10478164982626875817996) (lf 1144016568389754938) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 17114325179) (lf 9150566932148176764958) (lf 17114325179) (lf 17114325179)) (node (lf 1827033) (lf 141297579245594) (lf 1827033) (lf 1827033)) (node (lf 3482023) (lf 130852890460196) (lf 3482023) (lf 3482023))) (node (node (lf 57727112224777) (lf 7600770210677578252312) (lf 57727112224777) (lf 57727112224777)) (node (lf 1679437) (lf 9371783753541599313964) (lf 1679437) (lf 1679437)) (node (lf 1639378441600868396) (lf 16375881844) (lf 1639378441600868396) (lf 1639378441600868396)) (node (lf 3391797) (lf 9076870052035007725642) (lf 3391797) (lf 3391797))) (node (node (lf 16174686353) (lf 7600977376260437671960) (lf 16174686353) (lf 16174686353)) (node (lf 1531287651155116117) (lf 8043618185729653817398) (lf 1531287651155116117) (lf 1531287651155116117)) (node (lf 139104933028053) (lf 14093533192) (lf 139104933028053) (lf 139104933028053)) (lf 3211625))) (node (node (node (lf 936845490254913676) (lf 954849988058832926) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 94905178124558541550665754) (lf 7379454321087469649950) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 6241869901) (lf 1318920) (lf 6241869901) (lf 6241869901)) (node (lf 114852675792889672658419772) (lf 130849265991702) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 52231030431771) (lf 1117012562409111619) (lf 52231030431771) (lf 52231030431771)) (node (lf 1564833) (lf 9371729708147047514152) (lf 1564833) (lf 1564833)) (node (lf 1925349) (lf 1157540563961659428) (lf 1925349) (lf 1925349)) (node (lf 3293463) (lf 884774) (lf 3293463) (lf 3293463))) (node (node (lf 3020201997) (lf 8043537104443686584344) (lf 3020201997) (lf 3020201997)) (node (lf 52232104534031) (lf 7600878309163263246382) (lf 52232104534031) (lf 52232104534031)) (node (lf 140203907735727) (lf 1157562556744679498) (lf 140203907735727) (lf 140203907735727)) (lf 3457353)) (node (node (lf 64325255864371) (lf 9372080980121890029592) (lf 64325255864371) (lf 64325255864371)) (node (lf 14564384979) (lf 9372080996614564446262) (lf 14564384979) (lf 14564384979)) (node (lf 66528440148023) (lf 97865930522636) (lf 66528440148023) (lf 66528440148023)) (lf 3506545)))) (node (node (node (node (lf 40133315338245) (lf 3309947) (lf 40133315338245) (lf 40133315338245)) (node (lf 65424633258023) (lf 7600815248872875294748) (lf 65424633258023) (lf 65424633258023)) (node (lf 16711885015) (lf 8855401035659521736776) (lf 16711885015) (lf 16711885015)) (node (lf 66528440393833) (lf 10334978062) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 1253401) (lf 1144008871808360492) (lf 1253401) (lf 1253401)) (node (lf 8389107765) (lf 7896026205547059920926) (lf 8389107765) (lf 8389107765)) (node (lf 6376087639) (lf 141302814277646) (lf 6376087639) (lf 6376087639)) (node (lf 140204578824383) (lf 6567779565245240213530) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 1319065) (lf 6420241635954756255760) (lf 1319065) (lf 1319065)) (node (lf 1892553) (lf 7527172394363048755240) (lf 1892553) (lf 1892553)) (node (lf 66527500509225) (lf 141304022384678) (lf 66527500509225) (lf 66527500509225)) (node (lf 3178789) (lf 945853785531105330) (lf 3178789) (lf 3178789))) (node (node (lf 7449600047) (lf 9371729699350954491928) (lf 7449600047) (lf 7449600047)) (node (lf 7583965257) (lf 7896125293534955274286) (lf 7583965257) (lf 7583965257)) (node (lf 132507192074417) (lf 1157560360137310318) (lf 132507192074417) (lf 132507192074417)) (lf 3293523))) (node (node (node (lf 95118293082253) (lf 711647910458277904) (lf 95118293082253) (lf 95118293082253)) (node (lf 3825655833) (lf 8043600157037493141532) (lf 3825655833) (lf 3825655833)) (node (lf 67626072694811) (lf 9372062994310682837068) (lf 67626072694811) (lf 67626072694811)) (node (lf 69827377979483) (lf 1071954575231434766) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 120407194837147) (lf 954863182198366262) (lf 120407194837147) (lf 120407194837147)) (node (lf 4228341807) (lf 7896107270340352737310) (lf 4228341807) (lf 4228341807)) (node (lf 17114587343) (lf 10805411862) (lf 17114587343) (lf 17114587343)) (node (lf 3195139) (lf 801730896981180452) (lf 3195139) (lf 3195139))) (node (node (lf 125356406538405) (lf 7379400274593406222360) (lf 125356406538405) (lf 125356406538405)) (node (lf 1486230763086635074) (lf 8855419032465845207080) (lf 1486230763086635074) (lf 1486230763086635074)) (node (lf 9150634525732254580904) (lf 14093533217) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3309867) (lf 137454523727976) (lf 3309867) (lf 3309867))) (node (node (lf 3288670225) (lf 7600896311467144855576) (lf 3288670225) (lf 3288670225)) (node (lf 1522266157712302146) (lf 9372062977818008420398) (lf 1522266157712302146) (lf 1522266157712302146)) (node (lf 16309182643) (lf 11006148616) (lf 16309182643) (lf 16309182643)) (lf 3408225))) (node (node (node (lf 1216014783430770703) (lf 837755297094647836) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 16711622809) (lf 8043708243428550230044) (lf 16711622809) (lf 16711622809)) (node (lf 138003407855819) (lf 9298239996915272777818) (lf 138003407855819) (lf 138003407855819)) (node (lf 9372081034555501134010) (lf 801725399422943254) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 12684861595) (lf 1135017065582231619) (lf 12684861595) (lf 12684861595)) (node (lf 12819226783) (lf 9372026940224896368670) (lf 12819226783) (lf 12819226783)) (node (lf 1810649) (lf 1157540563290570778) (lf 1810649) (lf 1810649)) (node (lf 3178761) (lf 7748542328248197529636) (lf 3178761) (lf 3178761))) (node (node (lf 1044936280432255140) (lf 8855148807692109463576) (lf 1044936280432255140) (lf 1044936280432255140)) (node (lf 12249052440094493458444) (lf 8043699245025388494892) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 69826572574799) (lf 16778535034) (lf 69826572574799) (lf 69826572574799)) (lf 3391803)) (node (node (lf 168228903354419) (lf 8043708241229526974488) (lf 168228903354419) (lf 168228903354419)) (node (lf 16443416787) (lf 8043681236124437119030) (lf 16443416787) (lf 16443416787)) (node (lf 139104664461525) (lf 16509747208) (lf 139104664461525) (lf 139104664461525)) (lf 3244397))) (node (node (node (lf 14295474329) (lf 1116979577060089886) (lf 14295474329) (lf 14295474329)) (node (lf 105015911276699) (lf 8043537107742221467678) (lf 105015911276699) (lf 105015911276699)) (node (lf 8389369941) (lf 738667307118895116) (lf 8389369941) (lf 8389369941)) (node (lf 139105067245789) (lf 13556596758) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 86441664369572614550798358) (lf 1135039055815114819) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 1548449) (lf 7822230227550390878248) (lf 1548449) (lf 1548449)) (node (lf 1990891) (lf 1157559255659610148) (lf 1990891) (lf 1990891)) (node (lf 3490073) (lf 16778215462) (lf 3490073) (lf 3490073))) (node (node (lf 59926403915789) (lf 9371702677753190219800) (lf 59926403915789) (lf 59926403915789)) (node (lf 14027448523) (lf 9297978763947629002798) (lf 14027448523) (lf 14027448523)) (node (lf 140203773452463) (lf 1157559258746617938) (lf 140203773452463) (lf 140203773452463)) (lf 3244363)) (node (node (lf 101716973740197) (lf 6641539521041959993372) (lf 101716973740197) (lf 101716973740197)) (node (lf 16577650899) (lf 9150485882748046737466) (lf 16577650899) (lf 16577650899)) (node (lf 1684415537855774774) (lf 9396125708) (lf 1684415537855774774) (lf 1684415537855774774)) (lf 3309941)))) (node (node (node (node (lf 40133852274697) (lf 3416479) (lf 40133852274697) (lf 40133852274697)) (node (lf 65424633159703) (lf 7379472334386467536924) (lf 65424633159703) (lf 65424633159703)) (node (lf 14564368537) (lf 9372062992111659581512) (lf 14564368537) (lf 14564368537)) (node (lf 113643749955258445950812216) (lf 11006148622) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 10330573028833030774792) (lf 918829986596020270) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 12685107381) (lf 7527109338470707314718) (lf 12685107381) (lf 12685107381)) (node (lf 8523604055) (lf 134151224066062) (lf 8523604055) (lf 8523604055)) (node (lf 9445881521099197104318) (lf 9224110711864247484442) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 29139809902597) (lf 7896026197850478526480) (lf 29139809902597) (lf 29139809902597)) (node (lf 126458200178888) (lf 8043681228427855724584) (lf 126458200178888) (lf 126458200178888)) (node (lf 132506789404873) (lf 1157540564901183538) (lf 132506789404873) (lf 132506789404873)) (node (lf 3211559) (lf 13556875338) (lf 3211559) (lf 3211559))) (node (node (lf 12752126127) (lf 7896017195049270280216) (lf 12752126127) (lf 12752126127)) (node (lf 14027448521) (lf 9150512897748741242926) (lf 14027448521) (lf 14027448521)) (node (lf 1153054011731607728) (lf 1126034058066739316) (lf 1153054011731607728) (lf 1153054011731607728)) (lf 3539285))) (node (node (node (lf 94568470151309) (lf 900799095143686160) (lf 94568470151309) (lf 94568470151309)) (node (lf 3825541145) (lf 7600896313666168111132) (lf 3825541145) (lf 3825541145)) (node (lf 104576584825608357357895706) (lf 9371927887421373104206) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1702428837122097210) (lf 15570108430) (lf 1702428837122097210) (lf 1702428837122097210))) (node (node (lf 119857371906203) (lf 1135007169977540662) (lf 119857371906203) (lf 119857371906203)) (node (lf 4228309023) (lf 7600977379558972555294) (lf 4228309023) (lf 4228309023)) (node (lf 778321) (lf 134151224066070) (lf 778321) (lf 778321)) (node (lf 3260675) (lf 97867541135396) (lf 3260675) (lf 3260675))) (node (node (lf 161631296618535) (lf 6198817661073102192664) (lf 161631296618535) (lf 161631296618535)) (node (lf 129206509478091) (lf 7600842279266732589100) (lf 129206509478091) (lf 129206509478091)) (node (lf 16040943819) (lf 15570575464) (lf 16040943819) (lf 16040943819)) (node (lf 3506477) (lf 16778215532) (lf 3506477) (lf 3506477))) (node (node (lf 11879702697) (lf 7600959361861928157208) (lf 11879702697) (lf 11879702697)) (node (lf 133055269994707) (lf 8043618184630142189620) (lf 133055269994707) (lf 133055269994707)) (node (lf 68727597867061) (lf 7248068616) (lf 68727597867061) (lf 68727597867061)) (lf 3514795))) (node (node (node (lf 44531361898505) (lf 1144000075715338268) (lf 44531361898505) (lf 44531361898505)) (node (lf 67624059232283) (lf 9150566931048665137180) (lf 67624059232283) (lf 67624059232283)) (node (lf 9224371956933029675210) (lf 9372081028500401651824) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 9372076526007534436538) (lf 1125984577425457174) (lf 9372076526007534436538) (lf 9372076526007534436538))) (node (node (lf 14832345229) (lf 981897974504865859) (lf 14832345229) (lf 14832345229)) (node (lf 516145) (lf 7600833269868454576168) (lf 516145) (lf 516145)) (node (lf 1777873) (lf 1157559254988521498) (lf 1777873) (lf 1777873)) (node (lf 3293455) (lf 9224317882944665042980) (lf 3293455) (lf 3293455))) (node (node (lf 1044936280432255140) (lf 6420223625954293252120) (lf 1044936280432255140) (lf 1044936280432255140)) (node (lf 120960239378634) (lf 9371873825534146887724) (lf 120960239378634) (lf 120960239378634)) (node (lf 1648386740367253550) (lf 1157540566511796298) (lf 1648386740367253550) (lf 1648386740367253550)) (lf 3408193)) (node (node (lf 133602945179827) (lf 9371873814539030609944) (lf 133602945179827) (lf 133602945179827)) (node (lf 48934106587159) (lf 9371864823832450269238) (lf 48934106587159) (lf 48934106587159)) (node (lf 9298276040563618513108) (lf 9395355660) (lf 9298276040563618513108) (lf 9298276040563618513108)) (lf 3285391))) (node (node (node (lf 14228357272) (lf 783718698635870248) (lf 14228357272) (lf 14228357272)) (node (lf 1126004373065261234) (lf 7527046288075924013086) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 8389369885) (lf 141296640294924) (lf 8389369885) (lf 8389369885)) (node (lf 1153060609606779068) (lf 15972810774) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 104464343359642) (lf 7379382255796850196496) (lf 104464343359642) (lf 104464343359642)) (node (lf 2105529) (lf 7600878305864728363048) (lf 2105529) (lf 2105529)) (node (lf 16443547813) (lf 311329) (lf 16443547813) (lf 16443547813)) (node (lf 3277083) (lf 127555295051826) (lf 3277083) (lf 3277083))) (node (node (lf 846773498580074636) (lf 7527046284777389129752) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 16040714443) (lf 8855274920576303972398) (lf 16040714443) (lf 16040714443)) (node (lf 8855513644349823500462) (lf 1157555961688080488) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3375437)) (node (node (lf 12148170917) (lf 7526983236581629083676) (lf 12148170917) (lf 12148170917)) (node (lf 5973401685) (lf 9371873833230728282170) (lf 5973401685) (lf 5973401685)) (node (lf 136905775308983) (lf 137448349712396) (lf 136905775308983) (lf 136905775308983)) (lf 3309943)))) (node (node (node (node (lf 1155085) (lf 3359103) (lf 1155085) (lf 1155085)) (node (lf 1107989974287311026) (lf 6862972507520915324956) (lf 1107989974287311026) (lf 1107989974287311026)) (node (lf 1794139) (lf 9371900864724097204300) (lf 1794139) (lf 1794139)) (node (lf 136905775554777) (lf 97859890626574) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 50029859676187) (lf 981880382318731310) (lf 50029859676187) (lf 50029859676187)) (node (lf 12685058221) (lf 8043618172535514284062) (lf 12685058221) (lf 12685058221)) (node (lf 8523603999) (lf 137449758998542) (lf 8523603999) (lf 8523603999)) (node (lf 1056893) (lf 111061009776666) (lf 1056893) (lf 1056893))) (node (node (lf 1315079681179164676) (lf 7600977371862391160848) (lf 1315079681179164676) (lf 1315079681179164676)) (node (lf 1477237857751474184) (lf 9298077839840896450600) (lf 1477237857751474184) (lf 1477237857751474184)) (node (lf 136904835899593) (lf 1157555958064201778) (lf 136904835899593) (lf 136904835899593)) (node (lf 3326247) (lf 137452510462026) (lf 3326247) (lf 3326247))) (node (node (lf 130854635831471) (lf 7600878297068635340824) (lf 130854635831471) (lf 130854635831471)) (node (lf 16174948557) (lf 8855401021365870575662) (lf 16174948557) (lf 16174948557)) (node (lf 16846332147) (lf 9395339272) (lf 16846332147) (lf 16846332147)) (lf 3539287))) (node (node (node (lf 918828892453732493) (lf 1080943082922860560) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 12416639145) (lf 8855274910680699322396) (lf 12416639145) (lf 12416639145)) (node (lf 138003542139083) (lf 9372081009808703979598) (lf 138003542139083) (lf 138003542139083)) (node (lf 139105067163867) (lf 16509747214) (lf 139105067163867) (lf 139105067163867))) (node (node (lf 1286173) (lf 981886979388497978) (lf 1286173) (lf 1286173)) (node (lf 8523341855) (lf 8043735266125826129950) (lf 8523341855) (lf 8523341855)) (node (lf 1056857) (lf 141304022384662) (lf 1056857) (lf 1056857)) (node (lf 3326211) (lf 111061680865316) (lf 3326211) (lf 3326211))) (node (node (lf 22542605918217) (lf 6715326495137909162008) (lf 22542605918217) (lf 22542605918217)) (node (lf 119860593524939) (lf 9371765739143089799212) (lf 119860593524939) (lf 119860593524939)) (node (lf 68727060930605) (lf 2105452) (lf 68727060930605) (lf 68727060930605)) (node (lf 3227955) (lf 135256305746036) (lf 3227955) (lf 3227955))) (node (node (lf 11879686289) (lf 8855337958876459368472) (lf 11879686289) (lf 11879686289)) (node (lf 64327403610195) (lf 9371864822732938641460) (lf 64327403610195) (lf 64327403610195)) (node (lf 1675407238955171892) (lf 909824986230177800) (lf 1675407238955171892) (lf 1675407238955171892)) (lf 3228003))) (node (node (node (lf 82209907429036952849055752) (lf 819741998096760862) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 3959840795) (lf 6346436652957855711262) (lf 3959840795) (lf 3959840795)) (node (lf 9224362949183415074970) (lf 137449759055994) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 68727732019293) (lf 1071946878649925654) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 34636696870935) (lf 1144030862041055299) (lf 34636696870935) (lf 34636696870935)) (node (lf 96718788214909369626001440) (lf 7600842277067709333544) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 1712289) (lf 141298250334244) (lf 1712289) (lf 1712289)) (node (lf 3490065) (lf 909824986230177830) (lf 3490065) (lf 3490065))) (node (node (lf 19998916652) (lf 7379454317788934766616) (lf 19998916652) (lf 19998916652)) (node (lf 120960038027404) (lf 9372026947921477763116) (lf 120960038027404) (lf 120960038027404)) (node (lf 132507192090831) (lf 141300801044554) (lf 132507192090831) (lf 132507192090831)) (lf 3522881)) (node (node (lf 133053122248883) (lf 9371909843336049639448) (lf 133053122248883) (lf 133053122248883)) (node (lf 65427317907479) (lf 9150666024534118629430) (lf 65427317907479) (lf 65427317907479)) (node (lf 9298276040562678857908) (lf 9002749775282748817420) (lf 9298276040562678857908) (lf 9298276040562678857908)) (lf 3408241))) (node (node (node (lf 30238650343447) (lf 1134999473396146216) (lf 30238650343447) (lf 30238650343447)) (node (lf 1126004372998078618) (lf 6715398556030482104350) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 14832853149) (lf 17247158286) (lf 14832853149) (lf 14832853149)) (node (lf 69827243728991) (lf 945866977925742614) (lf 69827243728991) (lf 69827243728991))) (node (node (lf 122058542678175) (lf 6862891436130552741904) (lf 122058542678175) (lf 122058542678175)) (node (lf 9445588753034933305504) (lf 8855256902879259574312) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 1908967) (lf 141300800765990) (lf 1908967) (lf 1908967)) (node (lf 3391773) (lf 135251876560946) (lf 3391773) (lf 3391773))) (node (node (lf 103365704188044) (lf 6862972505321892069400) (lf 103365704188044) (lf 103365704188044)) (node (lf 1712209) (lf 7527172397661583638574) (lf 1712209) (lf 1712209)) (node (lf 1974385) (lf 1157562558757945448) (lf 1974385) (lf 1974385)) (lf 3539277)) (node (node (lf 12685058213) (lf 8043492070646436053020) (lf 12685058213) (lf 12685058213)) (node (lf 5973385289) (lf 9150566947541339553850) (lf 5973385289) (lf 5973385289)) (node (lf 140204310192311) (lf 97859890495502) (lf 140204310192311) (lf 140204310192311)) (lf 3449251))))))
set_option maxRecDepth 524288 in
private def p27499 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xf7404483b1199a1b8a802c1f700ea01ec097824b1ff5400e37b90018fae1cb27f2cfe51fff3f0c0038eb09fcb3fdc06e800b1fca081404386e30d621bcc05582511ffb07dc0f04ffb882e3fc27fcc1f700e93fde7e18ff70b5a3bba7fbcfc3000e3ac405f8051006e058c05080dd00163f9410280870dc61ac4394815e9feb16b42784ff3821e106c04c4ff1821e02627f7c10b058a03da369c6d310121db27f6cccd0e2d37863b7878a98f713a42d48c7b1bc207dc03d8075025e105c7f5c24b01313fa628084f09fcf013c36ac71907b71fcc36a43d787b60f5c2614fe583ee077a7f1c8210e991b9610b86e49fc314d4278434f86560d3a345c69d0d153f7e34f847705be032c3ab8fdd902e1bfa7edc6a30b120b7c3f187e50eb53f6634f86a30a8d3f5e2d383ba8dcb021c37286b90e3604e27eac78b1fa71fcc4054fd183ee07ec6ef4fcf89ee13c27e6c5a909e11e6641087989f971f743c0c8210f013f260ee81e30b5216b40fb8eda9f8f1c9c3e5c8070f953dfe7bf8f869f8b08040984fc3801a06240008fc19f6e04da3dec7bd09c512f63a387490d861b143ab870105be12f40654f9d8e361f5c3724b918d561a9c3528c3f0aa230ea59dc6a716762e427c5c4dd05fa0bec01980668c931aac35282fb05d2192429a8f9d032e15d23c8cf8b06651ace35980028d831c7c1d886c10f213efe0c481609f7b3e5438a4c438d561aa46214fb98d821cc27cec5030c913e0e39786bd80061aee35e86ba9ecf1b0438f4f6190121b4a7a8cf9d02752f7e35586a90a1a143c5ef4c438a1a143c6214ccd90121e223b7c7f30edd192635386a505e20ba466686490ca619342d682748d5b1ab40014649999a1a9c3528f670c9213a43278d451ec234d2395cf5f02b519263958649199a13c42d68d128e573d9c66686a70d4a0bec17484ed0c9e09440cc8fb91ada062c7a8872b0d6a1efc6b584ff1f0635a27dccccd0d4e1a942768fb90c9d0ebe18183ae9f773e543934fb99a8a3d8618182511ec13dee0018f7b024116162c285109f630c0c2db85b503a23eac1d74fa78f561e3a667c3030b763ed23e0c7d70f1919267b38fb10b3e169432487c1199e35c41078d6d03920ba417b821f05f6067c646819304be2d925ecc6ab0d521a945f28bdf0a9e2f623e0c7c119ae3654181825f1f451f067d381c905d20bdc10f87c09f3f062c0ae47c1883e3e7c35c87c10606138a7cfc3030d521a9c3a0878d039e3e7c1d74fb789c61c5c40487bc9f6b0ebc7d9c78d0d723e5a7d8c1c9199a1a9c35282f105d23ebe13a864e9f5b0c0c1d881d31f571e3c3d587429f53064c09d4f67999a1a9c35285ab089e3d9c3274fa7841e32ea7d2c14102713e8e1078f8f89c63e3c0e94fa18d4a0bdc174821d0c053e7e2dc85bb17c53e7638b86b10e7a074a7ccc20d1f3107360e6813b1ea61cf27cccf9903993e6e0e78f998e7a1ac438b81389977083465d4f978f82138a7cac8070e1d3e4e7c88f8f09c53e460f481d09f0b0c047c24f8f8f823e363eb874086630cc47c5c0030ede1fcc3594f679ece35127bccf5f02bd3d9e7b382511ef13e262f48bae9f0f0c041984f799ef21efc35a872b1ea13de62828f789f0716047c34f7985d20bec0cc84e30602062c7bc4f698d521a9c0fc85d899cb3d8c1994b3b8d561a9c6728b3a9ecf0ba417d819904a2137426984f11a8a3da427a83571ecd3dfe39787738f561dca7b3c2f105f605e435586a71a7e338c0c58f669ed30ba417d81991f06062c7a8872b0d6a1efc7c386a91ed2142c7bf8d5a9f0f1aac45084e29f0b3d8c1984f8383163d447b7c7290d621c5c09b4f699146138a7b1cf6d0edd333635386a509de14e47b18651199a0c0420f84ef1ed2334c6c0818b1f060ccc3b687730d621af438b872f1ede097c68e81e3040a04ea7c1c36919253da66668301083e0ba417d819909de13ac7c187bf0d6a1cac3b783311f0e062c7c28f689f0f33940ae4f839efe33327c0c6a90d4a3e027b4c2e905f606647b4818919293da67b48f829f0b1aa435282050c06363c10781e31a3d3e0e18087290eda05741988ce58d561a9c2a085431759333626984cb08b20ba417d819909de13ac27386a90d4a33346b08d5f031633947bc8f8187de18027bcc2f705d2359427182251ef133963de87bf0d621ad438b872b02c2057412f816302d2345467281e3025a081409e81349ecf05a459a8b3b967614f459c4f6385d20bec0cc853909de13ac35486a504a2192c7b386031ec635846b2818b1ea21cac35a87bf09c63de635486a51122229c2f288a29ec7094417882e904ea0c047b18f789eff0c042714f7984a2139c6c084e30f7e1ad4395815f1ef2058c0fb81309efb07ec2ec4f7b8e1e201c3564f799ea2057c7bac16919d93dbe7a88d809ecf094427784eb040a3d9c7ba8f6e9ecf0bdc17482251ece05841028f569ecf062c6b086a90d4a18041f78f4f085a3d9a7bbc72b02bd3dd60c58cd49ee7138c7ae81609ee31fcc3954f6f9eae05827b6c6b51ed71efc2714f698d621c5c09d4f6786021aac3538f631b02138c3df86b50e561dbc0af83311ecb15042a18c4e9ec70c047b0cf511ebf138c7aec72b0fe61efa7adc18b1eb33d447abc13b1eab1ca47a9c8090e2d3d460c581609e9f35b40c58d009e9b0e3c0d8850d0b11) (q (ReplayFast.packedGroup 6 0x1cd65f786a117d22fac5f6873388ca07f2371c2ab0dc62c1458c8af5141a0a1c35082310de7333406246e380f60b943718a21146605340918159142d1b8e17282e10dc6031437f87010d861b143d78795029a048c10086f308e20f0c1e387350e66056433c8b8b0b6a2e32399cb4b0e662d3239acbeb17de1cce35083d68de72d245f4815917051b8e1728287052240c45a046b188c611fc242894d129207f6247902c81130ab425e40878212015c02a800d0016003c06e81fd010e026c1719009011208564a182f305c6065c3be893a81130bac114809b000e091c1258241049e27a45318a6114e201bc53585b9080203dc145828314be029481786f314d21ac423686e307be022207bc6a103da1d1c36187570ff60b7c10a8616810f037400580070212015c02a800d001e026c0fe8a7501ee24dc04389430e6a1ccc17282ab128604240228edb05920b4449f895502aa141c2938529129e25442a782311fb51cd6003810900ae0154006800b001e026c06e81fd14ea03dc39b8087126e0b94818893912860a1439a503182460532817c10d091200d406c4737800e042402b8055001a002c007809b01ba07f453a80f70e6e24f2816c3f70756130c1e190258f5e1e4e40b87928f6b1b243da84c2a01f0b0c81289408e6f021c06e800b000e042402b8055001a003c04d81fd14ea03dc4a18737201e409615582c905a224fc4aa90238d3a12f239bc0070212015c02a800d0016003c04d80dd03fa29d407b8943010e1cd64a082c3201d05c61498734810f03740058007000a042402b8055001a003c04d81fd14ea03dc4938087054204344a1893700e6252439b893902e20bfc0db900f9db61df602287338612251a0b8c6a70d521aac4a98951129e11bc14985b5080214fc1e381710f2a1ffc3994737854206f40919024810f03740058007000a042402b8055001a003c04d81fd14ea03dc49e8943126e249c0438281054a0aa406a893912a61cd44a2839d0e6e3774193852102611cde1fa840d0832104c4a58951129208d42dc846f07bd1cd6239854302e20d4439b87b70ef9021e0848055001603740fe8007000a015c006800f013629d407b893d201e249c0868943126e0bfc0de81c5036e24e44a78edb05161a8c0228947010e408c06c8463090a12242458949128a254c2dd854302e219b439a87e51031408e08680d72045021e351828b091a12bc254895512960af42a8902d010e1b8c35886f302b20292816c22b0bd240ae16f868b20531d54813c821103d408e1cb84e12043104c03c500f800e1a6c35286a70d5225544a98951051e16dc11a81ed0e8e1b0c3ab82df05660ae40528087200b1bcc7ffc8090dc53fde34d86a50d4e1aa44aa895312a20af414782350dcb16dc30a40f7800e042402b8055001a002c007809b01ba07f453a810b01ee03e416582cf05a6401415584c7099212b4258897b131e1a7425e89331dae1b944ab804512c13b5e4c08045136d1b9617482e50dca053255ac5e50bd22772554ced7085a3b52372c00b001a07dc100901d064e14643048ff70dca083477f44bd850608ac0e582df097a07aa4c7c98f008a275a4bdc97d008a267a499c97b008a2652495c92b008a24ca53ac10f1fe20fd426384cf09b2105c20d841d082203e45338aaf155a2acc4fa86a100da2a242dc8235031a0f7c236846f15522ad415482ff01b20aac01a8a75051618560f682df097b1d1c40b875687bf1a841e387930d861ebc3fd84c307be185a0c6c1bd036e29d476d828b03da1d1c3618757031a0b7a0fec0dd0136002c00680550212001400381fd0c5a185411482e305d640247ff8937048a08fc49e893f097a09ec7fd4fff85d60b8c1258fff04f62992805c0ab0f161bd63f986f48c2b002c80580dd001e001c002810900ae00340fe8615126e408c17282e120420534316809b03ee09f480750238016402c05f807520460a5c80750238c5a026c811502599c6338417f502384f6403e13289409f87133c19346158c5a02fc7f883f5099e136420b841b083a1044807807b14ce2abc5568ab305c20b9423886a11f86055c28390230b660f1c3c986c30f5e1fec26183df0c29408e33a8ec90b6a2ad27e1c62d013607dc13e8265152907f60028fc303fa378a810c0bf00e9407e2d681e2a03b14a4315500f817e3fc480783f5082e106c20e841114ea2abc5568ab3052211c435080cb0dfe1c0436186c50f5e1e541eb83c2897b0a3425e501b8a720d5a80cc10f1fe2136417f5017819607b438087ff0e9140562d284f0a017026c08580f701364014050900aa027048c14f8202a023091403a4fff850e08a4123824b0482298453184bd83960ab425e81ea83fb07f47ff500f821e3fc426c8417083601ec533900d853e06f417f41fd817e01440fe8036a0170b9c07c82cf098e129c2588ff1131201144e75009821603da803c413073a0c9a802c2e701f20b1416784c709623fc44bfc9af008a25fa7fdca6504962502666c70505be1b243ae41fd817e0034005800f01360374666817503fa3f0c7fbc25f1db907f67fd8ff705c60bd40fe80f700ea092c5324ffb84ea3fbc1718fe50246299c7f989369fef3f94091895d1fe62c127f2c0751ff601ea76dca831fe624ea666cff7017e0374005800700023f9427485a90b5a16bc8028edb1dae) (ReplayFast.packedGroup 6 0x25d6251839705d20b9c23d84e1064a05522cdc6ab0b3525c602280431db5182616882c3059218224b6c5a50c05259e4a380411305258e3ab82de92bb138c7ae815c83af25740438005000e376c02881d71d2125760578074926716042ac4777810a267a0fec1b7032d031e49f804112f902be0568087001e014400280071fe2105c20d841d0822031c05782e503fa01ec05a826f05821ddc3028de71bea08445e98bcd0bc62f523bbd031006d1b8e1da83b70b5611720fece9100a207f2057cff1082e136408780ad010e00340288005015e01ec8068037016a094400280071bba079400281f71bce3e646f140af9fe2105c26c810f00a202ba063c051018e0b1c05a8e9103fb3f946ed81d7824600da063cff1082e136408780c700f6403401b8ff1082e01ec208841d09b2131c05b80b50c8e0a5c34a86970bc214040eb860703aa09da0ebcc7b04ed03d607a804500862a0a07acaab00822e02063cff1082e136408780af80f6403401b8dda815b021c005800d00aa015c0848005000e042c0fe80af04520b8c80480ff091a129c25684b10966031c05680f512de259c4b2895d0d3a0acc31a81d7048608f44b589590bc60a0c1ebc687040f40a416f41d792de1a744b2873312c6256c044807312b103d617982e3048a08fc1268a69032e0424499897b011225fa063c10b05c603fc25984ad094e131424682f705d60424808892912de259c4b2869d08d61ccc06389630dfa1bfc36686c30f421ebc26183d707f610d44b5862d0c5e28244b640af83fa003c005800d03ae0b3c057895f12ae0114068c30912c102be10381d705a60b3c16582c505d20b9417082ab03fa042c007800b00aa015c0848005000e03d425880f9015e0c244e289ad1302266c30489bd0d3a18d424980d10dc613841fa87771382179411889e10d0e207c36687550ff20b7c30b82850b66404c4ba4777882a103c4dc873313751b8e249869d07320e544df89b50aa2119c344881f0d9a1ddc3ee83510b12150428389750b83048c0ab40f583ae0b4c16782cb058a0ba40fe8087001e002c02a8109000e25ec76b898f12fe1a7404489330dc6131c25680f50b822ad43028eaa8dc7002c0fe81d7059e0b2c169800f1dae0b94103810b000a03e44c7897b0e9a1b8c4b885e5125525c61868604925703346fa474d8a520552103c1d705a60b3c16582c505d20aac0fe810b010e003c005800d00aa0424002892b12be24a44b7895d12b6255c34e8287008a03144b086fd0dfe12c41cb86cd0d861d343ab82df0462081c4b58267083218d431884e112ce11f44b6492b83ae0b4c16582c505d20b8415581fd0216021c007800b00aa04240028a1715b224ac258897101f124ae16982cf05960b1417482e5055624aa56cc92f138a26b44cd869d050e031437e86ff0d9a1b0c3a6875705be08c410389c104ce18b431a8631137a270c2e4847d0ce925c64b8841300ed25c61cb84e1017611e403b492b821225ec76b898f12fe24ac34e8287018a1bfc361875705be08c4371852902ae1064100901c8dc7274c022898a8c131b8c4e241d783fa042c007800b001a015402b8109000a001c80480ff098a131c26484cb094e12b425884b312e202b456c81d712de259c4b2869d0e6601cc4b141d785420bfc0db8ed70c122c2410e81d7044a2c2e2828600961314a41934609836e25fc4c782a112f6170455a89e1019a2c24302c60509da1822584cde9041a37924f0c1e31f92168c2d686350c6219d44f04ad982122b644ac896f12ba1a740448af312b52bbe2d481e095b32bbc34e8a6915b22712577c10915de06dc499897f011225ec579c21d03c216a41124aef819e0bfa56cc529203a18a42ce85050c16078410e4971821603fc25984ad094e132c262848d03fa021c005800d00ae04240028a1712e224a44b7896712ca1a742358733018e258c37e86ff0d9a1b0c3d087af09860f5c1fd843512d618b431a862f0b9a25744b682970ce925c650b810b01fe12cc25684cb098e07f4007800b00a20014003900d006e25c434e8a6915b227124b8c007000a0154005800f010e07f450b89712012042c07f84a701751706294901d0c5217044bcc5050c1525c608580ff096612c425684cb098e12340848051052e0bfc0de81b7006e3b5c4c7892b15b225c414880c50dfa1bfc36686c3103e1d5c4bc897b03aa087256dc5a50c0125e615c8ab50d160b7c0c88231131525c64b8804512f12b66294901d0c5216cc2e085051fa208743054a698d3a1a844f24a218d961ee250bc1fd00e928262e386748dc71a744cd8993011226b20fec10b010e003c006805500ae0424002800703fa08a417182f3048e092c120824f201203fc25384ad096212cc50486e3015a01bc50b8a2101122bf457d873315f128865858b0d0e662c2250bcaf315de1ccc57846e3801a1b8c504c69d0d422cca371c087001a01540028007032e1b8a3bec6c50ff91cd606384c30dfe205c3d746e382121b8c39a828d018a1bfc38086c30d8a1d5c3a482df03d6082c58182bd15b51cd6507804514111b8e56c804515d907f60858ff107ea131c26784d9082e106c20e841101f203fc15582c505960b3c16986e3015e01b439a873703fa1a743508c1683fb1df423281fd177612f45e6477d977a12f45e74737981a2ee45e586a10979))) (q (q (ReplayFast.packedGroup 6 0xaa419a82ff06fa033c0da8571019a04a4112821d1bbe168c5854087815e0434056800f0016003402a80570212001c0628087128601040758043130226dc0db80f50542055c17f82c91336021418989ba82af1a6c35386a913862704039848d137103d630481fc810f001c002805700aa0034005800f015a02bc062810d010e03d4150815703d61364206841912fa06dc17f82d1059218141a889a313be2ad40c6435185a20b2430280851356269c2f1818c83d7010c07580e9021207ac1a8869b0d4e1aa403983d7060a274c4ea89cb091b100424643d78d621aa4352860507ae268c4ef8ab50e6d0f5e35486a5010a26ac40989a686a306dc150810d05fe0b4416182c90dca29a41eb830513ae26bc4cf89d30bca08c403989cb08021ddc4e7847f094213841ce83a3138e274423684c30f5a1ebc3d886cd0d861b1440f87790ffa1a2c25e835087af0a8408681b705fe0b4416182c90dca29a41eb8397045601cc30a89a313ba277c4d889d913b6100455a87768c2b02144d08733134907ae0758041021225c4182898700e626141fb81eb0d361a9c354898d131612362da846f0557130c81283c683d70e5c11589890e661a7c350898d1316172480e415785420434084897d036e1ac449f815709b2103420c82ff1296254416885e703d5055e358893f0556251c182894b02ae25442f386e30c2a252a155c6b1127e06dc155869b0d4a1a9c35486ab12aa254c4a8894f09360ae411885e50a9e1a2c40f86cd0eaa1f7416f85890526141c2e0893885571ac449f81b70542043417f82ab05a20b0c4aa894109361d3424689510bca01cc4a484010e6a1ddc4a6847f12fd1dde34e84650c6a1bce26186f30d0d123634e8529203a173431485b30b9225242f08953051218c4237848c8e9b0a8408681b705fe0b444aa86b1127e252c2f486e503d51cd624d869d073a0e8c4a2894f08da153c261868b0de7409c3d646e5836e1d32371c6a50c0a1cda30ac9510d420e5c115894d0e6601cc4a4422b821a1cd20abc397161103d6003800500ae0154006800b001e02b405780c5010e042407a80e901d6010c4be815707ea1364206841908261b8c1eb86b1036e043430a89a313ba276411586a10b72022407b89b10502260a30ac1b7021a02144d389a10d4208d437985b90e660bfc1ef89a508da25d44ce43d7939a1ac43bb4157836e1b940ab83970c2a0c14358810d07ae268c4ee86a1011226c414d82c305fe1a9430289df0bca1cda1ebc085134e1bcc1eb86a513561814409c5e30e6f33640668c7c87af043417f82d1058626ac4cc85e307ae269439ac47f13591bce11a86a105020aa416f89a90eae16dc36185998e8e07b20abc1b7021a1ac44cf822b0de6055c4e986a1011226bc14d82ff0d4e16644ea46f385a20b0c4eb9023135d1b964ca83050dc7265c04289910d630b240fe4615836e1aa4294901d02ae0c14314859d05a20b244bc4599851e1b9225ec5810c310f5e11a86a107ad03d6003800500ae0154006800b001e02b405780c5010e042449e80f5201e07f20abc10d0d5214a480e82ff02ae13dc152813081eb04244b880f51db512363438669103e208440940f5a042043449e8ff701ea25443508397060a252c25e848d0d621382246c2350d42123425184af129a25542f182bd0b3218544a083d7850618d41eb4615821a0a6c16082fe8b330af411a86a1037a071449c894f0516154481544bd927a04347fb80f512a21a8411a839712960fec25e89490b720f7c3998463135a253225ec951127e252c2f38397021a121427084af03d718140c6c92b1d5503d61cb8419161103160848ff11fe601b403783f5098e133c26b841d0822031402080e901ea06dc2cc84bd031a07ac115823517a512f61648af283d706340f584bd0d4230440428bd28b330a6c1619018897b12f439b828317a616e430a41eb978a02145f5418d976602145dd40f5821203d45c18b8516c62e2c2dc82350d420f7c399846d170e2dfc19a80cf019a0d72067c6e308b103167f88411083a01bc0368ff3017e2abc5568a7515122acc2dc80cf046a1a840c6873320322ac415580b1152a0a0c30a40af815a021c007800b001a01540848005015e08a406281eb12be299c5068247049e03a4575898f163107ae1148245049609344c98943125e26d44e040c5815e08a405680870016003402a8109000a001c39a80c5126e24a402080e90086255c4b081eb0de60a344ac823d12b60214182896483d70e5c17b82f30d3a1a84351896f12d625a42b885230b3103161148109048e090412780c501d2010c18481ea937f13d409749bd85d60b8c13a827b041716b40ef41eb95da2c944c78a0e818b27a45308a7114c60a3435080c50dfe1c0436186c50eae1d2416f820b03d526d6074898f851a1a84379493b808a010c49d4735815e092c80840af815a021c007800b001a015c0848005015e263c4af8a67141a3fc407583f5082e10745898b1908e21a8439a498f815e02b4005800d1fe624dc068c04301a1260e16182fe83af06d40be40af815a003c00580af03ae260c4a18041130206dc05a82c3032d260e4c181d7015e02b4007800b131d26b625184e0931f02d4161897c92e325c44b34983815e02b4007800b03fa25f24bfc4a109c125f64b8830912cd25ee6398c7505fd) (ReplayFast.packedGroup 6 0x361c336c66d1a09177e35286a718621aac61582fb05e2177a336c21f041e0392304c2f105f61a943558c2b0d4e30c46ba85df8a7e05f45a845db8e821e340e785e7075916663dd84e28b17193c6bf45799b1a1a9417d82e9033234240c58b928a6701cc52645318d8e1f8a25ec40909190fee17d82f102f10f5e05f81630a7e008401f8c76864314cc2728530835b1f943b340ed8bbe13a42ed40e58d561aa435386a50d362f9c5f08be507f62f541c784050a1203944d5810704760c8459f81ad0a7e162c3f086c50dd6025c076801f0d4a03944d583fb17aa137417e82fb002e12f2076c6a50d562f841fd8bd5071e1aa45f285090d4e2f9c1908b3f0a7e1a6c0d6858b0fc61b1c3d9875b0fc21b1437587df0d861bfc1eb8d830b6e2ed407289ab0476041c304840500e6024c0768a3086431a943558be10d522f941fd8bd50a121a9c5f382fb05e219b42db8bb506422f5c29e8d7502f21aac3548127024614ca190c6a50d522f9407289ab0476041c1fd8bd5080a1aac5f0838f0b320c8400f8035006628c448c81b30af21b6436d86dd0d861b1436386ff0dd61d6c3d980ed01290c862cc86a50d522f943538be70cda16dc5da80e5135608ec3558be107f62f542848405071e0bec17881810226048c1908b030ed606c40a486cb0e4919b635286a917ca03944d5823b07ae1aac5f083fb17aa1424202838f0d4e2f9c34d8d830c3614f44008bd70d8e1d9c19085998d4a03944d583fb17aa005c7c5891881cb182435286ab17c21aa45f283fb17aa142420286a717ce1a6c17d82f10d6219b4038806f176a28c414782350c3603943fd81810d86044c2cc466d8c121a943548be50d4e19b45f346b187ae182435286ab17c21aa45f286a717ce2cfc29f8d830cdb16dc35843d78c121a943558be10d522f941fd8bd50a120e3c3538be70d3616cc36684f30a5613b42ec83d7167e06b429f82930b161f7c36188150cda11dc0398a3087af1b3427986a90d4e1aac1fd852b09da17641eb853281cb007c35286ab17c21aa45f283fb17aa142420286a717ce1a6c24680e50a7a24640198bd68d9b16cc30486a50d562f843548be507f62f5428484050d4e2f9c26e84d31aea14fc29e8b3f17ae0d8400f8033006a246451880e5047608d44d586b180e22ed2304c6a70d4a2f9c3548be517b616d43558be107f62f5428484dd09a60bdc2bd8bd706c2007c35886151b0614fc59f8033006a246451886090d991ac626984dd0d4a1a9c5f386ab17c20fec5ea857b17ae0d8400f86a917ca142417d82f71aea14fc59f8033006a246451886cd047208d458185c11769185635586a90d4e13cc2eb84ed0a5515ee29e8d3e87f71a943558be10d4e2f9c1fd8bd70a7a132c17e82fb05ee0bc4174830d01fe40646588bdd152602044d543fb8d621a9426e82fd05f60bdc17882e907f62c0c0349019123200544d543fb9a7e1a943548be50d562f843538be709ba136426982f70a7e185459f8f8b12320d84193801f006a141c51883fb01ca16dc2bd43fb8d4a1aa45f283fb061a2f72072c6a70d4a2f9c14a84770d562f841c981b302121aa45f2869b05fa0392366c6a70d4a2f9c14a84770d562f841c981b302121aa45f2869b05fa16d420080e58c361fec3fe86c30d8a1bfc36d87b10192016c261809b01ca015454940fb80be1b6c36286eb012d03b635386a517ce1a6c26582fd05d211dc14a84c301920b7c076809b01f62a4a358c6a50d562f843538be709ba134c635853f0a7a2cfc5eb8361003e00cc01a8919146204240d98477052a15e436c86c30dfe032a30ac6a50d562f843538be70a7e2cfc3548be505ee182611c8235160615ee0438bb48af3007c019891902120e4c02f44bd80d62462246c29508ee186c33687fb0833205c40a43c5878a1e4c3fd43df89fe14b21ebc2f7010d0d4617d82f702a90cbe36586f0855711dc065428b9b320984690424f900e1eea115c57b09d615e2062c5ab018908a62d6827303c5085627481e283fb0c0419741eb9b02062c682418d89ee168c7b44157876203de001878d0fae1ada07ac5010ae503ae13980b4803b007438a88070d9d03467db813a818f180c6c340c58d4e1a9432684530c9102be17d82e9032d02b61068f508113058c4ae4087837a40c202bc05705120a1450e4057942a0a4c521405585d2132c07e400f801e002c006805500ae001c05680af010e022406880c505e60b8c0cb40c5847e022449d80c712ce0314020808513020c144c340c5842a022617982eb04520424123824b0482093c07a80eb0086055c5758af516321a840448b0500de2c4c20085b901ee0a2c0628ad482af093c120824b048e0bdc114841b00de055c1cb822b031a0c145788b2d164e2ca435084010b721194155418d810a2bf45748af91602119420085b907bd055e17982eb04522c945768af716461a8420085b9011203dc583828b018a2b5a07ac24f0482092c12382f305d608a45308a6314e21a84044806f1ff629ac20085b901ee0a2c52f80c5937a03340be4087815e02b4007800b001a015c0028007010e0314068c93701a2257a067c5a90439031608681091fe23fcc036806f07ea131c26784d709b210742088a6715d62c4c58c8b150082010c2dc86a1046a02143998add16220f7c57a8b1708de11b41648b1b161e)) (q (ReplayFast.packedGroup 6 0x7c3538c570d360bf400d84bb08ee11bc2398a5d188207b40668073006a00c45e18b5f124616dc0d58055159e03a430d850701f600541a88b3081f7041c07d46c38dd61ffc36d40e9820e1ff440186c50d921b6c3ac86ef00b60b7c074809280371a9435583df13c6132c17e82e901fe2b3c00d86c301021b7462246c38d4a1aa43558c5507be278c11d8409020e007c3538c570d36134c2658ca901261b6437485b30d861bfc40a86b70cd2297431680cd08ba328c2188c5080371a9435584cb05d20bf407f8acf0d5231541ef89e30476102408386a718ae1a6c00d86e1188a020463f80930dd21bac36186c50d961d6452e80cd006a00c46518b5f1246038c0d582de8dc31a9435584cb05d20bf407f8acf07be278c36ec6ab0d4a137417e82fb06260c3461e8069182a248c00b804318c1006e35286ab09960ba417e80ff159e0f7c4f186a905f60bdc00d86d901023114189834109ce13ac18685db0a56055236cc6a50d521aac62a83df13c608ec2048107003e1a9c62b8cb9012616d42db86e918822f0c36180730dfe1adc52e46cf8322341a366c8210e951b2e26e84d30dfe1adc363c01f06c11ae63db86ee8d6f0a5406542ab8d92041c377809680df1aac352806f0a120aaa037c6ab0d4a01bc60a46b58c121eb2358c6eb0ffe1ec2336c6c70db9185636587a88c13208438345df8bde1cf42eac8090fe115ee3278d8a8af31adc00144bd85ee0ba410e44058d521a9c2bc43fb9a3a361c17b82e90cd90aae2878b3080db13dc097401b83da137426c82fb05ee006c25e82ab064e01b40aa857b0bb501be2858b1c80db1aa4353806f00da03b2155c01b097a07b435486a509b2132c17e82f705d213cc1558405061a16742d1822501fe3fc407283fb0baa27942f389de8bab1aac35285df1586311403f85d48bbf1aac35486a50bce020c62a85d58a7a32c225ec6a70d4a137426c84cb05fa0bec17b82e900d203fc7f8892515a2279c25e82ab06120c3461f8c4b0086020463f44bd8d4e1a943548c590d56315c26e84d9064e3064284801718d1101635486a70bb201cc2eb401b80360bdc20282011fc910160f6848d00721012246c4dd05fa0bec03444058d4e1a943558c5709ba0bf417d82f100d606044928b61004a150463b401b85f60bdc17882e90036406403b401b803601d41efc2fb05ee0bc41749018803716cc0f682010baa01c435586a909ba136417d82f7029a006c1ef832680370bdc17d814d0d561aa435283210bb614f42028c1713ca2ccc286801a880b0bdc17d814d0bb61aac35483210d4a1a6c2028b1d1492271411c850b0979101617b82fb029a1a9434d84050a1233a46818c69027e284c4b7823b0919176e35586a906421a9462a89e316623054287801b803631a21fdcd231976342a155c4f30d561aa435386150a5601cc15543d785f60bdc0a641ed8d4a1a9c61881ed0d5630ac1eb853f07f62d421ebcc6b03da33ac35282fb05ee0f5a2bcc5a31ef90f5e0a68d05027e2c8212cc6cb0dc107b635286a9185e1a9c61886ab185607b4590850b04b22d44096853f09ea35d212cc2590402177a12cc5df024e0f5c0b181e50d521a9461786ab185607b4590850b036208e400f88d50d4e30c42bc85b5183e18246ba8c5d0cb619946bf86b10d6a2e4c366853509e216b42d285ab1a3635ec6b480730bb6293435c8fdf0e5a09640ad46cd85f60ba40cc46b58d521a9461786ab185607b4590850b0d6a14d46bb8191191d1ad60c186a90d4a30bc3558c2b03da2c842858c5d0bbe06c411c83d7003e1a9c61885751aee063c0398fdf14991ac635386a509d613b432784e304a21efc35a8f768c131a943548c2f0d4e30c42bc85b5183e177c09383d70d5630ac0f68b21036208e400f82fb05ee0ba429684fb09fa06645c981eb0cca07dc039821f149a039408282b51fbd15e62ef81270d521a9461786ab185607b4590850b1af214b427d85788bbf1aa43528c2f0d5630ac0f68b210a161a9c6188bbf025e16dc27b84f51af10aae27685d883db0f5c35286a9185e1a9c61881ed0b6e16d45df8c1f024601cc01e41ed87ae007c08986a90d4a30bc3538c3103da24841558a4d007a11dc14a8123177e08d4082901685570f5c35286a718621aac615802f0bbd07b635286a718621aac61581ed02462d4429f82011b0507b635586a518560e4c0d9810907ae007c08986a9185e1a9c618869b177e0a3c11a8609139207b43a387490d861b1436c87570e02016c16f86b105562932358c6a90d4e1a9417e80cd00de01540768abb01c6335a304c6a90d4a30bc20482350d4e30c414786ab18560e4c0d9810907ae007c089869b09960bf417481ed0e8e1b0c36c86e90eae016c04982df01d203fc55d43d785f60bc40be83d70d4a1aac61586a71862177e5a8853f1b0614ce27b8fc487af1a943548c2f0d5630ac2ef850b1642182449086a7186216dc2da8bbf183e048c5a883d70a65182626e82fd05f601aa2efc6a90d4a30bc3538c310d5630ac2ef8bbf0d9a182409186b116a2293429f8d8300e616d460f46098c1213d417d82f102fa04b2366c6a50bbe08045df46b18d4a177c5df86a718621aac61584dd05fa0bec0918b5100d60f5c49045df8c1213d435486a5185e1a9c61882f705d207942db85df1b0606342ec8d1d0b3a) (ReplayFast.packedGroup 6 0x151a3aac75505bd1d8616f87610ebd1efe0e981610e8340043a0478f81b602f22a3c5350ca6195c32c84ed0a8e15fc2ba41a189c63e3c3e187bf0f561fcc3c7880b0fe20ec20cdc19b05ca06824a3c9471a0d1ce6410873892a70f5449049518cfa24fa246c6a70d4a12324a7c65b1af1251e68f820f1b1d247e35386a508aa1694326480d84a23d4236bcfe702750c1e3d586d680df0c1c03740c585f60bdc06284ff02a91fd6102825103c50c1e183870e8f8b11441a2471f96ce1aa43528b9b0bca2e5a38bc6a70d4a113c326458b8fae1fd2187c7d710190c1e2f4891e818b031428186cf128e0ba417d819f0a0a13fc275894f060e162c38b8d7b0f8a0da46b2834512960c3a38bc4ff0a0a031417482fb0a06067c4a386cf129e0c1c38f858b8d521a946818d0b0f8a254c2c5430f929e031428186cf05d20bec0cf850509fe1c5c38f830f1af51f1635586a915be2e5c2858b948e3f0c1c4a780c50a061b3c4a383d505d20bec0cf86a50e1a08147d4871f0ea61f144a88953114e138a4a9c6ab0d52178c2a78baa92a31aa43528b9b0bc62e5a38bc6a90d4a340c6858d0f0cfa162e00d8baf0a162b9a183c94f018a140c367894707aa0ba417d819f0a0a13fc27684eb0d4e1a941b183070ffa340c6bd870d040a04ec38f87170ea620243ed87290ab63efc33e82510b15253e06285030d9e0ba417d819f09fe35dc187c30f0ff9251e17d84ff05ee05544a3494b88aa19224a3c0c50a061b3c18a82e905f6140c0cf850509fe13b427586a70d4a0bdc5d189291a0635dc6bd867d0e1a35fc4a3821e8ffb1aa43fe494988aa19324a3c64f04e61922495cf5f1f7d1ff6495892f15ca142456e46cf83121b3a387c6a90ffa1c3a409c16902bd1ff6354881318861ff2387c8131822142c58a424f89c6093c38749458d561a9c00d8c4f0c622ff24a1c65b09c618dc7e987be8fab1fcc3ea493f8c723db4405493d8d561aa46098c4d0a1e2cba495c6ab0d5224aa49dc13b0d77000c35d871c922b098c056481f89c6000c35d87c2818b141406248138d5624523c6c363030608aa062c6a509da13ac353881f0c9a107c327825105ee0ba46418c9d0c92031422a8273191a1e34281821f190a32541078fad1026178c5ec49159656310c607406f8d521a9400d806f122a143460b49398c723f541d849298d561aa4494492f8a1614345c5492b97562b8c2878b8892532e84570850b173d24963ab86ab0d4a2fd42a88bf6924708147c747318e6218e43a9881092433ecc1d8491f8d561aa448f8bdf17a2142c5e9491f8d561aa457f8b010a122bd248ccfb70271207e282881e922b1aa4352806f1665207e281881e922319f42ad470d8d521a9438689110bca178c5b449118d4a1aa438680e50bce2e8a46acf8302c11f4e40487d2903f328464a8c9d0cfa204a40ac18b1905204e00d84ff191e160464947fd8a122cb23fdc7c509c51fc62f486388fc718d431980868fc3196c3078c088fbb2ce42a78b368f77285401189108f5331c40b68d048f1b1374265850306f91de663c816d1b011dde63c83491b011d9e5a2863116b51d667bf815e8eaf15542a9801a8e9b33541328d928e970c047b14749922a247c02389088e8f010c0228a848e6f3094611853f169d1cd60828237012d170e2e185cf09e11c960df80668e47129434c470d96da3e245d047079eaa056a0e3c3a7038e01a2382c2a90ced1c061ce847b09c1162635185888ceb174c24186748dff1a9c12485c90c4d1bc62d483ba8d6b0a54335461585e60b8c281819e88eb130c35a80f2886b041424a809f010a03bc21a86150e19032e084802308ea032a377c035054a075a375c5a1079e0ee2358c23b0812130c3588092891b169432740998a0a026217ec239029102662d38f80810f006c35386a50d5231642468c190a120bf426e84d909960bec17b82e900d2249404c80ff13ce2b4400b8c6118d2010437586ab0d52021c190448d86121a9c3528c3f0dde123449286ab05fa132c17480ff15a2010c64a80af04551b7e3db86de8ddf1a9c352801b05f60ba42a685530dd7067c5d8405b83660e4c02d434f88ce0d3a374c59d09e61b9627e84f08dc71aac35484dd09960df427d83090a551b860b48ce88dbb05a467346db8f6e1c122edc5db14b629140518a068bb7176c553809f18051b6666a858119a11b2e365826504be3492365ccdd04c233222edc0a1013a2b2a035c26502bd01562818572805f340c6bd820f1a35006e35286ab05f60ba417882f72032278c26e82fd003601ac49185db005e005402a8b30805f1a9435584dd05f60bf400d806b005e248a2edc6a50d560bec17482f105ee40644f184dd05fa006c035892300aa176a364c4cb05d20bf407f46c588ee1ade08280ca8d37041c23b86b6897733443078cd887bf16a4301438d8fca1c8a16dc7ff0dd503a63ac82de810f1aac35482fb05ee13ec29584f50299015635586a50d52132c17e82fb05ee0ba407f8155029a2b3c27f84f50dba14ac6228309010230f40218c7e805f1aac35284cb05fa0ba41848c3d18c203fc0218ace80371a9435486ab18aa0f7c4f1823b0812007c3538c5705ee0bc400d82db052a0a3c1498a5d17862d7c066902f005e07b4491838d01f600540438b3080371a9435486ab18aa0f7c4f1823b0812)))) (q (q (ReplayFast.packedGroup 6 0xc047e040898602022409649bb8692379a4c3c5ad03e6261a4dcc1c10b2d26de0f2812e936b162c38d49b18cca11a43af49af82c6057a103c2070d110916098824502a925e61de841f075d00b60b6802c81df25e407783011ed61ef47b8876f0faa3d4c4d7815d135a0da470a870b1bf526be0c581911c2920864108774935b07f42a085588fb73ee43ed497981de0c040b48f6b1ee205740c589789357195c326829d0cf1269615186789343090c313471381e21c4a4bec15f044f1d040e84223844e0b8c1114423827a3f02077c97d01de0c0470b84231cb526760a2813888470624211497d81de3ac24bac3cd0771093e1b1897481df03bc0b48301049e3dac7b8899d02b9093e1278169060225f44d2871292fb13fc2d583011dd2263c29a812104623bac0f487e51db9093e0b48301049e3dac3de85991ee23d4c7ca815d0a8e06246d089a11b4d093e180824f1dca25f46d940ef81de05a41808ee31ed616647b88f9502ba06242a38da4935316ac29a84fb09e1269e2d58fe0934b03c46d949a38caa19e417086989343085c7d2499f8f9616624cec1890b32368c7ca854693373b8c0c48e34933316ac1dd49958602207a3a5c74b03f926461cf8596900f09cc40547f38732165a329c1e501d9099e0038dca81a702dc08680d309c108c62cf84f309e10826183872e81df08c44c889950c5a03bc763818b0fe6201c18087bd09c63dac3e985d50ee63dc43dc8f8703fa05740b0841f02ca05b40b582510ca61a8c2a785ef041e084c10482671fc61d54660880b18dd08c64c880ef132a3b1c3f98230932b05a44c883011ed63dc40ae818b031203bc71d49919d6203bc774816906023dac7b8815d12f3064471048219f7205723a8c23b0ebd194e2a285570cb219ec328c65309de1942118c18b06023dac7b8815d09c63e9c3de87d30a8208c42ac4547827e25e20e5c19102b903c600386bc81df0c04316854d0396151c3de87511ea605940b587f301de085c09d8189030e03c2077cdfb06023dac7b8818901de3efa3f9c3dd1cb51d462a383011ed63dc40ae81891c2d151e18081690f7a138c7b585d51f4e3dc43dc815f02ba09440c181890ea2151c700475187ba38020e5ceb11042072a3a7c1890e17085c09d4423842e03421b3c20f0f7d03be18084e31f4e1f5c3de85d51ea63d84211813b06ce083c109820904ce1d443a7870b104603bc34480490bd60424350896281e30c043de84e31ffe17547d3808b011a17bc2f687d7020e08ec24f80f10d3a1c2c16f442386021ef42718f611ea61dcc027813b06660adc10782170846099c077870b0ea11fc60c4813a8f073d5c0ae4547842e1fc2195c7830f5d08c619583b083970c040b487bd09c63dac2cc85d50ee63e9c7b887b91f2a1f5c0af815d1fb209440c185470cf617bc2f58231039600241d8841f13223a620e5c205055e18b4090811d0506072c0d182670fe626524cbc40f0c4d26563a7896293273eec0ae49919016378a4c7c0071b65263609f8fc0931706240ae4989827a04b2404c80909c5261e13581e0930b0e84034498383ca04a24c0c2cb01fd25f60b4897c92ff19ec2be497d828e25e6003811c900f10b440387d68fcb1acc3568f711f2a057c09082510fc91b46368872e92eb1ee40ae8549030615fc2bb496b84be25aa4b8c60f0f7a17542f6496f8f6a20a24b5c1d102be07944b4c163026124e6066803c90430f7473148178b5a09cc0f048099f4e0eb2403cde11f0d1ffe2cf8fce8fe733cc1148cc48fdb07ec0f045478a6a140c2a3857d083e0d8c19947eb8b5a07823f2c1e503c11f5e21683b08f9f1dcc19947c7819a01ea360c3030d811ede18189388d63041c358443588d610d23d5c1051fbd1cd620187348d6b1a7c35a47a78d52407230dc6a10c35186635086188193041406446878d3a1a1a344c69d0d111a1634e86848c2f1a8430b46678d3e199a02fc10900bd025e08380968127041c0494095820e0252334c69f0cd119ae34f866a865b0c04196433386020cca2c3c6a30b0d1e163db87a68ed31edc3c247538f6e1da2385c7b70e15000e3a980028e8b1d4c3a246fb8ea61bea37cc7ab0df11b9e3d586e68da31eac36847838fca1e0a3bdc7e50ef51e6e3ff879a8f2b1ffc3ca47a3902e1e8a3a7c8170e9d1e8641087a08f871f5c3f646f78fae1bda3dcc7f30f9d1ece40487c68f63201c3f544e38f86138a261c7b909851ebe3d984c28f5b1ec4261475d8f5e130a3adc7ad09850b7e3ae82de8d7f1d6c16f40038d7e000a357c6af0005259e35580c50d4a15ca1d6c30307590ec618183b081df040c07740f1820603c202ec10900b903ce08180f2923f14e448f47238d4a1c8a33ac6a70ce91c1635387048e4b044439249618532075a02dc10900b5257e122901292bb1d5c5c8406582220192031c11100c501a6088806880cf044403340d9821a036207fc10b01fd165e35585968b2b1aac2ca45938d56164a4acc6a31e9919e635386788c571aa431546998d4a1a62314c6a90c51189e35486268c4b1aa431240f9821603e207ec10b01f91a5e35286968d2b1a9434a46938d4a1a4a33bc6a70ced19ce35386728ce31a9c33841c78222071a390c7ff0e41255e0e9874102bd1d7e16f84c314421d7a4aac5030aed202e06680ba8fe317bc1d8867b083e) (q (ReplayFast.packedGroup 6 0x1a9428885b3097619f46bd8603040a340c3fd8f671f52323a288c3d9018e35e427b86e087b3031c1ec8511031e031c1ec80870cb6144a1ecc2151a6a0f640c780c70d961b64317854b0f722a4a36cc4e9018a1a94354860107aa1d32365c4e7068e0d0c20f830309d2031435286a907b2254c30043d9831e031c10a83d90af61ade33e8d4a8af7006c29e808687b30f6433e80870cb61444289c4f31a91144600d85811a710f666b8830307b112ee00d80870b02253a1ecc59913ca1f2c6bd854b09e6196c6ca418f8d4a1a9c27484e7031e19346a9418f8af61f84365841f018e085427484e70d4e1a9426984cb08b6193c4a58d0104a2352c0c784f706063dac7b8815f02d2337a0c7c30304a215344a287bd1f2e1ecc3e0818f19a21b6466b84bb0a26144409e83190d4e1aa43558c530762333c1ea8bc103aa01ba0c7c3031ed63dc47cb87c10dee0ec40b083af02be02ac05483dd07b206440c7847102d605b407987091fba1ada4a2c4f506063dac7b8815f02d2338a3f0c21509d2139c35386a509a6132c17882e90af63ebc22d457b8d96107c10a857b1ae636741818f970f820ec41ee8cbe8d97107c10a84e9018a1aa4352860107aa1b2c6b9874d86062482365c6a9018a1a942748603040a18041ea841f09ce1a9c327894b0af609446638ca51906194e06e80ab0bd7401404640c7818e32c22eac3030d521a9c33e87bd0ff63e5c04385d50e8a1f042f583b1075a16d43f183bd1b06194c0e846c99f6e3ea2063c2151ad60c0c27486a90d4a136426586cb0d92334c3a683f31b0e031c68e857b1b1619f40438c490f7a3e5c2ea87c10bde0eb410285b503be07ec6c1457b89d2139c35386a51291031e6c384e909ce1a9c35281c9018e0fec128867d0af51d3627482151ad6031435486a50c060814181854d1a0a1ef47a981eb0275031e27480c71f1d1b2e06286a90d4a0f541ee86011b0d031e06286a90d4a081410880c68d9308546b584e909ce1a9c35286c91b1619344a58d048d93026c18186a509a6132c17882e90c5a10bc132845b04f6300c4a285511ee5085627386a509960bc417487170e9a08546588d8b143a03f413d8cd304ca02646c387e10cfa0374553421589ce137426986c901b61b2c10a84e70e2e0ba4178827b0e9a153417d8099033a1f840c8816111263d7a10ac4e70e2e0ba4178827b04291b2e2288ad1016e03341b046c989960ba456186cb0d9203fc2738717143a1aac3538acd05e20ba413d8cdd0c622a82364cac30e9a153427387170d4e0bec17886c9143a337436c84f309ea335c0bc8cc30cb605a453d46cb95861d342a686cb09960ba400d80870a7a07b419a80ff0036021c29e81ed0a7e1a9417d82f114fa05e40be803509ea02dc36c4ac389ce1c5c17482f1013609ec26580fd0e9a153417d8099033a1f840c88a8104ca354a50ec4e7159e2b423f0cc931942327433e801b010e160432d8c8f09e632623a6c74d09ce031435586a5015e15d464a474d89ce2b3c568871707521d3405782e905e209ec26580fd09ce031435586a50aea32d46c98cd5158603743f0886114391d362738acf15a21c5c3a64ad188a20d0a567c4e90d960cd418983ba84130824027474d818a1aac35280af0aea1d324b3ca9d151a020c4a046cb89ce1c5c17882e90f8a09ec4b382e909ce1f1438b821585ee1b2c10a80990449259e17484e712ce0bec567819912492b3e27389671a891f866c086a90d4e13dc27a8d8d0fc235da50ecd8119da05a47bc4925924a2872565c3cf076d2b0e6c780991ad92aee332875e956b1a9c3528f6b0ee63dc420f815f04a21f8c3288d528f1b09847c744598b5a1a9c35284d3099611621efc0c50d521a941ef477386021fec2718fb90ee60574199878d0eae3512559c67d1b19267e4cf854a8f1b1aac352815d0f1a0cca557c12302f12ab60a08136942b28540e84aab9f7a04da3e4cf670f911166327864d04e611624dbc13d136d208641081fc95270c0c7b5491f85e20ba4246891f04e91c5e2d58716951303740274a83818a1aac35283770ae51cc6398816094eb0c3c3964a71883e11444a8826519ad29ae7d68d1294d3064c09b4a67831604da530cf710ede05843ab833294bb1b3c64a47cf8f9e058252dc4190eb91f3e3e7872e949b062c0684a498a9e2eb250ecb710d561a9450e8b7c946335c433e8d729443064464c4a1d8a9e2dda50bc26112ad28567d583ae902b064440a47dd8d561a943ee4a1385b6025a155c2ab05bd1f7650987dd1679284e3ab86ab0d4a2d4c2a88b56828f051c634814118c9051e09f81471a050b762b88698821304243d787ad0cda0b6c02e82dd012d283e06c82a100f1283623c845c941316b47fe42a5854a05f2503c1bb0b2d279e209840b062d27962c0899f0a91278e6438c8909c127862d584530771144e3078512935b0c047b58f710ede1f544d649df83c2077c12882051eb127760dc806693b713241f949d9847a08820ebc12f053e075a1b3c25f06cd275e6568cab05fd2756334841912c526b64d6815c93a73e0c0af4089831202224e8c2170271273e22989989313058c4c449cd84be3a8a4e5c21103a51da63b482de9393195c327847d1349271e7c1815c938b083c09a49c3841e073a4dec13d026d02264de808893830e7c2cd49bd827a) (ReplayFast.packedGroup 6 0x354c2eb82f105d209dc38f82611a251c7e32d86a7118a250a2ecc33709e1175e17882e904ee031c35486a70bae1c7c2ec81e51aa6344c13087370d6f1a9435b88c68e6f354c4a887fb1a461d140e8471f85e20ba413b8d530d4a3654145867d118e254204cc0991add175e35480c51f410cb606380c509e20bc417d81790d521a9c0c785d70e3e24940ea85d9065a33ba38fc06f0a6e3dd22ebc06f018e031427885370d521a9c3ee8d6d1b1a175c2ec83b303aa2d120c7c06f066e0cec0c7471380de14dc541470f8b5e0eea381c16d02b91bce24f82bf0de51b8e15f86888d9f35b41ee8d8e8c93292c55c809d17e115ee22980b68a232d0c50c809d14ed13764f58a79014229ca246c0c900b619b438143d78b0235b20f6c57b03d9063e35586a7031e2d3c5ad853d16b1063e0b186ab0d4e3d942884147828a04da068cfd31ee2057c2a18636819f09940b0406f818e1aac35282fb05ee0ba405780d106a208ac3718313061205540678225028e0624647806f1939051e681806f1a15034667e80d102c6057405782f105f605e406384dd09b20bdc0a38155025e063c19387fc831f07943968f8d05f60bdc17882e913ae07dc68d814d841a073a0a3c0d102c605743948f53018e031435586a9137a14b2068c147018e031435586a90d4a0bec17b82e9032e03441ea814d07ae14b40c780cf044a0564386806f06a20c24115414d81a20f5417d82e9032e051c06386ab0d4a137426982f7025a033c0348155044a1b8c1ab822b00760d44386848c81a303440a382fb05d2065c35586a507ae0534324835104560c4c184870e8c931ff4186892886a3205452e40d185f60ba40cb814701a2031c06286ab0d521a9426e84d305ee04b403481550a561b8c1868357045600ec1a887790f52062c5c7414d818e031435586a905f60bdc0c7814d0a5912366c3816d18f90df67dc815e828f031c0a3812d01a21aac35284dd09a60bec17b80af00d20554371835704561f7401d8c950d9e1ddc59a4147818e031435586a9028e320405783d719be318c296818919d20514569414781a20c0406380c50d561aa426e84cb05f60ba405783d701fe01a4296814714be2434569804119063184389854681cb183c2c088ec819f031435486a505ee0ba430280cf0c01034667f82fb05e20ba46458197031203946b380d104ee34541308893125503460728d6719fe322c0c482fb05d2065c6af80c7018a1aac35284dd099603442ba8d6106fa144c32d8d6307bf168c27840d181ca322c67f818905f60ba40cb86ab0d4a0bdc277853b045603446ab809907be04ec38c8f711f7e094411281e287bf02646b28217195103466b380c7018a1aac35484d309960c0c1d48457091a034410283df1aca1c34182852b1ab624bc7e0448d8d561a9c00d8bad0c5e2e92072cc8b19fe1a9c352864901ca09cc2d682290ca2193c10284530a6a355c6b083030d9103962468d1519fe322c0c482fb05d2065c26e84cb05ee14d46b0837d043a0392246cd15191633fc0c482fb05d2065c06286ab0d4a137426582f70aea35841be80e5040a087c3df82510919039606286a90d4a03944b68d6481cb1aac107871f01ca153c5b546e19802027452c46dd9ec20132063c4e70d561a9406280c70db302bc2ba45118d561a9c39b435185f60bdc17882e91a7e0d244bd40c7818e0d4427a83d686a30d44063432d82d2360a10ac42d075d031e69f80c71a8a085404385510db226b428840c7842a1b6406386ab0d4e1374265837d1875085636c8d3f042a351406384e90d561aa426e84d306ae144419684f906421b8400d87e10ee6309c60d83051842178c6ca865b0dba36723f0c0c50d561aa435284d909a6180404c830507a630e461985b51a910cb66a28d3f065a1b6428886e18a7e14f426e80c709a60d5c0f6855110410cb637086a50d4e13a4273864d083e144436c8d3f065a1dce2a1830115690cb6180832c8dc3006c36c8d450dc21c2635b8d528dc313cc69c84d3018e132c04c845709d2031435286a90c02006c370862f1aa51b863558c35060a24f236ec6a50d4e139c274864f04a2193420f830114c23daa196cf6306591b6626e84d31a8a14441b484d90996278a365c77d0f5914460638d2c88b31aac35380870a9e2d721eccf971f1a073a10acd3f018e34b427a8d451a7213dc06386ab0d521a9c26984cb0b0208546a4845918a6183c6a5809907b234d46a984570856313a22cc4f71a9213a427386a70d4a150c32d8d530c9a107c3b943d98d4a1a9c27384e90c9e0944326841f018e031435486010c0602641ea82051a6a116453542158b02137406384d306ae13dc10a8d490d561aa461384d909a6183c1ec83d30132352a1ecc6ab0d52309c2da8c1c842b1aac35486a718522c7c2858c2c818f031c2738a831a89063e3708d7482b31c246c340c7842a031c0c783d902b21b2c32d8d6f09ee1b720acc3d9031e031c27383030a22160436c8f6b0f721f547e98545068e0d0c1a08363083e15640ac86368db3063c06385110b02006c33e83d90cb61b646ca84f70e1305a467846d98b02006c31786d88a23063c1ec80c70a2213cc27a86cb0cb605a467746cb831e021c33e8d4b09d2031435286a90c02205418980af0a27021c35586a714922e62288c18f0606031c27480c50d52))) (q (q (ReplayFast.packedGroup 6 0x14d433b41db889e0d0a0d0c5a51fd1056e23d84810771034e01e8039037e01a2063c4cf01ae0f34062c07b00ee091c7f840af8a6e0d541a0401b8036034a043c01b0e0101be00d84e0806b006c17f402f84fa0b8413f401b8036021c2cf8035005e34840378539123e36543898d8d0d4e1a94684894b0316083c4068650805f0bdc01a806f003614e448f82e9043e00bc06381a10c1e056c389806f003614e401a891f0d561aa40578bab018a2db20d0c1a1060600d40ad806f003614e448f87bd0fa61c4c6c7893306c6342c4a58344818f1c4c1a840c58b02251a017c71306a20684181806f003614e401a891f018e031435586a9005e342c6bd84230a5900be037801b0a7200d448f81a106063e5c7c684e31f4e1a9c057870d07aa076c68d8d03005e0eb44e185bb16dd076e0d083030f7a3d4c06380c50d561aa4296813d006a344c4e28cfc82b707b467581db034200d468e87130606031c7cb8f6b1f1a3dc40e881eb03ca25a40ad41ed83b6068401a8d1d0036021c2cf8d8306063e4a0edc0351a3a006c03786a70d4a094412f865108aa334a0d0c06f003614e438b8d3481330f7406e8211151d021e01a806f003614e435386a505e20ba4326864f08aa09d201ac06f003614e406380c51fe9006e04c84ef0d561a9406286d90132354c145830303b616742d1801b1b1e347c1308fa31a0d006e0ed83fb003602642d18d530316098467a401b9aa60a2c181809903b6168c0d0808700360f5c7b58fd307f6197c330853f03da0bc417482770d4a0bec5a3863902fa00cc01a842f0322007c48e848d14890f5e04c81db0b3a0a2c1818d870ff61d141eb43fb8132076c2ce828b06063dac3fd8f710e8a0fec1eb8d8687f70684043801b0a7e05721ebc2f105d202640ed85a304ee06841458d530d521a9468e82610baa074c2f38c0a83b7354c0d0808703b6006c145830307ae360c29f8f6b1ee228840ae43d785f60ba41eb81990342021c14583a90d521a9426c84d3175e16d41e98b9c87af06840438d530cb607aa0edc71f1b0106861458d5301321aa435382f105d206842ce85a904ee0f5c68e8d8304c2076c1eb8d53013206842d48d1d04c20a2c2ce8d8307f60bc417482770d561aa417d862f1f6230142a8819916f10f5e14583031f660a2c04c81a10b5216746a983d70cb63484317863106061aa435283b107aa248c30243d788b20f541eb8d530fc61d34145445983421a943548605013216a425e43d787f60bc41748099034216a413b86ab0d4e0bec1eb43fb85e20ba404c81a10b5209dc2ce828b1aa61aa43538d811b1a347c32d826103b7302418186a90d4a3e3c3fd82050e8a18140e883d50b7220220d0c28b1aa60264277806f018e031435586a90e12363c0d081db0b46175c1fd860f083e35dc25d852a83b71c246c781a10bca116414583031aa63e3c28941a188b21c2404c86a90d4e0bc417481db1b1a168c13b81a11811076e22c87091b1e360414583a91aa6026435486a709b2132c2d9865b0b6230240ed8be30bd20fcc62344599aa61c246c7828b0fc618c41fd828b07521aa43538459188e1b3c65a445989b2132c1f943fb8606178c49041a18e12360414580991aa618bc32d81a10b463632145c0991aa60a2c1fd85a10b4e175c22c8d810cfa361a2ebcab31b291166145809907f6169c6a985af0a26098432d84588a27144c68f445985e20ba404c83fb0b5e09dc2d3828b0d561a9c17d82f7180e066410f8b7b179215444a343fb8516354c04c86ab0d4e0bec17882e91ad635b422c859d0b5235bc13b8d170cb609841ebcc070aa206745bd428b8132354c043828b0b3a169c6b7865b1ad50a2e043801b1aa6026435282f105d20f5c1458d6b0a7e196c6b785a304ee345c13088c70ff63ee47a7815a851702642d783fb05e20ba404c85af04ee168406386ab018a1aa4295808709de354c037865b051636546c686b714e212ee184834487af02646a985d707ae35d46bb8d690b4212ea1ebc2f105d209dc00d80991aa61aa435283d70b421cac68e8d831b0e09843078c0a8e57021c00d85810e3f196c6c643d787ae35aa2ebc0991aa616bc2d18d6b097635b2289c67d1a4511665188d6c880b1b8456441a18606363c0d08d1e865b027c521418f9312056a0c6cb7b16fa18bc5ba40999a7e026403780c7018a13c429b8d4482b316fc1d78fa70fdd026606380c509e2354c04c87e302b2196c317801b0a7e01bc0f683370a9a0bec17882e903321f74492817904ee06346a441599aa602643f1854d00de1a9c17d82e9102a066419688a5066e2cec0b1872a8133153403780c7018a1aac35486a70d4a0bec17485d709e21c7c0ac86010c060f541028199031e063404c832d06762e9c2a88c4e865b257428940999aa6196c684818b02761b0404c418f8a9a0bec17485d702b2066435480c50d4a180c102860107aa354c06384f10e3e0bc40bc818f0fba05a466f818b0276144c32d86310d820cb20accd530bae031c06284f10e3e19f417d82f10e6e05e40ac818f08b2196c2028d9488b31a9c22c8b548e6f354c38f867d0a9a01bc35586a705f60ba40c68d950cb61cdc627833b12ba066428947378a9a01bc35382fb05d215442a7819917320cec5d3471f8a9a01bc35282fb05d207b419b8339186e1d5c0cc8ba88baf) (ReplayFast.packedGroup 6 0x1a342cb8a550366097c3aa86cd0431016626682e70c5a042434a818d0bea17cc02c82650216043c26a82ef0c5a19dc0888101021a137c17c8a9f1236300451e89b317f62f1c34f8477052a02141fe8499045e0adc657865b196e18742cd8bfd03660e4c3af40598c5a133417386950bc21a5c26a82ef0cee042c080810f084210bc214825704ba0cb434f8059013e0b644b38a9d07fa02563d6879b07c9016634f810b0222040408689f311fe28b451d807f045e0adc1fe83e5195e1e7c3cc8661065e1d543ad80590129095e085810d0cb9063608484d505de18b433b810b021a063412b865d814602843198a0484af18b426682e70d2a178434b8111021a24b412b865d05b2027c47f8393070e28fc2b28a368cbb0974204823b09aa0bbc3168677065a1a7c21484210222040408684df05f210143da85071006166c30b865d0ebe1d9c04f88ff036628fa3b3c1110216241c0d98aa084af1354177862d0cee0cb412e84cd05ce1a5c2a686950bc21d9c12b492d82160434551809f14810cb6085810d06591d9e088810d05b2027c15d88ff143e0e4c2b38a3e85b30444085890707260e1c550856515310976085810d021e24b404f894084af0b5c16a82d9085210840858101021a137c17c8409080a1ed428388030fce166c30b865b0b0e2a8404f8a3e831b18b426682e702121a5c2a686950bc2135417786770222042c08084df05f2043c0c6859b126a095c54f891b180226cc5ff8bfd0d3e0a5411d840903660e4c3b3832f0ec2037c04942578222042c080825704ba149404e8ac71592242c4a38ac4926b0444080810d021e28f452c8a57120624d452a825704ba251e34f823b081206cc1c987610ecf20143f486170cb6161a0c6c62d099a0b9c08486950bc21a5c26a82ef0cee141c132818c8d971534088810d12061c041c38a550aca293a345c09d08ee2b22292c10b021a043c4a6809d12691016350823b08121b2c30c418d8a9a04440858101021a043c54f891b180228f44d98bff0d3e11dc11d84090c32200440185310e022ff42b28bf3093a0e1c3da410989aa0bbc31686770222042c08684df05f2043c2ed869d080a251c54f891b180228f44d9849f08ee252c34581ab036606bc0d2876717fa2c340c689b90b361494293856917fe2fb45f98409002e0e4402181088d17043451e84d505de18b433b8c0108ee0a540858a9f093e0afc08789b30222246c34e810109be0be44a882df0ec220ac34585e112a62ff42cd895d17fe148c5f68391080e1d7a4aec10d147a1354177862d0cee300423b810b153e127c08789b30222246c34e81010bc610245fd87b507220e1c5f6830517e5254e08087610fd2043c4d981111236136c17a83930e021d7c28384090c522ffa4a8c10b153e127c15f810f1366044448d869d09b60bd40808237045e08ec1198b0d178e2ffc5db894f17fa0e4c4a88629123a17842fb8bf90d162fec1fb896e92a3141c294858917da1f9c20387b4929f137c17c85250b35252e26a82ef0c5a19dc085810d0bb610144a384df05f215342cb8bfd0aa206344a4c2f905ce066235fc05d0cda1afa202c10b021a18d43188404928f042c086862f065b0cb455249458b9618aa49ec18b06cd24be11e822492570b442b7819e925309a40f049258606371a491c3031e41248637a80a6880310042da861688ff11fc06c491f8d2a0bec34c491d84921734315490d882e0f4a36ec36906661e443b6800f0db9134e1b4819309a520867dd8120841308240b0481586860e541a2480d82da0d243ac479186020da43c847fd89661a523f7c7c508a213bc1dd44e18a7226aa211c2c102621384036415b872a16ac0ad85ab1332108c1dc47e38a6e0d123f0c3af1faa18da3eecf6b0faa24ca3e4c3031f691dce26f84d506ae1dca3d4c68d01e91e9e17782f902f21dda0acc65b02b11de6086810b05de0b9c25e47778222043401b47738222043401c47579ea61d36106813a8e6f196c4cf472b81260b6c074471f852a19a238bc5a303bd1c4e1de807c8e1b07dc4df417f885e0ec20bdc17b05da05fa384c2f305d608f40be81288e0306cc1c985888d8708ec20480950d860172079c041057603ca36cc23f036e0552368c23b0c2d1b3e25980fe81fb16bc07e8fef03c503f62d782cb09b203f425383ba82e705cc0ba80348d6f0b3425585ff0d3119d615186748c4b103c31246ab837e04b2354c3a500d11a9e06680b48d4b0e7c503465f8732164a31cc2d3096603f22f3c47d0ced175e16686968bab0e747e183608b8b0b4416e45b18ca2195c2cf86788b3b0b3434a45618ae615f40dd859a8a271284289435f94b619a21adc35f09a20d6a28bc4af0d2d0b7625782dc8a2b113c4cc4513881a021a27dc3690665138611f84ca89b30b2c25680fe89a70ccc369804e899706f414c8034898304340878ff8897b09dc05a44bb821a043c03b448d8b5e0eda22cc4ad01f1108e20583fb895201ba1ebc5010d1a1802059c2c5094e02cc07e43ad860233921a8c40f0c510bfe20583b307e50bee29a84fb04610bde25c84bf098218c415989d4849b09343d34235846a16dc30b42f189560b342ff869485d30a9c33b428b828a14543e4813884ff15842cb427d8b36165c33b85170a6a07b61188678805b05b401686d102b907ae2e282a309e2)) (q (ReplayFast.packedGroup 6 0x2ac4563821905aa176c16d82dd0ec206bc0d98a6f05562b1216ec4db021608dc1198a6f1516173412642db89b60bd4085882b103a1a1c2f086270b66171c16e42d589b6133417a82e70be6094e314891f0c4d0866085810d055a0acc548825b0bb5032e0858109013a044448582870a4a040408680cb14de00540d782370432176c16a8ac50d460e4c12982ad1522096c563850b01f608dc0d780150216043417782f9003e008426e809703021bb4089838d05f9094e11b825285ab0444085890b0202137c17c85970aca09fc55e8a85070e1d1c1578c5b0d7d086629282370222042c04e890b050e040434e82b304a5032e0858109013a0444485852500b2040408682ef09aa086406582d5045e08ec1198a91158e2a2c4a78ac50726096c2ed82db0bc217dc56084970d0e20a43da868b07cb172433c42db8216043404e825b0bb604444858393050e136c17a81010dfe18a44d0868b1592194428385b31b3619a440c881b0a621ed4340870084b7136c26682f505ce17d4314891f1341032e12d80ca843f133417a82e70d2a087c2d686548563133417a82ef09aa0be417386770cf218ec0d583e5029e1a642fe87fe84ff137c17c85670b2d032e084809d04320444085890b00b2040408682ef09be135417c80cb034a06cc5428ac504fe165c155854d0ad2159c5588abd0bb616c41c8849b0cee1a24345896e8197042404e82190222042c48582870a4a016426d81010ec203a440e82db050a2ac40658a8b05622b1c12685b30b921a2c16ec66915910ac6084809d0216032c54585250222242c0808219050e03a416d828515620aac56287610f2e207417784d5056219e42d985d3157e11c41e340cb8202042404e8219050e03a416d85250196025a158c109050e027402c810b021a0bbc17c868b15921ad433485b70a7e2a2c55784dc8557137c17c85270b350a1600b80968433042c35186a1158a253c56340cb8216042404e81111216149417784df09aa0be400b8ab101961a8c34f8ac504fa2b22065c1090216027429281111216005c55881e5050e016426d8101021a137c26a82df0db6032c3248219157e353c19383570a42146429c84f1046216ac1e94219821a043c3894109821a0bbc26a810f0212296433c821904af17242e3807c84a700540d782aa84331354177810d0212296433c85b3021627fc15881111206149426f82f914ae08ec20482190b3629540d9839304ae0b74142828304a6286c515840114220054285861b1a3220040fc866d0302007c02f440185de0be455742dd821a044448183930366102411d86a10b66133408082e70ec21d5416f88050fd2182439c86df0c361b44284850b0bc2291c34c854d0b0e0b74086810b13fe127424c8a4f060a294a16ec10d10a60b743fd43e585ea0be42b787ff029d0b7626682e70bc21a642a6810d0222240c0d9810b13fe3d9c7dc83e5144e057416e816d149e010c02d43e581e601044e8819484af0434088890305f2137c0848a590a4a295c11d84090432166c52a81b30d42135417786770cf2167c2d9810b13fe0ac402c81010cae176c29c849f04aa1d8441588050d12186c2c0854f075a357210cc10d14ae1a8426a82ef0cee19e42cf85b3021627fc15881111206040426f82f90a0e0bec279861b0b2e201452a81b30ec20a141418a1b145606ac32b84eb155e14b20d5c4cd05ce18ec374891e8213042c08689ff05620444481852509be1964144810914ae08ec20482190ca2095c28383e5035606940d98a1b144e29542b389b887cb1964328840904761a7c08681111206042c4ff84cd02020b9c3b088050f0e1fa430c85e10d3215343658fdb14aa1594527849d00860db212bc6590476102410c86510d3e04340888903099a040426f82f905ce166c52a81b307261d8416f88050d72095c30c8fdb0bc2153434c4257903a043426f86590ca2016408584d504ae199c335860f08e6361432485a52036195212bc10d05f2137c2cd8a55100a04444818393081208ec34f810b13fe040429e864904ae130c16cc0e10125095e20484cd09be135417386630da2178434c835706ee1f8a10cc69f021a0444481810b13fe0164266810109be0be41738d8904321a542ed849f04ae141c2cd8a55036616041034257821604344ff849f0d3e0444481810104ae29540d983930ec21d7c40286630c35095e085810d13fe127c34f81111206040426f82f90b2e15343448825105220ac3be87610c3606943318a270f6a15a41c38a4e84331a7c086811112060164085810109be178410c85070c321fe440290270ec206ac0d281b31436289c52a89b90ace153434285da8433178402c8d890d3e0434088890309b6042c08084df09aa0be42cd8d7d14aa16040d9850b0a7e1d845088a1b105620143428617080208d42ed85b314a228ac4af83d30b52078c2ff86f082130a2434f8659021604344ff82b10222240c292805909b60bd408084df05f2042432885db1b1208642cd86290c5635f452a85e10b6616040d98685104620ac20c87610cd208cc2378a2b0b9a294210cc059021a04444818c6d002e005452385291421063600a8c6c8213196426d84cd05ea0b9c08486990d2a189c29a859f0ca90426144869f021604344ff82b10222240c29280590202137c17c85e10bea28bc03f822f197a) (ReplayFast.packedGroup 6 0x241c08689f309be135400f802306c22a5a061c4df05f2030a06fc10b0222241c26f82f907260e445508a950187148c2cd409d80b6042c086805713e611ac088890704ba040426f82f90f6a1d74261881b1fba1e4c197809d1542166c4a7852314ca2a5411b8284813b016c085810d00ae27cc235825d00b20bbc26f84d5013a16cc33c832d0d6a14f454b86c70d350306085810d13e60a54060801f0d89030626f84d506c10276085810d13e60bbc26a871f154a19e42e383c71535015e02d810d05de1354087809d0cf2015c12b892c80af1354177809d0cee015c2d88539021a016c04f84df01be043402d809f018628fc24a810b00ae176c34e811111fe0e4c12e8409109e016408087b510521fec0608fb90aa2058206fc46706ae28d204ec0df0222043402d809f11fe030c51f83930366042c02b85db0d3a027424a825d00b20404196865108d236246c885811afa038c496823b08121d7c3da86651006186a071c111021a23fc6368017002a28cc2948a0a81bf0444086805b013e23fc0618a3f072606cc08580570bb61a7404e849504ba016426d82f502020bbc26a854d0d12209c41485310b12141c0708677065a11a43da8409125a037c31540e185de135429a85b081bf16cc41184191052040408684690cd21ed414784031452173451c40c38216043402b85db0d3a0274088805b013e23fc24a825d00b2137c17c85970b36153428380930d120cb43288825105220ac2348d890efa030c496894f031a282a061c111021a23fc080823b0812186c3da8665070e1d8451b81a50ad2287a02bc09d0222043402d809f11fe125402c84db05ea040426f82f900ae28fc2cb859b04fe158c2b2855d0126287c51b80df065a069402083871922327c34f868d05f6326c3138c97125a18443098aba80af0274086805b013e097402c84db099a0bd417380c300ae0384496825b145a01fc65e868d04a503862a68111021a027c47f8a1f00820e4c0d986a3109e125412e8101081203843da875b09861cec3f3860904b206542c480f300ba142c03f813900161aea070c10d05de13542348a430cee18ec28180de80af016c04f810d0186287c04e811111fe125412e84cd05de135417386990d2e03842f0892d0812015c2348a430cf218ec2d980df0da217ec2fe87f9147628b4304808501e5030e04e805b013e133408682f905ce030c34c86970bc20384496805708d2290c31d892b01bd015e02d825d081208ec088810d013e23fc1c981b30d46027424a810105de135417c84050ebe1ed428588031416185c2d98679065a015c1478aaf1451038626682e70d320444086809f11fe0e4c0d986a3092a097417a810105de135417c825b05aa28b451d807f045e32bc1fe8cb30b02275c30e8679196e26c419640c38222043404f88ff07261a8c24a825d020215342b5856f0ae228dc02180df018624b412d82d5145a28ec03f83fd08e9030e20480c281bf043417784d508d211945218a390197170c33c40c38222043447f83930d4604043ad878106d90276088810d00b6027c47f884f04ba016408582d7057e038c06f82bb056e176c50f8a2d04fe096c51f892d07261b0c00a800b0d7a282c38e82b1026a2524686856b0d1a087a02dc10b021a027454f805b17fa030c15f82bb0bb609fc5ba40c3821a027451e810b153e137c17c805b17fa165c2cd80930dc20a5423b854d021e26cc0658bff081208ec07481111236016408080c30bb6127c344882910561ed43b08387034a2fcc2b48b748187137c17c85970222246c0858a9f020209fc2b28b7517e6069424e83870ebd030624f86e281270bbc26a867705f619e202dc10f013a26cc0658bff081208ec074810d147a044448d810b153e040417784d505f206cc1c980e70dc219dc33c809300b60a3414880c1176e2d1407d8015155e2c32049c10f1366044448d810b153e043415f80e301be0aec15b85db0d862dd45e381ab002a1b64586405b81c20e4c0d9875f05be030c36f86b900b6037404940e183660382073c1b3081208ec14a810901c3039c070872a82130a5423b83930366102411d875f01be1ac2065c0e9013a043c4d9810d147a044448d810b153e016426d82f502020bbc26a8287019608dc1178233161a2f1c5db894f04b62ff42ed8393093e042433c8627049a1b842f08bed08ee101c3794109821e26cc0868a3d02162a7c08085b30b9a17245fc86e108e2100c1af40e9813a042c54f8059021a0bbc26f84d505f21a8c34e869f18be2ff42ed86e10c76165c2cd856303d9032e04e82d9050e032c08789b3021a28f4088891b02162a7c02c84db05ea040417784d505f20b7c4b180e90dbe1ae40d784190e422fb410c8b0d002a1cd45fc81090cf218ac37085070a4611dc35a814917fa044c1c9853f00be2d1400f81808433027416c82870196044448d8059129e08641c98bfc85b3042c54f810d057e0adc2ed825b178d0a1e086809d147a042c54f82ef09aa0a3414a8bb707ca1b8210cc10f1366043451e81111236042c54f84db02020b7c4b186b9083206bc5f6824d02122fe4238840305b21d7a0d7c6b9080e0a12084c5b30b8e1b8423b86688197044448d81af03662c344a78bfc813b0164088810b020204342928109013a0a1c48580cb096a12fc25c840307fa101c2048abf1582))))) (q (q (q (ReplayFast.packedGroup 6 0x1c043f387b508d2119450289fb0cee19e431d85c28017016c02b80a30142027402f8093021a044408588fb002e28041c986a300b2136c17a810105de135417c85070016178434686771b12281423482890a7e1d743d684dd08321df433485b30c56280c285823513d217044f7400b8a0e140c086810b021e249c26d84cd05ea0bbc26a82e70d2a18a429a8a030476002c03e846908ca281406589fa80fb02740868111021623ec1c986a3021e249c0808a130f59002e0868111021623ec08789271092002a02fc10b021a016c02b80a30142005c500810f124e1334173807d09d6017c04b86990bf61ba42fe89fd13e2020c6598caf0b0232aa04bc07d09d6043402d80570146042c05080171402016417784d50b6236246c8858109fe35f202fc07d09da13ac049810d00b6015c05181110216028447d801714020e4c0d986a3021e249c02c84db05ea0bbc26a867900be281432a85db08d20a246c48d910566160404b8d7d081213f43138a0280fb024c086805b00ae028c088810b014223ec00b8a01072606cc351810f124e016426d82f505de137c26a807d0cf22814234828900be176c32882b31b12364429e854f0b0227dc4fc8d7d012e0ff4203840913fa27d450186270a3e17c42ec8356812f042c087810d124e136c080875b0ebe409c117823b0d0e27c450185e11341017e086805b00ae028c08580a1012e27bc26a82ef0cf2281414484690126044447d801714020e4c0d986a3021e249c02c84cd0202137c17c82e70d321a5c04e85a50caa1d743d78539083219b4335853d0a7e27dc26e835d02f2007c091805f002a27a204bc0570216016c05180a1021a13541778679140a0a242348093022223ec00b8a01072606cc351810f124e133408082e70466025c34c85e1013a1eb43af877d055a08d44f8825b14050276086810b021e249c1fe840913fa0b54501409780b6015c051810b021e04340508927046613541778679140a0a242348093022223ec00b8a01072606cc351884900b204042ed8651056636246c88d9705be1d7c29e854f0b761e141fe88090e9610ca03ec093021a016c02b80a30222042c05088fb002e28041c981b30d46043c4938059020216cc03e8a0508d20a24334881b0f6a100c1fe840913f627f450185cd05aa27bc2ed823305ed01f6049810d00b6015c05181110216028447d801714020e4c0d986a3021e249c08082ef09aa19dc2cf807d0b92174c2e88a0313f613c411d840908ca18ec3da85db0566095416f407d8126043402d80570146044408580a111f6005c50081b30d46043c493805902020be417389ef050608cc03e85db05661d8441586890aa206744f6407d821a13541778677021e18ec2e1807c8127016c02b80a3021a042c050810f099a0bbc26a82e7091e124c213842513fa176c04986990d2e17e42fd80e30a7213c432a86790b9e174403e4093821a016c02b80a10146042c24889f90926176c17784d50ada024c1448283140a27bc33c85d103d5024e02b805b01460284085810d0926176c24889f90ae227b4157854d021e249c24789fd05aa280c11d811111f6005c5008393036604047ed8509060a27d200bc05b00ae0284051810b021a137c17c8597002e124c24885db0aca27e200bc05b00ae028c05080c1013a042c08684df05f2165c2cd8093140a0a24234869f022223ec087892700b2136c17a81010f6a130c40d832f0cd216cc06189f5002e025c501862718da1a3432840978216043c08689270476025a061c0c10216043408888fb021e249c06182ab140627a411d8015012d0306085810f021a249c203840913ea030c501409d80ae042c02d80a30142043426f82f90b2e166c0498a0505121a7c2a6811111f6043c4938059020212dc1c3839113f227d406f85690186176c4f68a030566069411d820680af016c02c81110216040408682ef09be135417c825d00ae27cc48380e7013a24b411d80c1096e0e4c1c3839115422a6454a859701be15a413e854d0bb62a0419682bd034a0a5410340c18216044402b890700b6097408689f3013a24b411d840901ce11ac08080c10bb6124c07484c28183042c02b80e700b6097404e892d081204344f9846b02020304261823b0222241c074c86101d2002e005881e81d30cbc04b40c180b60274496810b021a015c4f9846b04ba123c213842509222a7454c80df15420304074810b060a0ddc54a85091ab103a6204810b099a0bbc26a82e70d321a5c2f085fb0bf2038c29c865509e219e42d985cf0da20f1454d40e387de3552060c0570216016c2488a9901be123c54e825d013a24b4204823b0222241c26682e70a0e030434c85e10c32200c0d7830515290306283805702162a8402d810d13e611ac088890700b215340498701065a1f9c3ef86db08321ad429e80c1152d037e26f82f90aca165a04ec0e70216015c02d810d01be038c04e848f09262a7416a85da81cf042c02b8059021a0bbc26f84d505f21a8c34e869f18be2a842ed8aa50b3606ac33c40e38216015c08689f300b6097426d82f508060ff42038a9b153a2a5416a85db01861d9c07180e70c5218ac48e85f70b8e2a1c546832d051e08cc15c87aa81cf030c3b3810b1542037c088890705f20b9c283852914ca005402f86df0fce16242a6855103322a02071c10b0222) (q (ReplayFast.packedGroup 6 0x16a40ef466d825e13a40ef414b89ea052c355466b8ce619e421d84830bf918a63148351082a0eda334c6990e4612ac38746678822105c1db40678386019a304c40b090601ba245c1d513b109ae13587ea886f1d743d18436806300c430440498daa0122152c48b0cf106f60de82a48ccb07542fe807301750f2e1e5805e857b090415e422784be089c17b466386061af232ec21b03e2077a261c4c302b9196603a8079090a0362324c5a303c118ee27f84f08c6711e4252806e8c47001c09f8aab023d187e30f8623085a10bc78f46239e5610c4789461f9d5a3a842158e9e8c3b187474b8e9508563a4a30ecaa9086210bc76745fd8b5e0ee20fcc2570bf907be0f7821b0c2104ae0fc84f70255186e070892f01bd18663b687d31221185e05a82cb03c5184e777865b1dcd18462d781de8c13122406c41a18b4607e40ef81a103c10e6e01c839b01a517f620582ac8bf711e420584a100dd17d613b82c5016d0f7e27983de8be313d4278406d840201b22efc8150bb712241b04563819a0b5202bc4fd00ad0e5e1cb85628bb30c0400141578606055a297c4ff0a5d056e29c815a81470e1405142358a6e08d22e9c0cd13ce06ac03b42cf859e067a20dc5d30896119a0d5c41b0355021e19280868baf09443c7451d831214722e9c467088209f22e8c0cd00e915c6098857102590c861d189b8843b087411f83208b9f02fc2e6c1e500f5172606e820d06e1171e2908e268b87083c3f8449f8a72127a1aac53906a9170627e9014831f17040f281d10e7a1cfc7a98f71031e04da2e0c12f026204f40b18707026d16de20586068b3712ac144458d838a165a2c4c1c300d1161e25586928ae70624723457183ca04f47cd42d385a61a6228cc25f0a3115be06e819314fd146610784268847037405542b7841a0984211427984c214620f5c2e709aa0bbc13c81ea823b0adc08e456d831612fa2b5c2651f7d15a625586968a4b0844292452f864a188c295446f81ba11bc2bc44218842180202bc61d00ae14bc0e287f2850b1ef47a982848acf14e41a2456389a213241ce845b067d157629c90148aaf16b47f0454b83da01bc220833e8a7f14e47fa452d9f6e14b2298c2c70d3114b610683d9136e04e223bc53908ed149e7b587fb1ee21d144b545259caa083474d452184be08347ad451d841a24ea25cc141097114667c18fbe83a709440e9451787aa0232285c0dd04be13760c8820889873f1c2a444bf82d2057225cc6bb14d112de0c1857686e30dc40e944b59f6e1fc224fc45506850cbe35e832e892b174432742a7854e193a23bc467089210fc13e44758322271a238c26103a511be37b80aa88cf0d1416b834288cb065c2bb44618592065a22fd00b075d06961ee81a4886b08347d4442984be02b2213c1891ea10cae195836a8847062c7a844218c0e0b3428b434f87d60d3a20cc2430c5510160e0859488071dec3d74401898e03fa1fec16904be0bdc3a08f9087f709840b043e582da057a1ebcf2709ee3b021e3ce8909e63a1a1e2cf2709e63c821c8c68d0cad0e360e0859a870f3b8c1068e7086e302ac37c8742815b0624056435f82aa04a21aec0dd04110d5622a8344869f13a4272861f0c010cbe397898a865b0f6c02742ff82d2097c7bc42fd9d5a097c78042f784be057a17ac20d02710ade15b854885d308442ef40f7885a03da16fc4a314190b76066807685b70f4c25d42d9868a0d04250847b08b50b5e1ba81ec85ab00dc4c2803c8543080c1508076857f091c15ec4111fe10ac605f80a8853f0a8414f82b105da0a8414f8069006d056621581588577196c31b42b98242152c15bc7b90e210ace1ab80d2856300f41d0803683db0d4c0f642ad868a20541fd42ab89ce139407f80e7059e15f2148c4a701f10a3e16780fe81af0f3406b807a851b043c086807485130b4434b42878b1a0e74190428583161c2a141c25f1c5909fe0c58aac84fb01bc1a9836f06810976160827a84b7175c303425788f212041a14255885a0cca129c4e709ca0c9428e806f094a15ca126c44f077108d61b883530681056e227813502b60d12119cfed026d05360f4814c845f107c7c2421f82d22084409421986ee0d02103c1830af907b61aa806e83d7116c00541db93ce0f4a0d7cff11fe606ae208831681ef03dc1d741a78316277a049c107012506961818808834313dc2114199856e10d2051c1a70145065611f8708831b14d40d0415387020d3a02bc4fd00ad05460a982f302a1060629a87a88293128417f41358a72076a091c5a507ad04262d78ffc8203043c7f5409d858e0272079c415123903a616987fc81cf0b4c36740e3890e0ba2070c5af03c5037e2d781e08197122c38240c385ca0bcc10e40c188c2131422f40b9836a065a051c5530b11027632384a50d2d025e2d383ef0775024e204875080fb168c3f6405f8b420ee202dc7a10df901662348633086d015e279861d0a55005e3e985568017042c08680b91996136c17a81110216040408682ef09aa043c02c805b00ae028c050892711f6005c50086a303660e4c049805f0a9a002c2ed80e1056619dc3448a051046209c813846905121064298875b0cd2162420485b30a0e18ac501400b80be1534049810d00b6015c05181110216028447d801714020e4c351810105de135404e85030016) (ReplayFast.packedGroup 6 0xb84176819c85a30b4434a44d585820432266c5a115950b1616280fe810b12041ce806e804b0e840124083810613344b2808512b5133603f808115f5020e53689370106298a265c5f3132d01761c9805c898310ac7c243af9f1a1f0418781d1075e16ec31b42e985d2272a25ec3b30bb912ee1b9806e88ef0eac699873288df10fc1a14467813e3a9202ec1b300b9106e22982290cca205a1edc70b072303747f3435d82763e74046435986d2186419940178b02005c3de43318cfa09940c5873085f3099439841cd841e0732177c5a50a6a0e4216fc3b705be0eea173c42b075906860c482088017002c0d042db801618220fcc00b03f10ab600582ac85af002c319428d801617ea043c00b010d09f6005841a84eb002c2a54253801611da0fec00b08cd056e005815a83db002c0f641eb80160b5a0e9c00b04f90726005825282e7002c0b941118016144a086c00b099501be005806e806b002c01a410b83261b72015c00b08f2139403786330946182c58583170486147c4a2402580661c92011c3ef139d00862158f868017008c26f84d500560084012841f00160bbc173810d18e61b64085410d8f4e04342608d10821f06241ae410d804a107c00582ef05ce0724085c1eb04e90086012841f0216043405b802309be1354010802b8ee60d62010c02106c6009420f800b05de0b9c2b3827a8043008c65381110216137c26a81d318e60d6401083031a621aac6438ccb01ba20bc0298c668043009420f810b021a008405b8025083e1ac2010c021099a0092010cc8719c2074c35983db0d5a3e546398ca705de043c665802b01ba012c010812103ca19620e9c1d31a5207f40118d3d004a107c0058ca70216137c17c83031a621aac6438ccb01ba219419b83771a86165c43685811a6e1e9c17782e70be216ac13d41fd8d663dc4012841f001609444d7877683a7008c1a385d903f90096643828d004a34c465382db0d56074c66542db851a008c1a386c3066234a2146c023051a31cc3bb868b1a7a058c00080251a620d1c086810f00ee0f3c6a387371a9e1b1c26087a6851b12f40128d3109aa137c011801f06b21aac6658ca7190e074e06e81d308de0944368844f0015074e0128d310d56042c17782e710d6113c368827b10c1009e2d783cf03f61772012c027097a009c00f83a90606074c665846f04be344401284ba83a7042c08680b504a20ea426d810d09aa043c146807703ca0ef41e98a1503f63442013c02718e505de09e803f83123dbc4c5402787521a143d340238d9a009c01f849f00460bbc17c82e7003e074c20f800b0d0e05da0e9cca7004e00fc24f8ccb190e037408581d3060621ac2278d3083a7074c68882db097b001463342db804e00fc24f8ccb04be11ba0e9c027007e127c01181630db211bc12884c10fd61b546704023804e00fc24f8ccb194e008c06e8c86807f321c0e98ccb194e037434580238222043401f802318e5074e01381d30216043407541d38d16074a015cca70af21bdc01541d38d1231cc68881110216043417782e70d8a074c665827504be1eec28841d39a521a2463986c5004634443618ca705b6351c3678d3d069219dc03f808103a612f469842db9a22009c086810f00ea16cc0f282db08a6002c128897c8d8b05b469e468982220434362402589b60bbc26a810f07a607ec32c4023804a008a33bc10d021e24c4088810f12ee008447c402b81ba029433b8688804b0444085810d004a27dc0108908804b0444085810d0056009447d46d583ca3dea013c6cd004e321a34ec3dd02ad009e34e86c3004e1b6436a86de80470444085810d14ee27ac01189048dbf23540c48cf88d3b1b54653810b05de0b9c643869d060634c4355827b19960374430469d804e1b5464386d911aa060c0c8869d06ee350a36cc0090db11a7634e816313a5086629b82188db7064446a44cd8216043426646d98982338236ac2510216043405a86d1999609946a746cb81ba19f4439468981ba2484359402785de0b9c13b810b021a02d43668d1105de1a2417382770016107c6a38ccb1a9e1b2c01382bb1a791a2617782e704ee042c08680b50d111b3e004853319c11a2634486cd8222043401c8c728d130bbc17382771a221b2c34486cc804f203c40886f91f7202a40af802b004e22e435e4689803e0bbc17c868902ed1b36653810b021e34f40b6895714e601fc4b946cb84be098466d41eb821604340f580b683fb1dd40fe46ab88a21aaa237cccb190e11bc6534139803a04e2358c6b1001517c627f85f08d3b0444085810d0d3a1d243658b350042288a365c041008a2ada35ac6b51f7d07ae228845503d51b1e17782e7089e002c25e82748d8b1a2c01f41d382ae1af420f874303a6002a266c41f016d0b6e26d84d505b507ae3bc84cd03d51b0e1808d288d7f06247e0469d8222042c34e86bf0d8600ac4828047121d1b0e088810b021a23f402388fa8d7f042c08680250086008c4f5469d8d7e008c34e46bf82220434489802b12011aee22b80b68517183c14546b993161ad67aa87f08d630bbc17386868d57042c08680b68d3b042c0868a25008227e234dc211142d12f6085810d05de0b9c2bd84bc8d170bbc17c877302f91a26100828c8d0f130413a468589b6043426a810f051a01dc10083d28cef107c128800a8ce7))) (q (q (ReplayFast.packedGroup 6 0xfb41f387e30c0e07361cf857482a30bf413282611d3904961bb81250fc5051e16886950aee0b944e04125824a112c1bb821908f6107c1a38f23001a14dc71a8f2b1dc6371c0568ef5028e09440a88f29042e1d3c35c87151ea605a43e58ec100163c9c338865b0f7a151445b857f0b39054671a8ee3015a3bd44cd8aef03ca07dc23f41479f7e1ca43968f53061e1d3c0a382bb1e523c843748f26815b0984056412586ee086423d800d0a0614dc16c829108b6131c252857d00aa0de42c78ea11e5638d406e819708c20b8c16182651fe2259a053c217014e1c2a08dc21713a2029e4da85ee813301bc1b084a1067900361bb8537001a0d02041c00502ad00460088009006300146d740119bba001c6cf400d86ee140c2898253098e159c29b801105c60bcc0068197062e15dc04389c080230044006c51304a60fac18683d506ee0d5417d829f0a0606bc12b8077006202fc2b3841f02b6026404180a71c02398c6d483b10312003411940a7814e383c7558e990d821d3a053c3b10f121e2c7a986f5014e037471f8da31c4200344e8409982ae020e7388e351e523a84771899b072100461bb83550a060bec0d7851304ae159c1488253098e056c11a8537062e0c6404385610bba1a3c3238643044a13c40f181e5024a080439280831dee36f475b8edd0cee001c008408382a2026421481cd03120a840418e750236396a150c13f0d090736700866d010504960f282a1024a07343958677013210a40c48e3d1c7e0a2c71b46779c52062476e41cd839a3bdc6de8edd0cee39a20e6c72b013210a40e68f3f1c7a146475444299b5236b42148da2813338847318e9901323bb20e6c1cd1d5638fc2148e7a839b0a2c4e681cc8e573bd47938dc71e523b8c1458f208a27140c1bb82fb035e0d5412b8567087e144a0d7c247035d11fe7718dc71d823c8c09f811a85f70ddc28182fb05d6095c0d7807884af140c1bb89e70a6e095a17dc3770a0614dc23f89e704af056c2b3834104ae11241e984bd07e60bec2ee47259dea3b8c71a8f290a323a82391c16d02d2377223fc37706aa14dc03c807b0356094c06c847f09120cf208dc1691326046a1aec49d06d5053e0db814e83ab03740c4835c81c3139c2d6827101c2037c16681d513911c8618183011e250f3e12b841300dd03b61e780ec8c831904094411b82d2046a2cec59d00a91afe0a086be8e3f0c0435e471784be0dc20a3c189028d03b627483b909e6078425980ec8e2716b40f186550ca214d435b426b8cd60a8c135470d9f7e1fd43f8462983ea24a22fbc20f04c21ad21c8c0dd0b6d090e0c98391086903b62d783b70c2203b412185f70c51185618b84ff0c2a0552384c3a10c0d1c1e2748241048e077a382c36903221f3a380c3cf09f11bfe27484e713550a9615482a487c31e641f0420984ca0822379c6f31d7d1bf676284f71e6500465568f5300211bce27b8f1a8de3001c6d4468782d21a1a356c16d0d591b8610686e08ddb051453446d58dc61b5471046e38312064477442bf857e01ea2ffc43900dd03d628283170bfe03d216bc41305ad0306060827b005e0b0430846c781163e7409d464983c2043433944d589ea07dc324870d0ce61354098402b89d200aa292c5250d8d12f61bb84bc8bbb14042ee4641847e089202bc4f300ad185e1378616849b16ac126448b8582122a297c4f30a5d135611f84d489670a74320408588260212169c4b305a503de18080f683930c8c0e44589874a1622370c2111dd91b7e0c180ce8db3097c46a4399873215f236ac18b1c751b4e10782111ccd1b461f5806e8d9f17cc34c46cd84063f92363ce4d041e3952331c3030cc6138a298c4ab0a61181e23d84a100dd107620e80768947128c21f836f00dd13f628283ef062d03ce30885af0e1e1234303860b09fa03ca362c42d0f210afe15f83b687b7064c1ed46c3913e20f41d089dc8d630dd41b7806f082a070a357c39f13711ab6180834913c91aae0c883fa86f3132429b83788817033401b43bb88a22b4419f84ef06ea0dbc1dc83bb0bb2102c242806e8d5329a47aa81ca8d17299c344cf551f3d1a1e0c881cb0fb624ca1bcc3790ac11a166d78ec3028a3ac233bc145010519b670b813f1b45190632085e68ccb14e419e460781c2181c30285010139180e3038603058e15a225ec5370a060c5c04283408977113c37544ad8b42190425e42c5895a0b12025c6d300950dee1bd84ba8cb307ec38b41818a6a06042be81bb08c119260fb8aee8c33077c30c81e08c6707ec32481df0c33094410286b48c13097c3e745fb85820b2c05a44d381ba134a2dbc21706b9004e0fb866c80230c0c357400d8022003400988f6821b0b04098812f047e0432237c4150b6d0fa6280846e8387169c1dc83b708720fa403740638386018a2f8c20f133917763468535030215842c889c0805b014c01642a1854201e22ecc0b7058a02ea2cbc0cd10160b1405b45758aee0b4402a428b841e0a2a101c2ed05e6080a068c26101a112562748451092a0eea2a5c3c900dd147e1e789e08a27283c03b42bf857e01da24ac4e909ce11440fc83b8873703341cd41d589d2139c0ea84948a231c3c0fc85fc89bf0c041a48736837306e435444db838a08fc01a446f8d1a14d42ba436d8a7211ba051c3850aa6028c7e5836c833b) (ReplayFast.packedGroup 6 0x69c11142278602092411e822683970c047378f1d1e3616ac32786270396122c113cee1042e088645a88b70b6a22ba0edc30104e23bcc49e8ee08397072c112861083970c047378f1d1de6088410881bb916e22bc2dd88a881cb01fc2d583ef029e0c044d2867904d60b8417682eb0442039431d8f1b1e3a39bc77984f504223afc0f488a881cb01fc1f783e70c4e053c2ca83011e2a3c6478d8f1d01ca3c5a0aac1bb1355053e03f83030a72017c0a781550b560fb41f7844f09c206ee29889a283570fc43684155829e0c0c02f807f1e4a3c9c18983551d4206ac79485050aba076c73884591c6a03740aa886f10ca17cc439854f0aaa21b442d81bb0a3616520d5c1ab0bc20c0c18983551d42053c29c8e351ce2116406e886f081e094c4ed809883570c0c18983551d4201fc793814f0c1e3c8427f81db1c6a39c40aac0dd08b2219c2dc85b510ba2694438414f8606053c2d5804d8b5a3bd42678253060637b471a805f1e4a3c8c21f816d009a0d8c1aa86651d42120424485cd044d01361818f2302da072c3948f61032201340298924829f14e421f81f9029d043e181810e829f14e421f814f0c9a0c0c02f8655098a0b1c367816f00fe3c9c1818e351e4a066c0c8889b114616d4452410f9c6a3a84738810f1dc5053e243836c80f70ac403d411d917a23142da88c280ff053c03f811d0cf60c041ea83ef02aa13cc4d482a082ab01fc1808f150b3e047403f814f02aa0fbc255867b07aa0af434c8535035613c215ec11d00fe053c1f7867b06020f5434782a19e3a39bc7708f19047f062c05341ab8b660c043798f1d1cde3b840a0811a82ab0fbc2558301061613fc281869905c60b941a885951e2e3c5478c8581119a23b4287815510f9053e390807f8b660c0c29c807f06aa11541b181f913c2017c0a78f23078a0f5c71a86871e4901fe25d807e82df017c0d5407f829e13cc08e85b306063c8c1e2805f1e4a1adc31c858102de094c26b84110b26211c73888b300fe21b20b7c3030b66053c1e28f2300be3c942c08e35023a18e475083d709e637b40b78e7101ba21b42028858829f14e42cf831509e1047608e84bb060204741f78f1d1cde147c74f8e3306020f541508ee0823b04740068720823b1c8408e83eb081e103426b83030a7208c42c98f231e4a3ca4790858111e2233447685e50a1e22cc43e823f029e23641128555059222820a7c23f060614e41188f211e4616041888e350ffe053c0c888a0823b0c04181811d098a13242548f130a72094c04c42a1842e075208ec30305420d1c39082531e4a37b477183031e4614e41188f210b020474760816d0d1604f4036411d800205bc0a0811c846313fc11842a18e42167c29c82a1067a19341b7866f00dd0a8629c84a306810a7e0c8829084130374104429184ca033c80184228517066c45342879e0219f477d427d9d523ce47a086cb1c79095e01788928467085c770421988060d320e6c5ab038710ec4ba41b9908619f478c41ab87de14c2057c5fd049a00bc0a8886081070c0c1808f13068638d479281910d8501de7b3802d9f721c32006c3770a0614dc016800d0ba609f2006c3770a6e00b43f1841f015e017c1d4800d0a060a4416c845b062e12940e1857d00aa07342c78183037211840cb82e305863fcc04181ab1c02394473d80771cc6099417c85e90d6906ae0d58e0f1d563a646d683dd0d3a085c00789168357099412b896707ba037471f40839e863ab47208e7d1dde0f741c8402d86ee00b43f140779cfa095c728402d86ee140c10c847b005a0c5c1ce8360805b017c20f837704320f54041853708f612840d5807707520034281802d03f608cc03c402d87aa11ec20f8537068e0d84016839f096d020e0418dd680ef017c1d4800d06ee14dc03b82d9051503d60568e9c80ef107c02f83a906ee140c29b844b08820d040d581db00ee02c407a808706c20c5c26b839f07e615dc02a86910be6065c0db828681eb175407a41579cc636a40a28e728107020c6d140f58a060ddc02f83a90a6e00341a38303062e0f5414f806f07e60e7c2bb805501ea060c2fc81e3005a390471e8dd71c7205b439b402d805a055c1d8878b1ee20a846fb8de7015a378a150c0050e063722016cdd91b5239d4002802c853f135c1b041ab8a0606ac7f8806f05c60bcc1cf8464835f01ec0d7807684af10bc12b428b80be0ea400683770a0614dc18b83970fc60d0423d836084af09940bf87b70f1619ec7b886df0af908ce1bb85370682003428183df0b4601f40fd900703be0c5c15e82d9016201d20e6c3770a6e0d0423d800d0a060b6422d8317094a15f402a858f0a46118430241c3894a0de20a3c4c709420c9c18b412582da0bda02fc125028e017c1bb850313ce1f8c22283b30979017e00683770a0614dc02f84c9038613f40e6834083870ddc29b839d0681017e119805f038608d41928e7280bf0ddc29b87c51ca2003473e83b5067a17f402f83ed07ce116401781511cf201bc73a865b0912121c5528a43013e300211ac4450bfd08ce1bb85030a6e0c5c1f387e30c0e0d020e1c319088a10e40e1806f1cf60f9c24683b71b52398c73485a1051639e20a3ce71024b04941bb8537068200341bb85030a6e08cc18b839d0fc6111404380850386051c2b04233801a0ddc281853707de)) (q (ReplayFast.packedGroup 6 0x75c0bd40cf89de0ee2065c8f50a9e236a049c62f0a9e235a048c54f0195023e072854f0aa6223c2cd888280c7014c41f401b8606006c738801b00fe018c181805f1cee03941f785871cf619f47008191051501fe0728e7c8077023c09b401b8076018c09e80e506060fbc1f5805f07e23c94795809100fe3b8c00d82751d42299c0c5808e803701bc181805f1e4a0d8c71a819314d21c741838a89009e3a8406d8441003501fe031830300760fbc09e8ee3060637b402f8f2500fe3c8a048c0630606017c01d83ef1e4a3c8c09e80911bda05b43458ee2812300ec1f7830300c613440728f2b00be3c941f883eb03da3b8c15b8ef506063b8c7928f23027a38d40c8819b0d52225c0b485431d82229400586708077018c09e80e5060600ec7a18f291e6a017c1f383ed1e7602441b78093067e107c2288eab053e38fa049c30300be3cec0f680931be902460728063060600ec79483ed07ce3cd47a183031e5208d402f8f3b0122033c6fa81ed067e0d8c71f83bb04123aaa067c13d012705b43458eec8123062c776403b80c6039418183d501223cdc795805f07ce0fb4067803b01ca0f5409e80631e6e0c0c79583e707da017c067823500de118c777830300be3cf46a68d5113a2046c10b818b0e321c6c34086830d8e3dc43ea858b02ba1c0c2f6816b02ca37dc11d80930ec207b42c1877f11a615640a988e480770c0c02f8f3d1dde00ec10b818b05ca0bcc0db8225112100ee268813d1dde274410b818b0e321c6c7b8858b02ba1c0c2f6816302d237dc3068ecd03da074c01d84eb09ce16242958244819f07142c687f3074e066c36a8eef1c82226441980af808616da048c091038a018c072830300be161c2c687f31322132426b83a707e6066c1dd8120812304f418183d5012202bc792867d02363b8a04cc4c50992131c25084a903fa0262065c553114d02be07280910b0e018c1f380cf015e114419d83b3067208d41bf8459033604142c481010daa228445388951132211444d88970d4619fc33e8407020e11b40cb40af89de0fb407280af0bb2066c36a80cb114e227c31788a4815f018c057836f08b2066c08283a1067d02be1f683e700c601bc22c80e507960ee413e82db090a02bc33e887311d623d442b865b08cd033e04883ed07ce03942c38063023a0dbc0378235019e066c09c40cf819e2b4209cc063046a01bc1e580e50b0e116413e80af0cfa1b5445340af88b23cc47538e3b0cb6037405782db10e1047603183e70f8a11640cd8105068a1c241a04105820a047433e88f10aa6237208ecea7023a38ea090c4590daa041644c8833114e216c33e80431c75033e24485d881230034031408f8e323dc4067408b8eca1e4c1e140678242219a031c72107ce0404045806300ce0c4c180872107de022c6f58e330122023c0298dc481231c841f683e700c601bc231830107de3c74737808b1bd60d6c71980e51e3e349c695813d00020f542a680910cfe3b846e2821700a604e441688391076101c1c4819681230c0478e813d0209018e180872107de3c74737808b1bd60d6c71980e51e3e3c5c6938d2b06fe37140318053105a20e4048834b011e15341b9883b032e19fc24e884301d220ba0cbc3010655023e1808f1d01ca3c7c2c381b881171c841f7808a811b183c479408b86021c841f68e331cde3c7409e83d51dc2085c4e8871d0dce022c046808f01ba3a7c16e83b30b2d041608d8ee081cb053c02a872081c305a401f407f82da1a2a02ac14f060216ac1f383ed07de039429a850309e20734037837300fe27841dc80551cde3bcc77086e101c2094432382071ea1038611183011cde3bcc3708e9f04be22aa02ac0e10c360dcc28185350c8e01542be8591032d01fe03f83b3020a09ac0dd8712820b0fbc11181a301ca14d42d5850309e201fc0e683b30dfe19ec1f383ed00de0dcc1f7814f06020f5408286250a36255478e8ee10306029a082c1a307660f9c1f681cd00de039429a83ef0b56053c03f83d50386195415281048387068c07285350b56140c278807f039a0ecc37f867b07de053c1ea825106023c741748ef2820b14d428184f10dfe19ec3168655020a0a0433c41a3829e0c04737410586023c741b9837f0a9a068c0e18211020a0ba20e1c3011dbd041618085ef116222d4456884d0fee1244350810508d6028437384370812022a0d1c301042e029c08d88b1115622d4456884d055e068c24886a104720dac08287688377094407285350b56140c278807f039a0ecc37f867b07de053c18083d51e3a39bc1748ef308363a7c11983010bde1fdc373808d01ba38ca072c5ab03860392090c86f0b6a21c208ec0dd10ca20bc022885a81cb03941d983ef029e0c041ea8f1d1cde3b8436a8e33042e1ad42db81d504a2036c05e8e9e81cb03941f785ab029e01fc1808f191e3604741dc863f037504762d583b901ca0c040a78f1707de3c6403f81cb134a0794000864b023a3afc0b481210e223dc42b68ee0839709244cb411d8602053c4f08e9f023a097c0848ef281cb0fb41f785ab029e01fc18081550766039435b85310d3218f480f82e309963c6c78e8e6f1de6084411040e580fe16ac1f683ef02aa0ecc22983e7029e03942d5864f06023c6478d8e9f1e3a39bc0ed81cb044e06ee1808e6f1e3a16ac77082170376) (ReplayFast.packedGroup 6 0x6402b83c90769016e02f86d480a701bc026c48107690066026862d06ea0c0c02f8337066a0e5400c81eb00de3c9471a8ee31bda121c0c9892500ca014c041883310820a243178842803301341ba830300be0cd402b8f251c6a3b8c0c9801880b3064c492804f80ca014c0cd883280330c0c7928395068e3c8c0278f21064a249402c858d0d4a071c4198895003221da02cc3031e420c947918f2507ea133c316852f1e4e19c432d88e9114a238c46788ef0512123c1c788f5063a19f41f08762809f18b41b185071266160432f87d111ca22843e582890a8a18bc478404d8606017c19a836300ae0134387804f0a2a3cf47208f011cfa3bbc121820d1d5a1b5c2eb8f50809f145479e81911c810136026830300be3c947958e3500b20644267805b0cf60c0c71a805f1e4a0d8c2ad87d9060e013c7508a891ce1013e1b183031c6a017c792805b0cf6156c3ec8307009e036c19a80670179016e1818e3500be3c9419b833500ba016c033c30304a209cc77a81910f7e0c0c1c3405d866e0cd41b1805b04a2043a02dc651055216c202cc04d00ba016420a805a80bb0cd41818e3500be3c941b1805d017602dc12880db09b901761818e351d4218e402e80dd1ce1017619a805d10d5016e026841d00b301fc02b8335066e01641818f2b15b6019c794805d00b6022a02ec05d109101fe19a837500fd022e42888570bc6215203fc5d901f1019e47588e10606239c56d85e31e5101761818e3500be3c9402683f506c63b8c23583031a6634bc1808193009e0c1c3ec855b0ab2124c21987a10eb6160c7914059860638d4795805f1e4a0dd41b184ed0a0a3b8c794819300b2195c128806700fe017406d81a080bb064c02e887310d217a436b407f86063c9471a8ee30326066c425406786063c9471a8ee30326066c44f405d8606016e04f80b71d41016618182d30d321714166885b113e212c44e8199112101361818057066a0cdc1ba839500de122424083b51c6a3cac2438463009a0164073805b0bb23a8202dc30106060374435886910ce123c1fb843307861e543d24059860639c2026c303009a193202bc30301ca016402f805d01160dd419a833703f2015c03f8f2b1c820fbc1f385111e8601bc1438487091208441e585d91e823ab407c80dd00ce268442f4057814e0c0c02f805d01160dd419a8093060a016404c867d011e3ca41f581ab00b607ac24380a10c5e196c4728f270b02015c79040a1911a23bc47485510c6a22944b088c4811f0fbc1f38e3f00de39ec24384890796176479f808f1d55024e07283031cee3cf47928e3b07ce01bc24384890796176479c8ea7011f03e432d80dd10e1022e02e830300be016404c80e5011639dc79e8f2507da0fbc1f3806f1e76181c24085fd0d360a1a045c05d0606017c02c867b01320394049857f011e0284795867d1e520fac07186070116032a050c0590126153c2a8889901320c0c02f857f011e017407283ed07ce07b4037860712c2122424088bb0bfa02ec0a840938606017c02c80990126155444386af11b1024e04c80a7068e130a02ec30300be01640538099003603941a3837f072a0e741cf83a10126038c02e807f1e7a3cac77783ef1e8602842a488d90f9a15547a9870a8143153c41d8879119200646e8409380360c0443a888b110e2214047849b019101761a9839f072a0c0c02f80590cf6026404980a1011e01742a785510c6222ec4b088988143024c1ca839d06fe0c0c02f80590132006c1ea8e771e4a3ba41f78f3b0cfe085c08086310c5e028c050888882030c0443f88db119e03261b58fcb12b1028e181805f1cee0e541ce8ee91e4a0fbc79d821700b219fc1a9809900360f54318862f014221ec45f88d71196258428686b90146227a050c4511d4e194c71d409386a60e841cf839d072a0c0c02f80590132006c477888b10fa233446c883f0c6200644608961114215546e5408f9116023c443408b8c5e024c472405d819623ba02dc39f0d5e181c0378889090e18bc446405980b212ac07280990606017c2b482890b0e0b8417283eb07de07b47928ee302fa062c441405981320c0c447805911e2017c35740598132223c00d88810606017c02c833502222374468850d070a00944218019063e1dac3a982590fce01744ac8043012221cc0da82ce80b301640728099111e038c47a801b11020c0c475802508d2210c1c98345060a23440fc80190a1a237c18f83ff01150166181805f003622040d880e50132223c07188f50d3e029c18084e7066e0ce446e88eb09220e1402c8091114e3ba479e8d4106d61b8c05181870cc21e1c0a1876080b323ac07188f506021bbc0da88570202007c02c88c70586067a02cc29508d2028402c805b0191029e04c830300be039479183ef0b0e3cdc7988f350cfa223c1f683e703da37bc6e480251086014c71c40998606058c00d809909ce029c0b48105025a3b02082c099014e139c0b1801b07da0f9c0f6812d0e45029e04c84e70606058c00d8f2307da0f9c0f68def02ce04b4762409981320c4c1a2409981320c0c02f80e507aa11ec0828f251e563b8c791818b02da37b41a98e710356029c794410582220cd420f830300be039427e83e708a207b4082816d1e6a3cdc7738f3106623a92082cdf51bb637dc6f883311bc5029e33e80a68203)))) (q (q (ReplayFast.packedGroup 6 0xcba078c0010971039e00082fe81cb000413c40e3800211d206fc0010fb9036e00080f0819f00043f240cb80021aca064c0010af102be0008598814f00047b540a38002138a050c0010f79027e00086bc80070004001409980023e3a04ac0011f45024e0b480918d1209fa047c169031212fc7dd8546811b000440f408b80021fea043c2170101021609e80808107000404089b707b10206000891880ff000409f891880cf13d4372406589ea015a031c00107b101760008a4c80af07dc02b405b80021e3202cc0010a59015e308810d01bd01560008f9680a314043468123082a0112027c191007b00047b9403b841e0834741401b852e09da00cc0011f81005600086da802712d4000c0010602004c0b1803b00323bcc00a80e500360fbc78b8f1f1e3a05a475f812b1e3604a4096865b03e6072c27a866b011a3c5200ac03b0602000400c8ef30b5e12347708e330c320004180801302c600540fb80731d7e00f40b38dea803300041808ee1003200041808051009e1efa028c001060200ec12f82611d3e3c7c02a89ce802700640ae87271f2a0c0400080131d7e0c040008ee10a8e3712009c01902ba1ca47a9830100023b8409b813b027a0814737820d00263bca027c20d1cdd011630084190c15010e28285a70c020b5c7eb403b80021c82019cdb51ba605046d8400180660c0c01d8f2b1c6a017c7928019002a39c4771819b015a3bd40008f29008619f41ba88a7094a0cfa000c303000216a430c81e5008a299c38a8f95023e07dc7604045924a0c0c0a2813f1e421354760404386063cac79280191e521a4c02c403b802a14e41a0803b002a127c0a7830300be00cc1b183751e4a0c0c7508e351a6634bc00c8015060203e473880dd1512218c43488671ec20c1c23683f70e521f640ae85590ab60e2c2a08497043100ee181805f033614e400a83430682128c20b8019108a053c44e8375093e00cc18180f910b602047384033802a04d4181805f0066066c0218675002a0eec02780df0c220a7412e4033802a0eec019804f003200cc181805f002a0eec02188a500760dbc1ba8313113a225c239869f0e1e03f421c833b046a216c02983cf07ea105420b810309321a4c44a88a3108a0114453404f8032054412b403b8086005401d83b3067d00ee00a8019006622941dd830300be00ec222833e8077005400c889711320e04239869f0602015c45080511106150c1498d3b1e6e3a9471c834d1dce1dfc13286b50076224c102822d035200bc02780f30ec2084c79a4057802a006444b853d1e6e3a94798809104ca013c44940518642070418b84ff0b29010e181805f03360c0c02f8015077604d4028844500ae017420f833b00b603e400c88971132216c45285430a7a220c45089b9074e0e8c419804300c5017600c84b30bce0674151889301be054202bc01500ae0d0202dc0191e6e3a9473a82911c71015e00a8051077604d41b7823507ce12340a88015026a0144181805f06de08d41dd83e7091a0064017819b1125014600a80cf0685013e1638696808b178c04083890129006618080191c66062477040418992051a00cc6d50606017a00ac015072a010200ac0410602006400a8ee11c660c0c78984c9073a13f418b8f1d0a0639bc10b8f19032601144c0828f1121011600c8301002a0e7418b84ff1e2a140c78c83a1073e38cc02e85811e2d005602083950029010600c830106063c4c1ad80c706ad005600c835b003e0c041818f131cde0fbc78e801b01ca0f54719837f073a0e7c1d08ee1042e011417884d900ba013c0d9801510ca01442db40158082010c363887911920054203823701f5013e180883b106e20c4032882f12b23f2c1ae4045842e22b441a8045015d01361ca84810a95007623d804c80330c0c02d804f00ae006400e87ef01fa1c3c222848d010a16bc01985150606226444e885b112a12641fc838300c6010c41983a1046a199c20a8845114602041f1879d035a0c7428481c71141018e1818e4100be13f471d86931c7e016633e88a6809f00cc00c8057003a14543f78151005e013a028c047008a20ba027c30300b6224a019c30300be066a00ec30300be066c02c830300be3c9400c80571a5e007436a8e351136226444e889f06ca11da00ec01d060600647918063073a017c7928ee31c6a064c44c88330086216c25380871246164c2c088a0803b0c0c0278f2300c60e7418c805f1e4a3b8c019818b110605a47608051124a0c0c71a8069003a052c790404f860638d41818dc706063b8c02f8f25032637b4031839d009d007600086ed028a0072031c30300be3c9400c80571dc6249471a819300fe0c0c00c80571c6a249418b84ff1246017c792839f07420d4c79180631bd90166181805f1e4a006402b8e3500b20e741cf83a106a60c5c7918ded09fe248c49280638b02018a02cc4810606017c792801900ae3b8c71a819300b2249403f841300ce0f4c12983451e5613bc7388633015a3bd203fc3031e463c94771831709fe248c2c98581028a228443e81b70c29019e19c83031c6a120402f8f25010a104c80382d7094e112422583d30dd23cac7508f290d9639c202cc3031bda3b8c02f8f2500b238d2032c83b107e153c421405d91b221b4021883e80a714142d386b10841006600c8375066a0e5402b8053066a) (q (ReplayFast.packedGroup 6 0x3e0078e991b5a042c753400f81ba003c1068716801f0374061800f1dd20da402584fa8187030c6dc41118a0a045c08840f99bfe38c471780f91c3d06ae77f8e9d1df63b7410b856e82431b8406e8a7e81870da428540499d6200246f140138086004c7148e21132a070c0c38e3f0242383a009c9950186004c7348eff1d3a03746de800f1dba19dc024870a8027030c02180131cc6394428c8e7a80271b8400986e11d323bb406e825f13960dc439e841f1ffe145c4cc40c3808626540c381bd036a06ec10880130361019e3788e5a80870ca40d985050b4e26540e480430386066402081170a76019a021c1c9065206cc28285a707de0edc04b83cd03a6010416f8a0d09ea13f426484a50086182c29480c3025e01a403981ab06ae00e20d5c1b307de169c2828097076e0ca40e98a0d094a182c1028995037a06e40dd81ab038d074e0d98995033206f40dc81b1015a06ea0e4c995038226540e581c5002206cc28285a707de0ca40638097035a0664096804108ba045c252860b040a07220e5cecd000e37420e4c1ab020639da0ccc5a707de0edc1e4809706520334223819903920e6c01c83a509f907261f785050039071e6d680051bb5020e1078082836306c46d941c59d6e001c6de41b3836638040d98e211c52083402d8e408387375c0028da28383368c0038e16836706cc73481b30382054c73d41c18366398a0decdd9000a36a20d9c1bd0366059c77f41bd83663b720ddcdbd000a379a0d9c1b3041a004a0dccdd1000a37da0dacdcf000a37d20d9ceef1dda08440d58db30366098436a87be836706cc281832904c2255c0b18e990232007449c41b3932a06c60028de280c7083c031411b823610d20d7c0ad1d9906ae06e8263035506b64c78eb0835710c41b841a9808a068a032c1f70c82077a022c00b00ca01120d3c5ab0a6a019c08841a380ca068a058c04103ee04240588fe48343015c2d781f70212077c160822505d61c1c13d85d10329048e09781bd0261044628189a70b560fbc09181a08057140c4d383ef012e04442468373079200aa0d1c3ef012e14140208447033905262d7802c82330fb42cb80cd062605240d741178b4e045c27883ef012e0edc23c811906120dec2af86210a55046604b85a707de0edc27e832305ae010c305852301861184115411787de169c04b83b708f20444184837b0c4211bc58582cd0aca0872088c0970b4e0fbc1db84790231007600e8357073a0e5418b409d9c7e044471e4045822e0fbc24680970a0a16bc1e480450c8a02747e68a0909f1045e1f7848d0a0a14d42ab81170ffe1c020cec48d0b5e067426683c90c56096c02241a18b4e01441db4053801a014a0c0c5a30c6503b63468180804f03b401340518b4a01420cfc5a90c9100ae146802a80630ea4018419d8b5219720c0c5010301064670b8ec71d9606441ac419980de10f41da84850bb1065e26482b281c70234071808d01c306240704187819a114c4e7857b058a202a0bec7c712f2202a0b7c8070d4e11344c040cf8a6a169434682a7019d059e10b801282ab046c09d411d823a36fa0a0ce051c120444703413f8dd61334076807d03f612b2090c20f04be026208cc1c909f9045e1f78140820314d4346850107320fa2078c36907b5038e0038da281c3038400c40db83121822067c68d0b4a14d4177864f08fa19e202fc0071b8900ce0b480ce806314e402f823100650006018800106aa11541ba859680030004748800101b5032e0068ea68103083435c403181c63774071808106aa11541b180311c2e062408085d70195020607180011d21018e0318117010102f622a83550a7202f2067c5ad019d038e071849f06aa0e5422a83750bb6176205ec5ad04e602f42578656817b08a413989810179038e0008e0f1bb600340048ea702ce038a065c189065a032a000c0f10002396c00685211d8d04560068e5e821f003470d40f18002385c0008eb7012716b4016c0a101163d4c016407b877a0eac03d40018002001c0068dcb1b46024c070c11502f5000633180008127062c00c408f831600f2000c00102b6023c0038dc6811f023c2818f2501e2024c722408f89fe140c7a48dd303160472000c16f02b6000429f855d011e24f42908e8a811f3c4407c8e6c8003056c000816f09d2141c0c5847f03ca069c070808f1c59038629081e9078d023e787808f1b8100ce12685150b56113c29c809707da0552000c16f02b600cc2ae853f0316038401e8001050503867a583671e190246003813f024229a2019c18b006604746d24033831613a401981e50c320384048811901e103867868dd3000e043a019c18b0c4600cc0708dd482df056c0068f2482ab0554241865502de19320bdc1351315009e01386eb00fa0a742f34153841e004a0a7c2110131052e1ee811081db07ec076414784c200f20a1c15f14ea0aea091c3b70b96048a0a0c5a900a2123209cc37d011504de2d4860303c504d67dc808a825b3a4406dc0a301b636b203fc20d00fd04ae0a8803c80830fbc2d3809705be01041db4121813e1c72020c0411419047e0038dac8003000435f411d8002263208dc0011f6d04460008970821f000436c41078002250a082c001127d040e00086c8802f000400b41018002235207ec0010a3903ee000852681f3000414240f38002) (ReplayFast.packedGroup 6 0x3b3404580550f863d9c0068eb71d8e3b14081865b040a025c72d84ff00a2010476540979d863b1c3768dae80ff01fc0178ed90236398203fc00d00fd02560c483fa81230d8c076407f805e3b5203cc047015501d625380fe80e7097c05485cf03a1019e136817880cb0994217814280c705e42b1405f85e61b3202ec07b02fd015e3e384170ba1014e29c8455093e177c05d404d88aa0d5405b84b10bb1011602281690271012e14d8fe4802f0f7400b404584a201f2021c13507c90106339813703ca18342de403b843619ca017c189028d003e106800e805b098409c402b88860bba011c16d09bd005e33e823e802b051400c400f8ae2058c3c14009801200b40078017001a0052004c02d002e06840044017802e003c006802b004600ec0208e131c1638346fc82b71c2100ae0158017001e003401d8e110056005c01d8e0d0056005c01d8e0b0a4a0172015c017001e003407c8017001e00340178e490da600b4015402f802e00bc13180431c1202546fe404384c6053c15b8e24805f005c0178e09127a37f2017c017005a171a00bc00f001a00b400b802f0083026c016800f001a1b54095402f8076395c72780651ca5005e016803b002e3a6407a8eac802f00ec00b850507de169c020800f001a00b406e819b005e1b540a88a80808318e480482cb0c15005e01680171dda3bfc0568f42802f003c006802d002e00ee0078451077600ec3f783b506ea013201dc00f092a0eec228800907ce0fb40f685d909120ab427783b900e6048a00bc6d50446066c017801702a203a422c8b7d16ca17a45b9402d82b6003a011c3ef0a29005e0cd86d50bc206ac0908e9900c6032a007c00f1c66019c0a4802d0082005c011800f00863a0a011c02d00ce003c01185f71cd5008e01680230075010e27f81168083019c0a4802d001e39ac0078023005a00ec0328e808077003c742402d801e002400b84f50046019c02b80408047003c73780670012005c27a84ff134e003c01680450046012c74f402d801e010c78e4017801e39bc0338149001e005c0208066802f003c73780670012005c2d581f70c31005e01680670012003c00b81a71e16062401d815480973bcc2908f18802f00b4033800f002e14147858f470076017200bc00f00ce16ac016808b1ece1fc4102820d1e163c2478281891e0e0fbc305867b002d010677980ad1e3d00b6016800f0086012a016c5e1001200b40d08040805b019c2d5802d0081010e0b380668083019c0078ef300c63c62004c0090063070404640158a0a0fbc04b8031008100260048149002a3ac2018c03109fe0fbc04b848d0872014c27e89e700e90106222819c802b0234070898e8013003c00a800d1de60054006800f0086003c00a8009001a0102025c00d1cdd002602f8015001a003c02580091daa02b47594009801e00340118ed30012027c38e85c31d6500260c380088097005403c800f009603f203cc015001a019e0078ee080bf0054006800f00be3acc03380ad1da9019e0078015001a017c0968eb302221464769405f802a003c046804b801a017a015c05b1c95005600a8efb002a38a400a804b0056019c75e8eaf1cb201e47478451012e01fa03cc19300f201fe0288eba80f3025c20f829080cf00540338edc80eb0c8c11a4067812236f200ac04b005600540338ed91d6a0454056810e80cf019c70a8e1d056e37ea033ceb10236396a031c20f0205005601580151c763cf473b80ad1dd1005600a8e211c0201fc6d1401580ea012c0338451012e0054003898f00c6373a033c075002a019c4c7811f0326245203ac04b00563bbc73e84350e363e340a68f410a423ab422886ea80cb022c7dc86aa8097003c0258ed11d723864759811b1cb9012e007804b1dbe3c247158193001e047476f4051842e040a025c00f1cde003c0158ee11e320adc78f401584c20052004cdeb00123afa021ce2301c63862020ce5d01c63992015c15b001e3b840718ebe80270d1c117400f801e0ca401580410a06004c02b81a109ea07bc05880968083003c01583290026068c0d04013801e106c015800f0026261c2d781f7039a077c06c81951fc900ae009801d80222652009c00f0b5e010c28180c7003a009c025805703ee04240d084e709ea077c12882710836081411280650e0e02e403c8075079202fc1bd857d0c8e1c3c1ea802b00260502015c1df040a1ad47318e9901ba17ac052401d801e010c28180c706520fbc04b8199091a13341e4837b09fa00ac0208323003a034c03980d501822bba015c3ef091a00ac028404b932a07040d680e31cb6059c7654043801e0ca402181f701ae06a400781090b5e07dc0ef82c104a2015c00581a1044a19a420d86ff0e0e019420f807502c602fc04e804b0152383a025c6f70095027602586f70152186474c404b8e5a057a021c995038206b402180970332107c096804b000e019c2698dca8097396c2698ec68087265400781c10b5e010c096841b019a185c30d825100961c3c20f81c103961c14133819080970c5408c4043835a038c72d8ec701e23b2a013c13f004d004e71f8e211c6e085c04e400f801e010c0098023012e044476e8e29083e0624734804b0dba3bea025cdc309a636aa007c0430026008c4ca8097083e04440078e510daa097c01e400f801e388471d85211c1d))) (q (q (ReplayFast.packedGroup 6 0x94410f8ee68063001c017c0051dc10086405816304a204e2009c5a303b20052003c0190652001c40b8021005e004c1348062805f008400385d1019a16bc30886290c2e090401a4021800e0bcc0104007865203340f881f5005e00c430b8007006900c62d681d90025001e172802f0652033400384c701fe131c26780eb0d75001e0038071019a0312017c00700e203342d782be800f07d40f880cd000e16bc30b8035005a0d1c16e83cd083600140fd8eeb03ca0ca400c835700c200dc0b181ad1d623b9c777865b0571001e16e83bd000d00ae0168178800f00640008005065207ec77581e500fe004c128802b1de236d4003821e805700ac10f800702b236ea016c0cd007206fc49c4013819a202c35384a708ae133c23c80c4801f003c01484f5002500ae4ca80071b6d008e02081de803b049c01d8172803303340fb801d025e1744098824b02e609bc2fd81dc802f02ec03a80b4802b03343e385d1082e0f4c26284410bb1003e0118028800b038c00080038012000c0fb8005002a38d2002c003000a0ca4007800d005600640fb80151c82380471f80171c7500ae0fb84e900ed005630c84e90061000e001802b1c5a00546e0402b800a000c007800d00ce02843ab8e03005e3a3200ac1890096005427a8f0c80070014001820109ee00ac0188e288057080427b800f006213dc7208261031e003436a40038112003c02a808b1f1a3d9c001802b1cfa37441068059133a13d4797402b9f1a003c130805b03a208340f28e7900be10bc03d8e508007000c106808d08e206e2001cdd9000636a2009c2ed05d607fc0154005800a002c0094021819a3f92009c0050a66058c009802d00da04f401f8e2880270014036813d0a66058c01f800f1c8100160078005004213a427a801303ee077c0f082c1003a09ec17682eb005705d41af401d83ee03342e887071fc9004e007800500420074015811300263cac79183d70c3e0544083401d80d6003c0108005003e044c02a808b014e0c3c7dc876f0026187c0a8815f06663e140b08381030a05c431b801d1e01004e03d81ff024e004a00ec0551f1a1bdc30f8ead003a1f2203dc7c70ba2105c1e98479090200a40ba893880d7003c7798f1f005e38ca009c029002624e2014c0cd0bea202a011c1ff02ea04c2010c021000a008c03d80a31f4e029c7b88055009610ac260802903ee04c40b1815f00d609440be8e0e80f7012c71a402980523bf40688f328053017c7144023801e012c7204021809638ca002c00f000a044c01080291e560f5c6f680231e4500a6274800f005237cc6f78df70856041c7c2825104c23ff44dd402989ea139c272800f005210ac27484e709ca044c260805505ce0d241b186fd00be3be40fb81e104a200f40478105030625fc798405f84c20eba014cf371e5e05b41a486ad014e1d2c79e8f71049d0086274800f1bd63c7c78b804304a209847fe8ef2800b001400c81f7025e04f40188e3f010e3802002c083001e00847a08df31c7a03940028dcc8043003c0108deb1bda37dc02f8dd68043003c0108f2b1c6a02b4738402180f60984040842b075e1dc4396802102be00a406440819c6603940028dc480f7003c0dc808c801f0024040807b001e3bd2041c1bb011902062d681f7141209440ef808b1f7202044d7812881030814042407b812202042d681f71412205c128808b00aa1bec3e086191c1e085403d87d68103003c0488e2901060202048c00f011216b40fb807783be08140458f6700ee003436a813a80ef01dc71940899c52012c27a8080806304bc0188130810319dc6de80151ded00660fb819e801f003c040808b00323d9c0c480911b4617c471f400f801e022c7b3874500321b540c4808905ea3802007c4f5031a1b54007804b1c01020627a80808033028400c8f530e9a055a001c0050005024679685c31c6d022609e818302660fa408081cf071a260a041c4f50111020602580831c7d01f627a85c080cf062c2b9402b9e063d1472180ad0055017e130842b075e1cb404a405184c20f92025c18902f6262400c403182c605da015c0091cfd00060008030803b0ef40394001801200047604011898a065a000ceb1003a00440008ec703263afc1b489ad1d89007600e81811d9a02340e280ad1cb500460068ebf00a20074025808d038a0044096842d012d004628180111cb608342cf853509e2054c2138ecb04a21a341a7802b05de1a9c1bd844d0555014600e804b00fa19641288273025a10b4762818901de1f3c0488eca80970074025800d1daa060475c805f01c9012e006801d00120234028812d0c3a025c03e865903f60b0413d82eb00950146028805f9cb606bc0e2405180fa19640fd825100823b34762842b101a3772020c0cd0ba209047f2401d8082000475f801d00ce0144040805f025902062168093038a3b1c1b480da80bf033402f82d502c603cc0e280811cb5024e3628ec680cf00740288067013604b404981c50a323b2a04dc0cd00be0b540b180f3038a3b2c10786b880cf01040288067025a10b40468097838a396c12f85c8812710b438f80c901ee1d0c37b83bd00e63ada033c0cd00be0b5403380ce80ff08a4139816e80a3024c020c0411d9a1304028817b011a00a46ee405181163ee4260834702f615ac0b189390259010603f8ebf1d92) (ReplayFast.packedGroup 5 0x4600080031dce004400c800b1329004600089950012000c77181b1000e388474c842d04be01541d6803d0dee01e2007c113001e0044046400f80123b8c0078e98803b014c74c401b9dce0f946f14019800a3b7200bc0031dc1005612f81608027001c6f14011800e0122007c0111dcd002e007800b0092009c0098ee2801f0024771800f00260122007c0151d32003c0d8401580123b8c77580151dde07dc00b401583ee1fac12880151dd600240fb820b0fd63b8c08684f51dca081400c8eed0296398a00cc20b0fd604341388251130e086c00e80350252136c0db83e90daa00f200bc65b04ca10bc15d87e1101e1be47d3805c80273ac40088012802b010c6f1401180223bac02280e71db900460b483fd1dba263c03280331ddd00360068eef002a10bc00840159dce196c3f082630023003c74c400d8022005474c825f001a3ba40278e20802b00347748ee70a720d5473186d506c6069406f8eed00fa3b92008cee10022004e0038e988023097c216821508be1e2c7b8876f02c209540238e20800f005c00980210022005449c840b000e006423d806f094e1a9c017801a80270044007800700ae004c16e83d10045004e01286a70022004c02b40258042004402b800700360b942b140198042001c00c4021802224e40108455002a11ec1ab40238406158a010c011002a24e406685970046131c1298356802f004400a840b0ba2015c03482f31fe1004e123803a8023003c00882e105ca05e2008c007019a005c14c8277009a03340b1801704a2001400983471dc21d6420f85d9098a00441ab4013802203340694011801e001c0668017053209dc002825102c613242ec841f08aa3b843ac83470055003e0048007019a00440078037007205d4014801308f613241a98456802703340078039006e001c0088175005211ec1ab80cd001e00dc0b1800d014e3dc436a815c801f00440048007019a00b41d080250a66003c23d802103fe004c017c2e500d100b601680690992135c0174011819a004401884cf09ae034c2ec845506ad00c6008802f8012033406285d908f20f4c100806d0ba2092c7f24011819a113405b84b106aa0042011c4cf0902031200cc80b052e00a200ac40b074224e2009c277002d001e0048007005e001405e80310032005435382510002004c0118eeb007e05a4773403f9dce050c777402383f6008a010c7c7121a174200ac021002a168c0114021817a07940fd8eeb00420b741de80af0f62184c2df4021803207d40f880cd007605e401082e50166005a01dc0cd05aa3fc417284008063006420f880b00620004009802303ca00140d6841f1016)) (q (ReplayFast.packedGroup 2 0x5c0018ee7011a002c76e8007014e378c7b880510036049477782510039001e00480031b66007c7738cfb19ee3b8c0038eeb001a02840538055077a0efc1e087b30dea3dc47c680131d32097c07d82f7002a01cc04c81d109ea05940b582b5084a079c2dc8ee50ebe0c6c2c24007800613dc00380fb1d31) (ReplayFast.packedGroup 0 0x1400780010022))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27499 : (runProg 6 (evenMask 217) (s27499,get4 s27499 0) p27499).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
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
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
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
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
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
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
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
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1379 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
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
  have Z1466 := (m.sepC 28 (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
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
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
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
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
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
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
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
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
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
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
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
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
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
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 44] [32] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 28] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 44] [32] 0 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 44] [32] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4255 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4259 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4283 := (m.poolC true [19, 38] [32] 0 0 (by decide))
  have Z4295 := (m.poolC true [19, 44] [32] 0 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4351 := (m.poolC true [21, 44] [32] 0 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4379 := (m.poolC true [22, 28] [32] 0 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4403 := (m.poolC true [22, 44] [32] 0 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4471 := (m.poolC true [26, 28] [32] 0 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4495 := (m.poolC true [26, 44] [32] 0 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4519 := (m.poolC true [28, 37] [32] 0 0 (by decide))
  have Z4523 := (m.poolC true [28, 38] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [28, 41] [32] 0 0 (by decide))
  have Z4535 := (m.poolC true [28, 44] [32] 0 0 (by decide))
  have Z4539 := (m.poolC true [28, 55] [32] 0 0 (by decide))
  have Z4543 := (m.poolC true [28, 59] [32] 0 0 (by decide))
  have Z4547 := (m.poolC true [28, 61] [32] 0 0 (by decide))
  have Z4551 := (m.poolC true [28, 62] [32] 0 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4571 := (m.poolC true [35, 44] [32] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4631 := (m.poolC true [38, 44] [32] 0 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 44] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4695 := (m.poolC true [44, 55] [32] 0 0 (by decide))
  have Z4699 := (m.poolC true [44, 59] [32] 0 0 (by decide))
  have Z4703 := (m.poolC true [44, 61] [32] 0 0 (by decide))
  have Z4707 := (m.poolC true [44, 62] [32] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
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
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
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
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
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
  have Z5049 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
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
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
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
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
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
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [63] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6045 := (m.poolC false [5, 17] [15] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6293 := (m.poolC false [12, 17] [15] 0 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6297 := (m.poolC false [12, 18] [15] 0 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6405 := (m.poolC false [18, 24] [15] 0 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 33] [15] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 33] [63] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 36] [15] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [63] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 40] [63] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6549 := (m.poolC false [33, 53] [15] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6553 := (m.poolC false [33, 54] [15] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [15] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 60] [15] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 60] [63] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [15] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 60] [15] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  intro h3 h5 h9 h21 h34 h50 h51 h53 h57 h67 h74 h85 h98 h99 h118
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := posOk (f:=f) (i:=67) ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mpr h67)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u67 (R u65 Z19 65) 67)
  have u69 := (R u67 (R u65 Z24 65) 67)
  have u73 := (R u67 (R u65 Z25 65) 67)
  have u81 := (R u67 (R u65 Z26 65) 67)
  have u97 := (R u67 (R u65 Z27 65) 67)
  have u68 := (R u99 (R u67 (R u65 Z118 65) 67) 99)
  have u71 := (R u99 (R u67 (R u65 Z127 65) 67) 99)
  have u75 := (R u99 (R u67 (R u65 Z129 65) 67) 99)
  have u83 := (R u99 (R u67 (R u65 Z130 65) 67) 99)
  have u10 := (R u74 Z459 74)
  have u32 := Z1625
  have u96 := Z1626
  have u35 := (R u99 Z1765 99)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R u49 (R u21 (R u1 Z849 1) 21) 49)
  have good : Claims4 f s27499 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),Z3862,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u74 Z1353 74),Z5069,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨(R u48 Z2254 48),Z5745,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3046,(R (R (R (R Z7058 u34 34) u71 71) u75 75) u98 98),Z3046,Z3046⟩⟩,⟨⟨Z519,Z4311,Z519,Z519⟩,⟨Z1519,Z5224,Z1519,Z1519⟩,⟨(R u112 Z2385 112),(R Z6116 u71 71),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3228,(R Z7373 u75 75),Z3228,Z3228⟩⟩,⟨⟨Z777,Z4760,Z777,Z777⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5360,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2612 113),(R Z6424 u83 83),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3454,(R (R Z7696 u34 34) u98 98),Z3454,Z3454⟩⟩,⟨⟨(R Z1147 u118 118),Z4969,(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨(R u48 Z2032 48),Z5543,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2841,(R Z6676 u118 118),Z2841,Z2841⟩,Z3680⟩⟩,⟨⟨⟨Z261,Z3881,Z261,Z261⟩,⟨(R Z1409 u75 75),Z5105,(R Z1409 u75 75),(R Z1409 u75 75)⟩,⟨Z2305,Z5803,Z2305,Z2305⟩,⟨Z3086,(R (R (R (R Z7097 u34 34) u71 71) u83 83) u98 98),Z3086,Z3086⟩⟩,⟨⟨Z628,Z4407,Z628,Z628⟩,⟨(R u96 Z1557 96),Z5264,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2428 112),(R Z6168 u71 71),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R (R Z7446 u34 34) u98 98),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R (R Z908 u17 17) u50 50),Z4875,(R (R Z908 u17 17) u50 50),(R (R Z908 u17 17) u50 50)⟩,⟨(R Z1844 u34 34),Z5389,(R Z1844 u34 34),(R Z1844 u34 34)⟩,⟨Z2670,Z6524,Z2670,Z2670⟩,⟨Z3510,(R (R Z7748 u34 34) u98 98),Z3510,Z3510⟩⟩,⟨⟨(R (R (R Z1200 u71 71) u83 83) u85 85),Z4995,(R (R (R Z1200 u71 71) u83 83) u85 85),(R (R (R Z1200 u71 71) u83 83) u85 85)⟩,⟨(R u112 Z2071 112),Z5574,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u113 Z2927 113),(R (R (R Z6732 u68 68) u71 71) u75 75),(R u113 Z2927 113),(R u113 Z2927 113)⟩,Z3733⟩⟩,⟨⟨⟨Z308,Z4043,Z308,Z308⟩,⟨(R u96 Z1445 96),Z5145,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2330,Z5849,Z2330,Z2330⟩,⟨Z3141,(R (R (R Z7136 u34 34) u71 71) u98 98),Z3141,Z3141⟩⟩,⟨⟨Z679,Z4539,Z679,Z679⟩,⟨(R u96 Z1599 96),Z5298,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2467 48),Z6293,(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3328,(R (R Z7524 u34 34) u98 98),Z3328,Z3328⟩⟩,⟨⟨Z993,Z4926,Z993,Z993⟩,⟨(R (R Z1920 u69 69) u97 97),Z5454,(R (R Z1920 u69 69) u97 97),(R (R Z1920 u69 69) u97 97)⟩,⟨Z2750,(R (R Z6553 u34 34) u98 98),Z2750,Z2750⟩,⟨Z3559,(R (R Z7767 u34 34) u98 98),Z3559,Z3559⟩⟩,⟨⟨(R u96 Z1242 96),Z5018,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2142,Z5647,Z2142,Z2142⟩,⟨Z2976,(R Z6832 u68 68),Z2976,Z2976⟩,Z3771⟩⟩,⟨⟨⟨Z395,Z4211,Z395,Z395⟩,⟨(R u21 Z1484 21),Z5195,(R u21 Z1484 21),(R u21 Z1484 21)⟩,⟨Z2347,(R (R Z5960 u68 68) u71 71),Z2347,Z2347⟩,⟨Z3167,(R Z7319 u75 75),Z3167,Z3167⟩⟩,⟨⟨Z737,Z4675,Z737,Z737⟩,⟨(R u96 Z1643 96),Z5334,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2487 112),(R (R Z6362 u34 34) u98 98),(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3399,(R (R (R Z7589 u34 34) u83 83) u98 98),Z3399,Z3399⟩⟩,⟨⟨(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53),Z4944,(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53)⟩,⟨(R (R Z1976 u98 98) u118 118),Z5508,(R (R Z1976 u98 98) u118 118),(R (R Z1976 u98 98) u118 118)⟩,⟨Z2817,Z6616,Z2817,Z2817⟩,Z3620⟩,⟨⟨(R (R Z1305 u73 73) u81 81),Z5049,(R (R Z1305 u73 73) u81 81),(R (R Z1305 u73 73) u81 81)⟩,⟨(R Z2210 u35 35),Z5704,(R Z2210 u35 35),(R Z2210 u35 35)⟩,⟨Z2999,Z6957,Z2999,Z2999⟩,Z3828⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3868,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1369,Z5074,Z1369,Z1369⟩,⟨(R u48 Z2261 48),Z5750,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3050,(R (R Z7066 u71 71) u75 75),Z3050,Z3050⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z4351,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨(R u32 Z1523 32),Z5237,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u112 Z2389 112),(R (R (R Z6132 u34 34) u71 71) u98 98),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3235,(R Z7380 u75 75),Z3235,Z3235⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4775,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u99 (R u67 Z1798 67) 99),Z5366,(R u99 (R u67 Z1798 67) 99),(R u99 (R u67 Z1798 67) 99)⟩,⟨Z2645,(R Z6440 u83 83),Z2645,Z2645⟩,⟨Z3462,Z7708,Z3462,Z3462⟩⟩,⟨⟨(R u21 Z1160 21),Z4974,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R u48 Z2041 48),Z5547,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2865,(R Z6686 u118 118),Z2865,Z2865⟩,Z3699⟩⟩,⟨⟨⟨Z266,Z3885,Z266,Z266⟩,⟨Z1413,Z5116,Z1413,Z1413⟩,⟨Z2311,Z5812,Z2311,Z2311⟩,⟨Z3103,(R (R (R Z7118 u34 34) u71 71) u98 98),Z3103,Z3103⟩⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z4423,(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨(R u96 Z1561 96),Z5268,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2432 112),(R Z6264 u75 75),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R (R Z7450 u34 34) u98 98),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨(R (R Z930 u66 66) u81 81),Z4905,(R (R Z930 u66 66) u81 81),(R (R Z930 u66 66) u81 81)⟩,⟨Z1871,Z5403,Z1871,Z1871⟩,⟨Z2674,(R (R Z6538 u34 34) u98 98),Z2674,Z2674⟩,⟨Z3519,(R (R Z7752 u34 34) u98 98),Z3519,Z3519⟩⟩,⟨⟨(R u32 Z1212 32),Z5000,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2083,Z5580,Z2083,Z2083⟩,⟨(R u113 Z2934 113),(R (R (R (R Z6769 u34 34) u68 68) u75 75) u98 98),(R u113 Z2934 113),(R u113 Z2934 113)⟩,Z3741⟩⟩,⟨⟨⟨(R (R Z321 u3 3) u5 5),Z4123,(R (R Z321 u3 3) u5 5),(R (R Z321 u3 3) u5 5)⟩,⟨(R u96 Z1452 96),Z5156,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2335,Z5861,Z2335,Z2335⟩,⟨Z3150,(R Z7168 u71 71),Z3150,Z3150⟩⟩,⟨⟨Z695,Z4559,Z695,Z695⟩,⟨(R u96 Z1603 96),Z5305,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2474 112),Z6308,(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3337,(R (R Z7528 u34 34) u98 98),Z3337,Z3337⟩⟩,⟨⟨Z1015,Z4930,Z1015,Z1015⟩,⟨Z1934,Z5466,Z1934,Z1934⟩,⟨(R (R Z2757 u50 50) u53 53),(R (R Z6560 u34 34) u98 98),(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩,⟨Z3566,Z7819,Z3566,Z3566⟩⟩,⟨⟨Z1254,Z5028,Z1254,Z1254⟩,⟨(R u74 Z2166 74),Z5661,(R u74 Z2166 74),(R u74 Z2166 74)⟩,⟨Z2985,(R (R (R (R Z6843 u34 34) u68 68) u98 98) u118 118),Z2985,Z2985⟩,Z3800⟩⟩,⟨⟨⟨(R (R Z404 u68 68) u71 71),Z4231,(R (R Z404 u68 68) u71 71),(R (R Z404 u68 68) u71 71)⟩,⟨Z1498,Z5199,Z1498,Z1498⟩,⟨(R u48 Z2351 48),(R Z6008 u68 68),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3181,(R (R (R Z7343 u34 34) u75 75) u98 98),Z3181,Z3181⟩⟩,⟨⟨Z741,Z4703,Z741,Z741⟩,⟨(R u96 Z1647 96),Z5340,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u113 Z2508 113),Z6380,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3433,(R (R (R Z7593 u34 34) u83 83) u98 98),Z3433,Z3433⟩⟩,⟨⟨(R u21 Z1102 21),Z4948,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨Z1993,Z5526,Z1993,Z1993⟩,⟨Z2823,Z6632,Z2823,Z2823⟩,Z3658⟩,⟨⟨Z1316,Z5057,Z1316,Z1316⟩,⟨Z2218,Z5710,Z2218,Z2218⟩,⟨Z3018,Z6990,Z3018,Z3018⟩,Z3832⟩⟩⟩,⟨⟨⟨⟨Z155,Z3872,Z155,Z155⟩,⟨Z1376,Z5083,Z1376,Z1376⟩,⟨(R u112 Z2275 112),Z5776,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3055,(R Z7078 u71 71),Z3055,Z3055⟩⟩,⟨⟨Z574,Z4375,Z574,Z574⟩,⟨(R u32 Z1533 32),Z5253,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2403 48),(R (R Z6150 u71 71) u118 118),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3255,(R (R Z7401 u34 34) u98 98),Z3255,Z3255⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4802,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u99 Z1808 99),Z5374,(R u99 Z1808 99),(R u99 Z1808 99)⟩,⟨(R (R Z2649 u50 50) u51 51),(R (R Z6494 u34 34) u98 98),(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,⟨Z3491,Z7716,Z3491,Z3491⟩⟩,⟨⟨(R u21 Z1164 21),Z4979,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R u48 Z2048 48),Z5557,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2876,Z6698,Z2876,Z2876⟩,Z3706⟩⟩,⟨⟨⟨Z288,Z3987,Z288,Z288⟩,⟨(R u32 Z1420 32),Z5137,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2315,Z5816,Z2315,Z2315⟩,⟨Z3109,(R Z7126 u71 71),Z3109,Z3109⟩⟩,⟨⟨Z654,Z4495,Z654,Z654⟩,⟨(R u32 Z1575 32),Z5272,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2436 112),(R (R Z6276 u75 75) u118 118),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3320,(R (R (R Z7491 u34 34) u83 83) u98 98),Z3320,Z3320⟩⟩,⟨⟨(R (R Z934 u66 66) u81 81),Z4912,(R (R Z934 u66 66) u81 81),(R (R Z934 u66 66) u81 81)⟩,⟨(R (R Z1896 u5 5) u53 53),Z5414,(R (R Z1896 u5 5) u53 53),(R (R Z1896 u5 5) u53 53)⟩,⟨Z2679,(R (R Z6542 u34 34) u98 98),Z2679,Z2679⟩,⟨Z3525,(R (R (R Z7759 u34 34) u98 98) u118 118),Z3525,Z3525⟩⟩,⟨⟨(R u32 Z1219 32),Z5006,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R (R Z2109 u9 9) u57 57),Z5586,(R (R Z2109 u9 9) u57 57),(R (R Z2109 u9 9) u57 57)⟩,⟨Z2942,(R Z6799 u68 68),Z2942,Z2942⟩,Z3760⟩⟩,⟨⟨⟨Z353,Z4167,Z353,Z353⟩,⟨Z1466,Z5173,Z1466,Z1466⟩,⟨Z2339,Z5865,Z2339,Z2339⟩,⟨Z3154,(R (R (R Z7297 u34 34) u75 75) u98 98),Z3154,Z3154⟩⟩,⟨⟨(R u74 Z704 74),Z4587,(R u74 Z704 74),(R u74 Z704 74)⟩,⟨(R u96 Z1607 96),Z5312,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2478 112),Z6328,(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3378,Z7542,Z3378,Z3378⟩⟩,⟨⟨(R (R Z1038 u68 68) u83 83),Z4934,(R (R Z1038 u68 68) u83 83),(R (R Z1038 u68 68) u83 83)⟩,⟨(R Z1950 u34 34),Z5480,(R Z1950 u34 34),(R Z1950 u34 34)⟩,⟨Z2796,(R (R Z6567 u34 34) u98 98),Z2796,Z2796⟩,Z3595⟩,⟨⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z5032,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨(R u74 Z2178 74),Z5668,(R u74 Z2178 74),(R u74 Z2178 74)⟩,⟨Z2990,(R (R (R Z6847 u34 34) u68 68) u98 98),Z2990,Z2990⟩,Z3818⟩⟩,⟨⟨⟨(R u74 Z501 74),Z4247,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨Z1505,Z5205,Z1505,Z1505⟩,⟨(R u48 Z2361 48),(R Z6052 u83 83),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨(R Z3205 u118 118),(R (R (R Z7355 u34 34) u75 75) u98 98),(R Z3205 u118 118),(R Z3205 u118 118)⟩⟩,⟨⟨Z748,Z4719,Z748,Z748⟩,⟨(R u96 Z1651 96),Z5346,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u113 (R (R Z2521 u81 81) u97 97) 113),Z6396,(R u113 (R (R Z2521 u81 81) u97 97) 113),(R u113 (R (R Z2521 u81 81) u97 97) 113)⟩,⟨Z3439,(R (R Z7613 u83 83) u118 118),Z3439,Z3439⟩⟩,⟨⟨Z1121,Z4952,Z1121,Z1121⟩,⟨Z2006,Z5534,Z2006,Z2006⟩,⟨Z2833,Z6648,Z2833,Z2833⟩,Z3666⟩,⟨⟨(R u74 Z1336 74),Z5061,(R u74 Z1336 74),(R u74 Z1336 74)⟩,⟨(R u99 Z2232 99),Z5720,(R u99 Z2232 99),(R u99 Z2232 99)⟩,⟨Z3028,(R (R Z6997 u34 34) u98 98),Z3028,Z3028⟩,Z3852⟩⟩⟩,⟨⟨⟨⟨Z160,Z3877,Z160,Z160⟩,⟨Z1383,Z5093,Z1383,Z1383⟩,⟨(R u112 Z2285 112),Z5788,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3077,(R Z7087 u71 71),Z3077,Z3077⟩⟩,⟨⟨(R (R Z616 u68 68) u75 75),Z4391,(R (R Z616 u68 68) u75 75),(R (R Z616 u68 68) u75 75)⟩,⟨(R u96 Z1547 96),Z5260,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2408 48),(R Z6160 u71 71),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3262,(R (R (R Z7413 u34 34) u83 83) u98 98),Z3262,Z3262⟩⟩,⟨⟨Z900,Z4848,Z900,Z900⟩,⟨Z1818,Z5379,Z1818,Z1818⟩,⟨Z2664,Z6510,Z2664,Z2664⟩,⟨Z3501,(R (R Z7744 u34 34) u98 98),Z3501,Z3501⟩⟩,⟨⟨(R (R Z1196 u83 83) u85 85),Z4991,(R (R Z1196 u83 83) u85 85),(R (R Z1196 u83 83) u85 85)⟩,⟨(R u112 Z2064 112),Z5564,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2891,Z6708,Z2891,Z2891⟩,Z3716⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z4015,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨(R u32 Z1431 32),Z5141,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2326,Z5832,Z2326,Z2326⟩,⟨(R (R Z3131 u53 53) u57 57),(R (R (R (R Z7132 u34 34) u71 71) u98 98) u118 118),(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩,⟨⟨(R Z668 u69 69),Z4519,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u32 Z1579 32),Z5280,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2461 48),(R Z6284 u75 75),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3324,Z7514,Z3324,Z3324⟩⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z4922,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z1905,Z5427,Z1905,Z1905⟩,⟨(R u113 Z2724 113),(R (R Z6548 u34 34) u98 98),(R u113 Z2724 113),(R u113 Z2724 113)⟩,⟨Z3536,(R (R Z7763 u34 34) u98 98),Z3536,Z3536⟩⟩,⟨⟨(R u96 Z1235 96),Z5014,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R (R Z2134 u73 73) u97 97),Z5610,(R (R Z2134 u73 73) u97 97),(R (R Z2134 u73 73) u97 97)⟩,⟨Z2962,(R (R Z6814 u68 68) u83 83),Z2962,Z2962⟩,Z3764⟩⟩,⟨⟨⟨Z372,Z4195,Z372,Z372⟩,⟨(R u21 Z1477 21),Z5185,(R u21 Z1477 21),(R u21 Z1477 21)⟩,⟨Z2343,Z5872,Z2343,Z2343⟩,⟨Z3158,(R Z7309 u75 75),Z3158,Z3158⟩⟩,⟨⟨Z721,Z4635,Z721,Z721⟩,⟨(R u32 Z1631 32),Z5327,(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R u112 Z2482 112),Z6344,(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3393,Z7563,Z3393,Z3393⟩⟩,⟨⟨(R u21 Z1044 21),Z4939,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R Z1972 u98 98),Z5499,(R Z1972 u98 98),(R Z1972 u98 98)⟩,⟨(R (R Z2810 u51 51) u53 53),Z6606,(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩,Z3616⟩,⟨⟨Z1287,Z5036,Z1287,Z1287⟩,⟨Z2201,Z5684,Z2201,Z2201⟩,⟨Z2994,(R (R (R Z6922 u34 34) u75 75) u98 98),Z2994,Z2994⟩,Z3824⟩⟩,⟨⟨⟨(R u74 (R (R Z509 u66 66) u73 73) 74),Z4283,(R u74 (R (R Z509 u66 66) u73 73) 74),(R u74 (R (R Z509 u66 66) u73 73) 74)⟩,⟨Z1515,Z5217,Z1515,Z1515⟩,⟨(R u112 Z2375 112),Z6088,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨(R Z3210 u118 118),(R (R (R Z7359 u34 34) u75 75) u98 98),(R Z3210 u118 118),(R Z3210 u118 118)⟩⟩,⟨⟨(R (R Z772 u71 71) u75 75),Z4742,(R (R Z772 u71 71) u75 75),(R (R Z772 u71 71) u75 75)⟩,⟨(R u96 Z1655 96),Z5356,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R (R Z2574 u98 98) u118 118),(R (R (R Z6410 u34 34) u83 83) u98 98),(R (R Z2574 u98 98) u118 118),(R (R Z2574 u98 98) u118 118)⟩,⟨Z3447,(R (R (R Z7692 u34 34) u98 98) u118 118),Z3447,Z3447⟩⟩,⟨⟨(R (R Z1143 u85 85) u118 118),Z4958,(R (R Z1143 u85 85) u118 118),(R (R Z1143 u85 85) u118 118)⟩,⟨Z2017,Z5539,Z2017,Z2017⟩,⟨Z2837,Z6664,Z2837,Z2837⟩,Z3672⟩,⟨⟨Z1342,Z5065,Z1342,Z1342⟩,⟨(R u48 Z2247 48),Z5733,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3037,(R (R Z7053 u71 71) u75 75),Z3037,Z3037⟩,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17),Z3863,(R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17),(R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17)⟩,⟨Z1355,Z5070,Z1355,Z1355⟩,⟨(R u48 Z2255 48),Z5746,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3047,(R (R Z7061 u71 71) u75 75),Z3047,Z3047⟩⟩,⟨⟨Z522,Z4315,Z522,Z522⟩,⟨(R u32 Z1520 32),Z5225,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u112 Z2386 112),(R (R Z6120 u71 71) u83 83),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3229,(R Z7375 u75 75),Z3229,Z3229⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4763,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5362,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 (R u99 Z2613 99) 113),(R Z6428 u83 83),(R u113 (R u99 Z2613 99) 113),(R u113 (R u99 Z2613 99) 113)⟩,⟨Z3455,Z7705,Z3455,Z3455⟩⟩,⟨⟨Z1148,Z4971,Z1148,Z1148⟩,⟨(R u48 Z2035 48),Z5544,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2843,(R Z6680 u118 118),Z2843,Z2843⟩,Z3684⟩⟩,⟨⟨⟨Z262,Z3882,Z262,Z262⟩,⟨(R (R Z1410 u75 75) u83 83),Z5106,(R (R Z1410 u75 75) u83 83),(R (R Z1410 u75 75) u83 83)⟩,⟨Z2306,Z5807,Z2306,Z2306⟩,⟨Z3092,(R (R Z7099 u71 71) u83 83),Z3092,Z3092⟩⟩,⟨⟨Z634,Z4411,Z634,Z634⟩,⟨(R u96 Z1558 96),Z5265,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2429 112),(R Z6236 u75 75),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R (R Z7447 u34 34) u98 98),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z920,Z4900,Z920,Z920⟩,⟨(R u99 Z1850 99),Z5390,(R u99 Z1850 99),(R u99 Z1850 99)⟩,⟨Z2671,Z6528,Z2671,Z2671⟩,⟨Z3512,(R (R (R Z7749 u34 34) u98 98) u118 118),Z3512,Z3512⟩⟩,⟨⟨(R u32 Z1206 32),Z4996,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u112 Z2073 112),Z5576,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u113 Z2928 113),(R (R (R (R Z6738 u34 34) u68 68) u71 71) u98 98),(R u113 Z2928 113),(R u113 Z2928 113)⟩,Z3735⟩⟩,⟨⟨⟨Z309,Z4047,Z309,Z309⟩,⟨(R u96 Z1446 96),Z5146,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2331,Z5857,Z2331,Z2331⟩,⟨Z3143,(R Z7145 u71 71),Z3143,Z3143⟩⟩,⟨⟨Z680,Z4543,Z680,Z680⟩,⟨(R u96 Z1600 96),Z5302,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2471 48),Z6296,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3331,(R (R Z7525 u34 34) u98 98),Z3331,Z3331⟩⟩,⟨⟨Z998,Z4927,Z998,Z998⟩,⟨(R (R Z1922 u69 69) u97 97),Z5455,(R (R Z1922 u69 69) u97 97),(R (R Z1922 u69 69) u97 97)⟩,⟨Z2754,(R (R Z6554 u34 34) u98 98),Z2754,Z2754⟩,⟨Z3560,(R (R Z7768 u34 34) u98 98),Z3560,Z3560⟩⟩,⟨⟨(R u96 Z1244 96),Z5019,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R (R Z2158 u10 10) u34 34),Z5649,(R (R Z2158 u10 10) u34 34),(R (R Z2158 u10 10) u34 34)⟩,⟨Z2978,(R Z6835 u68 68),Z2978,Z2978⟩,Z3773⟩⟩,⟨⟨⟨(R (R Z400 u68 68) u71 71),Z4219,(R (R Z400 u68 68) u71 71),(R (R Z400 u68 68) u71 71)⟩,⟨Z1485,Z5196,Z1485,Z1485⟩,⟨Z2348,(R Z5976 u68 68),Z2348,Z2348⟩,⟨Z3175,(R (R (R (R Z7322 u34 34) u75 75) u83 83) u98 98),Z3175,Z3175⟩⟩,⟨⟨Z738,Z4687,Z738,Z738⟩,⟨(R u96 Z1644 96),Z5336,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R (R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u53 53) u57 57),(R (R Z6364 u34 34) u98 98),(R (R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u53 53) u57 57),(R (R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u53 53) u57 57)⟩,⟨Z3424,(R (R (R Z7590 u34 34) u83 83) u98 98),Z3424,Z3424⟩⟩,⟨⟨Z1095,Z4945,Z1095,Z1095⟩,⟨Z1977,Z5511,Z1977,Z1977⟩,⟨Z2818,Z6620,Z2818,Z2818⟩,Z3652⟩,⟨⟨(R (R Z1306 u73 73) u81 81),Z5053,(R (R Z1306 u73 73) u81 81),(R (R Z1306 u73 73) u81 81)⟩,⟨(R Z2211 u35 35),Z5705,(R Z2211 u35 35),(R Z2211 u35 35)⟩,⟨Z3005,(R (R (R Z6961 u34 34) u83 83) u98 98),Z3005,Z3005⟩,Z3829⟩⟩⟩,⟨⟨⟨⟨Z152,Z3869,Z152,Z152⟩,⟨Z1372,Z5077,Z1372,Z1372⟩,⟨(R u112 Z2269 112),Z5751,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3051,(R (R Z7069 u71 71) u83 83),Z3051,Z3051⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z4355,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u32 Z1530 32),Z5242,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u112 Z2390 112),(R Z6140 u71 71),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3236,(R Z7381 u75 75),Z3236,Z3236⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4779,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u99 Z1799 99),Z5367,(R u99 Z1799 99),(R u99 Z1799 99)⟩,⟨Z2646,(R Z6444 u83 83),Z2646,Z2646⟩,⟨Z3465,Z7710,Z3465,Z3465⟩⟩,⟨⟨(R u21 Z1161 21),Z4976,(R u21 Z1161 21),(R u21 Z1161 21)⟩,⟨(R u48 Z2044 48),Z5548,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2866,(R Z6688 u118 118),Z2866,Z2866⟩,Z3701⟩⟩,⟨⟨⟨Z267,Z3886,Z267,Z267⟩,⟨(R u32 Z1414 32),Z5122,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2312,Z5813,Z2312,Z2312⟩,⟨Z3104,(R Z7120 u71 71),Z3104,Z3104⟩⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z4471,(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨Z1572,Z5269,Z1572,Z1572⟩,⟨(R u112 Z2433 112),(R Z6270 u75 75),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R (R Z7451 u34 34) u98 98),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨(R Z931 u81 81),Z4907,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨Z1873,Z5404,Z1873,Z1873⟩,⟨Z2675,(R (R Z6539 u34 34) u98 98),Z2675,Z2675⟩,⟨Z3521,(R (R Z7753 u34 34) u98 98),Z3521,Z3521⟩⟩,⟨⟨(R u32 Z1215 32),Z5001,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2084,Z5581,Z2084,Z2084⟩,⟨(R u113 Z2936 113),(R Z6782 u68 68),(R u113 Z2936 113),(R u113 Z2936 113)⟩,Z3756⟩⟩,⟨⟨⟨(R (R Z322 u3 3) u5 5),Z4135,(R (R Z322 u3 3) u5 5),(R (R Z322 u3 3) u5 5)⟩,⟨(R u96 Z1456 96),Z5160,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2336,Z5862,Z2336,Z2336⟩,⟨Z3151,(R Z7169 u71 71),Z3151,Z3151⟩⟩,⟨⟨(R Z697 u10 10),Z4571,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨(R u96 Z1604 96),Z5306,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2475 112),(R (R Z6310 u34 34) u98 98),(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3339,(R (R Z7529 u34 34) u98 98),Z3339,Z3339⟩⟩,⟨⟨Z1028,Z4931,Z1028,Z1028⟩,⟨Z1944,Z5467,Z1944,Z1944⟩,⟨(R (R Z2759 u50 50) u53 53),(R (R Z6564 u34 34) u98 98),(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩,⟨Z3572,Z7821,Z3572,Z3572⟩⟩,⟨⟨Z1255,Z5029,Z1255,Z1255⟩,⟨Z2168,Z5665,Z2168,Z2168⟩,⟨Z2986,(R (R (R Z6844 u34 34) u68 68) u98 98),Z2986,Z2986⟩,Z3810⟩⟩,⟨⟨⟨(R Z405 u68 68),Z4235,(R Z405 u68 68),(R Z405 u68 68)⟩,⟨Z1499,Z5201,Z1499,Z1499⟩,⟨(R u48 Z2352 48),(R (R Z6012 u68 68) u118 118),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3182,(R Z7345 u75 75),Z3182,Z3182⟩⟩,⟨⟨Z742,Z4707,Z742,Z742⟩,⟨(R u96 Z1648 96),Z5342,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u113 Z2511 113),(R Z6384 u118 118),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3434,(R (R (R Z7594 u34 34) u83 83) u98 98),Z3434,Z3434⟩⟩,⟨⟨(R u21 Z1104 21),Z4949,(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨(R Z1998 u35 35),Z5528,(R Z1998 u35 35),(R Z1998 u35 35)⟩,⟨Z2828,(R Z6636 u118 118),Z2828,Z2828⟩,Z3660⟩,⟨⟨(R Z1328 u10 10),Z5058,(R Z1328 u10 10),(R Z1328 u10 10)⟩,⟨(R u99 Z2223 99),Z5711,(R u99 Z2223 99),(R u99 Z2223 99)⟩,⟨(R (R Z3020 u51 51) u57 57),(R (R Z6993 u34 34) u98 98),(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩,Z3842⟩⟩⟩,⟨⟨⟨⟨Z157,Z3873,Z157,Z157⟩,⟨Z1378,Z5087,Z1378,Z1378⟩,⟨(R u112 Z2279 112),Z5779,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3056,(R Z7081 u71 71),Z3056,Z3056⟩⟩,⟨⟨(R Z588 u10 10),Z4379,(R Z588 u10 10),(R Z588 u10 10)⟩,⟨(R u32 Z1534 32),Z5257,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2404 48),(R (R Z6152 u71 71) u118 118),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3258,Z7403,Z3258,Z3258⟩⟩,⟨⟨Z883,Z4805,Z883,Z883⟩,⟨(R u99 (R u67 Z1809 67) 99),Z5375,(R u99 (R u67 Z1809 67) 99),(R u99 (R u67 Z1809 67) 99)⟩,⟨(R (R Z2650 u50 50) u51 51),(R (R Z6496 u34 34) u98 98),(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,⟨Z3495,(R (R Z7741 u34 34) u98 98),Z3495,Z3495⟩⟩,⟨⟨Z1167,Z4981,Z1167,Z1167⟩,⟨(R u48 Z2050 48),Z5558,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R Z2887 u118 118),Z6700,(R Z2887 u118 118),(R Z2887 u118 118)⟩,Z3708⟩⟩,⟨⟨⟨Z289,Z3995,Z289,Z289⟩,⟨(R u32 Z1425 32),Z5138,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2316,Z5819,Z2316,Z2316⟩,⟨Z3115,(R (R (R Z7129 u34 34) u71 71) u98 98),Z3115,Z3115⟩⟩,⟨⟨Z660,Z4499,Z660,Z660⟩,⟨(R u32 Z1576 32),Z5274,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2437 112),(R Z6278 u75 75),(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3321,(R Z7493 u83 83),Z3321,Z3321⟩⟩,⟨⟨Z941,Z4913,Z941,Z941⟩,⟨(R (R Z1897 u5 5) u53 53),Z5416,(R (R Z1897 u5 5) u53 53),(R (R Z1897 u5 5) u53 53)⟩,⟨Z2680,(R (R Z6543 u34 34) u98 98),Z2680,Z2680⟩,⟨Z3530,(R (R (R Z7760 u34 34) u98 98) u118 118),Z3530,Z3530⟩⟩,⟨⟨(R u32 Z1221 32),Z5007,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2110,Z5588,Z2110,Z2110⟩,⟨Z2946,(R (R (R (R Z6808 u34 34) u68 68) u83 83) u98 98),Z2946,Z2946⟩,Z3761⟩⟩,⟨⟨⟨Z354,Z4171,Z354,Z354⟩,⟨Z1472,Z5178,Z1472,Z1472⟩,⟨Z2340,Z5869,Z2340,Z2340⟩,⟨Z3155,(R Z7303 u75 75),Z3155,Z3155⟩⟩,⟨⟨Z706,Z4607,Z706,Z706⟩,⟨(R u96 Z1608 96),Z5313,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2479 112),(R Z6332 u118 118),(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3384,Z7544,Z3384,Z3384⟩⟩,⟨⟨(R (R Z1039 u68 68) u83 83),Z4935,(R (R Z1039 u68 68) u83 83),(R (R Z1039 u68 68) u83 83)⟩,⟨Z1954,Z5484,Z1954,Z1954⟩,⟨Z2797,(R (R Z6568 u34 34) u98 98),Z2797,Z2797⟩,Z3613⟩,⟨⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z5033,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨(R Z2183 u98 98),Z5669,(R Z2183 u98 98),(R Z2183 u98 98)⟩,⟨Z2991,(R Z6863 u68 68),Z2991,Z2991⟩,Z3820⟩⟩,⟨⟨⟨(R u74 Z504 74),Z4251,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨Z1511,Z5211,Z1511,Z1511⟩,⟨(R u48 Z2362 48),(R (R Z6062 u34 34) u98 98),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨(R Z3206 u118 118),(R (R (R Z7356 u34 34) u75 75) u98 98),(R Z3206 u118 118),(R Z3206 u118 118)⟩⟩,⟨⟨Z749,Z4723,Z749,Z749⟩,⟨(R u96 Z1652 96),Z5347,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u113 Z2550 113),(R Z6405 u83 83),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3443,(R (R Z7689 u34 34) u98 98),Z3443,Z3443⟩⟩,⟨⟨Z1133,Z4955,Z1133,Z1133⟩,⟨(R u99 Z2009 99),Z5536,(R u99 Z2009 99),(R u99 Z2009 99)⟩,⟨Z2834,Z6652,Z2834,Z2834⟩,Z3668⟩,⟨⟨Z1338,Z5062,Z1338,Z1338⟩,⟨(R Z2238 u75 75),Z5727,(R Z2238 u75 75),(R Z2238 u75 75)⟩,⟨Z3031,(R (R Z6998 u34 34) u98 98),Z3031,Z3031⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨Z161,Z3878,Z161,Z161⟩,⟨Z1390,Z5097,Z1390,Z1390⟩,⟨(R u112 Z2286 112),Z5792,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3078,(R Z7091 u71 71),Z3078,Z3078⟩⟩,⟨⟨Z618,Z4395,Z618,Z618⟩,⟨(R u96 Z1548 96),Z5261,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2409 48),(R Z6162 u71 71),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3264,(R Z7421 u83 83),Z3264,Z3264⟩⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z4854,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨Z1837,Z5380,Z1837,Z1837⟩,⟨Z2665,Z6512,Z2665,Z2665⟩,⟨Z3503,(R (R Z7745 u34 34) u98 98),Z3503,Z3503⟩⟩,⟨⟨(R (R (R Z1197 u71 71) u83 83) u85 85),Z4992,(R (R (R Z1197 u71 71) u83 83) u85 85),(R (R (R Z1197 u71 71) u83 83) u85 85)⟩,⟨(R u112 Z2065 112),Z5565,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R Z2892 u118 118),Z6710,(R Z2892 u118 118),(R Z2892 u118 118)⟩,Z3719⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z4019,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,⟨(R u32 Z1432 32),Z5142,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2327,Z5833,Z2327,Z2327⟩,⟨Z3133,(R (R (R Z7133 u34 34) u71 71) u98 98),Z3133,Z3133⟩⟩,⟨⟨(R (R Z669 u69 69) u73 73),Z4523,(R (R Z669 u69 69) u73 73),(R (R Z669 u69 69) u73 73)⟩,⟨(R u32 Z1580 32),Z5284,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2462 48),(R Z6288 u75 75),(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3325,Z7520,Z3325,Z3325⟩⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z4923,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z1911,Z5429,Z1911,Z1911⟩,⟨(R (R Z2731 u85 85) u118 118),(R (R (R Z6549 u34 34) u98 98) u118 118),(R (R Z2731 u85 85) u118 118),(R (R Z2731 u85 85) u118 118)⟩,⟨Z3542,(R (R Z7764 u34 34) u98 98),Z3542,Z3542⟩⟩,⟨⟨(R u96 Z1236 96),Z5015,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R (R Z2135 u73 73) u97 97),Z5611,(R (R Z2135 u73 73) u97 97),(R (R Z2135 u73 73) u97 97)⟩,⟨Z2965,(R (R Z6817 u68 68) u83 83),Z2965,Z2965⟩,Z3765⟩⟩,⟨⟨⟨Z377,Z4199,Z377,Z377⟩,⟨(R u21 Z1480 21),Z5186,(R u21 Z1480 21),(R u21 Z1480 21)⟩,⟨Z2344,(R Z5883 u71 71),Z2344,Z2344⟩,⟨Z3163,(R (R (R Z7310 u34 34) u75 75) u98 98),Z3163,Z3163⟩⟩,⟨⟨Z724,Z4643,Z724,Z724⟩,⟨(R u32 Z1633 32),Z5328,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u112 Z2483 112),Z6346,(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3394,Z7566,Z3394,Z3394⟩⟩,⟨⟨(R (R u21 (R Z1064 u17 17) 21) u53 53),Z4940,(R (R u21 (R Z1064 u17 17) 21) u53 53),(R (R u21 (R Z1064 u17 17) 21) u53 53)⟩,⟨(R (R Z1973 u98 98) u118 118),Z5501,(R (R Z1973 u98 98) u118 118),(R (R Z1973 u98 98) u118 118)⟩,⟨(R (R Z2813 u51 51) u53 53),Z6608,(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩,Z3617⟩,⟨⟨Z1293,Z5042,Z1293,Z1293⟩,⟨Z2202,Z5692,Z2202,Z2202⟩,⟨Z2995,(R (R Z6936 u34 34) u98 98),Z2995,Z2995⟩,Z3825⟩⟩,⟨⟨⟨(R u74 (R (R Z510 u66 66) u73 73) 74),Z4295,(R u74 (R (R Z510 u66 66) u73 73) 74),(R u74 (R (R Z510 u66 66) u73 73) 74)⟩,⟨(R Z1516 u85 85),Z5220,(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨(R u112 Z2376 112),Z6094,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3211,(R (R (R Z7360 u34 34) u75 75) u98 98),Z3211,Z3211⟩⟩,⟨⟨(R Z773 u75 75),Z4751,(R Z773 u75 75),(R Z773 u75 75)⟩,⟨(R u96 Z1656 96),Z5357,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u113 Z2602 113),(R (R (R Z6411 u34 34) u83 83) u98 98),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3449,(R (R Z7693 u34 34) u98 98),Z3449,Z3449⟩⟩,⟨⟨(R (R Z1144 u85 85) u118 118),Z4966,(R (R Z1144 u85 85) u118 118),(R (R Z1144 u85 85) u118 118)⟩,⟨(R u99 Z2020 99),Z5540,(R u99 Z2020 99),(R u99 Z2020 99)⟩,⟨Z2838,Z6668,Z2838,Z2838⟩,Z3675⟩,⟨⟨(R u74 Z1343 74),Z5066,(R u74 Z1343 74),(R u74 Z1343 74)⟩,⟨(R u48 Z2248 48),Z5738,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3042,(R (R Z7054 u71 71) u75 75),Z3042,Z3042⟩,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z36 1),Z3864,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1360,Z5071,Z1360,Z1360⟩,⟨(R u48 Z2259 48),Z5747,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3048,(R (R Z7062 u71 71) u75 75),Z3048,Z3048⟩⟩,⟨⟨Z531,Z4331,Z531,Z531⟩,⟨(R u32 Z1521 32),Z5230,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u112 Z2387 112),(R Z6128 u71 71),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3233,(R Z7376 u75 75),Z3233,Z3233⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4769,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u99 Z1796 99),Z5363,(R u99 Z1796 99),(R u99 Z1796 99)⟩,⟨(R u113 (R u99 Z2615 99) 113),(R (R Z6432 u83 83) u118 118),(R u113 (R u99 Z2615 99) 113),(R u113 (R u99 Z2615 99) 113)⟩,⟨Z3456,Z7706,Z3456,Z3456⟩⟩,⟨⟨(R u21 Z1149 21),Z4972,(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨(R u48 Z2038 48),Z5545,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2852,(R Z6682 u118 118),Z2852,Z2852⟩,Z3686⟩⟩,⟨⟨⟨Z263,Z3883,Z263,Z263⟩,⟨(R (R Z1411 u75 75) u83 83),Z5107,(R (R Z1411 u75 75) u83 83),(R (R Z1411 u75 75) u83 83)⟩,⟨Z2308,Z5809,Z2308,Z2308⟩,⟨Z3099,(R (R Z7105 u71 71) u83 83),Z3099,Z3099⟩⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z4415,(R (R Z639 u5 5) u9 9),(R (R Z639 u5 5) u9 9)⟩,⟨(R u96 Z1559 96),Z5266,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2430 112),(R (R Z6244 u75 75) u83 83),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R (R (R Z7448 u34 34) u98 98) u118 118),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z924,Z4903,Z924,Z924⟩,⟨(R u99 Z1852 99),Z5394,(R u99 Z1852 99),(R u99 Z1852 99)⟩,⟨Z2672,Z6532,Z2672,Z2672⟩,⟨Z3515,(R (R Z7750 u34 34) u98 98),Z3515,Z3515⟩⟩,⟨⟨(R u32 Z1209 32),Z4997,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u112 Z2074 112),Z5577,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R u113 Z2930 113),(R (R Z6741 u68 68) u71 71),(R u113 Z2930 113),(R u113 Z2930 113)⟩,Z3737⟩⟩,⟨⟨⟨Z310,Z4067,Z310,Z310⟩,⟨(R u96 Z1450 96),Z5147,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2332,Z5859,Z2332,Z2332⟩,⟨Z3145,(R (R Z7153 u71 71) u118 118),Z3145,Z3145⟩⟩,⟨⟨(R Z692 u10 10),Z4547,(R Z692 u10 10),(R Z692 u10 10)⟩,⟨(R u96 Z1601 96),Z5303,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2472 112),(R Z6297 u83 83),(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3333,(R (R (R Z7526 u34 34) u98 98) u118 118),Z3333,Z3333⟩⟩,⟨⟨Z999,Z4928,Z999,Z999⟩,⟨(R (R Z1923 u69 69) u97 97),Z5459,(R (R Z1923 u69 69) u97 97),(R (R Z1923 u69 69) u97 97)⟩,⟨(R (R Z2755 u50 50) u53 53),(R (R Z6556 u34 34) u98 98),(R (R Z2755 u50 50) u53 53),(R (R Z2755 u50 50) u53 53)⟩,⟨Z3561,Z7802,Z3561,Z3561⟩⟩,⟨⟨(R u96 Z1245 96),Z5020,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R Z2159 u10 10),Z5653,(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨Z2979,(R (R (R Z6840 u34 34) u68 68) u98 98),Z2979,Z2979⟩,Z3774⟩⟩,⟨⟨⟨(R (R Z401 u68 68) u71 71),Z4223,(R (R Z401 u68 68) u71 71),(R (R Z401 u68 68) u71 71)⟩,⟨(R u21 Z1486 21),Z5197,(R u21 Z1486 21),(R u21 Z1486 21)⟩,⟨(R u48 Z2349 48),(R (R Z5980 u68 68) u83 83),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3176,(R (R Z7324 u75 75) u83 83),Z3176,Z3176⟩⟩,⟨⟨Z739,Z4695,Z739,Z739⟩,⟨(R u96 Z1645 96),Z5337,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u113 Z2506 113),Z6372,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3427,(R (R (R Z7591 u34 34) u83 83) u98 98),Z3427,Z3427⟩⟩,⟨⟨(R u21 Z1099 21),Z4946,(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨Z1987,Z5521,Z1987,Z1987⟩,⟨Z2821,Z6624,Z2821,Z2821⟩,Z3653⟩,⟨⟨Z1307,Z5055,Z1307,Z1307⟩,⟨Z2212,Z5706,Z2212,Z2212⟩,⟨Z3006,(R Z6969 u83 83),Z3006,Z3006⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨Z153,Z3870,Z153,Z153⟩,⟨Z1374,Z5078,Z1374,Z1374⟩,⟨(R u112 Z2273 112),Z5771,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3052,(R Z7071 u71 71),Z3052,Z3052⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z4363,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u32 Z1531 32),Z5247,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2401,(R Z6144 u71 71),Z2401,Z2401⟩,⟨Z3248,(R Z7382 u75 75),Z3248,Z3248⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4784,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u99 (R u67 Z1800 67) 99),Z5368,(R u99 (R u67 Z1800 67) 99),(R u99 (R u67 Z1800 67) 99)⟩,⟨Z2647,(R Z6446 u83 83),Z2647,Z2647⟩,⟨Z3467,Z7712,Z3467,Z3467⟩⟩,⟨⟨(R u21 Z1162 21),Z4977,(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨(R u48 Z2045 48),Z5549,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2872,Z6692,Z2872,Z2872⟩,Z3703⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3975,(R Z270 u5 5),(R Z270 u5 5)⟩,⟨(R u32 Z1418 32),Z5127,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2313,Z5814,Z2313,Z2313⟩,⟨Z3105,(R Z7121 u71 71),Z3105,Z3105⟩⟩,⟨⟨Z647,Z4483,Z647,Z647⟩,⟨(R u32 Z1573 32),Z5270,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2434 112),(R Z6272 u75 75),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3317,(R (R Z7452 u34 34) u98 98),Z3317,Z3317⟩⟩,⟨⟨(R (R Z932 u66 66) u81 81),Z4910,(R (R Z932 u66 66) u81 81),(R (R Z932 u66 66) u81 81)⟩,⟨(R Z1892 u53 53),Z5405,(R Z1892 u53 53),(R Z1892 u53 53)⟩,⟨Z2676,(R (R Z6540 u34 34) u98 98),Z2676,Z2676⟩,⟨Z3522,(R (R Z7757 u34 34) u98 98),Z3522,Z3522⟩⟩,⟨⟨(R u32 Z1216 32),Z5002,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R (R Z2107 u9 9) u57 57),Z5582,(R (R Z2107 u9 9) u57 57),(R (R Z2107 u9 9) u57 57)⟩,⟨(R u113 Z2937 113),(R (R (R Z6783 u34 34) u68 68) u98 98),(R u113 Z2937 113),(R u113 Z2937 113)⟩,Z3758⟩⟩,⟨⟨⟨(R (R Z323 u3 3) u5 5),Z4143,(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,⟨(R u96 Z1457 96),Z5164,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2337,Z5863,Z2337,Z2337⟩,⟨Z3152,(R (R Z7294 u75 75) u83 83),Z3152,Z3152⟩⟩,⟨⟨(R u74 Z702 74),Z4575,(R u74 Z702 74),(R u74 Z702 74)⟩,⟨(R u96 Z1605 96),Z5308,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2476 112),Z6320,(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3341,(R (R Z7530 u34 34) u98 98),Z3341,Z3341⟩⟩,⟨⟨(R (R Z1036 u68 68) u83 83),Z4932,(R (R Z1036 u68 68) u83 83),(R (R Z1036 u68 68) u83 83)⟩,⟨(R Z1945 u34 34),Z5470,(R Z1945 u34 34),(R Z1945 u34 34)⟩,⟨Z2787,(R (R Z6565 u34 34) u98 98),Z2787,Z2787⟩,Z3589⟩,⟨⟨(R (R Z1275 u9 9) u17 17),Z5030,(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,⟨(R u74 Z2169 74),Z5666,(R u74 Z2169 74),(R u74 Z2169 74)⟩,⟨Z2988,(R (R (R Z6845 u34 34) u68 68) u98 98),Z2988,Z2988⟩,Z3811⟩⟩,⟨⟨⟨(R u74 Z497 74),Z4239,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨Z1502,Z5202,Z1502,Z1502⟩,⟨(R u48 Z2359 48),(R Z6026 u68 68),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3184,(R Z7346 u75 75),Z3184,Z3184⟩⟩,⟨⟨Z743,Z4711,Z743,Z743⟩,⟨(R u96 Z1649 96),Z5344,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u113 Z2512 113),Z6388,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3436,(R (R (R Z7595 u34 34) u83 83) u98 98),Z3436,Z3436⟩⟩,⟨⟨(R u21 Z1105 21),Z4950,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R Z2002 u35 35),Z5529,(R Z2002 u35 35),(R Z2002 u35 35)⟩,⟨Z2830,Z6640,Z2830,Z2830⟩,Z3663⟩,⟨⟨(R Z1333 u10 10),Z5059,(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨(R u99 Z2226 99),Z5712,(R u99 Z2226 99),(R u99 Z2226 99)⟩,⟨(R (R Z3023 u51 51) u57 57),(R (R Z6994 u34 34) u98 98),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩,Z3847⟩⟩⟩,⟨⟨⟨⟨Z158,Z3874,Z158,Z158⟩,⟨Z1379,Z5091,Z1379,Z1379⟩,⟨(R u112 Z2280 112),Z5785,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3073,(R (R Z7082 u71 71) u83 83),Z3073,Z3073⟩⟩,⟨⟨Z590,Z4383,Z590,Z590⟩,⟨(R u32 Z1535 32),Z5258,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2405 48),(R Z6156 u71 71),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3260,Z7404,Z3260,Z3260⟩⟩,⟨⟨Z895,Z4817,Z895,Z895⟩,⟨(R u99 (R u67 Z1811 67) 99),Z5376,(R u99 (R u67 Z1811 67) 99),(R u99 (R u67 Z1811 67) 99)⟩,⟨(R (R Z2652 u50 50) u51 51),Z6504,(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,⟨Z3498,(R (R Z7742 u34 34) u98 98),Z3498,Z3498⟩⟩,⟨⟨Z1173,Z4983,Z1173,Z1173⟩,⟨(R u112 Z2058 112),Z5562,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R Z2888 u118 118),Z6704,(R Z2888 u118 118),(R Z2888 u118 118)⟩,Z3710⟩⟩,⟨⟨⟨Z293,Z4003,Z293,Z293⟩,⟨(R u32 Z1426 32),Z5139,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2318,Z5828,Z2318,Z2318⟩,⟨Z3121,(R (R (R Z7130 u34 34) u71 71) u98 98),Z3121,Z3121⟩⟩,⟨⟨(R (R Z665 u69 69) u73 73),Z4503,(R (R Z665 u69 69) u73 73),(R (R Z665 u69 69) u73 73)⟩,⟨(R u32 Z1577 32),Z5275,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2457 48),(R Z6280 u75 75),(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3322,(R Z7497 u83 83),Z3322,Z3322⟩⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z4916,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨Z1899,Z5422,Z1899,Z1899⟩,⟨(R u113 Z2718 113),(R (R Z6544 u34 34) u98 98),(R u113 Z2718 113),(R u113 Z2718 113)⟩,⟨Z3531,(R (R (R Z7761 u34 34) u98 98) u118 118),Z3531,Z3531⟩⟩,⟨⟨(R u96 Z1229 96),Z5012,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R (R Z2131 u73 73) u97 97),Z5597,(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,⟨Z2958,(R (R Z6811 u68 68) u83 83),Z2958,Z2958⟩,Z3762⟩⟩,⟨⟨⟨Z359,Z4179,Z359,Z359⟩,⟨(R u21 Z1474 21),Z5183,(R u21 Z1474 21),(R u21 Z1474 21)⟩,⟨Z2341,Z5870,Z2341,Z2341⟩,⟨Z3156,(R Z7305 u75 75),Z3156,Z3156⟩⟩,⟨⟨(R u74 Z714 74),Z4619,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨(R u32 Z1628 32),Z5317,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2480 112),Z6336,(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3385,Z7545,Z3385,Z3385⟩⟩,⟨⟨(R (R Z1040 u68 68) u83 83),Z4936,(R (R Z1040 u68 68) u83 83),(R (R Z1040 u68 68) u83 83)⟩,⟨Z1959,Z5486,Z1959,Z1959⟩,⟨Z2807,Z6602,Z2807,Z2807⟩,Z3614⟩,⟨⟨Z1281,Z5034,Z1281,Z1281⟩,⟨Z2189,Z5671,Z2189,Z2189⟩,⟨Z2992,(R (R Z6864 u68 68) u118 118),Z2992,Z2992⟩,Z3821⟩⟩,⟨⟨⟨(R u74 (R (R Z506 u66 66) u73 73) 74),Z4255,(R u74 (R (R Z506 u66 66) u73 73) 74),(R u74 (R (R Z506 u66 66) u73 73) 74)⟩,⟨(R Z1513 u85 85),Z5212,(R Z1513 u85 85),(R Z1513 u85 85)⟩,⟨(R u48 Z2363 48),(R (R Z6064 u34 34) u98 98),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3207,(R (R (R (R Z7357 u34 34) u75 75) u98 98) u118 118),Z3207,Z3207⟩⟩,⟨⟨Z766,Z4731,Z766,Z766⟩,⟨(R u96 Z1653 96),Z5353,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u113 Z2552 113),(R Z6408 u83 83),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3445,(R (R Z7690 u34 34) u98 98),Z3445,Z3445⟩⟩,⟨⟨Z1138,Z4956,Z1138,Z1138⟩,⟨(R u99 Z2014 99),Z5537,(R u99 Z2014 99),(R u99 Z2014 99)⟩,⟨Z2835,(R Z6656 u118 118),Z2835,Z2835⟩,Z3670⟩,⟨⟨(R u74 Z1339 74),Z5063,(R u74 Z1339 74),(R u74 Z1339 74)⟩,⟨Z2242,Z5728,Z2242,Z2242⟩,⟨Z3032,(R (R Z6999 u34 34) u98 98),Z3032,Z3032⟩,Z3855⟩⟩⟩,⟨⟨⟨⟨(R Z164 u3 3),Z3879,(R Z164 u3 3),(R Z164 u3 3)⟩,⟨(R (R Z1407 u75 75) u83 83),Z5100,(R (R Z1407 u75 75) u83 83),(R (R Z1407 u75 75) u83 83)⟩,⟨(R u112 Z2287 112),Z5798,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3080,(R Z7094 u71 71),Z3080,Z3080⟩⟩,⟨⟨Z621,Z4399,Z621,Z621⟩,⟨(R u96 Z1549 96),Z5262,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2410 48),(R Z6164 u71 71),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R (R Z7434 u34 34) u98 98),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R (R Z906 u17 17) u50 50),Z4858,(R (R Z906 u17 17) u50 50),(R (R Z906 u17 17) u50 50)⟩,⟨(R (R Z1839 u34 34) u35 35),Z5381,(R (R Z1839 u34 34) u35 35),(R (R Z1839 u34 34) u35 35)⟩,⟨Z2666,(R Z6516 u118 118),Z2666,Z2666⟩,⟨Z3505,(R (R Z7746 u34 34) u98 98),Z3505,Z3505⟩⟩,⟨⟨(R (R Z1198 u71 71) u85 85),Z4993,(R (R Z1198 u71 71) u85 85),(R (R Z1198 u71 71) u85 85)⟩,⟨(R u112 Z2067 112),Z5571,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u113 Z2921 113),Z6712,(R u113 Z2921 113),(R u113 Z2921 113)⟩,Z3721⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z4031,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨(R u96 Z1440 96),Z5143,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2328,Z5834,Z2328,Z2328⟩,⟨Z3134,(R (R (R Z7134 u34 34) u71 71) u98 98),Z3134,Z3134⟩⟩,⟨⟨(R (R Z670 u69 69) u73 73),Z4527,(R (R Z670 u69 69) u73 73),(R (R Z670 u69 69) u73 73)⟩,⟨(R u32 Z1581 32),Z5287,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2463 48),(R Z6290 u75 75),(R u48 Z2463 48),(R u48 Z2463 48)⟩,⟨Z3326,Z7521,Z3326,Z3326⟩⟩,⟨⟨Z989,Z4924,Z989,Z989⟩,⟨(R Z1918 u97 97),Z5430,(R Z1918 u97 97),(R Z1918 u97 97)⟩,⟨Z2748,(R (R (R Z6550 u34 34) u98 98) u118 118),Z2748,Z2748⟩,⟨Z3555,(R (R Z7765 u34 34) u98 98),Z3555,Z3555⟩⟩,⟨⟨(R u96 Z1238 96),Z5016,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2136,Z5612,Z2136,Z2136⟩,⟨(R (R Z2968 u50 50) u57 57),(R (R (R Z6829 u34 34) u68 68) u98 98),(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩,Z3767⟩⟩,⟨⟨⟨Z378,Z4203,Z378,Z378⟩,⟨Z1482,Z5189,Z1482,Z1482⟩,⟨Z2345,Z5930,Z2345,Z2345⟩,⟨Z3165,(R Z7312 u75 75),Z3165,Z3165⟩⟩,⟨⟨Z735,Z4647,Z735,Z735⟩,⟨(R u32 Z1636 32),Z5330,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 Z2484 112),Z6348,(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3395,(R (R (R Z7578 u34 34) u83 83) u98 98),Z3395,Z3395⟩⟩,⟨⟨(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53),Z4941,(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53)⟩,⟨(R Z1974 u118 118),Z5504,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨Z2815,(R Z6610 u118 118),Z2815,Z2815⟩,Z3618⟩,⟨⟨(R (R Z1301 u73 73) u81 81),Z5044,(R (R Z1301 u73 73) u81 81),(R (R Z1301 u73 73) u81 81)⟩,⟨Z2205,Z5697,Z2205,Z2205⟩,⟨Z2997,(R (R Z6949 u34 34) u98 98),Z2997,Z2997⟩,Z3826⟩⟩,⟨⟨⟨(R u74 (R Z511 u66 66) 74),Z4299,(R u74 (R Z511 u66 66) 74),(R u74 (R Z511 u66 66) 74)⟩,⟨(R Z1517 u85 85),Z5221,(R Z1517 u85 85),(R Z1517 u85 85)⟩,⟨(R u112 Z2377 112),Z6096,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3222,(R (R (R Z7361 u34 34) u75 75) u98 98),Z3222,Z3222⟩⟩,⟨⟨(R Z774 u71 71),Z4754,(R Z774 u71 71),(R Z774 u71 71)⟩,⟨(R u96 Z1657 96),Z5358,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u113 Z2603 113),(R (R (R Z6412 u34 34) u83 83) u98 98),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3451,(R (R Z7694 u34 34) u98 98),Z3451,Z3451⟩⟩,⟨⟨(R (R Z1145 u85 85) u118 118),Z4967,(R (R Z1145 u85 85) u118 118),(R (R Z1145 u85 85) u118 118)⟩,⟨(R Z2027 u71 71),Z5541,(R Z2027 u71 71),(R Z2027 u71 71)⟩,⟨Z2839,Z6670,Z2839,Z2839⟩,Z3677⟩,⟨⟨(R u74 Z1347 74),Z5067,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨(R u48 Z2249 48),Z5743,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3043,(R (R (R Z7055 u71 71) u75 75) u83 83),Z3043,Z3043⟩,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z38 1),Z3866,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1363,Z5072,Z1363,Z1363⟩,⟨(R u48 Z2260 48),Z5748,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3049,(R (R Z7065 u71 71) u75 75),Z3049,Z3049⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z4339,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨(R u32 Z1522 32),Z5236,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u112 Z2388 112),(R (R (R Z6130 u34 34) u71 71) u98 98),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3234,(R Z7377 u75 75),Z3234,Z3234⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4773,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u99 Z1797 99),Z5365,(R u99 Z1797 99),(R u99 Z1797 99)⟩,⟨Z2628,(R Z6436 u83 83),Z2628,Z2628⟩,⟨Z3460,(R Z7707 u118 118),Z3460,Z3460⟩⟩,⟨⟨(R u21 Z1159 21),Z4973,(R u21 Z1159 21),(R u21 Z1159 21)⟩,⟨(R u48 Z2039 48),Z5546,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2864,(R Z6684 u118 118),Z2864,Z2864⟩,Z3688⟩⟩,⟨⟨⟨Z264,Z3884,Z264,Z264⟩,⟨(R (R Z1412 u75 75) u83 83),Z5110,(R (R Z1412 u75 75) u83 83),(R (R Z1412 u75 75) u83 83)⟩,⟨Z2310,Z5811,Z2310,Z2310⟩,⟨Z3101,(R (R Z7106 u71 71) u83 83),Z3101,Z3101⟩⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z4419,(R (R Z640 u5 5) u9 9),(R (R Z640 u5 5) u9 9)⟩,⟨(R u96 Z1560 96),Z5267,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2431 112),(R (R (R Z6254 u34 34) u75 75) u98 98),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R (R Z7449 u34 34) u98 98),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z927,Z4904,Z927,Z927⟩,⟨(R (R Z1870 u68 68) u98 98),Z5397,(R (R Z1870 u68 68) u98 98),(R (R Z1870 u68 68) u98 98)⟩,⟨Z2673,(R (R Z6537 u34 34) u98 98),Z2673,Z2673⟩,⟨Z3517,(R (R Z7751 u34 34) u98 98),Z3517,Z3517⟩⟩,⟨⟨(R u32 Z1210 32),Z4999,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u112 Z2076 112),Z5579,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u113 Z2933 113),(R (R Z6742 u68 68) u71 71),(R u113 Z2933 113),(R u113 Z2933 113)⟩,Z3739⟩⟩,⟨⟨⟨Z320,Z4107,Z320,Z320⟩,⟨(R u96 Z1451 96),Z5152,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2334,Z5860,Z2334,Z2334⟩,⟨Z3147,(R Z7154 u71 71),Z3147,Z3147⟩⟩,⟨⟨(R Z693 u10 10),Z4551,(R Z693 u10 10),(R Z693 u10 10)⟩,⟨(R u96 Z1602 96),Z5304,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2473 112),(R Z6300 u83 83),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3335,(R (R Z7527 u34 34) u98 98),Z3335,Z3335⟩⟩,⟨⟨Z1005,Z4929,Z1005,Z1005⟩,⟨Z1924,Z5463,Z1924,Z1924⟩,⟨(R (R Z2756 u50 50) u53 53),(R (R Z6558 u34 34) u98 98),(R (R Z2756 u50 50) u53 53),(R (R Z2756 u50 50) u53 53)⟩,⟨Z3564,Z7813,Z3564,Z3564⟩⟩,⟨⟨(R u96 Z1247 96),Z5021,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R (R Z2162 u10 10) u34 34),Z5658,(R (R Z2162 u10 10) u34 34),(R (R Z2162 u10 10) u34 34)⟩,⟨Z2984,(R (R (R Z6841 u34 34) u68 68) u98 98),Z2984,Z2984⟩,Z3794⟩⟩,⟨⟨⟨(R Z403 u71 71),Z4227,(R Z403 u71 71),(R Z403 u71 71)⟩,⟨Z1489,Z5198,Z1489,Z1489⟩,⟨(R u48 Z2350 48),(R (R (R Z5990 u34 34) u68 68) u98 98),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3180,(R (R Z7328 u75 75) u83 83),Z3180,Z3180⟩⟩,⟨⟨Z740,Z4699,Z740,Z740⟩,⟨(R u96 Z1646 96),Z5339,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u113 Z2507 113),Z6376,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3428,(R (R (R (R Z7592 u34 34) u83 83) u98 98) u118 118),Z3428,Z3428⟩⟩,⟨⟨(R u21 Z1101 21),Z4947,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨Z1992,Z5524,Z1992,Z1992⟩,⟨Z2822,Z6628,Z2822,Z2822⟩,Z3656⟩,⟨⟨Z1311,Z5056,Z1311,Z1311⟩,⟨(R u99 Z2217 99),Z5707,(R u99 Z2217 99),(R u99 Z2217 99)⟩,⟨Z3009,(R (R Z6982 u34 34) u98 98),Z3009,Z3009⟩,Z3831⟩⟩⟩,⟨⟨⟨⟨Z154,Z3871,Z154,Z154⟩,⟨Z1375,Z5080,Z1375,Z1375⟩,⟨(R u112 Z2274 112),Z5775,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3054,(R (R (R Z7072 u34 34) u71 71) u98 98),Z3054,Z3054⟩⟩,⟨⟨Z565,Z4367,Z565,Z565⟩,⟨(R u32 Z1532 32),Z5252,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2402 48),(R Z6148 u71 71),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3252,Z7400,Z3252,Z3252⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4799,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u99 (R u67 Z1801 67) 99),Z5373,(R u99 (R u67 Z1801 67) 99),(R u99 (R u67 Z1801 67) 99)⟩,⟨Z2648,(R Z6448 u83 83),Z2648,Z2648⟩,⟨Z3488,(R Z7713 u118 118),Z3488,Z3488⟩⟩,⟨⟨(R u21 Z1163 21),Z4978,(R u21 Z1163 21),(R u21 Z1163 21)⟩,⟨(R u48 Z2047 48),Z5553,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2873,Z6696,Z2873,Z2873⟩,Z3704⟩⟩,⟨⟨⟨Z287,Z3983,Z287,Z287⟩,⟨(R u32 Z1419 32),Z5133,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2314,Z5815,Z2314,Z2314⟩,⟨Z3108,(R Z7124 u71 71),Z3108,Z3108⟩⟩,⟨⟨Z648,Z4487,Z648,Z648⟩,⟨(R u32 Z1574 32),Z5271,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2435 112),(R (R Z6274 u75 75) u118 118),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3319,(R Z7490 u83 83),Z3319,Z3319⟩⟩,⟨⟨(R (R Z933 u66 66) u81 81),Z4911,(R (R Z933 u66 66) u81 81),(R (R Z933 u66 66) u81 81)⟩,⟨(R (R Z1894 u5 5) u53 53),Z5408,(R (R Z1894 u5 5) u53 53),(R (R Z1894 u5 5) u53 53)⟩,⟨Z2678,(R (R Z6541 u34 34) u98 98),Z2678,Z2678⟩,⟨Z3524,(R (R Z7758 u34 34) u98 98),Z3524,Z3524⟩⟩,⟨⟨(R u32 Z1218 32),Z5004,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R (R Z2108 u9 9) u57 57),Z5585,(R (R Z2108 u9 9) u57 57),(R (R Z2108 u9 9) u57 57)⟩,⟨(R u113 Z2939 113),(R (R (R Z6796 u34 34) u68 68) u98 98),(R u113 Z2939 113),(R u113 Z2939 113)⟩,Z3759⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u5 5),Z4147,(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨(R u96 Z1458 96),Z5167,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2338,Z5864,Z2338,Z2338⟩,⟨Z3153,(R Z7296 u75 75),Z3153,Z3153⟩⟩,⟨⟨(R u74 Z703 74),Z4583,(R u74 Z703 74),(R u74 Z703 74)⟩,⟨(R u96 Z1606 96),Z5309,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2477 112),Z6324,(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3351,Z7539,Z3351,Z3351⟩⟩,⟨⟨(R Z1037 u83 83),Z4933,(R Z1037 u83 83),(R Z1037 u83 83)⟩,⟨(R Z1946 u34 34),Z5476,(R Z1946 u34 34),(R Z1946 u34 34)⟩,⟨Z2795,(R (R Z6566 u34 34) u98 98),Z2795,Z2795⟩,Z3591⟩,⟨⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z5031,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨(R u74 Z2172 74),Z5667,(R u74 Z2172 74),(R u74 Z2172 74)⟩,⟨Z2989,(R (R (R Z6846 u34 34) u68 68) u98 98),Z2989,Z2989⟩,Z3813⟩⟩,⟨⟨⟨(R u74 Z498 74),Z4243,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨Z1504,Z5203,Z1504,Z1504⟩,⟨(R u48 Z2360 48),Z6045,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3190,(R (R (R Z7354 u34 34) u75 75) u98 98),Z3190,Z3190⟩⟩,⟨⟨Z747,Z4715,Z747,Z747⟩,⟨(R u96 Z1650 96),Z5345,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u113 Z2515 113),Z6392,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3437,(R (R (R Z7596 u34 34) u83 83) u98 98),Z3437,Z3437⟩⟩,⟨⟨Z1114,Z4951,Z1114,Z1114⟩,⟨(R u99 Z2004 99),Z5530,(R u99 Z2004 99),(R u99 Z2004 99)⟩,⟨Z2831,Z6644,Z2831,Z2831⟩,Z3665⟩,⟨⟨Z1335,Z5060,Z1335,Z1335⟩,⟨(R u99 Z2229 99),Z5714,(R u99 Z2229 99),(R u99 Z2229 99)⟩,⟨(R (R Z3025 u51 51) u57 57),(R (R (R Z6996 u34 34) u98 98) u118 118),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩,Z3848⟩⟩⟩,⟨⟨⟨⟨Z159,Z3875,Z159,Z159⟩,⟨Z1380,Z5092,Z1380,Z1380⟩,⟨(R u112 Z2281 112),Z5787,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3075,(R (R (R Z7085 u34 34) u71 71) u98 98),Z3075,Z3075⟩⟩,⟨⟨(R Z591 u10 10),Z4387,(R Z591 u10 10),(R Z591 u10 10)⟩,⟨(R u96 Z1546 96),Z5259,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2407 48),(R Z6158 u71 71),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3261,Z7410,Z3261,Z3261⟩⟩,⟨⟨Z897,Z4843,Z897,Z897⟩,⟨(R u99 (R Z1812 u97 97) 99),Z5377,(R u99 (R Z1812 u97 97) 99),(R u99 (R Z1812 u97 97) 99)⟩,⟨Z2660,Z6508,Z2660,Z2660⟩,⟨Z3500,(R (R (R Z7743 u34 34) u98 98) u118 118),Z3500,Z3500⟩⟩,⟨⟨(R (R (R Z1195 u71 71) u83 83) u85 85),Z4985,(R (R (R Z1195 u71 71) u83 83) u85 85),(R (R (R Z1195 u71 71) u83 83) u85 85)⟩,⟨(R u112 Z2061 112),Z5563,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R Z2890 u118 118),Z6706,(R Z2890 u118 118),(R Z2890 u118 118)⟩,Z3715⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z4011,(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,⟨(R u32 Z1430 32),Z5140,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2319,Z5831,Z2319,Z2319⟩,⟨(R (R Z3130 u53 53) u57 57),(R (R (R Z7131 u34 34) u71 71) u98 98),(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩,⟨⟨(R (R Z666 u69 69) u73 73),Z4507,(R (R Z666 u69 69) u73 73),(R (R Z666 u69 69) u73 73)⟩,⟨(R u32 Z1578 32),Z5277,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2458 48),(R Z6282 u75 75),(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3323,(R (R Z7512 u34 34) u98 98),Z3323,Z3323⟩⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z4921,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z1900,Z5423,Z1900,Z1900⟩,⟨(R u113 Z2719 113),(R (R Z6546 u34 34) u98 98),(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3533,(R (R (R Z7762 u34 34) u98 98) u118 118),Z3533,Z3533⟩⟩,⟨⟨(R u96 Z1232 96),Z5013,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R (R Z2133 u73 73) u97 97),Z5603,(R (R Z2133 u73 73) u97 97),(R (R Z2133 u73 73) u97 97)⟩,⟨Z2959,(R (R (R Z6813 u68 68) u83 83) u118 118),Z2959,Z2959⟩,Z3763⟩⟩,⟨⟨⟨Z360,Z4187,Z360,Z360⟩,⟨Z1476,Z5184,Z1476,Z1476⟩,⟨Z2342,Z5871,Z2342,Z2342⟩,⟨Z3157,(R Z7306 u75 75),Z3157,Z3157⟩⟩,⟨⟨(R u74 Z715 74),Z4631,(R u74 Z715 74),(R u74 Z715 74)⟩,⟨(R u32 Z1629 32),Z5319,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2481 112),Z6340,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3388,Z7551,Z3388,Z3388⟩⟩,⟨⟨(R Z1041 u68 68),Z4938,(R Z1041 u68 68),(R Z1041 u68 68)⟩,⟨(R (R Z1971 u98 98) u118 118),Z5487,(R (R Z1971 u98 98) u118 118),(R (R Z1971 u98 98) u118 118)⟩,⟨(R (R Z2809 u51 51) u53 53),Z6604,(R (R Z2809 u51 51) u53 53),(R (R Z2809 u51 51) u53 53)⟩,Z3615⟩,⟨⟨Z1284,Z5035,Z1284,Z1284⟩,⟨Z2193,Z5679,Z2193,Z2193⟩,⟨Z2993,(R (R (R Z6891 u34 34) u71 71) u98 98),Z2993,Z2993⟩,Z3823⟩⟩,⟨⟨⟨(R u74 (R (R Z507 u66 66) u73 73) 74),Z4259,(R u74 (R (R Z507 u66 66) u73 73) 74),(R u74 (R (R Z507 u66 66) u73 73) 74)⟩,⟨(R Z1514 u85 85),Z5213,(R Z1514 u85 85),(R Z1514 u85 85)⟩,⟨(R u48 Z2364 48),(R Z6084 u118 118),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨(R Z3208 u118 118),(R (R (R Z7358 u34 34) u75 75) u98 98),(R Z3208 u118 118),(R Z3208 u118 118)⟩⟩,⟨⟨(R (R Z771 u71 71) u75 75),Z4741,(R (R Z771 u71 71) u75 75),(R (R Z771 u71 71) u75 75)⟩,⟨(R u96 Z1654 96),Z5355,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u113 Z2557 113),(R (R (R Z6409 u34 34) u83 83) u98 98),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3446,(R (R Z7691 u34 34) u98 98),Z3446,Z3446⟩⟩,⟨⟨(R Z1142 u85 85),Z4957,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R u99 Z2015 99),Z5538,(R u99 Z2015 99),(R u99 Z2015 99)⟩,⟨Z2836,Z6660,Z2836,Z2836⟩,Z3671⟩,⟨⟨(R u74 Z1341 74),Z5064,(R u74 Z1341 74),(R u74 Z1341 74)⟩,⟨(R u48 Z2243 48),Z5731,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3035,(R (R Z7000 u34 34) u98 98),Z3035,Z3035⟩,Z3856⟩⟩⟩,⟨⟨⟨⟨Z247,Z3880,Z247,Z247⟩,⟨(R Z1408 u83 83),Z5104,(R Z1408 u83 83),(R Z1408 u83 83)⟩,⟨Z2295,Z5801,Z2295,Z2295⟩,⟨Z3081,(R (R Z7096 u71 71) u83 83),Z3081,Z3081⟩⟩,⟨⟨Z622,Z4403,Z622,Z622⟩,⟨(R u96 Z1556 96),Z5263,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2411 48),(R Z6166 u71 71),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R (R Z7445 u34 34) u98 98),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R (R Z907 u17 17) u50 50),Z4868,(R (R Z907 u17 17) u50 50),(R (R Z907 u17 17) u50 50)⟩,⟨(R (R Z1841 u34 34) u35 35),Z5388,(R (R Z1841 u34 34) u35 35),(R (R Z1841 u34 34) u35 35)⟩,⟨Z2668,Z6520,Z2668,Z2668⟩,⟨Z3506,(R (R Z7747 u34 34) u98 98),Z3506,Z3506⟩⟩,⟨⟨(R (R Z1199 u71 71) u83 83),Z4994,(R (R Z1199 u71 71) u83 83),(R (R Z1199 u71 71) u83 83)⟩,⟨(R u112 Z2070 112),Z5573,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R u113 Z2924 113),(R (R (R Z6721 u34 34) u68 68) u98 98),(R u113 Z2924 113),(R u113 Z2924 113)⟩,Z3724⟩⟩,⟨⟨⟨(R Z299 u66 66),Z4035,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨(R u96 Z1444 96),Z5144,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2329,Z5837,Z2329,Z2329⟩,⟨Z3139,(R (R (R Z7135 u34 34) u71 71) u98 98),Z3139,Z3139⟩⟩,⟨⟨Z671,Z4535,Z671,Z671⟩,⟨(R u32 Z1582 32),Z5293,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2466 48),(R Z6292 u75 75),(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3327,(R (R Z7523 u34 34) u98 98),Z3327,Z3327⟩⟩,⟨⟨Z992,Z4925,Z992,Z992⟩,⟨(R (R Z1919 u69 69) u97 97),Z5453,(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,⟨Z2749,(R (R (R Z6552 u34 34) u98 98) u118 118),Z2749,Z2749⟩,⟨Z3557,(R (R Z7766 u34 34) u98 98),Z3557,Z3557⟩⟩,⟨⟨(R u96 Z1241 96),Z5017,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2139,Z5624,Z2139,Z2139⟩,⟨(R (R Z2971 u50 50) u57 57),(R Z6831 u68 68),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩,Z3769⟩⟩,⟨⟨⟨Z379,Z4207,Z379,Z379⟩,⟨(R u21 Z1483 21),Z5193,(R u21 Z1483 21),(R u21 Z1483 21)⟩,⟨Z2346,Z5951,Z2346,Z2346⟩,⟨Z3166,(R Z7316 u75 75),Z3166,Z3166⟩⟩,⟨⟨Z736,Z4671,Z736,Z736⟩,⟨(R u32 Z1642 32),Z5332,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2485 112),(R Z6352 u83 83),(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3397,(R Z7580 u83 83),Z3397,Z3397⟩⟩,⟨⟨(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53),Z4942,(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53)⟩,⟨(R (R Z1975 u98 98) u118 118),Z5505,(R (R Z1975 u98 98) u118 118),(R (R Z1975 u98 98) u118 118)⟩,⟨Z2816,(R Z6612 u118 118),Z2816,Z2816⟩,Z3619⟩,⟨⟨(R (R Z1304 u73 73) u81 81),Z5046,(R (R Z1304 u73 73) u81 81),(R (R Z1304 u73 73) u81 81)⟩,⟨Z2208,Z5702,Z2208,Z2208⟩,⟨Z2998,Z6956,Z2998,Z2998⟩,Z3827⟩⟩,⟨⟨⟨Z518,Z4307,Z518,Z518⟩,⟨(R Z1518 u85 85),Z5223,(R Z1518 u85 85),(R Z1518 u85 85)⟩,⟨(R u112 Z2378 112),(R (R Z6108 u71 71) u75 75),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3223,(R Z7370 u75 75),Z3223,Z3223⟩⟩,⟨⟨(R (R Z775 u71 71) u75 75),Z4757,(R (R Z775 u71 71) u75 75),(R (R Z775 u71 71) u75 75)⟩,⟨(R u96 Z1658 96),Z5359,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u113 (R u99 Z2604 99) 113),(R Z6420 u83 83),(R u113 (R u99 Z2604 99) 113),(R u113 (R u99 Z2604 99) 113)⟩,⟨Z3452,(R (R Z7695 u34 34) u98 98),Z3452,Z3452⟩⟩,⟨⟨(R (R Z1146 u85 85) u118 118),Z4968,(R (R Z1146 u85 85) u118 118),(R (R Z1146 u85 85) u118 118)⟩,⟨Z2030,Z5542,Z2030,Z2030⟩,⟨Z2840,Z6672,Z2840,Z2840⟩,Z3679⟩,⟨⟨(R u74 Z1350 74),Z5068,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨(R u48 Z2253 48),Z5744,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3044,(R (R Z7057 u71 71) u75 75),Z3044,Z3044⟩,Z3861⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27499 ok27499)
