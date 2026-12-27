import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1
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
private def s31756 : Store4 := (node (node (node (node (node (node (lf 548875) (lf 837761894164414504) (lf 9224444009022999085138) (lf 548875)) (node (lf 7449468943) (lf 725162012505718792) (lf 7449468943) (lf 7449468943)) (node (lf 117661972979858) (lf 945830696323792904) (lf 117661972979858) (lf 117661972979858)) (node (lf 2089087) (lf 1107994367903711252) (lf 2089087) (lf 2089087))) (node (node (lf 9961448981879765196810) (lf 5829873772398985314328) (lf 9961448981879765196810) (lf 9961448981879765196810)) (node (lf 1107989974287310998) (lf 17247535124) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 16711885001) (lf 1125976880844144652) (lf 16711885001) (lf 16711885001)) (node (lf 3293463) (lf 1071939182471790614) (lf 3293463) (lf 3293463))) (node (node (lf 17044376608779) (lf 8043681221830785957916) (lf 17044376608779) (lf 17044376608779)) (node (lf 17114325175) (lf 10805477426) (lf 17114325175) (lf 17114325175)) (node (lf 778329) (lf 8781325797102559870990) (lf 778329) (lf 778329)) (node (lf 3162439) (lf 135247849472036) (lf 3162439) (lf 3162439))) (node (node (lf 270361) (lf 9371729710346070769708) (lf 270361) (lf 270361)) (node (lf 1687756) (lf 639585921662042120) (lf 1687756) (lf 1687756)) (node (lf 139654084812974) (lf 9076870019049658892302) (lf 139654084812974) (lf 139654084812974)) (node (lf 3162487) (lf 6979878962) (lf 3162487) (lf 3162487)))) (node (node (node (lf 110510650499205) (lf 927843783054745658) (lf 110510650499205) (lf 110510650499205)) (node (lf 7583703085) (lf 725162012774154252) (lf 7583703085) (lf 7583703085)) (node (lf 120960776315090) (lf 639588119879991308) (lf 120960776315090) (lf 120960776315090)) (node (lf 1056889) (lf 693636808403271702) (lf 1056889) (lf 1056889))) (node (node (lf 82209907429036952849055752) (lf 7379535382582227583000) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 16711622809) (lf 945844442500841494) (lf 16711622809) (lf 16711622809)) (node (lf 16846135515) (lf 1107962482066341900) (lf 16846135515) (lf 16846135515)) (node (lf 3359007) (lf 7748380193164053757978) (lf 3359007) (lf 3359007))) (node (node (lf 120407194820755) (lf 8043555122140730982430) (lf 120407194820755) (lf 120407194820755)) (node (lf 1548449) (lf 7785185313) (lf 1548449) (lf 1548449)) (node (lf 1777873) (lf 78069889269774) (lf 1777873) (lf 1777873)) (node (lf 3457359) (lf 1071972167417741348) (lf 3457359) (lf 3457359))) (node (node (lf 100617059377319) (lf 9371927869829187059758) (lf 100617059377319) (lf 100617059377319)) (node (lf 61029271330887) (lf 675614715459846152) (lf 61029271330887) (lf 61029271330887)) (node (lf 69827109511255) (lf 84664811470868) (lf 69827109511255) (lf 69827109511255)) (node (lf 3391869) (lf 130849266532402) (lf 3391869) (lf 3391869)))) (node (node (node (lf 1155085) (lf 1144027563506122819) (lf 1155085) (lf 1155085)) (node (lf 168229171806259) (lf 1157560353560641548) (lf 168229171806259) (lf 168229171806259)) (node (lf 135804250415315) (lf 1125976880844013580) (lf 135804250415315) (lf 135804250415315)) (node (lf 3326211) (lf 1125982378402283542) (lf 3326211) (lf 3326211))) (node (node (lf 1243039680132481045) (lf 7600770212876601507868) (lf 1243039680132481045) (lf 1243039680132481045)) (node (lf 137451571470490) (lf 1125988427864424474) (lf 137451571470490) (lf 137451571470490)) (node (lf 8389369941) (lf 8781596011980690964492) (lf 8389369941) (lf 8389369941)) (node (lf 3424553) (lf 1071941381092048922) (lf 3424553) (lf 3424553))) (node (node (lf 85837127663781805736280076) (lf 8043618172535514284062) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1459212463857246274) (lf 1071972170840522834) (lf 1459212463857246274) (lf 1459212463857246274)) (node (lf 8255299691) (lf 9224119712466432475150) (lf 8255299691) (lf 8255299691)) (node (lf 3440987) (lf 945847186716246054) (lf 3440987) (lf 3440987))) (node (node (lf 101716168335497) (lf 9298113875234985246772) (lf 101716168335497) (lf 101716168335497)) (node (lf 16040845519) (lf 945830694041714696) (lf 16040845519) (lf 16040845519)) (node (lf 139654554370230) (lf 130849265975316) (lf 139654554370230) (lf 139654554370230)) (node (lf 927820693310562320) (lf 115455700910148) (lf 927820693310562320) (lf 927820693310562320)))) (node (node (node (lf 112710479093893) (lf 7379409277394614468624) (lf 112710479093893) (lf 112710479093893)) (node (lf 34638307680279) (lf 141296774479886) (lf 34638307680279) (lf 34638307680279)) (node (lf 9076798002144061571222) (lf 693631312992616460) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3244303) (lf 945838390623371286) (lf 3244303) (lf 3244303))) (node (node (lf 963870386017198226) (lf 6862999529118679597084) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 16980091053) (lf 17247928356) (lf 16980091053) (lf 16980091053)) (node (lf 6376087583) (lf 78069889138702) (lf 6376087583) (lf 6376087583)) (node (lf 3359031) (lf 1125984577426194458) (lf 3359031) (lf 3359031))) (node (node (lf 86441664369572614550798350) (lf 7527055300772736909352) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 57729259986953) (lf 137447141703713) (lf 57729259986953) (lf 57729259986953)) (node (lf 62129856929871) (lf 7748524301755060109326) (lf 62129856929871) (lf 62129856929871)) (node (lf 3211625) (lf 9076689888258703278118) (lf 3211625) (lf 3211625))) (node (node (lf 1342104577880981514) (lf 8855392028460266979400) (lf 1342104577880981514) (lf 1342104577880981514)) (node (lf 14027448465) (lf 1071931485487251464) (lf 14027448465) (lf 14027448465)) (node (lf 13946297033705294348346) (lf 6979731476) (lf 13946297033705294348346) (lf 13946297033705294348346)) (node (lf 963856087936163868) (lf 945864781184254022) (lf 963856087936163868) (lf 963856087936163868))))) (node (node (node (node (lf 9463472261) (lf 918829986596020270) (lf 1126030756914561134) (lf 9463472261)) (node (lf 131403519221903) (lf 1157516372826439688) (lf 131403519221903) (lf 131403519221903)) (node (lf 48933972369477) (lf 1125974681821446152) (lf 48933972369477) (lf 48933972369477)) (node (lf 115457138711704186097745982) (lf 115456506216468) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 96217938927759) (lf 6641539518842936737816) (lf 96217938927759) (lf 96217938927759)) (node (lf 3825655833) (lf 10805379092) (lf 3825655833) (lf 3825655833)) (node (lf 1794139) (lf 7748380185467472363532) (lf 1794139) (lf 1794139)) (node (lf 3490073) (lf 84665751076890) (lf 3490073) (lf 3490073))) (node (node (lf 50031738724379) (lf 8043735265026314502172) (lf 50031738724379) (lf 50031738724379)) (node (lf 516157) (lf 108856349327393) (lf 516157) (lf 516157)) (node (lf 1056857) (lf 693632410356760590) (lf 1056857) (lf 1056857)) (node (lf 3293511) (lf 6979878948) (lf 3293511) (lf 3293511))) (node (node (lf 1319065) (lf 9371873825534146887724) (lf 1319065) (lf 1319065)) (node (lf 1495245659191222340) (lf 74769206771720) (lf 1495245659191222340) (lf 1495245659191222340)) (node (lf 13577380161132323012656) (lf 9224480000436622770190) (lf 13577380161132323012656) (lf 13577380161132323012656)) (node (lf 3277175) (lf 137447141310514) (lf 3277175) (lf 3277175)))) (node (node (node (lf 110512261243017) (lf 1080966172667043898) (lf 110512261243017) (lf 110512261243017)) (node (lf 11879702697) (lf 747686058225090572) (lf 11879702697) (lf 11879702697)) (node (lf 1761367) (lf 675616911396077580) (lf 1761367) (lf 1761367)) (node (lf 2105593) (lf 693636812966674454) (lf 2105593) (lf 2105593))) (node (node (lf 7674638256168252850316) (lf 7896107267041817853976) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 67624193450011) (lf 84665751052314) (lf 67624193450011) (lf 67624193450011)) (node (lf 16846151899) (lf 76972793823244) (lf 16846151899) (lf 16846151899)) (node (lf 3178789) (lf 9224119719063502241818) (lf 3178789) (lf 3178789))) (node (node (lf 981886983952629915) (lf 6715425577628246376478) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 2105529) (lf 141303753916484) (lf 2105529) (lf 2105529)) (node (lf 1712289) (lf 1071934784022020110) (lf 1712289) (lf 1712289)) (node (lf 3195219) (lf 130849266532388) (lf 3195219) (lf 3195219))) (node (node (lf 12215238823) (lf 9372080992216517935150) (lf 12215238823) (lf 12215238823)) (node (lf 12322920488879407095878) (lf 6125012661583527231496) (lf 12322920488879407095878) (lf 12322920488879407095878)) (node (lf 1684415537923154006) (lf 891797393312530452) (lf 1684415537923154006) (lf 1684415537923154006)) (node (lf 3506557) (lf 130849669234738) (lf 3506557) (lf 3506557)))) (node (node (node (lf 42334217674763) (lf 1144031961552699459) (lf 42334217674763) (lf 42334217674763)) (node (lf 29140480991253) (lf 725162012908371982) (lf 29140480991253) (lf 29140480991253)) (node (lf 135804250415255) (lf 675616913275142156) (lf 135804250415255) (lf 135804250415255)) (node (lf 3482023) (lf 747680008495218710) (lf 3482023) (lf 3482023))) (node (node (lf 47830836387863) (lf 9150296715071022415900) (lf 47830836387863) (lf 47830836387863)) (node (lf 4094124061) (lf 17247535140) (lf 4094124061) (lf 4094124061)) (node (lf 8389369885) (lf 76973599424524) (lf 8389369885) (lf 8389369885)) (node (lf 3244331) (lf 7748524308352129875994) (lf 3244331) (lf 3244331))) (node (node (lf 990895282853224602) (lf 9371783745845017919518) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 1468216364308684866) (lf 115457378910290) (lf 1468216364308684866) (lf 1468216364308684866)) (node (lf 1974477) (lf 78072305303566) (lf 1974477) (lf 1974477)) (node (lf 3440993) (lf 1107976775717503014) (lf 3440993) (lf 3440993))) (node (node (lf 828759099802173576) (lf 8043618185729653817398) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 5436465229) (lf 1107960283042971656) (lf 5436465229) (lf 5436465229)) (node (lf 140754200477912) (lf 91262820859924) (lf 140754200477912) (lf 140754200477912)) (node (lf 1116971880478695440) (lf 1126015363751493700) (lf 1116971880478695440) (lf 1116971880478695440)))) (node (node (node (lf 918820095555379332) (lf 7822176171160722800656) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 34638307581975) (lf 78073983565838) (lf 34638307581975) (lf 34638307581975)) (node (lf 5973401673) (lf 8781343810401557757964) (lf 5973401673) (lf 5973401673)) (node (lf 3375377) (lf 1107967979624628246) (lf 3375377) (lf 3375377))) (node (node (lf 13745439023113) (lf 7379517370382741323804) (lf 13745439023113) (lf 13745439023113)) (node (lf 8523341883) (lf 141304022384676) (lf 8523341883) (lf 8523341883)) (node (lf 8523603999) (lf 1071934784021889038) (lf 8523603999) (lf 8523603999)) (node (lf 3408193) (lf 945847186716147748) (lf 3408193) (lf 3408193))) (node (node (lf 122606218076311) (lf 8043618178033072422952) (lf 122606218076311) (lf 122606218076311)) (node (lf 99135164195684672269221896) (lf 5239505895649074839560) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 62129856700463) (lf 9076689875064563744782) (lf 62129856700463) (lf 62129856700463)) (node (lf 3285391) (lf 945847188998209574) (lf 3285391) (lf 3285391))) (node (node (lf 1342130966965370890) (lf 9150666037728258162766) (lf 1342130966965370890) (lf 1342130966965370890)) (node (lf 14027399313) (lf 891787497708224520) (lf 14027399313) (lf 14027399313)) (node (lf 140204578660539) (lf 137447141163028) (lf 140204578660539) (lf 140204578660539)) (node (lf 774706001822973982) (lf 108859436630086) (lf 774706001822973982) (lf 774706001822973982))))) (node (node (node (node (lf 40133852274697) (lf 1116988373153112110) (lf 40133852274697) (lf 40133852274697)) (node (lf 855780697969049742) (lf 891801246032773128) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 64327135158293) (lf 639588114242846732) (lf 64327135158293) (lf 64327135158293)) (node (lf 140204578889919) (lf 7785480212) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 113260302041231) (lf 7379454317788934766616) (lf 113260302041231) (lf 113260302041231)) (node (lf 8120639529) (lf 8657993748) (lf 8120639529) (lf 8120639529)) (node (lf 52232909905947) (lf 9076545758776975998988) (lf 52232909905947) (lf 52232909905947)) (node (lf 3277083) (lf 84669374955546) (lf 3277083) (lf 3277083))) (node (node (lf 50031738707979) (lf 9150566931048665137180) (lf 50031738707979) (lf 50031738707979)) (node (lf 96718788214909369626001440) (lf 115454224400417) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 1827033) (lf 7305604285601620901902) (lf 1827033) (lf 1827033)) (node (lf 3457353) (lf 137447141310500) (lf 3457353) (lf 3457353))) (node (node (lf 160532187643941) (lf 8855337970971087274030) (lf 160532187643941) (lf 160532187643941)) (node (lf 1712333) (lf 945830694041583624) (lf 1712333) (lf 1712333)) (node (lf 68727597867061) (lf 82466727706644) (lf 68727597867061) (lf 68727597867061)) (node (lf 3449251) (lf 108859436351538) (lf 3449251) (lf 3449251)))) (node (node (node (lf 900812294652502148) (lf 963880277192015939) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 16174686381) (lf 891801246301208588) (lf 16174686381) (lf 16174686381)) (node (lf 52232641470535) (lf 76969169551372) (lf 52232641470535) (lf 52232641470535)) (node (lf 3195139) (lf 747680004066017302) (lf 3195139) (lf 3195139))) (node (node (lf 14161207443) (lf 9371846792941266337816) (lf 14161207443) (lf 14161207443)) (node (lf 8254873627) (lf 141297579491354) (lf 8254873627) (lf 8254873627)) (node (lf 138003407855771) (lf 1125976880844406796) (lf 138003407855771) (lf 138003407855771)) (node (lf 3309861) (lf 84669375070234) (lf 3309861) (lf 3309861))) (node (node (lf 15944730714125) (lf 7896017198347805163550) (lf 15944730714125) (lf 15944730714125)) (node (lf 9445588753034933305504) (lf 108862456528966) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 66528037642313) (lf 747675606824828942) (lf 66528037642313) (lf 66528037642313)) (node (lf 3391829) (lf 130849669234724) (lf 3391829) (lf 3391829))) (node (node (lf 22542605918217) (lf 7822257255745224917044) (lf 22542605918217) (lf 22542605918217)) (node (lf 100949364644900102929432590) (lf 7748326140072920563720) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 140204444672215) (lf 84670180179988) (lf 140204444672215) (lf 140204444672215)) (node (lf 3473791) (lf 137447141703730) (lf 3473791) (lf 3473791)))) (node (node (node (lf 42334217805837) (lf 7822104113566684741648) (lf 42334217805837) (lf 42334217805837)) (node (lf 12617973941) (lf 747686058359308302) (lf 12617973941) (lf 12617973941)) (node (lf 135804116164807) (lf 675616916899020812) (lf 135804116164807) (lf 135804116164807)) (node (lf 3211529) (lf 82467935895574) (lf 3211529) (lf 3211529))) (node (node (lf 1252047977422454807) (lf 7379454319987958022172) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 8389107765) (lf 115459526115364) (lf 8389107765) (lf 8389107765)) (node (lf 14832804045) (lf 9224443970540092112908) (lf 14832804045) (lf 14832804045)) (node (lf 3391789) (lf 9224263834251578359834) (lf 3391789) (lf 3391789))) (node (node (lf 17044242358287) (lf 8043708244528061857822) (lf 17044242358287) (lf 17044242358287)) (node (lf 117661570236615) (lf 17247928424) (lf 117661570236615) (lf 117661570236615)) (node (lf 16174915757) (lf 1125977980355887118) (lf 16174915757) (lf 16174915757)) (node (lf 3539297) (lf 1071947978161815590) (lf 3539297) (lf 3539297))) (node (node (lf 7181033517) (lf 8043699252721969889338) (lf 7181033517) (lf 7181033517)) (node (lf 7583965261) (lf 7748380183268449107976) (lf 7583965261) (lf 7583965261)) (node (lf 69827377979499) (lf 91266444738580) (lf 69827377979499) (lf 69827377979499)) (node (lf 900803493190197272) (lf 137447141605444) (lf 900803493190197272) (lf 900803493190197272)))) (node (node (node (lf 1171471) (lf 7822257235954015617040) (lf 1171471) (lf 1171471)) (node (lf 101717107859607) (lf 88521021014036) (lf 101717107859607) (lf 101717107859607)) (node (lf 8120901657) (lf 76969169682444) (lf 8120901657) (lf 8120901657)) (node (lf 3490065) (lf 8781541974282720559126) (lf 3490065) (lf 3490065))) (node (node (lf 84628054252200188107194376) (lf 7600896313666168111132) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 8523341871) (lf 141298385092646) (lf 8523341871) (lf 8523341871)) (node (lf 14967070879) (lf 5682272792713718054926) (lf 14967070879) (lf 14967070879)) (node (lf 3522881) (lf 1107976775717404708) (lf 3522881) (lf 3522881))) (node (node (lf 7010483411371519295630) (lf 9298059825442386935848) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 972891882211819656) (lf 9224002615577585745928) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 13503584177088541573198) (lf 945833994858676238) (lf 13503584177088541573198) (lf 13503584177088541573198)) (node (lf 3457393) (lf 91267250585638) (lf 3457393) (lf 3457393))) (node (node (lf 11068316686594672459788) (lf 9372063014101892137072) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 1522263958689046594) (lf 74774575874056) (lf 1522263958689046594) (lf 1522263958689046594)) (node (lf 138555311210682) (lf 130849266237460) (lf 138555311210682) (lf 138555311210682)) (node (lf 900806791725080606) (lf 9224444002425929318470) (lf 900806791725080606) (lf 900806791725080606))))) (node (node (node (node (lf 1188989886728896521) (lf 837769590745808950) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 1071961176664227982) (lf 141296371826696) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 102762974726248130400632852) (lf 639588116256112652) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 9445881521099197104318) (lf 1108016358136594452) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 9346855575561) (lf 7379508360984463310872) (lf 9346855575561) (lf 9346855575561)) (node (lf 16711622839) (lf 88520752660502) (lf 16711622839) (lf 16711622839)) (node (lf 12765696389844770185242) (lf 945832893065084940) (lf 12765696389844770185242) (lf 12765696389844770185242)) (node (lf 3440925) (lf 1125984577425539098) (lf 3440925) (lf 3440925))) (node (node (lf 10404369013426501148682) (lf 7379454321087469649950) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 1564833) (lf 10805379140) (lf 1564833) (lf 1564833)) (node (lf 1810649) (lf 693632415725469710) (lf 1810649) (lf 1810649)) (node (lf 3457357) (lf 108859436351524) (lf 3457357) (lf 3457357))) (node (node (lf 1324087980348211239) (lf 8855392014166615818286) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 1679501) (lf 1107960283042840584) (lf 1679501) (lf 1679501)) (node (lf 1675407239156768820) (lf 82470351585300) (lf 1675407239156768820) (lf 1675407239156768820)) (node (lf 3244411) (lf 1071972167417741362) (lf 3244411) (lf 3244411)))) (node (node (node (lf 106507) (lf 1144026463994478659) (lf 106507) (lf 106507)) (node (lf 32439284441139) (lf 141296640262156) (lf 32439284441139) (lf 32439284441139)) (node (lf 65426780905495) (lf 76972793430028) (lf 65426780905495) (lf 65426780905495)) (node (lf 3260675) (lf 945838390623109142) (lf 3260675) (lf 3260675))) (node (node (lf 46731190542357) (lf 6715326497336932417564) (lf 46731190542357) (lf 46731190542357)) (node (lf 104466222637210) (lf 88521021653018) (lf 104466222637210) (lf 104466222637210)) (node (lf 6241869901) (lf 891789699818504204) (lf 6241869901) (lf 6241869901)) (node (lf 3227943) (lf 1125984577425653786) (lf 3227943) (lf 3227943))) (node (node (lf 51129237069837) (lf 7379535385880762466334) (lf 51129237069837) (lf 51129237069837)) (node (lf 46734412161093) (lf 1107994370789785670) (lf 46734412161093) (lf 46734412161093)) (node (lf 1621361844068098120) (lf 747675610448707598) (lf 1621361844068098120) (lf 1621361844068098120)) (node (lf 3424599) (lf 137447141703716) (lf 3424599) (lf 3424599))) (node (node (lf 26940786647049) (lf 7822338320538517733428) (lf 26940786647049) (lf 26940786647049)) (node (lf 14027448463) (lf 747672307484622856) (lf 14027448463) (lf 14027448463)) (node (lf 139654621749462) (lf 4563697684) (lf 139654621749462) (lf 139654621749462)) (node (lf 711647910458277904) (lf 1071965570347876420) (lf 711647910458277904) (lf 711647910458277904)))) (node (node (node (lf 86321394720901) (lf 7822122127965194256400) (lf 86321394720901) (lf 86321394720901)) (node (lf 12617973941) (lf 141296774184974) (lf 12617973941) (lf 12617973941)) (node (lf 122609976533143) (lf 9224047653772882788364) (lf 122609976533143) (lf 122609976533143)) (node (lf 3244301) (lf 1071939182068645910) (lf 3244301) (lf 3244301))) (node (node (lf 100615985488019) (lf 9297933718055750565916) (lf 100615985488019) (lf 100615985488019)) (node (lf 12685107373) (lf 130852689133604) (lf 12685107373) (lf 12685107373)) (node (lf 16980353181) (lf 693632409685622798) (lf 16980353181) (lf 16980353181)) (node (lf 3227955) (lf 1071941381092343834) (lf 3227955) (lf 3227955))) (node (node (lf 52228882915343) (lf 9150566932148176764958) (lf 52228882915343) (lf 52228882915343)) (node (lf 1646665) (lf 141303217029230) (lf 1646665) (lf 1646665)) (node (lf 16980222125) (lf 1071934784022282254) (lf 16980222125) (lf 16980222125)) (node (lf 3260771) (lf 7748524314949199642662) (lf 3260771) (lf 3260771))) (node (node (lf 3959808011) (lf 9298140900131284402234) (lf 3959808011) (lf 3959808011)) (node (lf 7583965201) (lf 74771354501128) (lf 7583965201) (lf 7583965201)) (node (lf 68727731871803) (lf 1125991174495322132) (lf 68727731871803) (lf 68727731871803)) (node (lf 711654507528044572) (lf 137447141703748) (lf 711654507528044572) (lf 711654507528044572)))) (node (node (node (lf 43432789811215) (lf 7896107262643771342864) (lf 43432789811215) (lf 43432789811215)) (node (lf 135802505322663) (lf 141298384551956) (lf 135802505322663) (lf 135802505322663)) (node (lf 14564384921) (lf 76972793561100) (lf 14564384921) (lf 14564384921)) (node (lf 3293461) (lf 8781596017478249103382) (lf 3293461) (lf 3293461))) (node (node (lf 972878685320454294) (lf 9150422815860589019164) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 12819325087) (lf 17247535154) (lf 12819325087) (lf 12819325087)) (node (lf 17114587343) (lf 675618013994729486) (lf 17114587343) (lf 17114587343)) (node (lf 3227973) (lf 115454224252964) (lf 3227973) (lf 3227973))) (node (node (lf 8191210140627843072142) (lf 9372062974519473537064) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 118761216090248) (lf 639585918440816648) (lf 118761216090248) (lf 118761216090248)) (node (lf 140203907735727) (lf 78073111052302) (lf 140203907735727) (lf 140203907735727)) (node (lf 3178869) (lf 9224443984833743274022) (lf 3178869) (lf 3178869))) (node (node (lf 1433647) (lf 10805583892) (lf 1433647) (lf 1433647)) (node (lf 120410819158163) (lf 891787500795248648) (lf 120410819158163) (lf 120410819158163)) (node (lf 14020102025499227422780) (lf 945864778902454292) (lf 14020102025499227422780) (lf 14020102025499227422780)) (node (lf 963857187447791646) (lf 115456506396754) (lf 963857187447791646) (lf 963857187447791646)))))) (node (node (node (node (node (lf 17314627594) (lf 810743594935025710) (lf 1126015363751772242) (lf 17314627594)) (node (lf 61026049777679) (lf 725164211529007112) (lf 61026049777679) (lf 61026049777679)) (node (lf 119860996235410) (lf 1071931485487693832) (lf 119860996235410) (lf 119860996235410)) (node (lf 69827243729007) (lf 1126008766681628692) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 9961593097067841052682) (lf 6862891440528599253016) (lf 9961593097067841052682) (lf 9961593097067841052682)) (node (lf 1107986675685179542) (lf 108862456250388) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 14564270233) (lf 747674507313201164) (lf 14564270233) (lf 14564270233)) (node (lf 3326231) (lf 9076870023447705403414) (lf 3326231) (lf 3326231))) (node (node (lf 32437673631771) (lf 7822338307344378200092) (lf 32437673631771) (lf 32437673631771)) (node (lf 12819226783) (lf 17247928370) (lf 12819226783) (lf 12819226783)) (node (lf 778321) (lf 675618017215954958) (lf 778321) (lf 778321)) (node (lf 3211591) (lf 137447141163044) (lf 3211591) (lf 3211591))) (node (node (lf 270353) (lf 7822230229749414133804) (lf 270353) (lf 270353)) (node (lf 1786060) (lf 9224011622776840503304) (lf 1786060) (lf 1786060)) (node (lf 131957436039342) (lf 9224443971639603740686) (lf 131957436039342) (lf 131957436039342)) (node (lf 3211639) (lf 130849266237490) (lf 3211639) (lf 3211639)))) (node (node (node (lf 92919001325701) (lf 954865381221621818) (lf 92919001325701) (lf 92919001325701)) (node (lf 3288670225) (lf 725164211797442572) (lf 3288670225) (lf 3288670225)) (node (lf 14497259730) (lf 8781289767206029213708) (lf 14497259730) (lf 14497259730)) (node (lf 1056881) (lf 693636809342795798) (lf 1056881) (lf 1056881))) (node (node (lf 79724190736521) (lf 8043618169236979400728) (lf 79724190736521) (lf 79724190736521)) (node (lf 1531963) (lf 88520753315862) (lf 1531963) (lf 1531963)) (node (lf 14832853147) (lf 1125976880844259340) (lf 14832853147) (lf 14832853147)) (node (lf 3408159) (lf 747682207518474266) (lf 3408159) (lf 3408159))) (node (node (lf 120409073901723) (lf 6862972508620426952734) (lf 120409073901723) (lf 120409073901723)) (node (lf 2105533) (lf 10805477444) (lf 2105533) (lf 2105533)) (node (lf 2105561) (lf 891790796242845710) (lf 2105561) (lf 2105561)) (node (lf 3490127) (lf 115456506216484) (lf 3490127) (lf 3490127))) (node (node (lf 100067236446375) (lf 9150666020136072118318) (lf 100067236446375) (lf 100067236446375)) (node (lf 52232104501263) (lf 675614718681071624) (lf 52232104501263) (lf 52232104501263)) (node (lf 69827109511223) (lf 747682203089190932) (lf 69827109511223) (lf 69827109511223)) (node (lf 3416479) (lf 7785480242) (lf 3416479) (lf 3416479)))) (node (node (node (lf 15944059559947) (lf 963886874261880899) (lf 15944059559947) (lf 15944059559947)) (node (lf 1482805) (lf 1125988426924900364) (lf 1482805) (lf 1482805)) (node (lf 119311441748119) (lf 5682272791614206427148) (lf 119311441748119) (lf 119311441748119)) (node (lf 3350935) (lf 747680004871340054) (lf 3350935) (lf 3350935))) (node (node (lf 1243039680132513813) (lf 7895918118056491204636) (lf 1243039680132513813) (lf 1243039680132513813)) (node (lf 137451705688218) (lf 141298384551972) (lf 137451705688218) (lf 137451705688218)) (node (lf 6241820701) (lf 945832895347048460) (lf 6241820701) (lf 6241820701)) (node (lf 3522857) (lf 84670180524058) (lf 3522857) (lf 3522857))) (node (node (lf 85837127663781805736230924) (lf 8855274911780210950174) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1630279) (lf 1157555960211685458) (lf 1630279) (lf 1630279)) (node (lf 909419) (lf 78069889384462) (lf 909419) (lf 909419)) (node (lf 3318163) (lf 91266444836902) (lf 3318163) (lf 3318163))) (node (node (lf 828759099802173576) (lf 9372026952319524274228) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 14966972559) (lf 74773770305544) (lf 14966972559) (lf 14966972559)) (node (lf 2039929) (lf 7784923156) (lf 2039929) (lf 2039929)) (node (lf 963849490866397200) (lf 1071972167417741380) (lf 963849490866397200) (lf 963849490866397200)))) (node (node (node (lf 112711552835717) (lf 7526983229984559317008) (lf 112711552835717) (lf 112711552835717)) (node (lf 30239992635415) (lf 1071945231530573838) (lf 30239992635415) (lf 30239992635415)) (node (lf 9076798002144061472918) (lf 7305604284502109274124) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3260687) (lf 82470351962134) (lf 3260687) (lf 3260687))) (node (node (lf 963870386419859607) (lf 7379508363183486566428) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 16980091037) (lf 135248588226596) (lf 16980091037) (lf 16980091037)) (node (lf 6376054863) (lf 891790796242714638) (lf 6376054863) (lf 6376054863)) (node (lf 3522871) (lf 91262820859940) (lf 3522871) (lf 3522871))) (node (node (lf 86441664369572614550765582) (lf 8855220874082240544808) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 57729796874309) (lf 137449758998644) (lf 57729796874309) (lf 57729796874309)) (node (lf 62129856929839) (lf 891790798524825614) (lf 62129856929839) (lf 62129856929839)) (node (lf 3309929) (lf 9224263840848648126502) (lf 3309929) (lf 3309929))) (node (node (lf 1342130966965370924) (lf 9372026963314640552008) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 14027432137) (lf 74774575726600) (lf 14027432137) (lf 14027432137)) (node (lf 13946306040904549089338) (lf 130849266090004) (lf 13946306040904549089338) (lf 13946306040904549089338)) (node (lf 981870486714081308) (lf 9076743949046417866822) (lf 981870486714081308) (lf 981870486714081308))))) (node (node (node (node (lf 9396355205) (lf 954858784151855150) (lf 9224480053213180903534) (lf 9396355205)) (node (lf 105015105872015) (lf 88519813251080) (lf 105015105872015) (lf 105015105872015)) (node (lf 51132995625029) (lf 1071931485890396168) (lf 51132995625029) (lf 51132995625029)) (node (lf 115457138711701987074490430) (lf 1108000964973576212) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 113811198713999) (lf 6862900447727854010392) (lf 113811198713999) (lf 113811198713999)) (node (lf 8120639543) (lf 17247830036) (lf 8120639543) (lf 8120639543)) (node (lf 67626206978131) (lf 747674510937079820) (lf 67626206978131) (lf 67626206978131)) (node (lf 3522841) (lf 84666959036442) (lf 3522841) (lf 3522841))) (node (node (lf 32437673615371) (lf 8043744272225569259548) (lf 32437673615371) (lf 32437673615371)) (node (lf 516153) (lf 108862456250436) (lf 516153) (lf 516153)) (node (lf 1056849) (lf 6125012664882062114830) (lf 1056849) (lf 1056849)) (node (lf 3342663) (lf 130849266237476) (lf 3342663) (lf 3342663))) (node (node (lf 1319057) (lf 7379508373079091216430) (lf 1319057) (lf 1319057)) (node (lf 12249052440094493409292) (lf 747672307484491784) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 13577380161131920359472) (lf 693636807732150292) (lf 13577380161131920359472) (lf 13577380161131920359472)) (node (lf 3309943) (lf 945864778902454322) (lf 3309943) (lf 3309943)))) (node (node (node (lf 756688309946753156) (lf 1116994970222878778) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 11879702673) (lf 88520081686540) (lf 11879702673) (lf 11879702673)) (node (lf 48934106587207) (lf 693631310173995020) (lf 48934106587207) (lf 48934106587207)) (node (lf 2105585) (lf 8781343815899115896854) (lf 2105585) (lf 2105585))) (node (node (lf 7674638256168252850312) (lf 8043681219631762702360) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 3959840795) (lf 88521021210650) (lf 3959840795) (lf 3959840795)) (node (lf 14967070875) (lf 1071933684510654476) (lf 14967070875) (lf 14967070875)) (node (lf 3195173) (lf 84666959151130) (lf 3195173) (lf 3195173))) (node (node (lf 981886983818403986) (lf 6862999530218191224862) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 1450145) (lf 137449758998596) (lf 1450145) (lf 1450145)) (node (lf 9445732885817342951584) (lf 78073110495246) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3277139) (lf 7785480228) (lf 3277139) (lf 3277139))) (node (node (lf 1384489) (lf 7822239241346715402292) (lf 1384489) (lf 1384489)) (node (lf 12322848423588720590862) (lf 693629112761401352) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 1684415537923153974) (lf 945840589646282772) (lf 1684415537923153974) (lf 1684415537923153974)) (node (lf 3539325) (lf 1108016358136594482) (lf 3539325) (lf 3539325)))) (node (node (node (lf 24740957921293) (lf 1144034160575987779) (lf 24740957921293) (lf 24740957921293)) (node (lf 64324987412517) (lf 725164211931660302) (lf 64324987412517) (lf 64324987412517)) (node (lf 122609976631495) (lf 675616914483101708) (lf 122609976631495) (lf 122609976631495)) (node (lf 3514795) (lf 8781397859094644441110) (lf 3514795) (lf 3514795))) (node (node (lf 47832447000599) (lf 9297870667660967264284) (lf 47832447000599) (lf 47832447000599)) (node (lf 8389107771) (lf 108862456250404) (lf 8389107771) (lf 8389107771)) (node (lf 14832853205) (lf 1107962482066784268) (lf 14832853205) (lf 14832853205)) (node (lf 3260715) (lf 891797395594592282) (lf 3260715) (lf 3260715))) (node (node (lf 8117414157133615939724) (lf 7896107270340352737310) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1468220762355195970) (lf 141301337981010) (lf 1468220762355195970) (lf 1468220762355195970)) (node (lf 1974445) (lf 1071934784022134798) (lf 1974445) (lf 1974445)) (node (lf 3473761) (lf 1125991174495420454) (lf 3473761) (lf 3473761))) (node (node (lf 101166882300040) (lf 8043681238323460374586) (lf 101166882300040) (lf 101166882300040)) (node (lf 5436465225) (lf 1125974681820889096) (lf 5436465225) (lf 5436465225)) (node (lf 1153058410315055288) (lf 91264028819476) (lf 1153058410315055288) (lf 1153058410315055288)) (node (lf 702645109250031640) (lf 130849266532420) (lf 702645109250031640) (lf 702645109250031640)))) (node (node (node (lf 918828891648401540) (lf 7379481334988652527632) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 65424633159703) (lf 141296774578190) (lf 65424633159703) (lf 65424633159703)) (node (lf 5973401625) (lf 693631316213841932) (lf 5973401625) (lf 5973401625)) (node (lf 3408145) (lf 1125982378402545686) (lf 3408145) (lf 3408145))) (node (node (lf 31337759301641) (lf 8043600157037493141532) (lf 31337759301641) (lf 31337759301641)) (node (lf 4228309023) (lf 91270270189606) (lf 4228309023) (lf 4228309023)) (node (lf 14967070935) (lf 78073110364174) (lf 14967070935) (lf 14967070935)) (node (lf 3440961) (lf 91266444738596) (lf 3440961) (lf 3440961))) (node (node (lf 105014032031887) (lf 7822320299542938452008) (lf 105014032031887) (lf 105014032031887)) (node (lf 114912455614601) (lf 630578717038575624) (lf 114912455614601) (lf 114912455614601)) (node (lf 69826438324303) (lf 9224263827654508593166) (lf 69826438324303) (lf 69826438324303)) (node (lf 3309935) (lf 9076743931454231822374) (lf 3309935) (lf 3309935))) (node (node (lf 1417261) (lf 9372062995410194464846) (lf 1417261) (lf 1417261)) (node (lf 16174948497) (lf 945830694041976840) (lf 16174948497) (lf 16174948497)) (node (lf 139654890217690) (lf 108856349327380) (lf 139654890217690) (lf 139654890217690)) (node (lf 783713201077731358) (lf 1107994367903989830) (lf 783713201077731358) (lf 783713201077731358))))) (node (node (node (node (lf 40134926016521) (lf 837768491234181172) (lf 40134926016521) (lf 40134926016521)) (node (lf 1071961176731410598) (lf 1157533965012746248) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 64327135043605) (lf 5682236762817187397644) (lf 64327135043605) (lf 64327135043605)) (node (lf 140204310388927) (lf 135247849914388) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 113261375783055) (lf 7822176175558769311768) (lf 113261375783055) (lf 113261375783055)) (node (lf 8120639513) (lf 17247928340) (lf 8120639513) (lf 8120639513)) (node (lf 67626072694811) (lf 9224119711366920847372) (lf 67626072694811) (lf 67626072694811)) (node (lf 3293467) (lf 1071941381091786778) (lf 3293467) (lf 3293467))) (node (node (lf 10404224882845128286218) (lf 9298140883638609985564) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 1564861) (lf 115459526115396) (lf 1564861) (lf 1564861)) (node (lf 1827025) (lf 7748326143371455447054) (lf 1827025) (lf 1827025)) (node (lf 3539273) (lf 945864778902454308) (lf 3539273) (lf 3539273))) (node (node (lf 160532187676709) (lf 9150485876150976970798) (lf 160532187676709) (lf 160532187676709)) (node (lf 14027432077) (lf 74773770174472) (lf 14027432077) (lf 14027432077)) (node (lf 66528305913909) (lf 82467935666196) (lf 66528305913909) (lf 66528305913909)) (node (lf 3539321) (lf 1107994367903711282) (lf 3539321) (lf 3539321)))) (node (node (node (lf 900812294652559497) (lf 1080973869248479299) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 11879653521) (lf 1157533965281181708) (lf 11879653521) (lf 11879653521)) (node (lf 65426781003847) (lf 76970377510924) (lf 65426781003847) (lf 65426781003847)) (node (lf 3219847) (lf 82466727821334) (lf 3219847) (lf 3219847))) (node (node (lf 14161240211) (lf 7822338305145354944536) (lf 14161240211) (lf 14161240211)) (node (lf 94905178124558541550665754) (lf 891801247240732698) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 16846119067) (lf 7748524300655548481548) (lf 16846119067) (lf 16846119067)) (node (lf 3326245) (lf 1071941381091901466) (lf 3326245) (lf 3326245))) (node (node (lf 33537051025429) (lf 6863008537417445982238) (lf 33537051025429) (lf 33537051025429)) (node (lf 565315) (lf 141300532576326) (lf 565315) (lf 565315)) (node (lf 66528037642281) (lf 747675608032788494) (lf 66528037642281) (lf 66528037642281)) (node (lf 3424597) (lf 1108016358136594468) (lf 3424597) (lf 3424597))) (node (node (lf 57727112241189) (lf 7896044232040197341236) (lf 57727112241189) (lf 57727112241189)) (node (lf 12322920488879339913230) (lf 693629116385280008) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 140204444672183) (lf 1125984577425457172) (lf 140204444672183) (lf 140204444672183)) (node (lf 3506559) (lf 1126035154961088562) (lf 3506559) (lf 3506559)))) (node (node (node (lf 9887797112474236461066) (lf 5829873768000938803216) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 12617973941) (lf 1157516373229092878) (lf 12617973941) (lf 12617973941)) (node (lf 118211661586583) (lf 8781325796003048243212) (lf 118211661586583) (lf 118211661586583)) (node (lf 3293449) (lf 891795194289471510) (lf 3293449) (lf 3293449))) (node (node (lf 1252047979033067543) (lf 8043537106642709839900) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 4094009373) (lf 115457378631716) (lf 4094009373) (lf 4094009373)) (node (lf 16980353237) (lf 1107962482066882572) (lf 16980353237) (lf 16980353237)) (node (lf 3457325) (lf 945840591123136538) (lf 3457325) (lf 3457325))) (node (node (lf 34636696870935) (lf 8043735266125826129950) (lf 34636696870935) (lf 34636696870935)) (node (lf 13826064583) (lf 141303753916520) (lf 13826064583) (lf 13826064583)) (node (lf 2072781) (lf 891790796243107854) (lf 2072781) (lf 2072781)) (node (lf 3162467) (lf 91267250290726) (lf 3162467) (lf 3162467))) (node (node (lf 3959791627) (lf 8043735281518988918842) (lf 3959791627) (lf 3959791627)) (node (lf 5436448785) (lf 8781397851398063046664) (lf 5436448785) (lf 5436448785)) (node (lf 69827377979483) (lf 1071947978161569812) (lf 69827377979483) (lf 69827377979483)) (node (lf 927825091357073432) (lf 130849669234756) (lf 927825091357073432) (lf 927825091357073432)))) (node (node (node (lf 17043571204107) (lf 8043618164838932889616) (lf 17043571204107) (lf 17043571204107)) (node (lf 135802102669479) (lf 10804822036) (lf 135802102669479) (lf 135802102669479)) (node (lf 14564384981) (lf 76970377641996) (lf 14564384981) (lf 14564384981)) (node (lf 3522833) (lf 891795197376643094) (lf 3522833) (lf 3522833))) (node (node (lf 119307280507017) (lf 7822257242551085383708) (lf 119307280507017) (lf 119307280507017)) (node (lf 8523341855) (lf 1157555957258895398) (lf 8523341855) (lf 8523341855)) (node (lf 14967038159) (lf 675618011847245838) (lf 14967038159) (lf 14967038159)) (node (lf 3547567) (lf 1125991174495322148) (lf 3547567) (lf 3547567))) (node (node (lf 8191075032088930599054) (lf 9371846801737359360040) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 114362699792520) (lf 5682236760618164142088) (lf 114362699792520) (lf 114362699792520)) (node (lf 13503521126143666798638) (lf 9076743918260092289038) (lf 13503521126143666798638) (lf 13503521126143666798638)) (node (lf 3482023) (lf 1125991174495862822) (lf 3482023) (lf 3482023))) (node (node (lf 11879686285) (lf 9372081028500401651824) (lf 11879686285) (lf 11879686285)) (node (lf 1522266157712302146) (lf 7748524298456525225992) (lf 1522266157712302146) (lf 1522266157712302146)) (node (lf 139654822838458) (lf 7785185300) (lf 139654822838458) (lf 139654822838458)) (node (lf 918821190502998046) (lf 1126008766682005574) (lf 918821190502998046) (lf 918821190502998046))))) (node (node (node (node (lf 1188989886728962057) (lf 1144014369366499382) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 3288719377) (lf 1071945231127920648) (lf 3288719377) (lf 3288719377)) (node (lf 102762974726248130400518164) (lf 639588117464072204) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 9445881518900173848766) (lf 1126030756914511892) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 44531361898505) (lf 7822230218754297856024) (lf 44531361898505) (lf 44531361898505)) (node (lf 16711622837) (lf 88520752775190) (lf 16711622837) (lf 16711622837)) (node (lf 12765696389844703002650) (lf 76972793675788) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3473693) (lf 747682203894595610) (lf 3473693) (lf 3473693))) (node (node (lf 87421711769747) (lf 8043537107742221467678) (lf 87421711769747) (lf 87421711769747)) (node (lf 2105535) (lf 17247830084) (lf 2105535) (lf 2105535)) (node (lf 1810641) (lf 9224065669270903930894) (lf 1810641) (lf 1810641)) (node (lf 3539277) (lf 1107994367903711268) (lf 3539277) (lf 3539277))) (node (node (lf 161631296618535) (lf 9150539919346505515054) (lf 161631296618535) (lf 161631296618535)) (node (lf 1695823) (lf 5682272789415183171592) (lf 1695823) (lf 1695823)) (node (lf 1675405039931916340) (lf 1071939182068416532) (lf 1675405039931916340) (lf 1675405039931916340)) (node (lf 3277179) (lf 115456506216498) (lf 3277179) (lf 3277179)))) (node (node (node (lf 1812062219) (lf 963883575726948419) (lf 1812062219) (lf 1812062219)) (node (lf 1378133375436881971) (lf 1157555955514064908) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 103367511432038939215151174) (lf 1071933684510261260) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3285391) (lf 82470351699990) (lf 3285391) (lf 3285391))) (node (node (lf 46732801155093) (lf 6862900449926877265948) (lf 46732801155093) (lf 46732801155093)) (node (lf 137451705696443) (lf 1071945232335880218) (lf 137451705696443) (lf 137451705696443)) (node (lf 8389369947) (lf 9076689873965052117004) (lf 8389369947) (lf 8389369947)) (node (lf 3260711) (lf 891797393312874522) (lf 3260711) (lf 3260711))) (node (node (lf 85835946946058649289785356) (lf 7527109338470707314718) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 11953868503918762827842) (lf 1157562556476244038) (lf 11953868503918762827842) (lf 11953868503918762827842)) (node (lf 1621361844068098088) (lf 8781397854696597929998) (lf 1621361844068098088) (lf 1621361844068098088)) (node (lf 3473751) (lf 1126035154961088548) (lf 3473751) (lf 3473751))) (node (node (lf 57727112224777) (lf 7896161325630509187124) (lf 57727112224777) (lf 57727112224777)) (node (lf 14966972615) (lf 74770146426888) (lf 14966972615) (lf 14966972615)) (node (lf 139654621749430) (lf 108856349065236) (lf 139654621749430) (lf 139654621749430)) (node (lf 783705504496336912) (lf 108859436351556) (lf 783705504496336912) (lf 783705504496336912)))) (node (node (node (lf 112709673787525) (lf 8043483056850111528976) (lf 112709673787525) (lf 112709673787525)) (node (lf 1499191) (lf 1157533965415399438) (lf 1499191) (lf 1499191)) (node (lf 135804116066455) (lf 693631310845132812) (lf 135804116066455) (lf 135804116066455)) (node (lf 3293453) (lf 82471157121046) (lf 3293453) (lf 3293453))) (node (node (lf 118209782210711) (lf 6862972507520915324956) (lf 118209782210711) (lf 118209782210711)) (node (lf 12685107357) (lf 130850541649956) (lf 12685107357) (lf 12685107357)) (node (lf 1826911) (lf 78067741655054) (lf 1826911) (lf 1826911)) (node (lf 3277107) (lf 84670180818970) (lf 3277107) (lf 3277107))) (node (node (lf 52231030431771) (lf 9298140884738121613342) (lf 52231030431771) (lf 52231030431771)) (node (lf 57729259987013) (lf 1157560360137310318) (lf 57729259987013) (lf 57729259987013)) (node (lf 138554572898476) (lf 78073110757390) (lf 138554572898476) (lf 138554572898476)) (node (lf 3309923) (lf 891803992664358950) (lf 3309923) (lf 3309923))) (node (node (lf 7181131823) (lf 9371927876426256826426) (lf 7181131823) (lf 7181131823)) (node (lf 14027448525) (lf 891787497708077064) (lf 14027448525) (lf 14027448525)) (node (lf 69827243630651) (lf 4563812372) (lf 69827243630651) (lf 69827243630651)) (node (lf 837755297094647836) (lf 1126035154961088580) (lf 837755297094647836) (lf 837755297094647836)))) (node (node (node (lf 43433863553039) (lf 8043681215233716191248) (lf 43433863553039) (lf 43433863553039)) (node (lf 135802505322647) (lf 10804936724) (lf 135802505322647) (lf 135802505322647)) (node (lf 14564368585) (lf 1071933684510392332) (lf 14564368585) (lf 14564368585)) (node (lf 3326229) (lf 945838392905187350) (lf 3326229) (lf 3326229))) (node (node (lf 7969822190145161576584) (lf 9297996768450533867548) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 17114325179) (lf 108862456250418) (lf 17114325179) (lf 17114325179)) (node (lf 14966972575) (lf 7305586271203111387150) (lf 14966972575) (lf 14966972575)) (node (lf 3260741) (lf 6979731492) (lf 3260741) (lf 3260741))) (node (node (lf 1318945) (lf 9372080988917983051816) (lf 1318945) (lf 1318945)) (node (lf 14698537165) (lf 7305550239107557474312) (lf 14698537165) (lf 14698537165)) (node (lf 132507191861423) (lf 1107963581578412046) (lf 132507191861423) (lf 132507191861423)) (node (lf 3277173) (lf 1125991174495961126) (lf 3277173) (lf 3277173))) (node (node (lf 3154436111) (lf 725156514947497992) (lf 3154436111) (lf 3154436111)) (node (lf 120410953375891) (lf 9224263824355973709832) (lf 120410953375891) (lf 120410953375891)) (node (lf 14020102025498824769596) (lf 108858631045140) (lf 14020102025498824769596) (lf 14020102025498824769596)) (node (lf 981871586225709086) (lf 1126015363751673938) (lf 981871586225709086) (lf 981871586225709086)))))) (node (node (node (node (node (lf 1204357) (lf 837765192699297838) (lf 1108016358136594536) (lf 1204357)) (node (lf 97318524477583) (lf 88519813136392) (lf 97318524477583) (lf 97318524477583)) (node (lf 119861130453138) (lf 74774576168968) (lf 119861130453138) (lf 119861130453138)) (node (lf 69827243663455) (lf 115455700910100) (lf 69827243663455) (lf 69827243663455))) (node (node (lf 9961593105863934074890) (lf 7379400274593406222360) (lf 9961593105863934074890) (lf 9961593105863934074890)) (node (lf 1107989974220062870) (lf 141300532297748) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 16711884953) (lf 747674508521160716) (lf 16711884953) (lf 16711884953)) (node (lf 3408153) (lf 9224443976037650251798) (lf 3408153) (lf 3408153))) (node (node (lf 50029859676187) (lf 8043699236229295472668) (lf 50029859676187) (lf 50029859676187)) (node (lf 17114325167) (lf 137449758998578) (lf 17114325167) (lf 17114325167)) (node (lf 761945) (lf 9076473702282449567758) (lf 761945) (lf 761945)) (node (lf 3227975) (lf 108856349327396) (lf 3227975) (lf 3227975))) (node (node (lf 1319071) (lf 8043618180232095678508) (lf 1319071) (lf 1319071)) (node (lf 1786062) (lf 675614712372822024) (lf 1786062) (lf 1786062)) (node (lf 139654017433774) (lf 1107963581578510350) (lf 139654017433774) (lf 139654017433774)) (node (lf 3228023) (lf 7785185330) (lf 3228023) (lf 3228023)))) (node (node (node (lf 110512261111941) (lf 963872580610580538) (lf 110512261111941) (lf 110512261111941)) (node (lf 7583703057) (lf 88520081571852) (lf 7583703057) (lf 7583703057)) (node (lf 14765695186) (lf 639588120685297676) (lf 14765695186) (lf 14765695186)) (node (lf 2105599) (lf 693636810550755350) (lf 2105599) (lf 2105599))) (node (node (lf 97316511015053) (lf 7527172385566955733016) (lf 97316511015053) (lf 97316511015053)) (node (lf 67624059232283) (lf 1125988427595989014) (lf 67624059232283) (lf 67624059232283)) (node (lf 14967070931) (lf 891789696731480076) (lf 14967070931) (lf 14967070931)) (node (lf 3440927) (lf 8781397861293667696666) (lf 3440927) (lf 3440927))) (node (node (lf 837756402579759250) (lf 7379481342685233922078) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 1515697) (lf 8657993796) (lf 1515697) (lf 1515697)) (node (lf 1777825) (lf 945833992576598030) (lf 1777825) (lf 1777825)) (node (lf 3539279) (lf 1108000964973576228) (lf 3539279) (lf 3539279))) (node (node (lf 11678318759) (lf 9298276001523035996206) (lf 11678318759) (lf 11678318759)) (node (lf 61028197523471) (lf 9224047651573859532808) (lf 61028197523471) (lf 61028197523471)) (node (lf 66528440148023) (lf 84665750994964) (lf 66528440148023) (lf 66528440148023)) (node (lf 3441021) (lf 135247849914418) (lf 3441021) (lf 3441021)))) (node (node (node (lf 42332338626571) (lf 1117009263874179139) (lf 42332338626571) (lf 42332338626571)) (node (lf 31339638579237) (lf 1157562552583929868) (lf 31339638579237) (lf 31339638579237)) (node (lf 135804250415303) (lf 675616912335618060) (lf 135804250415303) (lf 135804250415303)) (node (lf 3416479) (lf 747680006079299606) (lf 3416479) (lf 3416479))) (node (node (lf 1237015) (lf 8043492070646436053020) (lf 1237015) (lf 1237015)) (node (lf 4094124085) (lf 10804936740) (lf 4094124085) (lf 4094124085)) (node (lf 8389369933) (lf 9076743917160580661260) (lf 8389369933) (lf 8389369933)) (node (lf 3162411) (lf 1107970178647883802) (lf 3162411) (lf 3162411))) (node (node (lf 846764701413228684) (lf 9150422816960100646942) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 47834058006599) (lf 115456506216481) (lf 47834058006599) (lf 47834058006599)) (node (lf 1007723) (lf 891790796242960398) (lf 1007723) (lf 1007723)) (node (lf 3375457) (lf 1071947978161668134) (lf 3375457) (lf 3375457))) (node (node (lf 96768366002312) (lf 9298276004821570879540) (lf 96768366002312) (lf 96768366002312)) (node (lf 16040714383) (lf 1071931485487136776) (lf 16040714383) (lf 16040714383)) (node (lf 66528440393833) (lf 135247849357332) (lf 66528440393833) (lf 66528440393833)) (node (lf 981863889644314640) (lf 115456506216516) (lf 981863889644314640) (lf 981863889644314640)))) (node (node (node (lf 112711552966797) (lf 8043492064049366286352) (lf 112711552966797) (lf 112711552966797)) (node (lf 65424633258023) (lf 78073110470670) (lf 65424633258023) (lf 65424633258023)) (node (lf 1777753) (lf 7748326142271943819276) (lf 1777753) (lf 1777753)) (node (lf 3293455) (lf 1071939182068793366) (lf 3293455) (lf 3293455))) (node (node (lf 963870386419851410) (lf 7822230220953321111580) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 4228341815) (lf 141303753916452) (lf 4228341815) (lf 4228341815)) (node (lf 8523604055) (lf 945833992576466958) (lf 8523604055) (lf 8523604055)) (node (lf 3391803) (lf 91264028819492) (lf 3391803) (lf 3391803))) (node (node (lf 87421577519247) (lf 9150368779262130241576) (lf 87421577519247) (lf 87421577519247)) (node (lf 57729259970569) (lf 137447611514996) (lf 57729259970569) (lf 57729259970569)) (node (lf 69826572574799) (lf 8781541969884674048014) (lf 69826572574799) (lf 69826572574799)) (node (lf 3211631) (lf 945847188192903206) (lf 3211631) (lf 3211631))) (node (node (lf 1342130966160048138) (lf 9372062992111659581512) (lf 1342130966160048138) (lf 1342130966160048138)) (node (lf 14027432081) (lf 1107960283043086344) (lf 14027432081) (lf 14027432081)) (node (lf 140204713140443) (lf 7785037844) (lf 140204713140443) (lf 140204713140443)) (node (lf 1116978477548462108) (lf 9224317901636362715206) (lf 1116978477548462108) (lf 1116978477548462108))))) (node (node (node (node (lf 1122313) (lf 963865983540813870) (lf 1122313) (lf 1122313)) (node (lf 131404458746023) (lf 88519813398536) (lf 131404458746023) (lf 131404458746023)) (node (lf 64327135158341) (lf 9224443968341068857352) (lf 64327135158341) (lf 64327135158341)) (node (lf 140204578889967) (lf 1126015363751493652) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 113811198828687) (lf 7379409281792660979736) (lf 113811198828687) (lf 113811198828687)) (node (lf 3825639465) (lf 130852689133588) (lf 3825639465) (lf 3825639465)) (node (lf 51133398278171) (lf 8781397853597086302220) (lf 51133398278171) (lf 51133398278171)) (node (lf 3195163) (lf 891797393312612378) (lf 3195163) (lf 3195163))) (node (node (lf 50029859659787) (lf 9298122869240100470812) (lf 50029859659787) (lf 50029859659787)) (node (lf 499769) (lf 108860308766788) (lf 499769) (lf 499769)) (node (lf 106390194915959185433296928) (lf 693632411296284686) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3375433) (lf 7785185316) (lf 3375433) (lf 3375433))) (node (node (lf 29140078370853) (lf 7822230230848925761582) (lf 29140078370853) (lf 29140078370853)) (node (lf 1495245659191222284) (lf 74770146295816) (lf 1495245659191222284) (lf 1495245659191222284)) (node (lf 16175194321) (lf 82465788182548) (lf 16175194321) (lf 16175194321)) (node (lf 3342711) (lf 108858631045170) (lf 3342711) (lf 3342711)))) (node (node (node (lf 900803498022609028) (lf 1144016568389754938) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 16174686383) (lf 88520081833996) (lf 16174686383) (lf 16174686383)) (node (lf 48934106587159) (lf 76968230027276) (lf 48934106587159) (lf 48934106587159)) (node (lf 3162371) (lf 693636813771980822) (lf 3162371) (lf 3162371))) (node (node (lf 7674638256168252833928) (lf 8855337958876459368472) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 8254873651) (lf 84671052791834) (lf 8254873651) (lf 8254873651)) (node (lf 16846119123) (lf 76973599129612) (lf 16846119123) (lf 16846119123)) (node (lf 3227941) (lf 891797393312727066) (lf 3227941) (lf 3227941))) (node (node (lf 981886983952621714) (lf 7379508364282998194206) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 2105521) (lf 141304022384708) (lf 2105521) (lf 2105521)) (node (lf 876611) (lf 1107963581577854990) (lf 876611) (lf 876611)) (node (lf 3293523) (lf 135247849914404) (lf 3293523) (lf 3293523))) (node (node (lf 26940786663461) (lf 8043600170231632674868) (lf 26940786663461) (lf 26940786663461)) (node (lf 12322920481182758518798) (lf 693629113969360904) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 1684412239320891446) (lf 84669374873620) (lf 1684412239320891446) (lf 1684412239320891446)) (node (lf 3359103) (lf 1126030756914511922) (lf 3359103) (lf 3359103)))) (node (node (node (lf 42333143965709) (lf 1144050653250650179) (lf 42333143965709) (lf 42333143965709)) (node (lf 64324987412501) (lf 88520215789582) (lf 64324987412501) (lf 64324987412501)) (node (lf 135804653068499) (lf 7305586270103599759372) (lf 135804653068499) (lf 135804653068499)) (node (lf 3547567) (lf 747680009300525078) (lf 3547567) (lf 3547567))) (node (node (lf 47832447049751) (lf 9371657643955939688476) (lf 47832447049751) (lf 47832447049751)) (node (lf 4094074925) (lf 141300532297764) (lf 4094074925) (lf 4094074925)) (node (lf 14832853197) (lf 1125976880844701708) (lf 14832853197) (lf 14832853197)) (node (lf 3309867) (lf 8781541976481743814682) (lf 3309867) (lf 3309867))) (node (node (lf 990895282853224588) (lf 8043681222930297585694) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 1468220762757849154) (lf 130852689133672) (lf 1468220762757849154) (lf 1468220762757849154)) (node (lf 16980517069) (lf 78073110609934) (lf 16980517069) (lf 16980517069)) (node (lf 3490145) (lf 891803990382641190) (lf 3490145) (lf 3490145))) (node (node (lf 3959808045) (lf 9298059835337991585850) (lf 3959808045) (lf 3959808045)) (node (lf 5436465169) (lf 747672308289945608) (lf 5436465169) (lf 5436465169)) (node (lf 140754200232120) (lf 891803990382395412) (lf 140754200232120) (lf 140754200232120)) (node (lf 711652308504789016) (lf 7785480260) (lf 711652308504789016) (lf 711652308504789016)))) (node (node (node (lf 918828892453732493) (lf 7822230214356251344912) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 93694038668630720082395158) (lf 1157562552718147598) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 5973385241) (lf 9076491715581447454732) (lf 5973385241) (lf 5973385241)) (node (lf 3440913) (lf 7748524306153106620438) (lf 3440913) (lf 3440913))) (node (node (lf 84628054252200188107210772) (lf 7379535384781250838556) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 8523341879) (lf 141298384797734) (lf 8523341879) (lf 8523341879)) (node (lf 14967070927) (lf 1107963581577723918) (lf 14967070927) (lf 14967070927)) (node (lf 3473729) (lf 1071947978161569828) (lf 3473729) (lf 3473729))) (node (node (lf 105014031999119) (lf 8855337967672552390696) (lf 105014031999119) (lf 105014031999119)) (node (lf 119310502125705) (lf 630578717978099720) (lf 119310502125705) (lf 119310502125705)) (node (lf 69826438324271) (lf 945833994053369870) (lf 69826438324271) (lf 69826438324271)) (node (lf 3342703) (lf 9224317884044176670758) (lf 3342703) (lf 3342703))) (node (node (lf 4094009381) (lf 9150666041026793046100) (lf 4094009381) (lf 4094009381)) (node (lf 1728595) (lf 74773770567688) (lf 1728595) (lf 1728595)) (node (lf 139654890217658) (lf 115454224400404) (lf 139654890217658) (lf 139654890217658)) (node (lf 810734798842003486) (lf 1126008766681907270) (lf 810734798842003486) (lf 810734798842003486))))) (node (node (node (node (lf 40134926082057) (lf 900818886352986164) (lf 40134926082057) (lf 40134926082057)) (node (lf 1071953480082833550) (lf 945844441561317384) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 102762974726248130400632900) (lf 639588115316588556) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 9445881521099734106334) (lf 137447141605396) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 113261375897743) (lf 7379472332187444281368) (lf 113261375897743) (lf 113261375897743)) (node (lf 12416639145) (lf 137449758998548) (lf 12416639145) (lf 12416639145)) (node (lf 12765696389844770185298) (lf 76970377756684) (lf 12765696389844770185298) (lf 12765696389844770185298)) (node (lf 3375389) (lf 84670180261914) (lf 3375389) (lf 3375389))) (node (node (lf 10404368998033204142090) (lf 9371927859933582409756) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 1564857) (lf 115457378631748) (lf 1564857) (lf 1564857)) (node (lf 2105567) (lf 693632414920163342) (lf 2105567) (lf 2105567)) (node (lf 3391821) (lf 108858631045156) (lf 3391821) (lf 3391821))) (node (node (lf 1368103) (lf 9371846805035894243374) (lf 1368103) (lf 1368103)) (node (lf 1810637) (lf 1071931485487005704) (lf 1810637) (lf 1810637)) (node (lf 68727329169461) (lf 891795194289242132) (lf 68727329169461) (lf 68727329169461)) (node (lf 3187075) (lf 1126008766681628722) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1006739467) (lf 1117002666804314179) (lf 1006739467) (lf 1006739467)) (node (lf 16174686377) (lf 945844441829752844) (lf 16174686377) (lf 16174686377)) (node (lf 47834326425623) (lf 891789696731086860) (lf 47834326425623) (lf 47834326425623)) (node (lf 3227907) (lf 82467935780886) (lf 3227907) (lf 3227907))) (node (node (lf 115459056910483) (lf 9372080980121890029592) (lf 115459056910483) (lf 115459056910483)) (node (lf 138001394393243) (lf 945844442769276954) (lf 138001394393243) (lf 138001394393243)) (node (lf 9224371956933029675162) (lf 891789699013197836) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3162407) (lf 84670180376602) (lf 3162407) (lf 3162407))) (node (node (lf 51129237069845) (lf 7379517371482252951582) (lf 51129237069845) (lf 51129237069845)) (node (lf 581699) (lf 1157555959406379078) (lf 581699) (lf 581699)) (node (lf 62129453998121) (lf 7305658328797149446158) (lf 62129453998121) (lf 62129453998121)) (node (lf 3539285) (lf 1126030756914511908) (lf 3539285) (lf 3539285))) (node (node (lf 57727649128487) (lf 8043618184630142189620) (lf 57727649128487) (lf 57727649128487)) (node (lf 14027448519) (lf 8781343808202534502408) (lf 14027448519) (lf 14027448519)) (node (lf 136905775308983) (lf 91262015537172) (lf 136905775308983) (lf 136905775308983)) (node (lf 3539327) (lf 945864778902454340) (lf 3539327) (lf 3539327)))) (node (node (node (lf 9887797121270329483274) (lf 6862891436130552741904) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 1507509) (lf 88520215904270) (lf 1507509) (lf 1507509)) (node (lf 135804116164759) (lf 675616917704327180) (lf 135804116164759) (lf 135804116164759)) (node (lf 3326217) (lf 945838390623223830) (lf 3326217) (lf 3326217))) (node (node (lf 1252047979033116695) (lf 6862963500321660567580) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 8389107757) (lf 141301337702436) (lf 8389107757) (lf 8389107757)) (node (lf 14832803997) (lf 1125976880844800012) (lf 14832803997) (lf 14832803997)) (node (lf 3162419) (lf 8781596019677272358938) (lf 3162419) (lf 3162419))) (node (node (lf 52228882915351) (lf 8043744273325080887326) (lf 52228882915351) (lf 52228882915351)) (node (lf 14362935495) (lf 137449758998632) (lf 14362935495) (lf 14362935495)) (node (lf 2072749) (lf 945833992576860174) (lf 2072749) (lf 2072749)) (node (lf 3195235) (lf 1107976775717650470) (lf 3195235) (lf 3195235))) (node (node (lf 7181131821) (lf 8855419042361449857082) (lf 7181131821) (lf 7181131821)) (node (lf 7583965257) (lf 747672312719130632) (lf 7583965257) (lf 7583965257)) (node (lf 69827377979451) (lf 91267250044948) (lf 69827377979451) (lf 69827377979451)) (node (lf 1116976278525206552) (lf 1126030756914511940) (lf 1116976278525206552) (lf 1116976278525206552)))) (node (node (node (lf 25839664226315) (lf 7527172381168909221904) (lf 25839664226315) (lf 25839664226315)) (node (lf 135802102669463) (lf 17247272980) (lf 135802102669463) (lf 135802102669463)) (node (lf 14564384969) (lf 891789696731217932) (lf 14564384969) (lf 14564384969)) (node (lf 3178773) (lf 9224263832052555104278) (lf 3178773) (lf 3178773))) (node (node (lf 119309428007063) (lf 8043618171436002656284) (lf 119309428007063) (lf 119309428007063)) (node (lf 12819325111) (lf 1157560355305472038) (lf 12819325111) (lf 12819325111)) (node (lf 17114587351) (lf 6124994650483552600078) (lf 17114587351) (lf 17114587351)) (node (lf 3178821) (lf 4563812388) (lf 3178821) (lf 3178821))) (node (node (lf 8191210140627843104918) (lf 8855392010868080934952) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 118760746303624) (lf 639585916293333000) (lf 118760746303624) (lf 118760746303624)) (node (lf 13503584176538449985582) (lf 9224317870850037137422) (lf 13503584176538449985582) (lf 13503584176538449985582)) (node (lf 3506545) (lf 1071947978564812838) (lf 3506545) (lf 3506545))) (node (node (lf 12684992653) (lf 9372081032898448162936) (lf 12684992653) (lf 12684992653)) (node (lf 1522266157846519874) (lf 891787499989942280) (lf 1522266157846519874) (lf 1522266157846519874)) (node (lf 2072701) (lf 135247849619476) (lf 2072701) (lf 2072701)) (node (lf 927828389891956766) (lf 9224480031222948347974) (lf 927828389891956766) (lf 927828389891956766))))) (node (node (node (node (lf 84122371432581) (lf 900822184887869498) (lf 84122371432581) (lf 84122371432581)) (node (lf 3288703017) (lf 725157614727577612) (lf 3288703017) (lf 3288703017)) (node (lf 120960776315090) (lf 7305550241306580729868) (lf 120960776315090) (lf 120960776315090)) (node (lf 1056895) (lf 135247850012692) (lf 1056895) (lf 1056895))) (node (node (lf 82209907429036952849072140) (lf 7896017195049270280216) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 12416524441) (lf 88520752922646) (lf 12416524441) (lf 12416524441)) (node (lf 14832853203) (lf 1071933684510507020) (lf 14832853203) (lf 14832853203)) (node (lf 3490077) (lf 747682205102555162) (lf 3490077) (lf 3490077))) (node (node (lf 120407194837147) (lf 6862963501421172195358) (lf 120407194837147) (lf 120407194837147)) (node (lf 1548473) (lf 130852689133636) (lf 1548473) (lf 1548473)) (node (lf 2105565) (lf 747675606019506190) (lf 2105565) (lf 2105565)) (node (lf 3359055) (lf 1126008766681628708) (lf 3359055) (lf 3359055))) (node (node (lf 161631833489447) (lf 9298113871936450363438) (lf 161631833489447) (lf 161631833489447)) (node (lf 61028331806791) (lf 675614713312362504) (lf 61028331806791) (lf 61028331806791)) (node (lf 1675407238955171892) (lf 82471156891668) (lf 1675407238955171892) (lf 1675407238955171892)) (node (lf 3342715) (lf 1108000964973576242) (lf 3342715) (lf 3342715)))) (node (node (node (lf 122891) (lf 1080977167783411779) (lf 122891) (lf 122891)) (node (lf 168228903354419) (lf 88520082227212) (lf 168228903354419) (lf 168228903354419)) (node (lf 103366625961301253300994070) (lf 76973598736396) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 3293443) (lf 1071939182068531222) (lf 3293443) (lf 3293443))) (node (node (lf 46732801187861) (lf 7379409283991684235292) (lf 46732801187861) (lf 46732801187861)) (node (lf 1126004373065261210) (lf 88521021751322) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 6241869853) (lf 9224263826554996965388) (lf 6241869853) (lf 6241869853)) (node (lf 3309863) (lf 945840589646626842) (lf 3309863) (lf 3309863))) (node (node (lf 85837127537679366701088780) (lf 7600896314765679738910) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1459208065542299714) (lf 115459526295634) (lf 1459208065542299714) (lf 1459208065542299714)) (node (lf 1621357445551554600) (lf 747675611254013966) (lf 1621357445551554600) (lf 1621357445551554600)) (node (lf 3359067) (lf 91264028917798) (lf 3359067) (lf 3359067))) (node (node (lf 89464347826477860678582280) (lf 8855392017465150701620) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 16040714439) (lf 74771354386440) (lf 16040714439) (lf 16040714439)) (node (lf 136356019486902) (lf 115454224138260) (lf 136356019486902) (lf 136356019486902)) (node (lf 837748700024881168) (lf 1107994367903711300) (lf 837748700024881168) (lf 837748700024881168)))) (node (node (node (lf 112710479126669) (lf 6346391609265000529936) (lf 112710479126669) (lf 112710479126669)) (node (lf 31339772796967) (lf 945844441963970574) (lf 31339772796967) (lf 31339772796967)) (node (lf 9076798002144061571270) (lf 6125012663782550487052) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3162383) (lf 1125982378402398230) (lf 3162383) (lf 3162383))) (node (node (lf 819742003801809042) (lf 7379481341585722294300) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 16980091067) (lf 141303216980004) (lf 16980091067) (lf 16980091067)) (node (lf 6376087631) (lf 747675606019375118) (lf 6376087631) (lf 6376087631)) (node (lf 3309875) (lf 9076870025646728658970) (lf 3309875) (lf 3309875))) (node (node (lf 52228882882575) (lf 9371927861033094037534) (lf 52228882882575) (lf 52228882882575)) (node (lf 40136939708425) (lf 1157562559160598638) (lf 40136939708425) (lf 40136939708425)) (node (lf 1957999) (lf 1107963581578117134) (lf 1957999) (lf 1957999)) (node (lf 3342691) (lf 8781541983078813581350) (lf 3342691) (lf 3342691))) (node (node (lf 7181033483) (lf 8855365006862502707272) (lf 7181033483) (lf 7181033483)) (node (lf 14027448521) (lf 945830694041829384) (lf 14027448521) (lf 14027448521)) (node (lf 69827243499579) (lf 108856349179924) (lf 69827243499579) (lf 69827243499579)) (node (lf 900805692213452828) (lf 945864780378947654) (lf 900805692213452828) (lf 900805692213452828)))) (node (node (node (lf 25840603750411) (lf 9371846788543219826704) (lf 25840603750411) (lf 25840603750411)) (node (lf 135801968320663) (lf 17247387668) (lf 135801968320663) (lf 135801968320663)) (node (lf 16711885013) (lf 76973598867468) (lf 16711885013) (lf 16711885013)) (node (lf 3211543) (lf 1071939182069088278) (lf 3211543) (lf 3211543))) (node (node (lf 972878685320454280) (lf 9371783744745506291740) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 12819292335) (lf 115459526115378) (lf 12819292335) (lf 12819292335)) (node (lf 17114587295) (lf 7748308128972945932302) (lf 17114587295) (lf 17114587295)) (node (lf 3293509) (lf 130849266090020) (lf 3293509) (lf 3293509))) (node (node (lf 270367) (lf 7600842279266732589100) (lf 270367) (lf 270367)) (node (lf 14631420108) (lf 7748272096877392019464) (lf 14631420108) (lf 14631420108)) (node (lf 140203773255855) (lf 1125977980356329486) (lf 140203773255855) (lf 140203773255855)) (node (lf 3309941) (lf 108856349327410) (lf 3309941) (lf 3309941))) (node (node (lf 7449468967) (lf 725157614459142152) (lf 7449468967) (lf 7449468967)) (node (lf 119861130461395) (lf 945830695518486536) (lf 119861130461395) (lf 119861130461395)) (node (lf 16980598973) (lf 1071965570347876372) (lf 16980598973) (lf 16980598973)) (node (lf 1116979577060089886) (lf 1071972167820623954) (lf 1116979577060089886) (lf 1116979577060089886)))))) (node (node (node (node (node (lf 1196164) (lf 900815587818102830) (lf 1126030756914511976) (lf 1196164)) (node (lf 131403519221927) (lf 141296371269640) (lf 131403519221927) (lf 131403519221927)) (node (lf 1744981) (lf 1107960283043528712) (lf 1744981) (lf 1744981)) (node (lf 115457138711704186634616894) (lf 1071972167417741332) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 9961593105864873598986) (lf 8043483061248158040088) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 3825655861) (lf 115459526115348) (lf 3825655861) (lf 3825655861)) (node (lf 9150562459341049888920) (lf 7305658327697637818380) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 3424537) (lf 747682203089272858) (lf 3424537) (lf 3424537))) (node (node (lf 50029725442059) (lf 8043708243428550230044) (lf 50029725442059) (lf 50029725442059)) (node (lf 17114325151) (lf 141304022384690) (lf 17114325151) (lf 17114325151)) (node (lf 761937) (lf 9224047654872394416142) (lf 761937) (lf 761937)) (node (lf 3260743) (lf 115454224400420) (lf 3260743) (lf 3260743))) (node (node (lf 1319069) (lf 8855364991469339918380) (lf 1319069) (lf 1319069)) (node (lf 1679437) (lf 693629111150739464) (lf 1679437) (lf 1679437)) (node (lf 1974385) (lf 1125977980356427790) (lf 1974385) (lf 1974385)) (node (lf 3252619) (lf 135247849619506) (lf 3252619) (lf 3252619)))) (node (node (node (lf 110512261177481) (lf 981886979388497978) (lf 110512261177481) (lf 110512261177481)) (node (lf 11879702701) (lf 141296639705100) (lf 11879702701) (lf 11879702701)) (node (lf 14765719765) (lf 9224011624975863758860) (lf 14765719765) (lf 14765719765)) (node (lf 2105597) (lf 7305604289999667413014) (lf 2105597) (lf 2105597))) (node (node (lf 7674566190327676371080) (lf 7822320290746845429784) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 4228341787) (lf 88521021095962) (lf 4228341787) (lf 4228341787)) (node (lf 138003676356819) (lf 945832893065232396) (lf 138003676356819) (lf 138003676356819)) (node (lf 3490079) (lf 747682208323780634) (lf 3490079) (lf 3490079))) (node (node (lf 981871590655615122) (lf 8043564129339985739806) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 1515681) (lf 17247928388) (lf 1515681) (lf 1515681)) (node (lf 2105553) (lf 78072305188878) (lf 2105553) (lf 2105553)) (node (lf 3162451) (lf 1126015363751493668) (lf 3162451) (lf 3162451))) (node (node (lf 12215189671) (lf 9372062977818008420398) (lf 12215189671) (lf 12215189671)) (node (lf 61029271330831) (lf 693629111821877256) (lf 61029271330831) (lf 61029271330831)) (node (lf 69826975031351) (lf 84666958954516) (lf 69826975031351) (lf 69826975031351)) (node (lf 3473789) (lf 137447141605426) (lf 3473789) (lf 3473789)))) (node (node (node (lf 42333143932939) (lf 1144030862041055299) (lf 42333143932939) (lf 42333143932939)) (node (lf 33538661834789) (lf 88520215658510) (lf 33538661834789) (lf 33538661834789)) (node (lf 119311441649815) (lf 6124994649384040972300) (lf 119311441649815) (lf 119311441649815)) (node (lf 3449251) (lf 7305658333195195957270) (lf 3449251) (lf 3449251))) (node (node (lf 30238650343447) (lf 8855148809891132719132) (lf 30238650343447) (lf 30238650343447)) (node (lf 4094124077) (lf 10805084196) (lf 4094124077) (lf 4094124077)) (node (lf 6241755165) (lf 1071933684510949388) (lf 6241755165) (lf 6241755165)) (node (lf 3195179) (lf 1125984577425801242) (lf 3195179) (lf 3195179))) (node (node (lf 990879889489084556) (lf 9297996769550045495326) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 12027664488512367419458) (lf 115459526393938) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 2072817) (lf 945833992576712718) (lf 2072817) (lf 2072817)) (node (lf 3408225) (lf 91267250143270) (lf 3408225) (lf 3408225))) (node (node (lf 101166412513416) (lf 9372080995515052818484) (lf 101166412513416) (lf 101166412513416)) (node (lf 8781650092566125265038) (lf 74774575611912) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 113643749955258445145505848) (lf 137447141048340) (lf 113643749955258445145505848) (lf 113643749955258445145505848)) (node (lf 1080943082922860560) (lf 1108000964973576260) (lf 1080943082922860560) (lf 1080943082922860560)))) (node (node (node (lf 774704907479523460) (lf 7379454313390888255504) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 65424633258007) (lf 88520216444942) (lf 65424633258007) (lf 65424633258007)) (node (lf 5973401685) (lf 693631315408535564) (lf 5973401685) (lf 5973401685)) (node (lf 3326223) (lf 82471157268502) (lf 3326223) (lf 3326223))) (node (node (lf 1253401) (lf 6863008536317934354460) (lf 1253401) (lf 1253401)) (node (lf 4228341791) (lf 137449758998564) (lf 4228341791) (lf 4228341791)) (node (lf 6375989279) (lf 78072305057806) (lf 6375989279) (lf 6375989279)) (node (lf 3350935) (lf 891803990382395428) (lf 3350935) (lf 3350935))) (node (node (lf 105014032031895) (lf 7379508369780556333096) (lf 105014032031895) (lf 105014032031895)) (node (lf 99135754527527676485877828) (lf 141304022384756) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 69826572574767) (lf 891790799330131982) (lf 69826572574767) (lf 69826572574767)) (node (lf 3244399) (lf 8781596026274342125606) (lf 3244399) (lf 3244399))) (node (node (lf 1342130966965354506) (lf 9372081006510169096264) (lf 1342130966965354506) (lf 1342130966965354506)) (node (lf 16174948553) (lf 1125974681821003784) (lf 16174948553) (lf 16174948553)) (node (lf 139105067032763) (lf 135247849472020) (lf 139105067032763) (lf 139105067032763)) (node (lf 1144000075715338268) (lf 1071965570348154950) (lf 1144000075715338268) (lf 1144000075715338268))))) (node (node (node (node (lf 22541666230281) (lf 981880382318731310) (lf 22541666230281) (lf 22541666230281)) (node (lf 131403384938639) (lf 141296371531784) (lf 131403384938639) (lf 131403384938639)) (node (lf 46734814781461) (lf 1125974681821544456) (lf 46734814781461) (lf 46734814781461)) (node (lf 140204578889951) (lf 130849266532372) (lf 140204578889951) (lf 140204578889951))) (node (node (lf 95668115996815) (lf 8043492068447412797464) (lf 95668115996815) (lf 95668115996815)) (node (lf 3825541145) (lf 10805477396) (lf 3825541145) (lf 3825541145)) (node (lf 67626206978075) (lf 747674511742386188) (lf 67626206978075) (lf 67626206978075)) (node (lf 3244315) (lf 945840589646364698) (lf 3244315) (lf 3244315))) (node (node (lf 50031738740763) (lf 8855419025868775440412) (lf 50031738740763) (lf 50031738740763)) (node (lf 499761) (lf 141300532297796) (lf 499761) (lf 499761)) (node (lf 1827037) (lf 693632412504244238) (lf 1827037) (lf 1827037)) (node (lf 3424585) (lf 135247849619492) (lf 3424585) (lf 3424585))) (node (node (lf 160531650773029) (lf 7600959373956556062766) (lf 160531650773029) (lf 160531650773029)) (node (lf 12249052440094493409292) (lf 74771354255368) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 1153054011731607728) (lf 747680004065902612) (lf 1153054011731607728) (lf 1153054011731607728)) (node (lf 3424633) (lf 1071965570347876402) (lf 3424633) (lf 3424633)))) (node (node (node (lf 900812294115631236) (lf 927851479636181059) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 11879686289) (lf 141296639967244) (lf 11879686289) (lf 11879686289)) (node (lf 65426915254343) (lf 747674506507747340) (lf 65426915254343) (lf 65426915254343)) (node (lf 3187075) (lf 9224065673668950442006) (lf 3187075) (lf 3187075))) (node (node (lf 10403111059) (lf 9298059816646293913624) (lf 10403111059) (lf 10403111059)) (node (lf 67623924949019) (lf 88521021358106) (lf 67623924949019) (lf 67623924949019)) (node (lf 14698569883) (lf 1107962482066489356) (lf 14698569883) (lf 14698569883)) (node (lf 3260709) (lf 945840589646479386) (lf 3260709) (lf 3260709))) (node (node (lf 1286173) (lf 7822230222052832739358) (lf 1286173) (lf 1286173)) (node (lf 2105505) (lf 945864784204152902) (lf 2105505) (lf 2105505)) (node (lf 23757406274) (lf 1125977980355772430) (lf 23757406274) (lf 23757406274)) (node (lf 3342675) (lf 137447141605412) (lf 3342675) (lf 3342675))) (node (node (lf 31338833174565) (lf 7379535397975390371892) (lf 31338833174565) (lf 31338833174565)) (node (lf 12322920488879407095822) (lf 7305604282303086018568) (lf 12322920488879407095822) (lf 12322920488879407095822)) (node (lf 1684415537855774774) (lf 1071941381091704852) (lf 1684415537855774774) (lf 1684415537855774774)) (node (lf 3383707) (lf 135247850012722) (lf 3383707) (lf 3383707)))) (node (node (node (lf 42334217707533) (lf 7379382255796850196496) (lf 42334217707533) (lf 42334217707533)) (node (lf 64324987297813) (lf 141296773922830) (lf 64324987297813) (lf 64324987297813)) (node (lf 122609976631447) (lf 7748308127873434304524) (lf 122609976631447) (lf 122609976631447)) (node (lf 3178761) (lf 9224119716864478986262) (lf 3178761) (lf 3178761))) (node (node (lf 1252030385236410391) (lf 6862945485923151052828) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 4094074909) (lf 115454224138273) (lf 4094074909) (lf 4094074909)) (node (lf 14832853149) (lf 9076870017950147264524) (lf 14832853149) (lf 14832853149)) (node (lf 3326251) (lf 891797396399898650) (lf 3326251) (lf 3326251))) (node (node (lf 1302559) (lf 8043699237328807100446) (lf 1302559) (lf 1302559)) (node (lf 118211393167559) (lf 141303216980072) (lf 118211393167559) (lf 118211393167559)) (node (lf 16980517037) (lf 1107963581577969678) (lf 16980517037) (lf 16980517037)) (node (lf 3514795) (lf 945847186716393510) (lf 3514795) (lf 3514795))) (node (node (lf 3154485259) (lf 9371846811632964010042) (lf 3154485259) (lf 3154485259)) (node (lf 5436448841) (lf 7305658325498614562824) (lf 5436448841) (lf 5436448841)) (node (lf 2056315) (lf 945847186716147732) (lf 2056315) (lf 2056315)) (node (lf 837753098071392280) (lf 135247849914436) (lf 837753098071392280) (lf 837753098071392280)))) (node (node (node (lf 918828892453707908) (lf 7379517363785671557136) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 93696104730989123407757334) (lf 88520752545812) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 5973286937) (lf 747674506507878412) (lf 5973286937) (lf 5973286937)) (node (lf 3457297) (lf 891795196571336726) (lf 3457297) (lf 3457297))) (node (node (lf 84628054252200188107210760) (lf 7527109337371195686940) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 4228243487) (lf 1157533967026012198) (lf 4228243487) (lf 4228243487)) (node (lf 17114587355) (lf 1125977980355641358) (lf 17114587355) (lf 17114587355)) (node (lf 3506497) (lf 91267250044964) (lf 3506497) (lf 3506497))) (node (node (lf 122606218043535) (lf 9150485872852442087464) (lf 122606218043535) (lf 122606218043535)) (node (lf 118761216090310) (lf 630578722407284744) (lf 118761216090310) (lf 118761216090310)) (node (lf 69826438094895) (lf 8781596013080202592270) (lf 69826438094895) (lf 69826438094895)) (node (lf 3408241) (lf 1071947978162110502) (lf 3408241) (lf 3408241))) (node (node (lf 3020201997) (lf 9372081013107238862932) (lf 3020201997) (lf 3020201997)) (node (lf 12470404365078758056002) (lf 1071931485487398920) (lf 12470404365078758056002) (lf 12470404365078758056002)) (node (lf 1144052860663316666) (lf 6979878932) (lf 1144052860663316666) (lf 1144052860663316666)) (node (lf 837756396606275614) (lf 1071965570750857286) (lf 837756396606275614) (lf 837756396606275614))))) (node (node (node (node (lf 1188989885655154697) (lf 1116991671687995444) (lf 1188989885655154697) (lf 1188989885655154697)) (node (lf 1071961176731410574) (lf 88519813693448) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 102762089264516544363790356) (lf 6124958620587021942796) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 9445881521099733975230) (lf 130849669234708) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 1187857) (lf 6862999526919656341528) (lf 1187857) (lf 1187857)) (node (lf 12416639129) (lf 725164212468531222) (lf 12416639129) (lf 12416639129)) (node (lf 12765570287955625000986) (lf 891789696731332620) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 3391773) (lf 1107970178647621658) (lf 3391773) (lf 3391773))) (node (node (lf 10404369013426366930954) (lf 6862945487022662680606) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 1564849) (lf 141301337702468) (lf 1564849) (lf 1564849)) (node (lf 1826977) (lf 8781343811501069385742) (lf 1826977) (lf 1826977)) (node (lf 3440973) (lf 1071965570347876388) (lf 3440973) (lf 3440973))) (node (node (lf 30239724216359) (lf 9150512897748741242926) (lf 30239724216359) (lf 30239724216359)) (node (lf 14832738445) (lf 74774575480840) (lf 14832738445) (lf 14832738445)) (node (lf 1675407239156768852) (lf 945838390622994452) (lf 1675407239156768852) (lf 1675407239156768852)) (node (lf 3219847) (lf 115455700910130) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1812045835) (lf 1144024264971190339) (lf 1812045835) (lf 1812045835)) (node (lf 16174686353) (lf 1157540562351046668) (lf 16174686353) (lf 16174686353)) (node (lf 65426781003799) (lf 945832893064839180) (lf 65426781003799) (lf 65426781003799)) (node (lf 3252619) (lf 891795194289356822) (lf 3252619) (lf 3252619))) (node (node (lf 29139004497941) (lf 6346391615862070296604) (lf 29139004497941) (lf 29139004497941)) (node (lf 138001528610971) (lf 1157540563290570778) (lf 138001528610971) (lf 138001528610971)) (node (lf 6241869909) (lf 8781541968785162420236) (lf 6241869909) (lf 6241869909)) (node (lf 3211559) (lf 1107970178647736346) (lf 3211559) (lf 3211559))) (node (node (lf 33537051025421) (lf 8043600158137004769310) (lf 33537051025421) (lf 33537051025421)) (node (lf 680003) (lf 141300532674630) (lf 680003) (lf 680003)) (node (lf 66527500509225) (lf 7748380186566983991310) (lf 66527500509225) (lf 66527500509225)) (node (lf 3359063) (lf 135247850012708) (lf 3359063) (lf 3359063))) (node (node (lf 57727112241161) (lf 7822320306140008218676) (lf 57727112241161) (lf 57727112241161)) (node (lf 16040730831) (lf 693629117190586376) (lf 16040730831) (lf 16040730831)) (node (lf 140204310192311) (lf 3355738132) (lf 140204310192311) (lf 140204310192311)) (node (lf 702640711203520528) (lf 108858631045188) (lf 702640711203520528) (lf 702640711203520528)))) (node (node (node (lf 9887797121271134789642) (lf 7379400270195359711248) (lf 9887797121271134789642) (lf 9887797121271134789642)) (node (lf 1540277) (lf 88520216051726) (lf 1540277) (lf 1540277)) (node (lf 135804653068487) (lf 9076473701182937939980) (lf 135804653068487) (lf 135804653068487)) (node (lf 3195149) (lf 82470351814678) (lf 3195149) (lf 3195149))) (node (node (lf 118208171548823) (lf 8043555121041219354652) (lf 118208171548823) (lf 118208171548823)) (node (lf 8389107741) (lf 17247830052) (lf 8389107741) (lf 8389107741)) (node (lf 14832738461) (lf 675618010907705358) (lf 14832738461) (lf 14832738461)) (node (lf 3195187) (lf 945840591928442906) (lf 3195187) (lf 3195187))) (node (node (lf 34636696870927) (lf 8855419026968287068190) (lf 34636696870927) (lf 34636696870927)) (node (lf 14362984647) (lf 141304022384744) (lf 14362984647) (lf 14362984647)) (node (lf 1679533) (lf 78072305451022) (lf 1679533) (lf 1679533)) (node (lf 3228003) (lf 1125991174495567910) (lf 3228003) (lf 3228003))) (node (node (lf 7181017099) (lf 9150566947541339553850) (lf 7181017099) (lf 7181017099)) (node (lf 5436416017) (lf 9224119709167897591816) (lf 5436416017) (lf 5436416017)) (node (lf 68727732002875) (lf 1107976775717404692) (lf 68727732002875) (lf 68727732002875)) (node (lf 1143997876692082712) (lf 135247850012740) (lf 1143997876692082712) (lf 1143997876692082712)))) (node (node (node (lf 25840603766799) (lf 7822320286348798918672) (lf 25840603766799) (lf 25840603766799)) (node (lf 105015642742935) (lf 91270269943828) (lf 105015642742935) (lf 105015642742935)) (node (lf 16711885015) (lf 945832893064970252) (lf 16711885015) (lf 16711885015)) (node (lf 3277077) (lf 945838392099880982) (lf 3277077) (lf 3277077))) (node (node (lf 828750302635278472) (lf 8855274910680699322396) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 12819325103) (lf 10805084210) (lf 12819325103) (lf 12819325103)) (node (lf 14967038111) (lf 675618012786769934) (lf 14967038111) (lf 14967038111)) (node (lf 3195205) (lf 108856349179940) (lf 3195205) (lf 3195205))) (node (node (lf 8191210140627843104910) (lf 9372026945722454507560) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 972891882211819656) (lf 639585917232857096) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 140203907735759) (lf 1071934784022577166) (lf 140203907735759) (lf 140203907735759)) (node (lf 3539313) (lf 9076870032243798425638) (lf 3539313) (lf 3539313))) (node (node (lf 103365905588364) (lf 88520082333708) (lf 103365905588364) (lf 103365905588364)) (node (lf 120410953392339) (lf 8781541966586139164680) (lf 120410953392339) (lf 120410953392339)) (node (lf 114852675792889672658288700) (lf 137447141310484) (lf 114852675792889672658288700) (lf 114852675792889672658288700)) (node (lf 954849988058832926) (lf 1071972167417921618) (lf 954849988058832926) (lf 954849988058832926))))) (node (node (node (node (lf 92918464454789) (lf 918836583665786938) (lf 92918464454789) (lf 92918464454789)) (node (lf 3288702993) (lf 88520081440780) (lf 3288702993) (lf 3288702993)) (node (lf 120960776315090) (lf 7748272099076415275020) (lf 120960776315090) (lf 120960776315090)) (node (lf 1056893) (lf 137447141703700) (lf 1056893) (lf 1056893))) (node (node (lf 82209907429036952849072136) (lf 7379517368183718068248) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 16711622825) (lf 891801246972297238) (lf 16711622825) (lf 16711622825)) (node (lf 138003542139091) (lf 76973598982156) (lf 138003542139091) (lf 138003542139091)) (node (lf 3522845) (lf 7305658335394219212826) (lf 3522845) (lf 3522845))) (node (node (lf 120407060603027) (lf 7527046288075924013086) (lf 120407060603027) (lf 120407060603027)) (node (lf 1548465) (lf 141303216980036) (lf 1548465) (lf 1548465)) (node (lf 1810593) (lf 78068681310222) (lf 1810593) (lf 1810593)) (node (lf 3440975) (lf 115455700910116) (lf 3440975) (lf 3440975))) (node (node (lf 161631833538599) (lf 9371900848231422787630) (lf 161631833538599) (lf 161631833538599)) (node (lf 44535523106831) (lf 675614714251886600) (lf 44535523106831) (lf 44535523106831)) (node (lf 2023543) (lf 1107967979624251412) (lf 2023543) (lf 2023543)) (node (lf 3375485) (lf 1126015363751493682) (lf 3375485) (lf 3375485)))) (node (node (node (lf 221195) (lf 1117005965339246659) (lf 221195) (lf 221195)) (node (lf 168229171789875) (lf 141296640360460) (lf 168229171789875) (lf 168229171789875)) (node (lf 119311441748167) (lf 1107962482066096140) (lf 119311441748167) (lf 119311441748167)) (node (lf 3318163) (lf 82471157006358) (lf 3318163) (lf 3318163))) (node (node (lf 1243039678521868309) (lf 7526983236581629083676) (lf 1243039678521868309) (lf 1243039678521868309)) (node (lf 1126004373065261210) (lf 141297579884570) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 6241820749) (lf 945832894541742092) (lf 6241820749) (lf 6241820749)) (node (lf 3326247) (lf 84669375217690) (lf 3326247) (lf 3326247))) (node (node (lf 85837127663781805736280084) (lf 7822257243650597011486) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1459212463588810818) (lf 141301337882706) (lf 1459212463588810818) (lf 1459212463588810818)) (node (lf 1621361843598065704) (lf 9076545759876487626766) (lf 1621361843598065704) (lf 1621361843598065704)) (node (lf 3391835) (lf 891803990382493734) (lf 3391835) (lf 3391835))) (node (node (lf 97318121824393) (lf 9150539922645040398388) (lf 97318121824393) (lf 97318121824393)) (node (lf 13893165199) (lf 891787497707962376) (lf 13893165199) (lf 13893165199)) (node (lf 1144050661371592886) (lf 6979616788) (lf 1144050661371592886) (lf 1144050661371592886)) (node (lf 900799095143686160) (lf 1126008766681628740) (lf 900799095143686160) (lf 900799095143686160)))) (node (node (node (lf 112711552868493) (lf 6862900443329807499280) (lf 112711552868493) (lf 112711552868493)) (node (lf 34638307680295) (lf 88520216346638) (lf 34638307680295) (lf 34638307680295)) (node (lf 8191327264458147414166) (lf 693631311784656908) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3211535) (lf 891795194289618966) (lf 3211535) (lf 3211535))) (node (node (lf 963857191877664914) (lf 8043564128240474112028) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 12684992669) (lf 10805477412) (lf 12684992669) (lf 12684992669)) (node (lf 8523604059) (lf 78068681179150) (lf 8523604059) (lf 8523604059)) (node (lf 3326259) (lf 9224443978236673507354) (lf 3326259) (lf 3326259))) (node (node (lf 86441664369572614550798358) (lf 7379481348182792060968) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 48933166964745) (lf 141303753916532) (lf 48933166964745) (lf 48933166964745)) (node (lf 69826572574827) (lf 1125977980356034574) (lf 69826572574827) (lf 69826572574827)) (node (lf 3178857) (lf 891803993469665318) (lf 3178857) (lf 3178857))) (node (node (lf 7181131787) (lf 9371873840927309676616) (lf 7181131787) (lf 7181131787)) (node (lf 16174948559) (lf 74773770420232) (lf 16174948559) (lf 16174948559)) (node (lf 13946306041455445885018) (lf 115454224252948) (lf 13946306041455445885018) (lf 13946306041455445885018)) (node (lf 927827290380328988) (lf 8781596043866528170054) (lf 927827290380328988) (lf 927827290380328988)))) (node (node (node (lf 43433863667727) (lf 8043744265628499492880) (lf 43433863667727) (lf 43433863667727)) (node (lf 1107989974287311014) (lf 10805084180) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 14564368537) (lf 1107962482066227212) (lf 14564368537) (lf 14564368537)) (node (lf 3277079) (lf 82471157563414) (lf 3277079) (lf 3277079))) (node (node (lf 1269787) (lf 7527172387765978988572) (lf 1269787) (lf 1269787)) (node (lf 12819292319) (lf 141301337702450) (lf 12819292319) (lf 12819292319)) (node (lf 778333) (lf 675618016410648590) (lf 778333) (lf 778333)) (node (lf 3342661) (lf 7785037860) (lf 3342661) (lf 3342661))) (node (node (lf 270365) (lf 8855220876281263800364) (lf 270365) (lf 270365)) (node (lf 14631420108) (lf 639585920856735752) (lf 14631420108) (lf 14631420108)) (node (lf 139654084813006) (lf 1071934784425279502) (lf 139654084813006) (lf 139654084813006)) (node (lf 3342709) (lf 115454224400434) (lf 3342709) (lf 3342709))) (node (node (lf 7449600047) (lf 88519813005320) (lf 7449600047) (lf 7449600047)) (node (lf 981902380739747986) (lf 8781596009781667708936) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 1153060609606779068) (lf 108859436351508) (lf 1153060609606779068) (lf 1153060609606779068)) (node (lf 1144001175226966046) (lf 9076870056433054236754) (lf 1144001175226966046) (lf 1144001175226966046)))))))
set_option maxRecDepth 524288 in
private def p31756 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x258e315862912c5265e4f589970ace27a24bcc435205925de3148625065e25dc4bc853513c9264e29985351325258e4d189630a6e264287ac0af02ca0392879c25b20891b3e36785e30dce1e72816c335205922d62eb85db11691d663ac83f48e5b1cb41fa50f18d6e06724bcc6290c4a25dc4bc50ef84c64112874c6030ae9431e0b280948ecb1e5c3b2508fa11e067a3aec75d0a5d42562ee85d9116925fe19b901a92fb25fc2b2897ca04f15bc2b4832e93bf01e403d8926931f14bc81383488cc3263c4ef856713b918d60a88087000618d43304a938022087c025866c951708bc0544a7d89de186a1bac3eb046e02aa1b9c3730a420dd253ac3e3099a14aa0a6c187029927d616b85f893df11d427983dd0a55279e0bf82d30096050a4e3c24b049e37724bdc003212a044a337c29308e2143433780ec8d7f1afc0ce48b593ce189c312862913ea0cbc291851d065a0ca4191825914fa271c299897b039600a453a8427116a02ec4f749e78c4e189431489f5065e279c2988a7d96a22b5c313862506520c8c5454a758c4e189419483231526096453a89c7049629f2148c2910379428605c84c30da12a2e5458259049e271a4f9c7750ce31d3c33849db844a0f6404e491588a6037a47ec7a90d3b1d3c34e48cd8666432a3c9c793122a23f408788cc8f271e4c4a4810513b527c61df8384938742842c547938212040c4ae46eb8562079a374c3f7083d1b8e0c084c9016e283a368c18121d1191618886e90c8a1b440f846878f221a1a197c62b0c4a189c4f9862913e20ca41918251218e270a0a4c6eb0621046e28e832f0646046c0a4466d830203c4050864d8d0e1e44336426f8f2609bc32686e28dc31ebc37046898e9e1a22876d0e321ca0d6c806d00d15e1439657781fd1669438e58f81fd15d9283e16b814285a3164416849e3a1c6283c5878361163525de315862513c614c44bb49e38c56189487289e2a1d71434337c6870f221d22324c6490cdd1a863d786a0a1d303c434281428f071e5c3c150e7a0ca08f2871ca0f06ca438a4bbc53712ed43962998972a1c70d7459950e18682437e86781908ce7193433950dda04e14ba86dc527065e0cb401380ac94271bd41a046978ea614ba342c6970f461a123b8c6490ee1283e5098a0f06b62862388c7730e21436600480068d87193436150d7815e001a86ad03d0e01434e11283d90b150b4616885fa8f431e8c3d050d18dfe1acc0c950cf8d621bf63a186fca18f164458190c715c11a2e326868aa19b2d9c1568b02a1970cf437ac52f0dea43263ca8752a18f0924549472b87ea18e6001872b0ed218e2862c165024d18b6001801b0c5a193e3ca864e8e071adc0cf46bf8d7e1c0c1a550c384c64172860c45306ad42fe0598006a17b093c0c948d9a17a0b2c16388d8a17b235416a88fa8c8f0c442e386470dd542ee1f1837095cf2b9c0a150b9830e0522398c7310a19106e2868731083542de5168a2f066142d653a8a73066142ce3748310a03314bc80c81e48f1f19343a846478c8e1e3a573c50d0d2e1e8c3a3474d8a1a105c398c7470f461cc2325c64b0e9a14323d6c7af0f5919f63cb867c8d1f1e1c3474a2795922b1c1984a25944e28941984a7995ce2ba419840f7831203da0b8c18502e129de53b8a79066142c617a82b8a15f1a44856c7690d9503ee0c480faa157061417c81708d73021c35c90a98f0e1982305c61d09ca182a853c60d0b81429630e860aa1471e8c34b50a186221dc43b986ec8edf1c543d1876ea13f1e1c3cc47378f5e1cda38ec7af0e39427635b819a8eab1d5429746bb8d7619fe3b4867ea13742341a447098e861c2284cc03d03f607a284bd04d0d69425631a868e8c87190c36750938c7a1b32848c6430d7d423e35f834d0e07190c38546338c660cd4381834ca1070cdc841468d8d1a197e3cb865ea0bb41740cf508d8e121d0c35e463b8db618ec845c639000542260a780e4a10b0cdc84250878c5618942bf50858866420e1a683f521031c0c3cb8728a0ff0d04317c6f50c5e1b2631680028c6f1b240c786370d5941f619b840d20dd1ace32186b2a0f7150c81143f3866e0fca83cc193209a1b12807c543201d41de81e872680af00dc02b507586520c8c1295031800640c40c946758f2a19d2839c0370262045a838c7430e591d663ac852ea0df14bc1f987598eb241b63b4872aa0d710a41ab506983fa079235bc52f0d6e1e5c3aa5067866e0fd412090658e5a1d0c36e50638406067a830c1b30339417e13290458a5e4114120505d8d6e18cc36b8240a0b704c406150598476067c82bd0130dad415631986b70339414e1328240a0a31d64297504f8daa41363ca86a8a0974124822852ea093092c11f5047849a14bc11f90458eb2410e3b486da8c6b1e1c31a50418146024a81fc635000540f63ca86f4a07718a431284510b7140e61558240a06f067c814d0290d6d18fe297875b0c7b18fc31e8002a06b0644819c00320631aa43ca862c80af04c402b502f807e07a2816c34d20571c0c814c6330c6318c400150278eaa40963cb8702a04714bc80c81e8a0431e1c364501f8c6e1d5e3ab852ea03b114c202500fa01e406e29790198d921e1c3ab5017833e405636390138f2e1ada808c03f03fa150c0f4500f807e07f40f4500d83fa2d3a1f7c33707dd) (ReplayFast.packedGroup 6 0x148c293836f12be258c87690e321ca286684d915b0e0128260d28b0f0cd62bb45788aef140f150c4b9c35b219525c62a1898e8cd71454293895f078e18ac3138523065a0c8c1c3855b03ee0dbc335811b12df25c40d28973235a25ba4b9cac315ae2b740fe896292e3028c0d2896f140e2b0c0db8ad692df25bc50c81b3141125be0d881bb15e1257e31586250b0119ae291852706de18ac31383870ab618a4312832d06460f140fb811b0cd6028c4f1907512be25cc4b7897112da259c2b3859116b119ae02085230a4e0dbc038866b13c646b6004802e82370cb419481cb0012028c03480070236023a335c62b0c4e25b44b8886707a213144ed838d0e2a19aa30dc57d0c3546ae10a91a9842e08a40d351a7860605da014c029053a03f252cca5714b214aa8d2c4b10166100a29dc5c50a75405e80b9010a347025404891a1845602b28cfc6cd20e20fd28cec1f9221943ce0fc81cd21e5466e219834ca2870aac8a1519986b20d528cbc7a12165465612d81a6a32707e412d90aca1e743cc0d451918852463e2038400a31b10a420383fca31712c40598404a3130e6c1a6518784ce090251bca37146a0cc255bcab7156a0cc28c2c5c50a7d460e132823c8b3317142cc5181881a37528bfc0dd08f211728becd0f06ba2dca8bdcd4306ba2dda8bcc35d176545de219834aa2eb0f7c1a9517389120fca545c3e5151545c61f8916f86b210a41aa516d88520d328b5d033031d45a614c85caa2cf0cf48b2d0cf031d0a16356902103cd0a0e14283150505414e1559052a2c70d6c19e516188520d2a8afc40720fd129e3888746893f127c253852aa2bb41348a6515ba07a0cf28acc62f0679455e8218240a2ab10441f851538cca1b328a8c2672269453e14986f0a29b06c40c7514b840207928a4c2012031451e135819ea28b19f406a514384ca42b28a0c6a7062144fe0fd819ea27b1c843a3513ba1ba0d2a89cc48907e944de1258192a26b092c11e513383624272898c1fb03c944be1ad834aa25b028c017512b84b644a60d581a6a24f0d945d751258b8a166a891c7870a5d448684083f0a23f034c33f908aa23b18f436e823ca2370a5414042b7856a0ada88cc24d04790ade15b8330a22f1364171814ca22b0d741a55113881a10446dc51119e1a103c6e1510f8376063a886c25b0351439e214839b06ad428683886b0a09f083c0d24ae78822093487383f08c6f06a40d381f9035618dc0f24a93813240fc32c8054941f092c11e89f5a09e064a3d7c18f03ca06ac0fc81a48f4710341f8479784ce43ea3cac2a303d11e4619b80028f0f41c41f8477b8c621de6812834a8ee741dc1a04769866e18fa3b0c5890ee21d1a3afc5af07ea180424485f28e9f05fc573474387ae2a4a337c1810cdd1c8e23690a08de7187c4fa42d18c420b4230ec17f141d0d0619983408b8f18842e3414182fe050209fc17f027d04ee0bf813a827b05fc09e414382fe050a303c61d0c0d182630e860886770ccc19d433f86660cfa19ec33306790d1e19a834686970cd41a540a18306028204ec1830139162e311858a81e3060407840ed830203b2077c18101dd17de30f85f68bf7187c2fd45f98c3e17e22c4c6230b111a7e379869e8dcf1d3c39146a78e9e1a9a001c6e700051b7e37386de8d071b9c341467b8dce19ea32ac6e70ca91a4e3a186928d031d0c34046798e8619e232dc7430cb5194e3a186528e431dcc39047198ee61c62369c7730da51ce63c887388e671e44399470f8f221c3a39fc7a30e7d1c563d187148dcb1e8c372473d8f5e1cf23adc7690ef51a463b486908cef1da433b46598f0e19623a8c7970ec119463cb86508e971e543bc47498f2a1d7a297c75b0a5d14363a8850c8e8f1d2c28647458e921432377c7470a191bb63a2850c86231bbc18846418dda0c42001c64100050fc619b83f087eb0cdc1fa415f82fa057a0b0c17d02c1027e0c1809e869b0cd41a6416382fa058a53ec62514f92a2e0c58a8a93b7060c4ed50d38c46434a85dc47b217502b60c580ac814f062c05340ab831602aa054c18b0151051e0c38146828b061c0a2414b830e052a0bcc18502f105d60c281748b1f18ac2c740fd831203f207cc18901f1173631485cc8c37189430d45cb8c52172a2e4c6290b9105ce0c2817282ef06140bb46198c4a186230bc6250c2d185631286148bff189c2ff437583160dd2360c7910d811e3e12086db03cd1bc6188850d0f1e1bc23a9c52f13d21d4a885c3110de61bc2856c24103d21b6e85686daa213059404850e9814601aa10cc0af02ca04b210ac215062e086284ac54121d11afe19a86be8ac34094355432f8ad61584197472d8c5218942dd825b0a5e1d6c8228743212a1cb2883c33521b944162a086030f31440e31386250bd944063138625096617aa35cc6b9033d0d268158348a1ff18a431285bb0b72096c214901e8ccf1b9c33346658e86199287ec439069918d601d8634a1f717142d650f9895e0e1287bc0b101c9264e3138625095a17aa3c4c7690f111e6e3b4879a92c718a44b14965a03642624b1c96313262594298895ea1934094363509b866a0d22587c33506662c3a847c1930d5314bc86486a8a03f0cd484746618c56189433049eb866a426c0cf47678f0e1d9a4f4c7950d52063a4f2d0130ded1e662f1901f0f31)) (q (ReplayFast.packedGroup 6 0x25d44be8993162d25f608d81f90c4e189419b875d0c8617b42f582a3096640bc55849758042147428ac543163d0ca60a880868043090c08d851d03f2149c2918515065a0c6c10b83bf12c60d4c1ab8381070a0d641bc8429070e122419e86f90df640848368b350652430487c83fb02ea001c010809086530cb4194832306362d0c56a8a3703de25be2a189608f2b0efc4b1451d8c5618941de857e8487046c196831b0a3a1e5428e839b04862c9c1998b3716a225b61ad8545131d257e384909a8a3b421c08d832d0636085c121896302360e041c3895f06ae10a41a983850912421c5ac8541147e173c0fc85230a2a00e44b68b5f0c061b3c1588abf095e147423046cf8d9e07a24b6d03b219a2d2c8cf81e892bf090c8438b590a822c9c1998b3712e62d4228ec5270a3a14541968385096a435c0b289f301211e561de83bf042d090e5b38b27023607e431586270c4a090c5ac857f078a0e6c1de8a6b166e00f45a8835b21361c04382903d20421e542ad81eb03c20a8c2f64795964e1cb61c3833c84871574593811b065a0c6c2a1821704862cdc5a8835b0e5a0e6c3c3c5430666263a396cb2706660e041c390ca84872c9c19983bf070a0d5c24484ad08521d645a5411b8c4e18944af811b04862d6459383330a861cb45af875720421d9c3ca83bf0f0e2bb453589a516cd1e561218ae112be2d64196832312c607dc4b78a3e8f0f0e6c1df8aed21291cb681d8b4b0c4a18a42dc84290a86189c828906d07ea12242f58b670e5a2c0a121c11b12be18a43128a270f2a20441218b5b12fa40ec2dc8b43085210341f88727209a40f44b6818e84871e1c2a182428f0f046c3ca895f10220ccc31586290c4a148c28e8b53147240ec2dc841d167e2bc4214899f13321e1c5664243944e257c08d879510220ccc34b904d207a25b4847818f0486092c0d581b312ea069457a49758a46147481d841d15fe10344ce833f06b225d24b6ca2712be046c3ca88110c56189c196832906460c6c0f581ef0ab60e1c1cc83411482103481d8a36902318a43138625163e2ca42a1903b0b722c5c214833720a241b41fa84890bd62cb43968af88f2b046c4af86290c4e189429385230a3a14544b68b1f1636150c2e28997077e296401e8201134e2044301875d165a190c3ca496d944e046c4af862b0c4e0ccc4b68b4f12fa17144cd875d0d66063c0f581ef0ab60e6451d499b8c52189c31285230a3a15145ae85eb095a12245a1841d081a266c80c81d10d62063a4b6c5430666046c34b90510e921e244b68a390b8a265c1df89a10352069412d81ab0b56159c29d4a398236257c100900d14c206941df896315dd25b61998a270eae1d9c3ae864302360cb4191896d148a258c0fb8a3912df07bc4b74a458c4e18941cd83bf212a29845ab89a5807a1e563ca85ec92db0ccc51387570ece1d74321811b0c56189c2e2896d132e42541df89a514da00f40f281eb03de156c1cc8a44934b189c31489a5144e0ccc31586250a4614742f584ad06f610742ad899b03d616548474a278236257c3138625065a0ca4191831b15ba289c199854320ca2b943ae87570c861d9c56b85c512da265c1df8a4f007a08040f49095054617b453c506592be046c56e854306520c8c196831b144e0ccc3148625207616e456a8429081a448a82ac2030335409e01d863c933b18a4313899ca03341c437e840d166a45bc19f4b35881a0fba599c6f5067d036606c817495e707f40cd497d92be25f45a749f3804202b24f6d0d313e6276a4cbc96d0c5618a4312899693c307f40cf49778f1241424bac62b0c5225dc2b389ed12ea14dc4f04af1967e10345a84aef877e024c86d8352952700d4549499d933626742c8898c95db08045354acd8abe14ba529c2ad00721e3a519c5450a5d282683283f2940f063c4d1d0550d55268610081fd14a5265684d86550e1525be315862512dd264601c863c930307f480c47b18ee21ec24b6d0270c5618a431289a30aca269a330cb3b165a0d6c5ab411b92be18ac313832d0646046c4b181f70ab60e1c3308b4f15ba25b44bec1b303560694579466186460cb40fb85230a4e0dbc31586250cc2261c4c481ef12df25bc4be898093130cb4194832306362b5c513835b1599261e196832906460c6c51c8a3306b642da4b7d0270c5618944c38567131125b658f8b35169e2b7451d81ef06b6459a4b1c3990701198631586250cc2409c4c88565132919ae587866a92c300e40f2466b8072406208dc5150a4e257c1e3839b161e18ac3138625065a0c8c33589610356258c08d81f70ab60dec2f5896d146625bc566496d92da2d5c51c8ad70a821d4a4b6c32d06520c8c18d896d12de281c85b496f8a861d4e0f7875292db0cb419483230636281c513411b8732046a4b1c6290c4a2c7c59a8b4f16b20d6c19e86f7204a1d441a3853f085217142dc8b5a92c319ac4af839b034a25bc5768a0912c62ccc80689a112c1258e291852706de18ac4b1897721da159c4b6496f8cd6257c1cd896f15db2c7c59a8b4f15870d6c50c49a9a1aa426a4b7c5150a4e257c1e3852306de25bc33581a5073628245618b33201a26824b7c95f0c56189c19683230ab625bc0fb49a18a860e6c313862507320dec51c80390bd643fc5ab8b530c0642544d489a10eda176432181e89587) (ReplayFast.packedGroup 6 0x46f450e51bf817202dc50451bd83160614048839b068e0efc51851b9831606148dc51b5831606248da803300151ba6292851f0dd146ee0c48185111a00140c381271156041451151b788aa09fa8daca29000a06140c48a1f236a096c06e8a2104c628aa8dac1ab031606140c491b5109e22348db91b983f201dc0478a1ca36f28b4193832106560c6451281990d7a1ad437e904d067e02f40c851b5835628b4193832106560c648d9c0b9016e2824512512d801a0c9c0c581870656062442b8885001e23448d7912d236306240c38885030a22f400280dd11d2031c51051af830e061445e818b10ae023c46e8077143946b6257837b21c6117a448c0050a4a0c9c0c281870a3e0cac0c48aeb141a2b1c0e18a7f0362234448c8891020203a405c8aaf153a25ac09386e901bd01160c58187008a011c42b519f86ca0d6c508503b87c240ea8bac3330c7943961b285c5067e439429f516f89260fd28b4c165043202bc09284cf0299459666d81511b4145761ad909a8c9b0a4c23880ef0c9a027a8adc3d3097e1d1289bc295045244b60d081c8a20713f40bc510189260fca87fc47b08e60d52876c5c10b7611142e650e9881a439e1f89077a0ee0cfa872c6fd0ec5438e1df8380a1bf0f9c8ba858ea1b70f141c050cd8c9e0062865c2770351432621a83f0a16f104c19f80c10cf61bfa850c1ab0031425e14b81a6a10f0de41aa5075860e13f40bb506586ba286281dc22b011602a230bc40d164d13be27785e90c2d186e182861a85f70bec30b4b3789d62cda806c4d702992d9e37b833e96bf0d9419e4b5d813200621f3c3e70b1d2d6e10781a896b33e341ae8f8096af116c0704b538b76170423b85cc89f313e430c4b518caa1bfa5a7c35d0679186e27c861a96970a7406e4b4381d2006a57acaf50a7d00a62418028967f0d6c19f4b3b895a101253ec5b714f92cde23a852a966b0bfc06d84f702f12cb627d84fd0b092ca6209833e964f2c1c1a04b1f8e5e0fc258dc38706812c5e3978b0f807a000a583d07707e52c0e21a908295ff0aec0924af98362066c8ae86b4845b0f7c2bd822d0b1d2bd6384876295e313dc0b9468381aa0d34341870a95df11cc576c4f3063918ae2a2862a95d318342dc4ae5800a409432890130696006c0ce842901ce096c070412385f213c4091817495c3404c812834b0b4a067256ec0a300121aa456bc06915ab0b7c85c4acd85321732564c5b522d1118623983f708c12afe058845508010a7e14f85cc850f0b9414390b2956313243d090a30bf20ac40a048fd899201440a088fd0bf1121624282a101f916fe24284790b7d2a1624280f89503116c1ab46858d0a03b253ac4850b9929b6256838294d713342688402845f01bc034822f015527be32f867d010e439c06a449f84e6069a010c021093d0ade01082b68a57008453a4331804227ba18ec0210a550b0e010833085830ab41588da484af0b0418982c284ab095c18e8254939b002407989cc94c310cc1a34a5b8732323a527c62f067d2916864909a94830e1c51fc39b070126264c4895a91f7041447d4a3b806a18f251cc59d07e641c43be4a2f832642841f94a278c86078a504d0df067d27ce199863e8c4b122431249e385e618224e7c25b08522b9a482c905129e040c4e84921816612c4093491d916e2484084891c939b028c01649a78c921a6a4d2c1ab0a7d26863a887830a7e44ac2d6499f836e066a4cec009217d266e15881e89333098c11e49978c86079a4c9d0332299263e199875c931327640818912865300ec1944987855a42b2354c00921d116462c886a9032125f6206833e92ef41444bad0430479258637e833e9293459419f48b5807a0212426c9770b5d1d6621b875890230cd431f4787895e0e0a396d153010d19ae81e83408cc3174c4a4462b855a4112313c59f0c0d189621483f48a4f1d2c34b4523801244b228ec1b3033514568498960865f093c0c84323941208fa18dc1b3031e425c0cd4243a07a0cfa0f2c7b10b11046e890834c804300840f2811b0636090c84385450a3a0cbc5ae431b8a8a1982121c02106460c6c0f282bb0236148c293836f0c4e189412188b5139e17444e64243873600840f28515160e2cec84d8701209a40f439682430c56189c2ad81eb226e2ba228ec021023607942a286610042079428a8b3b0f0e2d720f2c32306360792196c43307e9079688191010571046e28a8021161e046c0fc862b0c4e07942ad838707321a5c81e833d130e26240f7866a83cb090c28a802102360cb419181f712c60e6c0f58b0f03f21a5c297875d209a40f4384864303ca00f428e8a6114b618a61ad898e8a3b0e6c045851d21360cfc2098a848a3b0c8c19681f703d6148c293836f13c62624004818f035600ba28ac021161e090c3158627159214542ad81eb070618a434b904d0a3918a6313862506460c6c2a28b2d0bda12cc15c45159592008408d81f90c4e18941cc8a2f03de18a459689930bd62c5c1bd897d210e1452314c5450cd5147685e8a80804314740108b1f12ea2cb42a082430c522c5c08d81f9109a180c408484d96360cdc3aa87830eca147458f857507360d5c21488110b5317142d446298a3a008458f8975165a1504121811b03f218a4312903b1652180c58d85c5109a1d543b28783212a439c2d449758042))) (q (q (ReplayFast.packedGroup 6 0x62442780df10f20324537406383320024002832706420cac18c806313fe29fc85a809b001e179c0838507097a130c5048949059e087c03a814100e6040404e89a7027501d64ff800f06420c9c1958319216a29fc0c2891900ea2532083c00503320024031809b0bce27fc0078321064e0cac18c90b514fe06140c385e90b2a049c4a68a71020e05022f4c00503320024031809b0bce27fc0078a7f06420c9c1958319216a06140c38595024e05040808a708bcf27fc0078327030a061c1958189117a23440e185e70342037447480c714dd179e0c38185117a062c04785e911b916560cc800900c627fc04d800f06420c9c1958319216a29fc00281850b2a246403ac1c30282149428b818b030a062403a81a101ba24d453780cb129600f45238091007e46b4538407583160614047892500ea291a2caca7f06420c9c1958319216a062c0c28187028201cc0808a47027a024434d87190b2a459c0f5837b00d916561e9838c82830ccc0c581870d924564826838713f6063a04dc063030a061c0c48885111a026c0808595098605022caca7f0666293a0a0c06314fe026c0c48185111a061c44281050206228445585950bee179c0a088af0f521a7430e45f78312061c4428185111a026c07f810311420c8418c82be8bd301dc5234595864e0c8428f8189081a09645438899095a16542ff88ae8137061c0318005030a29c409384af013505062e785e7115e0b5c2fb409b80c606240c388850332149428f841f114e130c09e90a3150e29fc2048005030a29c409282a3024e122444689f9001227fc0bd84b3152a15140a0807700e6026c36784e90ddd05060c28187000a018c5388127096604940c4888d0a2e062c18c8a470122023c1e285e90c324712031c199000a149428b818b030a061c294851f03122054442888d0fa201cc080806311222964557898b01222a7425783bf16262c2c22f84351151018e0c48185102a22340c3888503321f44080800500c62a9c0938141114e103c2578ad0828306140c381270a4a147c44a40638312061440a888d030e22140cc87d10202002400285250a3e018c50181270282229c44ac4af083d050620784af1429018e0c48185102a22340c3888503321f440808073064e0c844b0833f0dee1bfc328867b0036030411182cf031a225403188a5098e0f4c0a089a7013917a60c48185111a0c6434a869b0d4219240b089db09d222b4458857b0bd213e23e8c0050012238c0c48187110a1f4449680bd149d24b61938321031224b2502c6c9209a062c0c3915903260e1c4fdc1eb00d9238e0c487d1141a2b1c47182a30c7a1b74364864f003606ac0d88aeb034e096c57b82490475262e0c48187110a0c9c0c2832101be1ba44538961817a24b6128889891c706240c2888d030e221409288a102062aba448c189030a22340c38885024e22ac0828aae902b0664004800512c2238c50680e9153a224440a824915ed20560c4818501ba096c193832115ee094440a911c912300140c4818511c606640048a0d01d22a7406e800f12c2149428b832703160c84294851f11222bdc1288249125a259c03981a1011e2962471c1990316061c002800912c2262c05b80b9067e1bfc359819303d601b4471800f066627ec0c58185030e2c3c4fe8091007e280c1bd8126931700140cc800911c6003c4b08327030e0c844c58a0a93f70ccc0c5818700061b248ac86ff209a0e1c19f806d017607ac0c948e392c20c9c0c2818706420cac0c491bf117a23440e189fb0342037447480c704a2061c4718249153527ee0c38185117a2584193818b0642023c46e807714aa262e128824911c52586193818b030a061c1958189140a03a40078a9901ba262c45e88d103860684047896111b9262e0c48185140a03a454c80dd001e0c9c0c5832b016e227c4b3892d03860684047898b12c301dc526489f864e0c841284199864e062c0c2818706420cac18c8a2d113e066443088bd223e46cc50f4199913e28b41998005064e062c0c2818706420cac18c8a1f03320a8c8e3812510ae288c88f810b23961b220ccca1f113e28b40c581870332215c8e180b91456455c4b086dc8333287c44f8a2d064e0c8419583192372447c4fd8a29236a46c412d819923961ad24fdc89f223e287c516832703160c841958319031244b44fd8033144a46fc8d781a1236144b650f91cd113e28b41998005030a062489680e9238628848e480df0dba10a48e051cf8c7609028e6c89f0316061c3839043239a447c42b91c3238e472450f51cd8e02227c516832706420cac18c8a1f239746f451251c9a2ae28aa8ded03d209a0cfc05d8190a2af02dc11d511f831606240d5800f006627ea44fca2d066600140c58185030e06244278885111a46d48e1889f22ae09f4510911f08520d545188435146a100420391bd0487090c38051bda136062c0c2839b00f2024450e51bb8736024288fd11f01a601cc33f8a1d0e0e46f28abc189030e22140c2888d238e470c44f8a2b23761224002832706320a0406f842920ce28d42298a310696455c38351c7800a06140c382a30206049451151c585e622c28e1d1b504b644a40028189030a096c06e8a21145a0ccc193818b06420cac18c8a25143e46fc427888d2376033445486e9114e02f40c886ab0d6240948e0c63d00e6) (ReplayFast.packedGroup 6 0x153c2ac89d513a20134263829b0d36050c44f80b713690a6e0c5887307b204de38c838c826704a4186830f05a604dc167813305ae26144da89d90a9e27544e1818b10e60f640c488a30a4a19b4238829b11fd270e0c588730312228c193832b001a003c0e5896892af08941ec89c28e2b1bbc38a838c921f06140c3890f0206255a47fc12911fe275a4c4c129030a061c4c44933a0b619d436448ff830a061c47f48e7825206140c389c91266041447349fb830a062400280de934317144d049f98aa617c2094c185030e04a455e8ab9155e0ccc4fc8383070e0d0437b86fd204a1a9455d838507360ef48ae8ab293f3104c53849818a86260243cc757204221e24f1c4510809276e1e28384934f094c4da498b844a16223b0c22507b21d824b0c471229d257630185ae92b30e641c1494b873201b20a0caaf0a4a14a40a0892d86e2018a323c29308e2191a330c6610bb217544ae46618cc225021a3d02b068d19be345867312590aa627489e282b70894238829305ae19bc0ad815902aa0c443388689055119be16b84c907b2089423882930de214340ab81530ce6276c098866e923706144a0818705e60bac3c985b3139111be344867108de24d2147c525030a0a3c14f891a9293149419387b5124b181c2cf85ca8b63149419385b10b9504f61478223001e0c4409e86711249251e29283270b9516ce29283270b66172a49ac01107ae24b607889258262028209ec00f044604f40784919801a0dda48ac185030e043c08485d91195244e0c5818510be08944a148f9830a061c4a2810511f122c60c28187116124460c5818510be0f641e689430aee24f2445c185030e0624441810511150aa64ed813101d90a960c5817b030e062447a89131222216c443890f054a0aa430f8293044a0f6488587770b1123fe488810312b123ee08184c912b523a60c281870312223c081888691c7031c144914102c523760c281870bba17544c448d1830a061c2e988b191f6251a457c1fd228522b62568a6d07fa1344455d0ff063902f605e8340915311142de48a586a60d5c1ac88a18852439a44cd1651b19225688991109127133c56a48918c720fca446c33706662faa442c1ef031d21f619b83331f8121ee434908690f300f4898468d866a0d6c89d44f78402150c2b9417d82fe060c0be81d503a2044c34680808297133c0a540db81b613dc0ba429b8536173243ac03b000521be01f800290d709f45ad486986aa0f741ab424384860d1a396c72d03d1219e1c183db070921861c8878690af422c33b90430186042411f484f800a431240ac40f0fa30cfc37d906d0c391ba620691248d4b150c297463387b629ac2028aef0805187620783f288db11441ab425183de416c0c986770d5d04ee1998a1280eb0cdc83740458276147c29283ed083e0112024c6330e510116244813b08da0dec03a803907360c9c0c5818706420cac18c9083085210d40228069144a28b45158251143e103c0244045868614940c285290312001406f8a21153a00241b88a0106ba01120e1c34d21020fba03ac0750c3a070a024c3f30e4e40f4826818b031209241a086a5067e226c436819100920d6488f461d82be187203ac46d06f604ec0c58187091201b40f5807502be2c2c5658a83081e1a9457d40758316061c09d83ed08da0dec03681eb091200f45238075149a2954352c249145d1a86124840f06451a56434801111251a16306857e8c3b00e4518446d83160614048846c8bef103c54445e9854608fa2f3c51f0a52145c2928a59008200241bc89fd06ca018a2cac18b031213be004802c88db258c0e14045808a018a185c43720cd0c2621480de838700e401e8a1c8373149428b85290a3e00f452c41a1886a098c83341998316061404840458316061c0228875008623fa0b0c525031614a40c4836f0065057e0c5818502930efc048413b807a04ec01f803902920c9c190832b063228dc2578a22829314940c581870a520e6403490e300120dc40318149155e12bc5894149828212bc597835d14290506559835d140504ee52e84af007e292a083c9f5047d04061ae806281d7092411f409b830a0624058891480fb062c0c2808e80eb149428b85290a3e29642078a5c80c714940c581870a3e06240318857109e01d405c842710ed01d60c5818500c621840c4884f030e215c0cc8009000a0c9c190832b063227fc4fc8a7f216a01d404d86e900fa21dc53784c308da0374075813b0202057c53884e9024a041c43e410183161efc0c288610312213c0c3885702f604040a08a05051e06e416780ed027b1a1c0a4413b8d461a94851868702860c3407641078b6e13ba075c30906161a140a1409b83160614430818710ae049c43d810514e101f6193819906420c6419590b5001227fc0318a7f00fa06c453b81ab034a07e40dc818b030a21840c4884f01d6001403a89f90f7e061c42b817b0dd221dc261809b207e281481082cf031a050c34e831105ce078204dc1870316018c42b8199000a01d4374887709860c9c1908319065642d400489ff14fe01f40d88a77035606940c288610312213c063886f020204f434a86a1007a291c1078a7d10fa13a4179816080fb062c0c288610312213c063886f06420c9c1958319216a219c0a081c30342023c435807d148d01d60c5818510c2)) (q (ReplayFast.packedGroup 6 0xa4c2388621027a06140c388bb0316217c292817b0a520cac0f289430b1e04d42ae89110af224f4376850d12461c74339868b0cde01ec1d88935001a0d0c1bb893883cb0c9c0bd832b07b21434337800d039504f60c28129013a222c07685170632140c26e893d026a250c09e861902b717c42a98382827b06140c388bb0316217c14984710a4a14a42ae83bd13161dd43bb846f0cde246449c41358a520cac2bb858e81db04a404e80ed02120614082815b128903b604e81290a4a0c9c2e680ec8267116c1aa40ed830a061c47c810f11910276094818b030e027447a885b01da087c11288d70a96243a085c15102b243ac07740ed830e0274076810b00e20614462818b10b601dc46f8079120e04d419583190afa085a085c0ed0642147c08585cf0bfd042e0c48187013a221c0c5885b0216003c469800d064e0cac0e5410b8a4a0c9c085828f030e062c04e885b026606144628189110e0c9c18c864d018a031c14088ea8217061c0c5809d10b604cc04f86690f5a19c447a8185118a0b9c0c488870252167c08588ff0c9a031c064815511d6242c30385b70f25042e0768187013a23d40c288c505ce05ec085813d06220b1c2aa88d6827b061c04e88f50252188c2a3890e821706240c3809d110e0a2447585b3026903b60998187013a23d40948185118a042c173818b10b6262407684ff098a04f40f887930bde0794152809f0cd20a6c3d68626854b06240c388870316216c3f1801122b22caa14dc187013a23d44c482cb0c3e061446282e70312221c292832702f619c41888293051f172c47f41e583e217bc0c28187025203b409e809d1312130448488c50316216c29285170a52147c038815100f22a9448381e5078e026c20f41e5813a061c0c288c50316216c03c890700ee237c09481f10f2604f409988f50aba15ec15481e5121d07c60c381850252262407684c5120a0274462818b10b6145c18c81f1120e0a3c03b88df0afa27e430c428f813a061c0f88907131203b42608909030a04a4262890509fe23d4165861f026623141738189110e062c42d817b11c623ac2d988ff0526190418886490d4e027c0b1800d00220324480890b069e42ea0f8c187013a262407684c11212061409484c5120a13fc47a82cb0c3e04cc46282e70312221c0c5885b02f601e447188eb0b6623fc14986410c921c8404f800d0022240485d8343075504f60c3809d11ea0ac409440ed830e027447a89890596187c0998185118a0b9c0c488870316216c094817b027a17543c980ed120e01e427388e312c223ac2d988fe81db173c28b8319030a061c0948989013a23d42ea87930c321574292832701da1734152413d830e027447a82cb0c3e061446282e70312221c0948525064e05ec2fc879f0f561eb48858289052623ac47f85b30f2613a44924133830e027447a8185118a0b9c0c488870316216c094852502f6142c28383d307b20f34482890f120e15442a6898911b203b42fc87ab22160a24149813311d503b60948517030a061c18c85cf0baa1e4c2bb8618813b04a4076813d03e20a9c04e41f18316061409480ed020621940c386230c3e243c4ad854d0a9e253c036804d13ed04f60c58185025203b408188650a2e061c18c821f0436089448e8927121e153c09e857902a717c430c413d8316061409480ed02062194112890f030e087c48e854f131217bc33082ab160902760c2812901da040c16488e902f6061c190851f013a1404235847112aa23fc2d8828f0f26442c4a485cf0bfe237204ec185025203b408188e9030e02741448293126e23fc2d98793026a262447d88dd0de61e7c3d6813d09ca25542da8946827b181c2cf8946826b0c8428f80f18be617fa04ec18b030a04a4076810310ca0b24474852502f614a4320910b21660c4436987190ee21eac851868908de2534167813d013a07c4378813502a603c20f8c12901da040c0c2894d031621941648529065613fc14d8589121e163c0f889890bf219842bb857913be25420f8c18b030a04a4076810310ca0b2447481870a9e153448e894f009607c44f391bf071d0a6e27f8071030a04a407681030316219428b81870a520c642ae83a712a20f1c1a7895509ca1e4c30c85f10aa6253c026838c813b05ec07682c921660b3c88587ab0c821dc4324818b030a04a408188650a2e061c18c829b013a13fc025804d123a24142ac85511312243c2fc898b0b9e19842ae8618859f062c0c2812901da040c43282c9030e0f4c1ec8905121e15342a88989123a012c558429b8c821bc432481390139050e2bc858e81db0624451852501da0a2414988e702672b3447f40ed8a3e0624451852501da02e421389d281db062c4398143130a087c0998189114604a40bd80ed0a12141423889e711fe1a7448d831081db062c4398143130a012c10f8189114614942948743139603b4283866d02a700341bc40ed831621cc0c488a302862614025821f026606144a081290a4a05ec4f386d10d321a74007868712d203b414f815311fe1884188415b8a4a0c9c2e6414382862624264818b10e6056c4ea855113a20f4c0268137031621cc0a1898902b627542a889d1009a0624451832706421a6c37189a682b7187c0c588730312228c0c2894102521494193817b02b6173447f41438266062c43981891146) (ReplayFast.packedGroup 6 0x141615784930645140e1d38501861a358227fcd23071e3492270c3bd09bf0d4c1ab838109932cdc1c244c78826339225dc03f1a2511c60ee819e88df151431f446b8a8a0c346b5446187020e141c38489164d0f4e6918d2b07630ef4153c381054e0e121d3c4ad12b10e3e1de846c86ef01d409d834f89120ba2187cd35061b0ef44b142ef886a21bc58f42e9870e0e0a173c413049e0ccc828875d027619dc359838705af030c85e82d5825e07ac03742d3870e0d6414d42d1881a103c67542cf87e21ca43939025207a0d04520834c854f12241c38616854b0ccc42642a1866e448a14dc33322b1060e0c1895685270604323417d807e05f2147c03d0e590a262a286ce850f00fc457426d8306456a12cc2c5050d088e199903e843f0ccc87041f1866a000a0f2c2d511f9071e19a90fc838b071c19281c4839302c480e417b89d611820abc4c90de5036e17f80da82a70c1c881414389020a7a09ec2a114e904d623b8ac882530a845424111881a45dc219912082170d9419f41098322092c1248cea81e3104403a40ef88720d2a076c27d0351028603883c6813b145c0c28187063204a404e80a10212043c0778793021603c427f850309ba230407688cb059617e43d3877102a6061c0c5818510a615742bb898b118d03b60c2818702520274050810f0212042c078850309fe03b40c488810526062c429862102f6154c45f8555123a013c1c6871b054e0442085c3210a3e173c2ff891481e304a405082a7030a061c09480ed013a02840848189021e22042388621021604d448e82c701e212ec25c88cb0aa622fa078c7ab030a05ec0c3850d0bf203c44654135830e062c0c2885302f604d428683d307b222fc2a888c6826b06140c38134821703b4094809d014204240c28189030e043c44082930316214c310817b022224740858135897612e44658559117d042e0948187030a0274050810f02f603b431081090316214c0c488810526044448e810b0aaa232a088c2c7043e442a085c0ed025202740508109030a06240c3810f11020a4c238818b10a618840bd82cb0bf2442c3d48225043e192c463891d07a6154445f40ef81da04a404e80a1021206140c48187021e220414984710316214c310817b0bba137c17480ef119612ec16585f90f521eac325910b07a60f6410f88bf118e154448e40ef81420ba404e84df0bba03b40948109030a06240c3810f11020a4c0c588530c4214940bd852901de12e445f854d0ab2231c48e8225058e255c88585310f6a22f430486070aca16841b788c1069e230a077c129013a0284084810f01e20ba426f85dd01da06140c48187110211c4088862102f603bc45e86ed0f5a1cf430486070b3e1684461810b07da1252085c185030e1f64292851708ba0d3c460856b0c7d03c60c3818b030a214c1e983d9117e153446340ef81420ba404e84df0bba03b40948109030a06240c3810f11020a4c238818b10a61884193817b063200441eb86ed0a1a1eb4345860701de167c2d180c5050222e2050c0ed02520274445829308e218840c5817b030e03c4270810510aa028447b822507b2042c46a8135028612ec25c88b10ab223ba09ac09d025203c408281871116062c09a410b8252027408580f1020a061c25b88f30a4a147c213413590aa149429481e48217062c0c3809d025203c40828855014223dc1ec82250fb6138408680ed11160a4c238862102f607c43b086ed0a1a192c46786e10ce604d418882cd021604f446d85630c7d042e085809e827b061c04e8129020a1f6c08680ed11160a4c193832b001a072489b863d032a239c36e80c7047e09b209ac0ed0252027444584710316061c078810510aa028447b83d90c4213840bd850d0ce60a4c0f888cf044a055c17782eb013e236c473800d226d02860c58187013a04a4078810510aa1384076888b052611c43108517030a05ec18c8223026a143432586730f52096446a821f014223bc2a6813d116223642e785d30de21e4c17786190af2236a12cc223030e0c9c190854f11620b4412c88e08143062c0c388550a4a14a410f804f01420796006801106f223b209ec223030e15442a688d90bf222c209ac09d025203c4082818703162154076888b052618840c283d3079a23bc478855111aa04d410f879305e6079409e4223830e12ec25c88b10a9a23ba0f8c00f0446050e085850d0ce6027a09ec18b030e21540bd850707a623bc2a8854d11b222c488587ab0bf103c60768129013a222c1498525031606140c3851f10be22ec09e8917001e050c07883d307b224ec4a18551123a0b4c0258723084e24fa0a1c185027a245c0c5885f01da027409485170632050c1e983d9122224ec4a186190a9a17c20a1c88b030a062c42f800f0446061c45d84bd052611c4310817b0cde1ddc28684dd127a050c09a8942828714cc869413d830a062c42f8129030e14a4195813d1226087c10d891d1246154449d83d3028603c209ec09d030a061c45d84bd0316217c076812911160a4c310817b027a1e4c0f280f107a60f641e6893b128624f42a8854d045a2474458892305a617e4178919681e304a404e8185030e1e4c0f284df117612f4076888b08e218840bd83210a3e192c3d486f301e222c20f2c3210a3e173c2ff88d0827b02740c28187117612f407681291116)))) (q (q (q (ReplayFast.packedGroup 6 0xb3e69283b11a46141c67982cf1a5a0a7c2a28d2e859f0b3c691429f84fa183485381a70b76112414f43b19a560ccc29786fd19b6070e2a580f0821b04340e1838f07a60a0c2d983b108e2104c6bf85410ce111c61d386268763101c199847119d635fc82887890d120ec42004689885211442298d851a0609ac4ae8671874e361a238c4070666104c674905120861e24238842908a2114c6768cd704d625741d38cee8b670f4c1d385b30c4e104c6bf85411b0d189e674854119dd16ce1d38407066616cc6bf8d8720a214bc3c487090c4e100467583b18162353468182490761189e6b382d108520d341a5839b06ba0e141c08b81093a12941c98647063a340c220867104d625722d9c4070666104c67490510a5e1d748218709212211c4214896307360d346b184c783fa1472238c4010d12109466f438f88e234aa0e1c38f021a16cc37181c3098e1b3c09d838714da1e1c199875720421bc431386e08de3189c6be46cf8666298c36744c7898e1b8e1d386d38a8615146c144c78666131c3ab852f0276408437e8387067e1e1c53686e31a221b4c6b546e386b635f4370cd150da70ac480846d195ae01aa263c3331aca14bc37e833f06b635da0e1c33314a2070c2638d350d9f14bc09d86fd0d9d16ce1c7810d06662934280852f0dfa16cc1a086cf870e0e0c1c0849d094a0ed418e843f0a051afe1ae833e8b67348c199852f0e1216ca2bdc3590af60d52345c43305411986127833320a214bc3ae875b0dfa1acc2cd833f0d9e0cba1c7c10d071e198435f8d6f1ae2150c19990510a5e1d743ad86fd0d660cfc345859b03221b3e29b8d6c8d7f04341bb85430bde35da345c24f19c9198669285d38a020dda2a5c4890a9514062a18d28898f0ccc29786fd067e0d6c69c438f9a6e070c1bb430f899613441c141c38a8634ea086c1c3021a0c340da42d194ce104c523428385060b446b84283881a131a0dacd670826338a086c1c3036a0e3c199830f0a0210a4330830d1ace1a2c0868cfb0162191c2028b7b08d606c42e9410d88520ccc062826b0d7e11ac1c28405078202cc6a282831a2205cc67189c7135a215c08689288d7f0ccc3ae9091033a06cc6b1468b9ac21a2c1f9869d89122562345c72f0dbe1a72280c30f0a021a2c4ac846b895a11aa345c3330eba04ec1c383810f0e0ef4688833310dd19861868d688a031a2c28086bf0cc2359a35fc3f10e4e1cbc81e86df06820e1c1c083bd0d3b271c8c18d448d3712241c1468b9ad235cc330c3bd070a0e0424483870ee60fba0e1c1b5071e070c1e982d1080e19c43308d710d1610a421c84010162340a345cd7903660d6c35f82651a9919861688671080e104c330842908721a2a330c4130ce2258c1cd834d0e021d243308ce68d330edc1c983808d17339420086898162335a343c0e7003519c66c2841319d919be2449082871b0d34152c39b22720e120e1c38d03860e644b1839b0c920d741ad8b7f1af635b45368d7d0c8e33fc21c8545054919a61ad833f21aa45da330c1b306b646120e1c39912c6070c1cd84331af619361ad864993520cfa323c0b121b1190619f90d50695162667e84ad1a0d070e1c1838109120e6c0e1438d9a7e34f469c835b067e1bec3ad9125049e3372167c433059d06d61c78d2b036a0c34691433b866614bc37e857b0a0506d62388d2d1a4e171468e855d1a4e0d6c2d98701207a1d243a5833b0a7e14e42cb81b507a21624262876f071914362568a6d0c660e12152c26b066614bc3ae82a50e124244300834d0a1a451a1e9c3d31a79189e0d985dd8666177484e460989960c722ffc1d1031d17be0d983330baa17740e881dd22d517763ae863f0d66073c0c745d58366147484e86bd0d6a18f482681d7031d174e3ae86b3065e338a2bdc4290541153e0c8904d0daa4122281d199067d13fe2288400884b092c4cc4423884a146421143b184c625da1c7c3b10a9e15ec281838f09fe0ccc2358963077a35ac156904a871f359c1c78d708af7351c1c78d448a9f0ec4199857b0a9e0e9c4ac8d711a4a351c2598d130b6b00fc15585b18c7641222a7c3330a9e361c2a2852f0e12258c2d88d788a9f0ccc2da839912c60e6c2e5824b0a9e101c20985d30a8a33ba2e9c24b0eba14bc359870903220d340d98429058235b22a7c3330ba6153c0d9835b1411174e1cd90510eba14bc3ad86b30e1216742cd8193069a17d42e181eb085216e42bb855a8b970ccc6a8896d1a910b0620080b319de0b0482545b58666347c69782ad0a8a411c66d45b392c6349c2d8c39b22b915ee1998d1d1a7a34c469b83a71a820ab42b5c545209515966a6841319bd1566214855184b6170c2de44718826336a1e9c41319b90ec6238855912b2122425983d30aa20ec41f987270e5e40f436f8341070e0e041de8d671a22158e15590488ab311c423583770aa310341868d66876335341d88d4488e30ccc2a8855912b212242598471081a353468c803f055618f439586dd0852090412d90a688e325642448377059e0fcc21487290e5e429c80981f104b611c22accd1d1a7a34c4206824b12b2122425983230556342a2a8c2d107320e0c1c0848907360ddc1f98729204a426c1ad854f8a8a35f22a6c4890dfa152e58d83828a1b0e6c0fc85848a170e5c18e4509896a0272283c435059d) (ReplayFast.packedGroup 6 0x104267856b11db04346a9456b91da23c4058856a91e301040868d548ad703dc19a8041016a04346a18d5b1a1e0e645368d5f055e15aa477c6df0f3923b602084cf021a338402084cf021a03dc26785d3066a350c6ad8d0f082223b442bc00310ae1cbc1f948ed807e343a267c399014600141c184cf15b923ae0dd903491d30d7459448e7881e0cfa471c35d11bf103443942ef866a0bba46ec35d2135232e1b089951195236e1ae90b691b3437446348d7807e1c6a46ac5430c7d234e1ae8648899f133c034488b8146222c278809091a3103c467c1bb01d20d940858b510035232e1b088c983762d0a463c4350699230e01f8dac918307ac04b806a917b10441c1848907e61c9c33a904d05af001412782d6917710342078dfe9163258c1cd88b11b2522e64b1839b1cce22c64ac866f886a19ba024c43500924322451c413114522be01f829a91470d6c4b1889d87361922317c62f0215222e0519041012222261818174910f103c23048818c724322439c33f21aa219621a834a81f321bc3ae40f7808204346904065a172019407b405da172017407bc4cf070500be07b80f9090600ba42fc473083d216e8b8833e90ab114c1aa484d8a160c741da83808fc70e141c084eb099a12d23e8c3bb0a151ed61b281bb14111eb60c3818b00cd1eae36e90488f5311cc21347a58ca61ac23c7c5370d2d1dc6864835d20ed1dbe0d98ce68bcf151434b459586b615861998b32871f06442b0909a821b095408642d186ba28220dad0d10681043608682d1071e06d22b2c86f08e3150c3ae438f85820a0a198c5d30d621b742388108858313841cc896312b212bc24e83b50776165418e800507f60d541b6822f21720b8c16f831f21be156a0dac2c1080e0a0c1c78401080606d414182d112c612bc24e84ad0662179c12b85d30ede104c6bc85651b0d1dbe6738cef0acb0d6c15889ae85830e3c14180b30bce1594199839912b229b41fd82c11b0e11be01f846e8583101c199841319de1514160471b86ba0a6a368c63704b61e3a323c5b70be617ac16e90b08bcf33642098d188a170e4c285444f8352446c0d2430187f611041c18397059d0bd617a830087a70db41aa429185b642e2086c10d05220e644b189590f0e29b41da83bb093a095c2ca80b1089e174c1e94595800e118c18e8503887e43fc20044638bce297a227c58907f60fe41aa89bb08c626c424187430da10f4e19983d308a2140a1e9cd2b19b6347c67983d31a5a0934133897687bf06ec87243dd855608fa167c38510ce2bb2086c2910ee20f74058810d059e100428d850f078e258a167c5d308aa0ccc4ac864707ee0dcc1ef876f059e26da086c29107ba02c4086844f080a100438d850f08fe037c0708277095e05da227c29107ba1dc42e98443089e1652138c2711696069a3c9c58d0afd16564ac849d0d320fdc2ca430185ee06a2106c20d03520c042c2450f8a1e1444213451b8a36148421347758c1a17aa3a4c1c1034d1b862bf85470bd5172e37f833e819326cc49580c9112d1626278817288c726c436889bb0e86172c231446b8c7608fa231c76113550f7e1b989b706b60d945bd43dd821a0a443b885d307da0ccc1cc896312b212b425284af02e6095c1ee846307be14841e3846b0b9611fc3708d0319ee1624368856a8dc31d2449880c71139172e4dd892f13620334368446384ae05cc2e9846307ee11dc23c892f136226fc44d86d1018e172c6b38d690b8a358a1eec10d0522256424e8963095a12bc12b84a50ee2174c1ee83df0a420f1c235825b0b8215f40d4446b873225644b184ad0ba60ccc2e5846b12ee35122e5c39b0ba619242e5835b047a35e437086d48da333dc1558cf087bf256424e84af094a258c1cc871b084e165400283e10da10f761fb8441136216541f083df07ba21b44de89b713da0d6c6a282ab1a2116561b7831d0b2a26dc8cf8a5e8ee30ccc6958d2319b6349c68f835b049a0cfc37f86fb0dfa1b7c3ad852f047e16742eb83a71a5d1dbe6b48d651ac6150c8288d670eb644923b0c29701f11d2606680cb11111d0e44d80c9125d1c6e200871b08091cb618282168aa30c0c0bc45039a56336c68f8503049a1bfc37d86df0eb608f42a8859a8e4708ac05545d38ba633ac1248d4c8213064408485d31a991c6e26584268de70644371c9750d5d1986182861883eb07d40f982c2859f0d745bf4291821a0b3c14886e31ae233943308a5d09c2150c6b746e38dc60c341bb85431afd1bc635986df0a011b8e1678333061a0e644b189590912406429786f1049e1b8c30e46f18a8633a2371c7270dc341343a58191032616740d581eb0bea0694116855a8d9f092c2804291852235844b18d6d07361932360cb07067d0a461488d6719d635e44ac835b09121f42148c423021a0b3c1cc895909120a446718d63049e18743938537a09a40f43a58191067e14dc2cd4291832a174c4dc86cf06460ddc1f98a390bae0b2c39384c50bf2413481e874b0f4a06440c9833f0b361b0410e835d06b60a42367ccdf1a9218741ad90768d131b74338c6fd20e2189e1a0834f07e5174e125824f19bd16ee15583228b6718342dd454b8d621b74280c19108e306ac8ca823c876344a40c842cf859e0f4c1d88d2487a729342708500859f349416785d283870ccc29786fd0385)) (q (ReplayFast.packedGroup 6 0xa173c2e7060202cc0588969066a00f431e86dd1132256c1558241047e09346da82631b19256e6d08e871c4209344cc4899866a00f481f868f0c7a1b7436686310cbe2c3c37f8071000a25b41558241047e096c12681a9113207e408981e112b602024b6cda108260cfc1ad8e9092d30cd44abc24b007a18f481886dd20920754297430185ce02c40598335127e2b7c74a8e3f007a0aac49a8151207e1b74347918702323cdc244830107060ff41c3915e927f02c4059893f066a00f4318863d20261b744ab82ab048208fc1248d9d04c637524abce2d1d4e098c89f493f866a00f4587863d12561d742a289568f5707ec86142e780e2028419a842304aa25a44b68413049a26143d58215131a0b9c77481fd1e411eae0508969066a25b44c2824d0826095421182e71dd200f458781fb0c7a41fc31f877f131a1b741c385450b3a08fc1c08f270bea0a8c2be85ec85cf02844b482e7127e3b4c15589350f550b9e0508969066a25b400282e7127e26224c5c63b084926264ac854509663fea4c2c24d082625d436e877d125608fc2ce82a305560ab42fa8e8f1e4e12cc2f84975866a25c601e863c92db36f4125803d0c7a1b742a59049047a373c15585ef04c623024b4c335161e259e4768ff8927702cc6f0893b1b4925860598fa312763ad24adc097025e07ac0334957874e387a4aac6b3129125461008151051d253e2598384929b080431a4949849206424a3c24904c606c44d18190928b00ec31f4943866a1bd24a0c35b05350cc61c38330927f0cd458788ec927b00f431f493b86b600ec492893985361c2c49bc387147e426a498c42907f923b61ad870b0dfe22f684d8a4122c522c6256838711d9215e85480868cdf17c42de8fda8b771b741ee40a1814222c4057866f10ae22547458ef51e1a256412684890b75215e050866f10ae22f47c248579162028433780af12620d0c2b58249066a00ec49a88570d6224ac20881911ea606cc7e64935866a409a498cec3117b0e6445e481583660642050c34312620e644b18959102a01941f084ed014124c6458866f1be636e46ed80af1b4e0d0c19a839912c6256440a80650736122404b90851bea0aac824904b0dae151432f8df7116a0a7c0fd8dca92133b1c1558f88917300f446a48b1868615ac458866f121238d41cc88bd117124ae124854a922706cc489429583520a540d248b18cde22c2494c4350e1241c415288c6924f451436b4925866a21d208fc35b10ca1c1c8368435054a0b7c244811f0705248e06280b48d83025c042466f868615ac1cc866f066a0e0c2448b170c3919be1cc838107360d0c2b583350706122433786c1007618c4812909b06b6000c397838309120fcc48ec40d1c211b06487840d0d820d6c460491b9b2202bc6d249198556079a337c39907020e6c3378382922f069c8c981a4922b02bc6d0491384c60672488c25b0912419a487cd9d015e36c2484c435007a241e19a8900920b039c04b802c9203000c47fc70b0e5e0e321c7c38f1d110b7e21a82df10c923066cc80af1b59228e75980af1cb115ae1cc801687f326a45a7438f815e38ca08fc3871431017677d81b71dc5005e40a805d07020e6c07b838f07f2228c08f8fc50162019404b808b002e0d847e6411f87020f141cd8335023e02cc0588a6d00ca025c045801706c23f2c7c08ebf0ad63f4200bd09b0e02193c8268019002e23040d581bb034a37440748e48823f3f0408f8f7e8ad715042b548a3871e3c341c783f91dea095478380b314da3c241b98db91d163c4412b8361049a0abc4d743f987020f145f88335177a2fbc5ec8beb0a8602cc82582ab17590e3e1c0839b071e0fe41ae909b0e02193c826903d11820d741c08065012e022c00c81ab037606946e888e91ee10fe61b9838f07020f141c1833500ca095404583f91146150c47f8c01180a2e5c0598a6d06b609245db8257055626ba451cbe317be228c5c643f997fe302c5f08c03172a0fe4125835b082626da1c7c38107360cd41c7909b0c921c241c083c50d4a3cc42098dc091ff001447f82e7172202c45c248ff84960014173897704b6098c0d48b8a91fb3bfc2098db691b7093c07488da902b017407b8381078a20541c18489073623f458188ff1202420c21989051cce3e147eb8fcd06e637cc032825506c206ec124808b12ce03b40e24905870612241c0839b210610cc5818335117a0e046c980651bea022c0768def1b9607f42ea490197e222f45c748ff9fa622f46f848fd91fa426c383906d112a0fca47ecbbd11ef0d8478448c1800a06c48a688c1003120561c1848907020e6c1e2833511ee1b042068971102923de1c1848911ee23f41ae835b07da0e0c244838100ca0954211808b172609242078323131a076c03a48fd91fa23ec36048fd86ba0d6c5ef481598160d7440a48fb881e10346f248f986ba10343244815902a385a47bc89507e61c9c81e833f071f0d74117c35b1785047e12581bb06c20e3a02ec0f7073200141c1838100ca0f84055822f063e047c02e48f584fa069a476c38506630e6c56142dfa1020fd2032c005066201ac03482df00c915ae157904a81ef15ac07b80a307320cc60028383023e01a207bc04111da15ac05980af008223c408680f71a86356c6708cf9082210d48648ae720e2098c1988d328ad7) (ReplayFast.packedGroup 6 0x2cc74a4881910202cc0588e2c8e631cc44e580b11b151cc607f80b31395106639984188aa70cd48158864823f10645a48b450e61045619a897280df01bc0978114822700e401f8c5e802f154c08f80b30226005c4b6c039007e316a2a9c55302263bd408f83350c7a1b742a980b3022625b4786824d047e0aac745496d8aa6044c6dc45538aa6044c1748efa8aa7047c0598113066a000c31e82e90dfe1b74795855312cf24ec6df455392da3a5208fc113023e005c2a9803918ed154e08f81131e0e0ba4089811f1e3d0ba619a800311d90946209907e8227047c00b811305d2154c4e48967016602c47118d91049e09442098e5092cf005c08f81130aa6272417483351bbe093c4ad455385d2044c08f8017066a092c2a980b30162256c12589c318860aac82486d5189631443bbc4130a6d154e174824b066a1ddc4ad85528eef0ba41258113023e005c19a895b0496270c6278413015e319415590490daa14dc65f42e982260ba43bb80b11cb51dde08f8f9b05d3044c08f82e903de1ddc05980b112ce064c3579043047e0aac7164967849236723bbc1ef0eee064c3579043047e0aac440ce7b015e3b5a3bbc2491c110ba6089801713a602c462a4113802e0cd408982e90eee32544ad824f1bb51dde1748113023e005c19a87770072256c001824f11011dde19a800502ae00fc437863d21161bfc35886771862104c474824f065e030419f8b6d0356039c4d742e982263e14089833505d200e400188ed1f450ba60898017193d044e00b833505d2092c089895b0aa602cc19a824b12b616d46304553823e005c653411385d2092c00b83350b6a256c2a980b312ce044c3bb496784961b742a5842518b9256e01c81ef2061154e174811f002e154c0898cbe8aa7092c36e854b084a3222174c017066a259c05982e90aa600e40f79031126309246f94553866a24c42a98c6a92631b744ad42e9866a0ba401c800311da0ba419a80390c7a07bc818824900061bfc38586cd12ce02cc76d82ab03ce15144988e1e85d3259c05980171992044c1ad86bd05d2244c4c24967823e3f1408f833513a600e4001896693a7047c00b8cc293a339540578eae9397365c0578daa939332640588c48938730dc0588c2893830e6c8b649bb922606cc4dbc6b5136741344a449af86b200c2498ca6d095a0e1c1c283410736101c498834c910323b46f04047849e104c06180470681055e62f80b31931047e1f68157023e3bd4440811f07da055c00b8c951ca202bc6ed8eab1f0a093c2088250925306cc4424881823e0fb40ab80171dea24a43588c951f0a26d46ed464d806a342208fc9af07da055c08f88fb1102221c1cd864d136526d60f790bc936723ec72b8fa3015e3ac477d824f04a126be44083ed0072055c6f08de5135b0b9c0f886fe9103005c1f68157110126a620690c8926700dc12789329347396c0578eb48a0f00dc001411f823e247428348819862103c64d835b132115ae19a888082af26a44d18157007215ac6dc8f0d1c6a225412680af1d160aac82d823f135719d436a49a9934600e40ab8335112a26224d3ce3d078a33ca4d1c157002e31cc00b8c2d002e0cd42078507188a02bc62d803f1311266601e8988923b103c48e4995881e103461e4991913a221a4c4d07f00060e1c39791730705258601a800292b731842b18cac921f092c3cfc2ab0bab07bc0834157866a17544c881568d8702bc6d141578baa24a48388679066a243c2a2842302ae154e01f863c82af095400b86c30492256c20883f101860fcc21884bd091212641c1873d0aa61e7c0ab89c092b731540578c6a921f005c4878c33187a10341bb490f866a1a5c826905120861d74124823f0326074c0f846c3985202bc61545d5866a14bc36e86b10d8617544ad81ef110a243c0c981ab0556092c124824104b6069c6ea495b8d620cd429785d50dba005c4ad82ab047e41242ffc2491879175619a85d5036617fa487c6b103de00e40c9856b04960924487495b866a14bc358801712c2256c0578985985624ac62e49618ad6047c0eb8c33217a32b24adcc291256311a361c6dd0d860aac11f9049117b092470846c38dba1ac400b88bd18ce1b0c0578c51084a332245ec1ef0072064c2b5824911811dde19a899118cd1b0e61c892b191515ae21a8906837b06f4361877685cf103459f40a1806e18f2032c42520ae244a00bc0a1066a005c05882e71ca202cc755803f0c62197c1cc89630ad601941cd88bc8143028400b82e71efd236e08c86930db90b9e4ad80b3002e0cd44b183990ad60e6c032803d05ce025c46d863d0c62093436e852f0cbe08fc0ed88b492b7005c0508fc50ad60cd401e863f0a8a3f244ac8f07096616d475e493f8dba08fa49dc24d07b9236e6dc85b51b4d0b9e00b893f1e19005e49d895b05ce02cc0588343066a03dc00b838712c22614209907f007e388c74488db1755261675a88d717c525866d288d7171924ee4ad82e7066a2c3c37f898506b62584594893a930b0cd401e908b0cee18f435889611bc23bec1cc841305ad256e4ad856b868615aa4adc0a105ce24e619a8b0f11da3e5a45ec09702a2020a445c88b07090ba601f833510de24e2089c35b0e121bf445e40bd8232044c24482e901790b9e1a182e70ad5226637f86b30dbe064c824830183a6))) (q (q (ReplayFast.packedGroup 6 0xe6c26f4047884a098407b804704761a6c01f8413066624cc209824f0666001431e80030d9241fc35886ff0cea0e1c197833f01820b5c0d5835901ce03a439a469b967e337a212c0f7008e08ec199887500761bfc34d842506661b2433a863d0d620014127841312660cbc83f833f018206ac0d8838706b2039c16b873580622db234dc69b084b098407b80470666109234dc33301ee00ec36486750c7a1ac431888750dfe05441308047047600141278413065e0cfc06081ab06b2039c074873500622f32212ca7b09c2137c34d8de284c303dc023823b002e377401f84130666005c499907f0c7a1b2464b83870d6219d416b40f7802e070c02380f704c21094059803d167e3432212c261002e070c02380f7007a33ea130c1c3008e28bc130823a8583150c209824f06661e3a130c413049e0ccc31e86c9206241fc3588675070e030c16b805102ad03de75680b31f15011e023823b066616d2023c23b01ee070c1998261084a1b7433c86fd0c7a00f402382c084c308ec07b81c304c200f446782c101662cfc68548cf847603dc130803d0496152c33c86fd119e011e0598046919f08ec0e180f704c200f4160cb3f05810986130823a858f1acc36f86ce84c3092c0e183330c7a1b2481886b10dba1df42a58675032208fc11e915113da08741638261082614dc060859d0b36187c14940f7866616d44d9833301ee262c4e940f7802e29640598da90072104c6318ecb01ee233c5d74a598386005c01c8df919663f7420980f7119e2fca4e9c24b0666005c4e980b312263a7a4e9c24b03860ccc00b89131eb126ce12581c30666005c01e863d0dba152c2128f59016616d474f49138c7a152a478c4130da1011e59f8cd9008e33c2160c03905811b4607480c0858323c460f423b84760b046a68017167e3e42160c2c10476274c1998b0109be13841cd894d1f511a6e1cd894c858308ec00b8f908477274c160803f04c60ccc31e86bd0dba244c7088249055608ea160c9d318721a6c1608b3f1a790b064e98c3914b21a6c59f803f0556299c16084e1184a35fc0f785430da1245e11f89170daa06ac4d948c986ca23224f7c1bb12911a6e199803b02a21b24318904d13de09244a481ab0e6a00ec199908b0d220aac4ad811914b61a6a4f7c03b066618f436689ef151e150c2708e1693df2a3c155902f09c2080470b4735834e069412d89ee8d3f1a7c39a4c3993a60ccc00b8c391b1637fc124803f055635cc5fc80f70baa32e26c5c333002e00ec364908b209a410c6ff8249129206ac155823b04b6069c7af492b8c7a24aa61cc0171fd1296652c89d294a340a482a49d39872294475a81c313a626ec6d84d7b9572138476c4a519872070c05989d31c1226ec52848ad86ae21a44564d738c7a06ec3588948915b0eec4564cff8966256261ccc3919fe02cc7534cff83863da261cc333187233fc75a8b3f1a3236c44b8892a99b32cfc66c4cff802e3b3a61cc1c3016630e401e8cff0166005c7f04d69870e2a2267fcb3f1ae133ee57e84c91a8d30e605981c3066618f4704892b1f352b562068333049633ea558c33317dd236e46d82408d6f1adc89f4a8989660e0a0e1c1c315aa0ccc59f8a89149a13846948cdb16661a92544cc3902130ccc59f867108c20ef467f877d0d620fb455882550ba604242cd8a890a6e14cc39389bd07e6152434d4a89967e2a244da810d184133fe3528d7e9873103c61c4ad583862b540e1840f081a0ccc547803d09c218f43528e1699fb166c29989bc838733fc67e8333002e35a415381c31a8a0f1433886a51f1d070e67e8d69054e005c6b98d23078a3c5c2a181c31b7535ce338824b0d621b740c9823f03aa0dda6b4c333002e359c2308671078a1a947f74d658a862bb267fc99919fb005c45d4cfb8a6e1b22678c10d18250d3e397907f069e1872645c33310ea2cda56ac333161e2cda544ca8915a930e61f6840d05062a3c2644c2b86662c3a605c7d10952128442646678cce1db25f7c003166d2e46199907e970b0ab41204b7f819a09025bdc691023127be0fc89ee969f0aac80847d1870a1f441c14b4b888a0f4a5a4c2011a792d1654784e0967f057c2644b378e5e1bfc42d4b33881e2c7e37e907110b5277e06080cb07e1266619989988af7103c199857b13bd2c6e15587aa960f07ec82e4aef95b213246944aeda0360aac48c90f3205d2bae0fe905c95af099c4ae4ad58992339a564c33312792ac618790ff083d132687183bf06a613241ab4aa581e23e12542cb2d02e92a0e77c80b11c6529f672880b11efd29de20883f294eb396c0588f9a94c7395c0588f9694b303fc4914a519d6a02cc7cd4a4f836645aa523ce51015e3aaa4e8c9d1016602c47114a3f9bbe02c46c84a399cae02bc7584a2f9bbe28a60598da4944b289405980b11c41289674780af1c7128660578e94942738d40578e8a940b02cc0578e6094071c643a349ff9b2602c46f649fd9b1e02c46e7495592aa1d72361c6c31b1d27e675e80b11c4927de35886dd032244ac11d49ed9b9e02cc6d149e78556246436d904893bf103c59949d9881e0a824ebc40d054127564ea80b3016238a24eaced3015e39da48cc03f1231274e7fc80b31db5272e70480b11b3927266c680b11b79270e1ad8864935f02cc6de49859e4602c471f49739e46) (ReplayFast.packedGroup 6 0x56a087c43704ce422c395867f2086035408791868a0b150428249a3881a0b1c59b434f881e0ccc01d8875069d1dce20783bf21c60e141c384890ee5262e155898a850f150c143499ba052418a4c5c265160d261601c8c268ee71dcc30e40d381d2034a4b9c249047a1b7c13049658a8a150c800493382a2046207dc29d01f5246e10081e8922b103459b48fd876a0eec18e839509460e0a47dc26311f5216e206885a91f70ab457543018d661b7c0c98301047d230612486f104c122962a282ad12c9142618c851f06420af42844029815e00a2451c5430a8a386a440c6df0f230ab411f478f8dfa042a3bfc03f13351ba613182671ed51b8e37189488d371bc43ae46258c4a0dfa2b1c03b02a2158c845467189260abc2ddc03b02a22dec84545638cfe0352282d0510f122572235c33310e90e3e155895085831b7c88c421f8c76461a0adc75504d6404c4f04029805203b43bf8a8109f6469a099d02104450426155826303fa405a05ec263206d011e00b8047017a0424099821f015e37746d48dff117637ec6dd824b0a0a14dc70186d50e4e41241f982a30912056a10fc017008e02f40848d94826736540588df8821302f40238017021204cc207821f015e3b3c756824d1d963a3429b86d50e4e412430e82a309120ab40ad8ed0843f005c02380bd021204cc2078e531cde38dc73982490a6e1b5439390490c3a0a8c24482ad02b639d2099c133015e02c476441339c4e02cc7364109817a005c0848f8d002e042405e80471ca602c47c5840f1f223bdc2118255049e14dc393861d09120e0c33883870a921df467e821e821302f400b8109071e3fa2084c133016202f400b82c10492042420786710b75042612481091fc10b0605e801705810e3e01f82ab08d50b0601f82ab08d63c620e1c24d1e3104ce05e8047002e39bc05e8047002e38dc73982490213104c29b86d50ac502f602380bd0212246c05e8047021228fc47d8c8b0d3504260e180bd008e28e405e8047038627442078109167e0b040578eb5049e1ba459981b30efa3a6c89281328583070c05e804702122a6c27088a30582268a099c1331d6d070e01f838f03851dfe5408029011a03b20e1c0bd008e298c05e81c301622bf4084804714ea13841608f988267116c014827d02651cc6207810b0f221bfa374c109065e1acc13046c3836629421c7c40f1561070e07f80bd008e02d41f68a7508262cfc0e18cf6821302f46db80bd008e0e3c02380bd1506103c59f8c8b1a3d02f60238109017a1cc437480af122a36b43618db08dd3011c08480bd0e621ba44608d9d0d8710341258b370d660b1c0c881b30d851ba60238d8d017b02f412486e904c21b7c11f86b3032607542bd46e9817a0424023878f13aa1ba405780b1156a0b04270877e8dd3042405e878f008e275437482c10efd1e3e084804711011ba61de84e1070a2a5c2578aa0817b1e3c452824d16661df420782610dbe44642cd85c304b604240238333017a38ec05786a51af502f63be8109008e0ccc37480bd015e15f474b40bd8d4a02f22bec45b0b7913e6182857d09f1229608480471149233e19986a4914b286471f478f8212011c512477f8efe02bc0588ed48eff38ac0598e78826741d42e04109914a04cc2068b3706661dfc43a81088eff2294099840d166e2cfc3c783330efd04ce3c78333167e2d1409985431c2d22963c78047066627242da89ca8f1f0ccc01f82ab08d61e3c20782611666229436f823f04920ef43528f3088d70934235478f808e261412482ab007e11ae199846a81f30ccc07c4133855600fc70b8aed0eba190c8088b4903d100a613e845b005204ca3bfc87519b50b5e15182408053069c01480e284c3103c59b41c380760ccc364903d05ad02f654c84e11c79011e023801704c236ec13080bd008e070c3bf89af14e6368415590c303fa13846e0477f84c2011c6db4261817a011c0e180170666098478980b31d1a3bdc39ac03f0556133e13191ce84c3011c0e184cf007a00fc13080b3167e3422267c0bd0e6a098c02381c3066618f436e9119099d1cd60e18735007a00fc59f84c88e6b0ccc00186ff008e1cd447e82d68e6b011c0e18ef8899f40e44b944c99a8e02cc686442583f618d20a1c355028616f20f2c365053502f60238017017a07945398dbb0992336a0f2c0bd03ca011c00b84251a3a2cfc77344258166011c00b8333084a1cd47468d23007e0aac78a8f1908260934317823f177e1b74267867920b631d239acb3f149a34242708d6515dd109677b8b3f1a3d02f605e81e485af0ccc83f833f070e0d641c183fb06a903de2a189f2817b00f4199804705ae109481f868f0c7a1b7458786ff0e6a054405e8ac509c203da05ec2ab01791cd60598333154e13843528e9281ef03dc77e442580e202cc6db8a731b42459427084df055637041cd82010a860a3a16bc03d0166011c19980171d1a36ec77b82ab02a221d431e903f0dfe1b7434780bd817a08fa11dc04d11c9079611d80470386079401e826083cb011c0e181e504c32cfc69241e584c2011c0e18ef915a2138426f8f21073608042a181e51d1e0544155828e83cb150c100833301fe26bc209824d161e18f4845914920fe1dfc36686770b3a07a406182ad03c9098602381c31e4508ee02381c3002e3c4a07bc2010c6a)) (q (ReplayFast.packedGroup 6 0x224406f44ef830a062408180b101ba096c4888045095e0cd427747798ef21b5a371c2490dc5244608183210632225e04e8921057118ee19a877a89df18ec2774891a36e0372277c23d04820a8c04e84ad0842092454a82af14e11086193832106560c6453c82af154d040e08184ee85af06c481a42d1881a0b42081c103002e040c2108891030a062406e889701be096c214833514e20b5c022803712b2287a16bc6230c7a122436e82d7013910864e78420912f06140c488968843040c00b81850312037c0818abd002e06141908319031210a415c80dd013a0aac488410594fe0924563410389de149428f8421020a273c5388a8f06420c9c1298a730496040c2068a7e939f06140c480af112f037406f825b085206140c389cf030a061c39786df04820a8c0924105820a225c05784ef030a061c0c480dd01be096c214823d0dba41c44e7c3f50912049a448c185031203744e780de820b13bc0828ab3157a104419b832106320ae40af809d142e1224448410589de041444bc24d04922b7a082c321064e094c28f85250842040c20784111645040e0c2818711ca24bc0828103064513be2928327030a0c8428f818909de096c06e80af150e2d1c2108253049a2ad40c383210632062415c82ab112e26c405c88e089df2c4c29283270316061c190851f03122d1c20e8a8704a6446412684130dba2394436889b0dfa0d0419f804d06b2004451a84ef142914262848185030e0c8418c8afe8a13145c2844a0d941a171c5854a0d8b8e2c641b08a0c99e3405489f4cd9815e049a490c185030e0c8418c80b312422bfa645c543229530e60fd831a84a30ccc1284befa17a104c867834096ff08e40cf413382661baa00ac01510a12dee1c3829a96bb0e64195832103ed2d260c5818900592d160fd819a96670274190831905752cc684986ea942f00fc01e8a4a8b8f467c50b835d166109be13785c695ab1bfc37d86fd0dbe1d6c297823f0bae1672562ca9103520c0c161464186b61902558c47d08012a460d38229035108160df820503492a1623c847f08011cfe15882ad1d11134e23984d306391bbe17f80e102e51266377873f0931299e27d817894a70cdc31e4a3996fe188a499c03b126522ae45583c689970c3c2654a078eca42524fcc9ed1e9e3d4c2088dca93db27b48c08dce93db104c2078f68939311d41a943eb87d6163a42fc00901f9006e32781b1237a006a265c473059d0d261b0834887ef132c1fb885e91ab0ccc01c88d4935f00f46124927910e383a48ec40f1b8124061df894e909b0f1423047e386660c2e131830b1392249a086c04102191cae19a863c8c470cdc39541838c46060a3e8c33506911dfe2a28a528e9f28144fc46eb8a8a1baa381c5450efd19c60fe85430e0519b6151812c8817102c25587d08c5f0a8c0a7812c8ac707ec01e80bc885b150c8a4440b8fa2128c426430b8c7e133c0ed80bc81030ccc48080808437103c6e8410f84ce158a067c40d15610206087821b06660204067887504c22cdc2068dc2819f00fc59f83ed06660a0c5f74081861610b401d8081019d091e1b281bb16b90206199803b0d92413481f90a90812102c43a826102a2268c317825b0352069c0fc81ab0c6a02040c78191079a091c11c85bb12f61244548804b0e9d18be01d8b32885b268c59f82ab14ce0ccc2708d7f0a86414482185d3047d0c2e4d18b3f066635e443a891d166d09160098054843700fc45d8988819f0ccc318867d0d92413481f90a910ea1bfc39781510c5e41fc1c383f307e20cfc244842d079e0df41cd8635010607e410d81a5035206ac12d8949031e0644067804f048a19b2108c20f078a2a1404a410f842226bc185803f0666043c3f183331a7e19c443a872f158a103c6eb47e3807e057c2708333021e19c619988d51eed0c2e4d7821106660c2a237c1b3140d0846199846f0fc626bc59f8671042234744f68eec8ce32cfc19986708fc711bc4d78ee684232cfc108446f88de1f8c59f89af042200fc59f8333147221d431e8261119e374a51cc8d51a7508461de860d09c2161418c832b04211f8e4d78f5b007e2b547af446f87da0ccc2378735147200fc15587e31a8216ec31e8489168a233c7bc4b45877a0e123f1c0ff0fc52b461de835688df0ccc2378ad08ce334743388ef2966718f436e903895df0e6c1be4aeb86ba154a2acc40d0496166c1f8855904792b6656c8c0b18f52b4639a8f62958b0ef483583f08fc70efc3f18a83877e0d5a540c3bf06a524de384893694eb150c0f7908e94c700fc31d90528347096c0d146278e5e1bfc206862694b70ccc2b24a51881e2942493c2630eaa18fc822901303b2067a480c435007e24022b1c927230d0c2e7b082ab086e099c8c3830b0ac61b7c2448d3508e2276c7ae453583fa066c29a857293130ccc4c44a598912276a0c0c17f030202fa105c279041606a2528c435054129361ac88648f4310cc1f842c7881a0b1c351c6ff0e5e189a2fdc6a30f4217ea283c3330a0d28fe1e288868617099c18546eb807e1baa51cc03f145f15144f94a258a8a150c7f84a198a8a39d22efc6030bbd27b643a847093ab08cc05549d389ea18524e5c5430a8a3a12477c8ef0bc527260ef81dd20b9245e124803f0556245a050c333014126ce36f9052935f0ccc39a415b8a86) (q (ReplayFast.packedGroup 6 0x2c4c1548b3300a2295c0af825300862c4c4908aaf008a12b403e863d165607e4366870280a3010c589807300e22484557815100a2252c1518133095a0272028c043162624840c2832106321fec2568133057e1fba027c04f0fb1010e02580b707da026c292851703160614028815f1616117c0488073086a062c0c3837b0c46242c021887e80a3295c025805106f60412028c0b7006a01cc1f6809d0546018c0288af6820b02dc01a80730c4610a421a8357161502ee082823e816f01345164063830e06144628189111e149428f8a7f083e02e44a94051866e422c8218a38809b0e64025c0b7009a2a24557804b03d6014452b803b14da29fc5638b1314a61ac485e8b2280a3013405b805100e5012e02680b715122abc039804b02a2295c028c15f03320e0c5368b0b073612245818b12809701340c5818700da012c516404f826229fa026c07306420cac026804100a2013c0a881f70095013e05b82a9016e2a24028804d006a0ccc193832106560c6455b80030e5e013c538840f07e1013e199803500e618c432f8429086a2acc568835506ae2aec1ac839b040210b414d804f0109014602680b7151201cc193832106560c640288a4b02be0e0c01c8a6d156612240648ab680a3013401b80b7066629b41c0839b00a229740af8b2f00061c2c84d835b167901460398081017601cc0408051086a2bea028c3830912013401b8622809b02dc0268a89144601cc193832106560c6401f8051143a057c0cc8a6d14620e6c4bc8a3680a32a245118333064e0c84195831910ea1cbc1c18489095a28dc30e8a1e809b02dc0c5818700da0e0c0f5856d0b5e29b41c08045009a0ccc03985250a520de403185c7077a10b456c8a8d169a286c4688b40809b15b42d7846302be283444b404b809a062c0c2818700a222fc025886280a3062c0c2818700a2013c42943fb8666000a026c18b030a061c48f88b7009a2172142c03903de0a144424253866a0ccc5854133955e0ac459540c9886a188a05dc15f14a902de29283270642147c18c82bb016e094c21380c907f610740c3818909de04cc55e8a8f026223cc44180bb11c104ce277813310e229c2099c18702662a54098841311e510760c38b23155e29fc12684ef026223821fdc0c9016e062c0c383fb164628b45578b2b00da15140f589e7158d0fee06485250a3e109c190832704a602dc18c82bb084210741fd8a3c883b108419985250a3e109c04e80450316061c20e44218316061c5388a1f152a01b40f58508883b01b40f5863d0d621b3420e8abd0dd62d8a20ec24d082642f421089b08193032408043fb9136290a11dc1ef13cd04ce19980a1146502de06481010a4a147c2138321064e094c53d8af71602104c05b8b0506320aec5558133056208ea064c04706420c9c20e825306320aec04e83fb016601cc0c2818915ee2c8c53f84ef049a032220ec32106320aec29283270a3e10744288253008e2c8c5958b1314fe0ab4208886c91370ab4438c41310db09344d84851808e2bda284c333013a0114598413386420c6415d809d008a062c0c38af7160a28ac555806d03d604ca277c2ab055a2b0211dc18b030e21c402688f280e7026c0398aa28207002443685ae820306140c38103024d01ce44f809b1532026c0398a210a1213bc29281870a3e29bc213824f04762142039c509070e026c0808a4909de2a74292818b030a061c28f806d14de109c0f588511532093c85e892f0d6201cc8ba4859873643e2284c4ef01362a74292851f031229bc2138851016e0d045ae86ff0d66142451087ad00122a64500824f065e003c44d450981362a740808a4906662582080c1011242142205bc187031226e448180b71165142642c809b153a13bc5508047164e1224284410181362a74080885914de2a5c01b825090b3026c277810114de149428f842710a2061c026885889df026c54e841314dd040604d818b030e28840af8a9f020213ba436cb5d0f59040604d8a21153a00240808a0090b323941268a9a90a3062c0c3818910da216405b8850939f0aac0f0494b81362abc52b85bb153924b61cd902c92234134197489780821494294892c91230cd4353d029033516be0c58187001201a2284c185030e049a04dc09b013a06140c383210632336415c43ef94a61af2184ccf12131026e04d80af020712bc259850881370114244810301362bf419b830915ee15b44fd842914f6103c31c83ee820314942948343020115b60c5818709df0e64034430982062aac04d8afd091206140c48a2b15ee011c283872f06120fd204dc10309de28ac081809b15f62aac2568b0505620cd45558045091229ec839868f207d13be020810301362bec292852909de282c2b68af702030dc4080456d808a2bdc1ae8b7b0316061c03444ef8206026c57d80b1008a06140c4800901be2d2421483590c750aa61908319095a225a081c4ef0206026c05880c5030a062444880dd04fa037c59c825b0552096c2b68921156515b601d80ff03160c8418c82ab0572090404e86dd091218f446d852d0f7a01dc85642a98852062c0c383210632248455982b9007e0aac04e824109121b5c36c88db0f0640842d784e905e6058c35387b315960aa40f581ef129628c2154c2ab007e1bac48c81e10ada0aa2448c10301620c9c0c283190312) (ReplayFast.packedGroup 6 0x9e1f4802713a9229e1248d28913f083c04a44f58556408a274c4f309ea15fa0b1c4e902c50a4e3108292913707f46ac489788ea0fa4039489383fa37c2447c7630822104c7bf468b881e1a2a26ec39100e50afe26e82be9113070c7c889c71ded09fe574827e87d7315c1318ca0846f08dc1f54883878a253a2ffc8710bfe0c6463844b9863e084a12cc2e504b10afe15f84b9227908a6114821290ff07ec1008f6e8387070c124824b1bfd070e0e18dba90ef0744297484f8482294c36e442187ae0f641e689dc883b1074427842089d7133427580728eb30cdc3ac458b89861304486422184420f542c5427993ea4122139c27904e6019a407c8ef230d0df6256837c8f8b203c3e283e509a521c62ff824d049630b2436c5410b56080450386c690c71bf4838885a90bf0ccc1ad8115126e14ba42ec36112be08321a4c3350691214e4588a6c90a302444448092909f06c40dd8dd08c17182c6ce8e67081e39ea305c60b1b2e104c73047fb83760b3a305c411081a364a19cc4bf0671169e2d3860a81530e6405447d9868a0f2c1d44339879e0ce23d6c2b50bd906de5de8f09036e3b923d3c33506663c123c4d10701dd10765c9841d171100567728eeb06b63b9a007c00f002a21da007c013001e229a3bdc1b10366300a3b1cddf1bca10346ed47459b7a38241258dde8c170bb430545ff98fa17fc64f46ef897e280a2f4c35b165104d65748135214d1216002827d090902ae055808b04660692108c33711b1083619a852e826b04d45588acc825f08441e2820c80d301a4449806a8187030c09785e902551b96023852786b6149c89746bb87720e0234cc0b1088603cc070414d8996086416d814c890b038424285bc81170f8404540d18c6219f406846138c2609e45a9464d895e1012224c35b22ed09d6135827481fb037422480fc8c970cd41ad877a89e313c431984b5011a13341c0463389e2469a304c005058b114403142b38a8214ba12cc2c50472096437282b28623087416683108c0f1bb439b843c8bef13b41ed80728b8f092428045af847a26ac36845ab807a246a2b6c4030802127422080728abf04b409382db201914ee64583a51489022e04587228a7307f44b74277a19609dc18180dc8a5714ac1ad91788a57449c7654179824e05e4095452988aa16f2293c429231e0cfa292c44707a50cc64a783311511147e38486fd0a2f426c28aca41067914367fe824b1e41142e789824b1fc114261cd894e89c312bc270840489fb114c03144ef8a4e166a270c4af0316100a0b4c169024d018e0318404860f12b420141c7838e10e4383878915ad0a46183829088c7139423144df8c1a16020dec1bd21a51366290847706aa0f1a189c313063e085a269c22b01510d1e19a834687cf08d41f344bd82fe12f432544d1855a3efa19cc33907110be622c835682f30be40bc429189fa05d20a2c2db0522051428c885e8997213c86b44a189a20f8c03944638b4e181a04fc3d9013d1136226840488bf00dc326405d80ba06c40dd8f42884336d40db8dbe883f2f641ad8bda883b06cc5c5422f977e08bc5de441996b2102e1b083651ef9006e1ae801a875f1004275840286f306c4448436f83de1452195c29904fd0c9e0c990cf067d05de3778176864322547838f23082636f218ec40d1f3d0c661278c3085c712841c142d39b62092475a42cf859e09241278fa2859f38441258de0826f04dc3d342c39bd2092c70f42bf87920eba15bc46708321d12154c5770bd5027e112809e8097037c072847f00950a260b280de84eb067c35d80d4804b09f422d8355034e001c012887b090216f20e0c2b1051106fe0df81c100cd094e26c82e3217109161118bbb178e09345c4422384462f8c1278b8c8447092c1248b9683eb30145e1824b17bd06e60cd908d0699066634c84a100e5010e02184d28317010c265418980860b3a0c3c043115506160218ac482c3010c205415f808623f20a0c04309bd04ce0218c0a820b010c456410380861432080c0430a1502ee02184e0816f010c0fa409d808618ca010c0430041026e02182b680fb010c295407380860c72033c0430585018e021835709da21a420085030c11014623e813d0b9a09d4070404d8f161d8c2e2804d0abe14ec29c81ab06b2069c1aa825b009f10a487d404d8b8a1e2c3b185a90b5610a412d8355034e0d644d2404b852e03f2022c4ad0709010e02181010089010e0238042808b018c022804b06420c6415c835306f60272022c04f15960114026804f00a1018e022804305a6012a028c04b073201440d5804314620e1c0f781611422088c14d8659048901460218a31110a0284358404f809a0114025804306660e1c00186ff22c60a6c0218333207e1a3c02583870b8e41fc203804f0bee2cf2027c5290a4a0dbc027804b00e6100c244837b095a06645aa8a5f056224ca027c18b03120014016404d808a010c02583871566250455c4045807e011401c8a22808b00fc0258b5d0082040c3d6814102be285a021c0450086122404e82a300e6062c0c28187007e2abc0938921000a2c4c0dc803902be023c04883c5145a2c2c0fc8b1d00ce10d42a181eb144e23fa022c073030a061c0268a2d008a0cdc1298b1302be248452b8aaf02a2013a022c63d0dba010c244809d054602ec57b40438086)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x39c01e8025008e0c144958f0a82c302dc1de804c816f00c400b80471f6a3c1404380e7007a0cdc037c92b0609013604380e7005e0cdc58b8047002e01342148357070a12241828a771f7501360238017060a45540a08fba805f009402380171f8602ec7da4025808e00947c28047010e039c012802f07de0c12017c08701ce00f4182804d049200bc2968305004a01bc0238fc50166245c761404d804a011c786402f8cee0134012806f0aba021c07380470c7a1ac44a484d90356069c0d282fd03f2085c192822b1f8a001405980b1050200bc236802b07362eb431a8ba0809b009402380171f7500960188025010e039c023804d060a3a2c49d82ab11890136012806f008e02cc783402580de15740438047002e00940598a05060a00c47da824f0cee05847a786f10f1a05041dd815f083e013436a904d129222ac0d58beb034e2d2c1b6825b1f8e013c1aa404da232454412d88a91f8d009633b8031009a021c07380250aba011c032824b1d3a095401d82151136200c2a184f4809b0c14018824f004a03142ae808701ce011c00b86f1016a1db40268ebb040205041dd839b05423b1c2a090950aea3b1430084510b72170420f8acc809b095404380e7018a00ec0a889130fda183c0b8830303510096037855d010e011c00b874f13fe29f41278255009a15940588fb502820eec33b80b71e9e00947e385c5102e107c2e4456580de011c53e89ff0e9e159405b8e448acb011c037852d13fe29f448b874e809b01bc0238a7d13fe093c04380e70e9e00ec00b804d1cbe398433b86c31c8a1bc43ae85411cd60a860828a6d095a10fc078c3950311013633b804700de005c0588fb514fa27fc127808701ce1d3c01d86c31e9e1bc4012875d1f8e18f4026406f808e00c4182806f05421b7c078911885430cdc238406f860a0a8419b804700de3c32208d03312910a860188305010e039c02382a107df3f347868f53040606cc4db851c85430cdc12682a10a8625da150c04701e3150c12d8411049a0cdc078875d20a20a8424486df0eb610a411f859d0b360a8c2fa85d90b861694337416193760c120a9c3ef0a3904be02380171cbe02bc75d4087967e021a094c3370ac902de5a786db1275021e02380171e0a011c00b80b71d7602bc0598e5f060a021c7da867704920cdc4dd8f4d0de211c47dc83c513b6048444f40b78062011c00b80b7066e0c1412482ab047e1b7436f907108e23eec7dc8a5914ed02de02380171f6a02dc0588e5f025219dc4dd852d122e3d32094c047002e19dc72f80ff1f7601947a68d65025e3ee2073c017008e354c690804701762cfc6ac80e71aaa02cc23d80311a1e0c1467c8677137634cc2a1891681cf011c59f80e7060a093c6ad40e78176011c59f8d59060a150c19b8d5b14ea03c434e8c1a80df092437884708063011c0188a7d1efe02cc0378eaa8063011c7c28047010e350c0188eab00760fb419b8671002e3df4182888f049e18e41f8842910d20d54073836d0cee23ac5ec40e78ce20c14127825507da223c211804700623aac34880171efa29dc88084891f1204cc1dd8383192a01cc09884d711c900c634883ed066e19c40438017008e3df407f80af148e0c14211888f04aa093c01883f1085210dc1aa8f8701ce120409485cd0e860c5453340e7885216e42de81530e86120c3b040318ce20c141278047010e350c07f8a47002e3df400287270e5e19d4826800301821b44197803501ce2f640d58c9500620db40b04691808e005c0a08f7c8ce3011c77a4087808e005c59f8f7c80df011c77a8017008e3df401f8005028202ec59f839b1f06350c1008151010e198c32f86910d8e118c0f581ef192a25641cc848900dd183e12a87ed05fe05c2182c0471bb602de02380171bd622dc023875f1bea005c6f586711b9602dc6f6846d073602cc6d380251b26150c1558b3f12a2338205bc047002e37ac3af8df50ce2372c33b855d066e150c3ae86b30dbe36e46f9824b1156412c89a8a75171e0ab412d8c3316961d246fb8a91035243b4307830502021cb405b86a88ce3011c2a186711b4e04245a7897f13fd19c602380af0166364c6f68263066e19c23afc04711b222fc6f888e11b961d7c1438da691c3011c45f8df111b2005c6f585430ebe369c57682ab007e0cdc4ff8267167e42b41008ce08ebf011c45f8df10a86236405780b31b2637b421b8267066e1a9428290450eaa41c46fb82a30f061d7a46cc0471bb522fe0238017017637aa45bc0bb1be119de02388bf1f020aac75f80af0166398c6f7887d1f8222dc46c8d571f9a104401e8b0f21164474397867713bd23660238017167e3eda468c1ef04aa260a45fc0471bde011c00b8fb7167e355c45f8fcb1f0222dc11f88c58db240842d548bf808e005c05d8fb6916f09347e648b3807a41ea44dc8b1113634ca458c1fb04023d42456c49d00e522ae12584d881b30bfc06c47d9983e07bc69245f7868a11a41b4417f82fe130c37645df84fa039226cc1bb03210dbe01c836e885b00f4216441f89021362188c28d0621070601f81c08817102c20f453b89c61f62179c5410bbd00a601e853a804b00a40124199895206620b1c2f302c516ae2a185aa88c700f46454289815e0a22176c2ed08c513f626685f6894302cc270447b816213f21f4c47b0941) (ReplayFast.packedGroup 6 0x2d6c2388caa86c7092c1d8433192ea1ac20a1c2c1026e32b4125854b167e306c4b88337194e0b1423d8caf04ce312a09bc13706c6050c65c8b3f135d050e09b82e50582050c1988c8f04b6069c0d5835b187a25241f5c51f0d610d8e19986c9209a0b94160813702860cc4647825b034e06ac43881908663096c132826319a631542e68cb905970d6c199851f03661ac435e818f10ee066a0a1c13702860ccc01281030c5633520a1c13705ca330c0a18cb9066618ac66a833118d600fc155884e828704dc66182c112e630f209bc2c105ca092c2be8137226a1b5c36a87830a6e1ddc203840d186e0094200842921f630d41628c3e826f0b941608137036606ac125825b034e050c3bb8c2e828715f417282c1026e06cc0d5825b034e321c36a87270286099c64882c51912218c3be8558828715f417282c1026e06cc0d581a7190e0ccc623847b191214c442d4137826e101c165413785ca0b042be814306c6092c37981910d5e410c824875b0d621bf43558783209a0ccc01284c507da10041f58137004a10041ac8413186a10a412d83330352114423d83530c3630fc15182670b52166434b85db0bea17b462c44c58bb20b2e17282c10afa050c1b1824b03221abc82190490eb61ac437e8333026f0d042cd859d059616442eb84c5026e17e22ecc413081a30da0a1c24b03221ac437e86ab0ea21bcc12d8025141225f420385d90c1e10a42008cb3034e050c8c28cc48c1f092c37981910d561d4435886fd12fa282420385d916521acc12d8333186e183c30f8c1d0c7a00ec2508c628c3f2d6c14e8cb68c1f101c012840108a2268461f45d984b600941f584011912099429f85c30c1d0fae1f5826304ce321c644845119210fae12d83eb1966322462782650b9a33121f5c3eb08f62afc643826519750fae6238c4d04ca11441f5457d8582092c19982e506b614c44be85e9067e101c30f85d904b615f40d98c2e8bb3092c01291350de61b5c0d990250bb2322230fc2c105ca0d6c1998531067e101c2f4897d004a187c3108429080230da310c7792269187e16082e506b60ccc298833f080e25f4125825b225215f60c886ab204a1d4429f85c30b8a15f4307c0250b7a100466245d9880215f6214912e8a630b04125889885830b940128c7318fa0ccc160835b0a621bdc812912f213610a41cd8381070a0e1c244861718ee100402284070c4114c62f48c2c858331cc63a82c1004a018c63b8c7d081a2cdc199860f00050b061728c7318ea31f4214853118de17642be886318ee0b1463f90fb0f1a0b0461645d984b609941318c7f0b9a31122bec77d0dba31f46168871082644642cd912504b6098c2e18c7f0afa3112298c2e518e631d463e85d90efa1e2c30f8c77081a1e8c393903d12fa0d641a98c2d04aa108c4388ae70b36096c29881a9045a26f22eccc7518fa1bf483888630bb231dc30f82c50f1a31fc36f826710e208f2310cc8110e22b5230fc02508f6018c1628c4508521e5c63f460f950600f460a460790c6233a2eccc7518fa311442d847b18ed0b1601282c48b9b00945ab813d0af904ae3d484d50255171e219820d20e245ba2cbd11702550c262a28265055a0c222c6c0b30205145e21988fe85cb0b9428b456590c614ba172c2e5184232a406886df0dba2cfc65a8627197e1284633803f0e55145e28b8ca9066631e435980d10b6a319c2508627197d145e0688c79049608fc65483330326074c0ea863e86030ccc18042e598f232a4199895701a1008609a860d0d0a1104370858d00410a2e1ae897c84df166c172828b04dd11b630f86210b2d104612d908881a3034460280250822436466444119e563f34199841112b503462b28d790a2e3fa4708846d1f9a03441308ff881a33f341998025094211ec0318edb1cfe10a406845a5881e1a8a28bc46d0dfe1c2c28b8fcc8acb11b437f870b1f9a2cfc7f4851786ba145a236cf2b1f9a0ccc359909108da3dc42b28c05229a06c40cd81cf0005159601290d9199200e41fd8fcc88db3e8c36f86b31e56171c7084411917a3e8a15cc2f706260ae202fc05f15150d16271834508d2181a1f7c39921b50ef60df81a4864b00f40fd86a6860b00e431f429d866611c20b0c86702c20e0a05fc0050cb619e40298905017d077e1e1807282c30e54039412f856221b2068c151007603a406840e7a33a2e1205bc03f0072318a043c3c100e501be8a988b4809b0a7484b403180021d74017c1df03ae041a012c047002e009401780b100620c1405b8677009a26ec037812f1e9901be037804d00620c14192852d122d01be0b0802f006202c404380e7008e0c9403782ab160e098c733406f808e05847a98161008e3c34018808701ce00ec0374161805e00c4182824d016202cc04380e702c2013412a832502a20aac2da87ed2156204a192c02f01660094023801706073b0405d8eba85431cdc21d4161805e02c405b402f8cee00bc018404d804a011c00b8f0501763c2a017c04d005e011c00b8f4d004a04be05d8f50805f00bc19b8047002e05847828305010e039c4dd822b007604ba0b0c08701ce00bc19b8025008e02ec7858305137608ac732803b02c108ae0d9841082c302bc76040b7804a011c00b8e5f01763992026c04d016e05840128047077a3e0a0b0c025008e05847e18337010e)) (q (ReplayFast.packedGroup 6 0xe141cd83b71f7204bc5368fbe818f0cd4199805310c23aec24484ad1f7e031c1cd83b7025e3ee2063c333066a14b44b18ca5018e1b2c3cd85e30c02180c3c98fb8818f0ccc19a86eb03de3c1205cc07106660cd402988611d760e44062815115e202e43f780c706fa095a063c333066a14b41cd83b7051e08047dc40b986660cd4041c2ab1ef9014e016853f01e2014a02fc2ab021d014e016853f070500b623c847308ca0ccc19b8053087e111c2228fc701763f0c063802d00be03fc2598fc913a6180c42387ff0fae048c08e882d0fce0b2426180b9082e1a7c09f405f818e0cdc1998053087e111c2228fc708ee017c59f8af080bf0cdc1998fc50ffa17147e0402d818e0cdc1998053087e111c05d8fc31cc211147e3847908ee11d4288842912b20e144f8839b1aaa017c3fe802d1d7a08041cd83290fd6198c30d867f0ffe168c06a405f866e0ccc6aa80bb1cc200042a88b3503523d3c44d826b0d7100b61998337070635541cd8001005a020c3dc865f00be40ec36387e90fd607342d540c7866e0ccc029843f088e02ec7e18e6108f211d40a780db12b20e144f88d5502a23af41c1802d018e1efc81d8201100d031e029843f06660cdc22380bb01b6256473089f11aaa054475e847508f2053c1c28383005a0bcc0ae839b1f862c4458a84451f8e11cc23b8465066a031c2e78fc502aa126c0bf8741108a1c3c2e2836685e70ccc19b838313e235547e182010f8905fe25b8498805b0ccc19b8ca7012e0264446802d000a157a0aac337066627c46aa800107aa0f5c10084f70cce0212063c33706663f0c5888b151f8e11e423984650a5a10a47e489d30c06211c42587d7096e031c24b895d0e7a1e14376876707aa15c206dc3370666014c21f844701763f0c7308b11162a11147e3847308ea119406d83bf06f635540a8815d1d7a12cc7e489d30c0620e44238837079e1bbc19c40db9392014e23c847308ee11d42328333066e0cd42148fb50886110472f8fbd0b3610541c28489095a1624038838105e615747db80db0756014c2c8883480a70cd41998ebb02aa0e1c4b18ca5161a000426085c50faa211441f80c707660f2c2d6871f0e3a1e2c387817f0cb60da4008805289830cd41998fba87570ccc19a85910ff9036e19a83331d76397c000814f01b62d6c7a68f7d0a7a09ac46d42f3866a0ccc7df83371f6a11047de84431cbe2c34584847908e611d423284291f72274c3018841108e20dc3eb83cb05e61ffc06d881b04ce3df2179c33509ce031c1d5895d0e3a1e14376909f09820bca2c4c415070a166c1998335066e3ed422185891d76397c6a9815108ee1ff422085931f79105619a83330b363aec19b8fb508823ef42218e5f08e611dc23a84650b3216742d483c51f6e16246a981510fee1fcc3fe87f1097e0ce42e287170e6610522d4c33506660cdc7da847314da3efc2208fbd0886397c23c847508ca3ee44e986031072211c41b87d7079e0ce425f87170e1e1ccc1b480e9082d16762cc83828b370ccc19a833709423ed22ccc37b08e60cd419983371f6a009420145939f6e16462e28fba8afb438c26689f08ad3111c0394559a13a1a5c0e789e88a7f129445644dd872a137229ec90905620ab47554531855a1eaa281c5490d0913fe3fd8222897700f425d44f3807a00fc68444c59a8607ec79e446f8492256a228c1fb133d0fc60f780390d66190c3d743b189ce0ea21b1d0db13b60f1426690c7012a05bc25a43198076305a162c333117105ee4ba820c828713cc048404f809e31c409bc04f193e05ec0a18137009e0b12172c54319190b1664a82e5058a326464a833310c614bc18c83f108520d541ac854306c6327218ccc950e4e0c6429b4363a1ce10a456842e5804a101c20684ff193105ee0278c9f192a05ec2098c3082f7013c6508143193e04dc1728c9908f6009403184290896140c2e485c5192a0ccc12a8c31049e1ddc4df87810d2e05ec28d80430b52271430085d10bd6328a198c9a116cd0b9664a8c9f10c6327c64a840d0efa0c6489242c1804a018a09bc14300ca013c64f82e506620b0409b804f19320d6c20682e711be1bdc3a88ca1189223d413e81ab0a7e170c45085bc8663013c64b80650582013c1ad8c9f02223262172c04f192d0b06032804f004a0ccc1608c9b192e0d6c19f86f7207a40948978429080a12b42f38ca28583101c1608025080210a40278c9b192e328c2a2868c858300941834137826e050c6438c8506b6323c19a8c2f082617a412785950dfe0c9c0eb8002826f050c09b82c120c232e40d986b5209a0cbc61a42c1826e050c237906120260cd43aa86bd03ae18f209bc1370287013c64d4137809e320c027806504b606cc64f8c9706b604dc35586f703220b9c19f8c990b262bd43724137a026066c0fc8751204a0d6c897909b0a7e14f4214839b0b862b842c385690b7a160c6674065992a013e1728025058204dc656824b00ca44d436b86dd0dbe1e0c0a18ca506620cdc65382c500c6013c6574331826e32b4160824b00ca44d436f86dd0286329459f89711835050e19a875d005e1caa032c2c1026e32b412582e504b6050c64281b300ca09940c88c4b195e1aac35886af0b9a404c8218ca520920cd40cd81d90c79050e12d8137195a0b040a18ca5066a0d8c35983311836) (ReplayFast.packedGroup 6 0x4e11983e500b6007c05640118022029c0168155008a43e41998079002614f412b8333066a1fbc402882100fe0d5c6a9401380f200440538155008a43e4199801304ae14f483a8333066a20b440288210ade43042c28fb8802701e401680a702aa43e40088045066605cc0b890ab0026144c18b853d100a208403d80a90f7901e600880a70126004405383e5012a01c400880a7005a055402290f9002603140b7816d021e119412b8333066e0cd429e880510422094271843d0e761c841d9855d0ade1864416401386660cd414882570a7a20144168821104a0bc42b784e307661b9c3d990a50b4e167c2d0881910560bfc14c82808023029c0168155008a43e41998335013e03a475d8fbf002201e41f291a10112016c7be82af0026051c41287ef019a001c0588e5e80f300440538155008a0ccc19a80e91f7e43e475d81f900023df41578091029e1c0c3668693023212241c24013808a43e412b4011814e00b40aa8333066a03a487c8ebb013e354c09c801107c60dc41c284830c66004c3dc81511cbe02c406f4013805a029c04f8139066603a419a8d5302aa43e400883850c6604bc75d80451f7e3df415783e306e2120c03c814706660cd412d80cb01c6397a008c09f02720cd419980e917d2029c0168155008a3efc87c8ebb161a2c2419b80f10a22129405f82571042209c412881d0f7a0f34247801300220d1440087cf018a03ea078c09f02720ccc07483351aa62fa401680a702aa43e48d3812f0262040465280f1013211a43df4131814e055487c91a7013e04e409840798f9a01e43e9413987ca1c8a098c0a708ca258c078c02d014e0ccc07483351aa604bc04f8be902aa01147df90f91d762c3458481f9066e329404c87bf0f821ee41e584e302a210f41a2873b091e04e439087c50f6e14ec0a5855d062503a601680a706ad027e053802d06ae027c1f180a701e214641c2896301d103c6053810f02a9027e078800d005a029c0aa90f906660cd41a883910262043c232809f107620c41e583690e1a1c741d683b100e2469c3fc409f805a029c0aa839106a20ccc07883351f72043c0228fbf21f23aec04f85791efa0abc0a3825b0d32397c13385c11f79051e0fc80010a5a42b2087c53f0709027e006802d014e0d4419980f1066a0e440988155008a3efc87c8ebb021e027a098c51102bd043e19983351f7207e44ed8489038218042bf409f805a029c0aa90f9001a03c4199833506a23aec04f839112c6134a04fc333066a051c210813109c60ea438f87250e1e19cc0878833013e01c48d3815c828f0ccc3df87c10796051c29d415d86660cd4210813109c601e41d487f1028f1c7c38785f682630ccc19b8335107620bc41e87c108d20da438687130e6e19cc04f8071234e1fd40ac8151087903c600680a7005a05741a8839101e1043e1e585f681e3029c0168155008a0ccc19a8fbf21f23aec5868b090aba0e641ca815f0a22119433080f1070a3df424482af021e095c410410f821e095c40e410f86660cd41e583690e1a1c4439b810f1092210c412860505ee0af43a382db05ba162a087c337066a14b4271843d0876180c40740f188ca0ccc19a8ca51d760cdc23e8deb028e04c43ef87e10fba03c427183cb021e0da20afc0a7005a05540228333066a3efc87c8ebb161a2c2426e853f09b602fc12b881d1042209c412846907960da424784a682bb029c016835707320e541c280e9814e00b40aa804521f20f8c252853f07d212040128333066a3df42b680e882ab0ccc19b80a7005a0cd41ab8fb4827f00b4541412f8f8620ec03c87f8817f02fc15582b11f2902fe75682ad1da1029e05f83c30782029c1bd839b005a0ccc19b83350a5a3ed47dc8d531efa101405880b31cbe0e3c75d40bf814e0dec0168333066e0cd47da8399072a137405f840481d30ccc19a8deb1f7a3efc6528ebb028e04c415780f105f61f6a05fc333066a329419b8fb51efa02cc6f581471d7604c43f083fd06660cd419b8fb51bd602cc75d81310162397c1c38001080e0fa423f87cb1f7603a4065911917d202fc36e40a787b600b409790870a320dec053802d077e0eec05d83db030e0ff2097c02d07760f4c26e40a7877600b41aa80a706da1372053c3bb005a0d5443e8337066602ec7e183bf1aaa08041ac83db0736000443d888d083e0e6465380a701321eec04287c9045a19743e3864f0a660062087c2a10e1903c63f087e70b421f9206dc333066a0ab47be40d5930e3dfa063c851112e0d4a02fc78b0d02034a029c2ab1efd00b6016805301b60ccc19b842901aa13741c884eb0896116406389f11d7a3554730815100be3dfa06ac053005a035409980db06660cdc2968a6d1d7a329c7e28f0704763dfa06ac02d00a6036c078844b09ba058406a838081b7036c08740f186660cdc7e4805301763f0c07886030b3e274c75e81238562047612b882c81e30cdc199805301763f0c016852d018e3f1c26e845b21c639846aa8201021e3af4158815101e20a3c2448aee821f057c1c040f185621c0c857893281b70e541c884eb031103561da853e818f014c199833708ae112c7e340b984ae2012041ca030711014e1998337066a3ed4199833500a60e4435d8d5306660cd402988611d7602e472f808306660cd422a8fbd00a6218475d8391018e))) (q (q (ReplayFast.packedGroup 6 0x13a601d80e889cf06cc1924105820a150c272c03f0105138e0d8841188224152082c10509c602ec59f82751ade06cc0fd851d0d6a41347fe832f1c0d138e13a8fe105e63e2a23dd0db078a140a082c1051fba09d6012810282a313742a484e8820b065405d8b3f1fee35dc256847b1cfa0094082815113c610a4802887f04e9136e1248790883f099c20f44d382e61b32267c2a307610f4613283d0898307f405e44b7885a2372253c02521b1126e3a48b5289330ab423280e2892f093c119449588b611ba247c72b05911206125847f82e6152a23ac3f106d111c6160891488df0b4c0874469a04a2372232d19d0759116e14786b30502410c367445984b6038a22bc249021d096611c8aad15520962225c1551d9d111e15683ac888b31a486c8bb4887b096c07d443b849e0bfa0ced013204a18340ce819b04b607e485389c10b0910de45586b3051d10b68128252884b0924156842182e624fa20fc24901f5105e8368290882b131c208c1730d790ff600186fe87d307f41d84001800215621f3c00108dd0f8e000862887b300043a9430580020c121ebc00113250f56000862c87a700042f3422b800208aa192c00106490f4600086b6879b00044aa43cb800244ca1dcc00111d50ece00084f48567000415943b1800241ea10fc001043d0ebe000879886df00041b743ad8002408a1d5c00114e90ea600085b08723000451d438f8002298a1c5c0011ac90e2600085ba817b000405e437b800243ba1b8c0010ac50da6000847086cf000428243578002133a1aac0010e690d4e0008aec868b0004807415b8002056a19cc00110f10cde00086c2866b0004452433380022512194c00112990c5e000842c861f0004527430b8002109217fc00120610bee000895a85e700042da42f1800221ba16bc00110e90b2600086a48583000458742bd8002441215cc0010c610a8600086c88533000481f42918002422a147c0010eb90a06000905084db000434b426b80021d5a12bc0010a5d094e000875480070004001423b80022a4a11ac0010c6908ce000908e845b00044bd41e98002411a0efc00120890736000905e8397103474a4021804a00820e0c4c7202a41a20c5c2491b5105fe219862282ef000416b4173800218f20b8c001209505be5d790d918c5057e5d590d918bd057612582d2826306cc098415991ea09f407081ab0d0d017e21b805e82ab0004156803d0b61017e02f895c82970d742b04147800224f209fc433222904e6000830a82630004878412f80021592091c35d0221047600086f511d1043e000869a81f700044bb40f1800213ba074c0011335038e000862a81b7042c4f2899e81ab00044c040cb8402000445940c783de30e205cc8a719d102b601e8a2e815309246c740a782ee037a04fc40303161012048c001040241ea042c5430107000431f407f85ee084a029c25300d9000603f8333066a0cdc7da813f000100b60e583152355007e012800680232f445fe81b317810006016833300fe0cdc0088fc91aaa02ec7e183570736014c0008fc710da0ab47bf400186660cdc7e48001035213e42e04001803e0ccc00083370a5a096c06a405380fe0ccc19b80111aaa02ec7a7805300fe0ccc19b8fc906ae0e6c0418e610a623dfa041c333066e3f2400f852d015e3dfc156828f08224172029c215013d0046016835707760e6c0538011151200b419b8333017601fc7e1808306660cdc75e8d55162a2c447e185cf003e0044000852d0152056402982a303d21b1c366865f0eca1a4c042857307b20ae4405880d08ce20241998337097e02443a386ed0e321cf41c5849520e5014e19983371aaa3af40548159018a2c5400f801100020cd429680531046209440f81e908ce1b1c21e865f0e7209b4042405386660cdc0298ebc81530ccc19b8d55003e14b4029828e81070ccc19b8ebd1aaa2c54588801f002214b40b98e6102a20ca43f987f90fee199425f84670ed615cc2ba83d109ca020a053c0bb00220e0418783b50776061a04fc01f066614f405c407f813e01fa048c333066e12fc3a64089875e15b2043c3b7010d01fe19a833300fe3efc00887871d76007c38186cb20863df47dd893b1bd501de157823e804f0ee40ef401f803e15740fc8333066a009c044807703fa3d340d2823500221aec2c74089803e157400883330112438c44d4089804e007c2ae81f9034a00b41f38354804f007c01385670ade20f404883bf0111027e01682c08123007c013856706660cdc19a8fb500fe3efc06d8829005a095c059864c804f009c03b8089805a0b0400f8333066e08046aa4077803e0ccc19a82011aa5009e00f855d00220ccc19b8335004e438c1c083831f6a0f0c257807f0c2a3aec0918fbe804f007c2ae801106660cdc19a90e307020e0c7da84ed00fe1e1c0fe8fbf1d763d34158820b0c32047200fc333066e0cd40488fb91f860224252849d095e027c6ac88b106660cd40488fb9066e3f0c04484a5093a12bc04f801f076a14fc21f8d591d8212b47ea848903f200040d281a906aa096c01382b11f06095c46d80770f79027e1df8a832182031a048c33301760cd400881f91efa436c6a9809106660cd40d281a90f4e06ac12d86e31bd502460fd8f4c811300441c1407f802229b203dc38107060edc29f40798162012a00fc02d06ad) (ReplayFast.packedGroup 6 0x294c47f86cd0dba10a45a78241047e096c12f825d08a206dc01f81fb064a42640f0817d043a0b34322445195c6429c56d441180ba0aac008841100ca07c4529838f0d9a1b745a7824104b6114205bc35b016d114620888ff085204220dbcd29214e34b2084c109214e3c2c1748f2882133c3c1748f2c820b189c798406580ba004403281091a423c1405d81331e160654274810504ca3c3c5a581b68213004403280470ace117c01d82d714a61af4084845109d643645df456789de0172032c05d002201947828c730022348405d8f0b07221b345a7445f9a4602ec6944411806e00ec60a40658022104460a803b00c9104600880ff08be0196008800306421a8a02ec01100ba019477a8011008e43642088bba871b0834838870908660e3223dcf0b08f63c3a28cc35d0a3d141e796847b1e51017602e8011167e3bda0f2cbbf1e2e00fc86d838703c9140e78b83c5110e36ea02ec0111a3e017403280111dea004401d80470ab243645dd405d8022347c03280111dee3bd405d8efd032a011c86c8bbb00ba0412275c0bb094e2f12084c72f1e2a140c068406580ca004477a40b587360842032c065002202d463b80111e3e0d6c28386ff016f0c8419f40b580ca004477d8c710a0e1bfc1738efe80cb004403280bb1ded019601f801102e60b2477e401180ca0e9c03280110616042405b8567016a104401f84ea816b146407f90d915ba02d41c389cd06b222ba2b3cfc1007e06cc44881fd07de3f0a2b2c2f111d915661ae871b097729043e8441188220e6c1c0838711ad10461ae803f0fa10c2e1858381070a12a4080430b8786009c08082e2802300440848065016e0e9c25d830b08220c940d98fc0882307c447682f31ff10c2e672822b1ad9004608480b7082200442ac84ad01620e146a18e5107360c2a2acc011016e042420880ff124629f2008c065020602dc08484111aaa12ec0fd8379064a065486c80108823156425d81f111da104225dc0ff097513ae1748bfc882b005c08143338a860cca0cec0b10205042605b8065033a105420e82ab007e0bc427682b914a61b7411f824909d6131c476810889d70fbc6f8441d9366145a20ac19d00ca02dc20a82ab007e02dc0ca82f109da0e3c15c8a530dba08fc124841d02120c944768ce0882b0aac01f82f109da0e3c52988ff0dba10a411f82410492096c2638415214e37c2263c04721b106760ce84eb0a22019401f82b920260fbc7c184c71f01158e57286f689d7376c17886271bc9139e21a8562833b02dc0ce85111a8624d435e81fb0a3a3e0220acfcf09ce35720cec0b709d6379c20a803f0572404c0ce85650edd105601f82b920261594673841519d115960fd851d1bc1158e17888fe8a230bc42d244eb85e2145a208cf970a9e3e02167c1fd0a2104260ca841d1c260674707406588220b3c03284eb192a329c256810313b602c46558109189513ae1678065016e00fc2a78c9905e6330a032c2cf00ca0bc44ca86a2859f104405b82cf09d50fae1ae83eb229913ae01b81730d621b3436e856303de14e42b284eb110915967bf8f83095a276a2b1c03702e61b7436686b10a9e07bc49488851f2e13ae15584ea8a6729b42998384859f00dc52986b105f624a416744118822158c01f8d57061e306a2b1c411007e01940fd80c703de0e447c086cd139d15460f885168a670e1c1cd8b91231a40b2208c0b7007e10442a7803f04520bcc0b986b10d7a14cc2a84559807e153a2a8cd6d1252307a2a7c0250a932cec1838429080e40b45c8839b070e0df229dc39b06f9104601f80b714a607c435886cd0dba1bfc208853b12520b9c612453b9a923084155888503de13ae120819703c1104605b803f03e21cbc52986cd0d7a10445a2913f0366096c27590a708521e8c29944eb83f613ac0f78cc7169e326a208c0b7007e07c43978a530d9a1af45a281fb03661044219898b0f463e8a208cfa519960aac0f781e0820b00ec20840b7816e14ec3ca810482a71af45794105816e14ec05d810502a615242a781291ab1153e01f81fb14a61af428e8bed09c63f2a2a4c0bb0a9204a417886271afd152601f832514a60b243bd41538176065486c80471136152401f81531aad152601f8325036613b47e5453b820a02dc59f803f14a61af405d81950a76226c28e836a8a77041405b8b3f007e294c36686bd05e21bfc39780bb10b614ec6bf84c71af114ee0fd851d199207bc275453383f61474068452f85923e0a288c54306dd140e37f885a86d732a46ab836b1f9513ae23181e105563e820bbc40f131102de2758105016e0fbc281803f02ee009486c851117d1140e7c884ef1fdd02de27581050a5e14cc0d980b704960aac2a740b7816e325c0f780d50a0514ce65a890f1f1914c612582ab04f114be65c8f911fd20aac49486af208614b6444823e89d713ac1798fe909ce359a0bbc1770006092c3138f7c8a23000c3134233849608ca282c40d1971140e281830f1f6d140e2818fe7061f07bc1874503878a22ec2304417882e0fca05bc0ff016d13e60f7853889eb0b041b444ef807e0aac1f444ed94a60b22275cf8d09ce35121b5c54303de0ce2114cf971932031c6a341499982031c6b740d78016001a019c3bf06d60f941a8814910a2024c06b816d045200ca0e0c54303810f2e2a181fd0795)) (q (ReplayFast.packedGroup 6 0xac4e88eaf1d5a0196256901c8057019467f802a8067435c03084ca805700cc0158e8b006600ac6d080330056036c7468065008e43645d3835d02f9036e0328795005600cc74584f301b63a34032804721b215645d340db806600ac684806501763a2c7498047040643645d38e910396036a015c03300ca04240b78153061604dc0158183175900ae712843501460024445839b078a231c76087050e16150c0fe8767212206e480f8575228e06ac12d86011d8a16fc015413780660194084816f02a6369c09b8bad02a6060e1e583ef1d8104de06290d9148e3afc12481b3026d054e02390d90082054c0c181b107d615640eb80008307011c5c38a3f0889054e2a1815317562e1c1248301131d054e1ae815282df0424019816f167e3aea0b7c065021201040198047167e05bc1e583ef1d99042601981091a1e0c940d98ebe821300cc0328109008e060c86c917d16e6147c0d883eb0ab21af40e7819a8307011c01e82c10ab223b486c8bb282a7147c0d88152821304241818183007a07ec16082b90c4e404c28e8eda8307344405d8d168213256424489630736150c0848d0f20fa3462084c54303fa00f419c821d05820c9415c833701d207b4175876d035e197c27b81831169041675680bb1d6501960328259020a042454484b3129e0e6c1c385cf033e31cc5618c78833f0e6c01c87d103e20ae40b9902d0eda404c3668435073601c41ca819f029a269a0cfc1fd0a8614d429c85750ae6067c17687b10441042601980651d1600cc0328c5b007209640f881cb0d4504160328033059a253c54484b307360dac01c81050aba019412c82cd15120e1c4a7839b205a10a421981091a420d565618d26821309640b986bd00ca44fc12d8108820b019412c82cd1512253c1ed839b09660d0c01983c709f640b421a8355025a041415183e91a510b3603280331a123a2c032803304b20b0437f8e9105ce3a5212cc25900ca0b344a7888309660efc63a8f051dee3c5c01c87e303fa38dc2678218859b096403280331d1a3a2c05d90e31d260e1c2a181cb02750966032803304b2253c54484b307360b341b5cc1518e200f41b542cd80ca09644a784b315120b3401c839b00660e1c1b58d2108be336c20781b486d707ec10e80bd029e157c1aac04714250416160825f020a3c2a166c0390736347c77b8ef50176011c77e825f83f60ec4317821c84b301940198e8d09e602ec2768e92826f08ac01783cc80cb019409b825f129e0e6c259888315120b341aa80af06d632ac64a8c4b03fa09621aac39b0abe053c0b2836b192a0d54625436b83de00e40b9902d0d9a10d429c8e6486ab098c1a8c4350d050b3612f813715120e1c4a7839b0966019444180471586157c0b282cd19361f8c62842cd83de00e45c88173205a103c36684350a72366a12fc13715120e1c032894f077e220c12f8cb7194a150c282813a84bf019409b894f077e220c12f82cf1f71097e09b8a89070e01944a783bf110607bc01c8b910532103c81085391bf904de09b803304be0b3401c81730d6224a475f42cd80720b32186c6b311d90b360f888ed0b4a36b212fc06500662cfc75d8b3f007207bc6d4888701aa0f14766425984c610d480f4065826e019401c800302e61ac405c89291aae189c0684239807202e40b986b112523452032c23900ca253c1cd84b303de00e4816843504b233dc728804704bd09660f7803902e61ac4494894f073612cc057825f1a9108e60198d0d033300e40b986cd0d7a07bc2e781fb064a44fc0f081ad04b20bea05cc03903de0e440fd86bd0d9a067c0f0823905fd01960ca80b90332019416680bb11360c3460d8cf9007202f2186c03d06e205cc6258e650d9a13e2166cd5306e2397a12fc039072207ec10e86cd029e19b40f0425d83de0c5a063c5431d6502e601980650172031c60d8ca5007a02ec0428caa818f2a24259894f073600e40f7825d0176031c06a8d58818f02ec063836a84bb02bc6a9821d029e157a05ccd0f1d76318401a80bb1d820cdc75f4065833201944a78a8909660e6c1c380470abe053c10e80b9183a304405d840f184606d61a086fd059102e610e81ef0072097406a80bb19d202e420781b4843b00f410e425d83de00e410e8ce3081e09240da421d83f6215c14c4065806601920c5c18b05f6318a0f2cd0d1d5a317c05d81ef07223acc3668538833306640ca8f7d192a131405d836f036f150c7c141998066019454483870332103c1a086fd059226646a280bb1a95066666f8c31018e3782050c0d51a2d019603286270d46103c6d840658582000c02ec039182500ce01983ed00ba0194008803f014210740b986cd169e141c23d835b008e05f42ac90d9171102861f6805d055600fc032803300220fa4050417d881e2642050c0a1061a0efc78588871b8102862818f04806700cc1f6805d00ca004401f838f05e205cc37f86cd169e11ec283835b0976458a03ec46106ba2272019c3ed00ca0174008835500662cfc71b403380ca01740198b3f002231d478280a10d9a2d3c0f28f148067017415580650022065407f817d0176438c1df857d13e212a403e80330ad20d420bec17d0a5901f61b6807c82fb3c146dd840f0d110196032805d02fa10420c4d0a70b6611dc0cc8383072e06220bec041002200fc155841d05e2) (q (ReplayFast.packedGroup 6 0x320c6e489b51dc504ae059918b096204ac8d2425f80720c3a11ac0e31fa9087e1978dda80c72cfc03141dd8556076e23281de839f0ab415e41c98b56190c14e41878a8a111a073c3ad0dba039a0bcc2ad0a8a05c20a0c2b10b5504162a2808280c702ec0314073807a0ce2031c01f000a018c0828073030e33da039c1031aa203140398d0d007e073a082c063003e04140a081871cb1050600f80050282061c0394141820a018c00f81790a82061c0a08e2282f3001408181871cb90416031801f09ea00140818fad018a0d0c03981050a8a0ac418283890d3a32720a0c03b071d018e00f8063028205e40c38d0082f3007c3048063028200140818d8104ce038c6c1414180c6007c304800502823ccc0bc81871c7905e6081830b1e690506031801f02f2050400281030c12061c74183091d09050600f806302f200140e481871c96076c039c4af0f0e050443383bb00e5076e715803b055e05cc4fb82491b3507260028103030e3a120bcc37100c6007c0bc8005020618248058f770606128476e41798616007c002810300c63de40e48103018a05041cd83b50776076c0bc8ede83b700ec11a81db043d0726140826d208641340ee4063803e13d403181c9030e33ca0e4c6091a5a099c002810301c634ba031c4f5003e072412f86090636099403182628637061c682425f84c6097c0c38cf484bf15040c3825e84c7001408181871a0d072609c84f5003e18240028103039234fc6c485410c120c6a0e4c2670392018e1b38429000a018a0e4c005020635042a1845719dd061e002845310d2215486083bb039212bc131853e82f312bc3c3807382f2135c0c38073087e0ffa1c8c2b106890e3e10082c286f308fc821828086db15140e0436b8162001a19cc54509310c3e2a2830e866f150c23a431b88ae33b218ac45719c10c3e0f7863704b61dfa185c2ad007a087a181c03b055e05cc4fb821f04923862176c2af08410bae2a2814681970ab4065402d952200b40d342cd849a3bba165cdb504963752161c2b107590afe13280e2840f1e3c12b406780ce081c1de427983de443a131c483014d097e22b8cd6844b0f2415f41bd844a06f2028c02500a102ae1f080aa84b30c543094239807e0eca114c24b0a9508861248dca839f073c6a5420380da002a0f2c2b10579077628082491c35075e12482c283a307bc06a41cf82e60aca0e0c3f1051d06e664a90d917b106be64b90d917b5067e60390d91995066e1248420833306cc00081d703ba0c6a0c5c039061d060e0d983d882fb1d8c447840f1f3505be4da8f8481b7036c0d8800103ba075c57c4157806227cc0b982ff03aa24fa018c3010061054e5f990d919650526214911481b7036c041410989a62462074c2f31fa5036e1eb81d106f103561258278817b10d47344091885224b2025c04b080100ae1238b5116bd00460128103002200ac05e80db002200ac04880d5017a13bc1f78f20812302f4008802b0122036e67f8e8e8123004401580bd1a4a035401e81fb055641744c5825b1e4a06240488f20817b00ac0088f1f017a31dc01c8b3f1e260ba478340bd817a004401580db1d1e253c544839b070e3c7c5618f0681b7035405e80110056349463b803905562c1c4c5825b1e4a036c79090a708523c7c3258f0681b700e404840d5802200ac77c40bd802200ac63b8f13002200ac05d8f210143150c1824065a19a0a82008c01119fe0044259894f151203a40328883014200ac06a80af017903562af8165017b02f409c8c4e817b00e41f38d970982381a008c275002102e601c8c42802300440158ebd01420194008802b017202f476482cb1da502f63ca8c6481730f9c6d540a180ca00ac050894f151212cc0748f7f0966253c54480e9077e3e2c1c3839b15863e5a050c275002200ac757406580ca0e9c03280110056028467f8d12814300ac008806519fe3af405c80a11d9102e601e80bb008e43640848ed481430b044768ed280cb00ac03280a1129e2a2425980e91aaa00ac03280a10966253c54480e9194e00ac03280a1017212cc4a78a8901d23dfa050c02b00220194050823918c1028606d8d0f0332055c081406580560194050894f151212cc1cd838701d2052406a8ac31ada253c54484b301d207ec01e80bd0172313a06ac02b0142052454484b3129e03a40a98d610fb2307c05d803901aa35ba0a9c94f151212cc074839b007a02e465980bb008e097c6604149951212cc4a7822901d302cc04e40a180ca004401580a101d208e460940e983f600f405e80b91885028605080db01d2132460980390a9103a601e819902ae152206dcc650332344a050c1e501b6344460980bb03de00e405040db807a02e46318c430176098c0748c6880cb00ac03280db129e2a2425980af07360e1c04e8ac3045232fc1f38e0481b7004401580db033a054c68940db802200ac06289d102063aba032c02b00ca02bc259894f1512027406d8d610fb2307c05d80391ade07046b640db8056019406d80af0966253c544809d007a05bc05d817d066e05220bec0b9197d05be015806501b602bc259894f1512027409bccb307ce37e206dc0af0966253c544809d04510196008802b008e036c68980651a21036e015801101b6011c09b806502a702e463241378022062c06d410989c62ec206dc0c50022) (ReplayFast.packedGroup 6 0xcc1ae87891c79039e1299025069646442b04033806607a2011c45504fa23d4011812880ff01fc02480e709c213cc07b40e78092039c03f82190292436410b41498206150c0a48bbb1c663c0c744835d0e7e00fc1a282c30c761f4477181f9085210e41cd8f01012a101410584a502e90526081822d0e7e040c11681c70a8608e424482450106038c16483af007e096c3848601174e05242e042458a86139474b42398a86100c20380830ac200fc1ae8ba6838f150c301823909120e0c1c283870736071c5ce88d71c4108e640785e31c420bc43ce422d8a862f2c74c835d007e08e415582990fa218ec0fc868f073610a404a814f07b6101210cc4a10091046e1ae83b281cf039c08d90d903fe021208dc0e721b201240f4811a8047008c07041e9895e05942af878680b3059410c84cb05b6016415d82f7011d039e03f80e700910476257895881cf150c0738085007a040c1858cdb023a34aa073c543000e021401f800b0066039c5d3412988aa121203fc04902063bd42a18f11055a36e40f48f0c806712bc01987868093012403f81f11e163c840948e3d00061cbc4d48f3083e300e486c8c7a825301fc02490d918f600e40948eed002207c4152828e825301fc7908f0b009208b4152891d048a3ccc13e80ed0e922a445a98611025109163348f28845b01fc02490d9060a31ea03fc04900fe43642238c7680ff01fc024822d0a86021401c8245086a43644ec8c2c848b4364222422d9c6a10d486c8c730072241a112c94f011a02d203fc07f009243640508c76834707e40d1421792da123a0ffc03d0072305206ec16501b904a610b800708c202340944143874a40b203fc07f0092436408dc96d0109037606e80e501e600740a1845c80ff01fc08d8048839709f407688f502522a44011827702ca085a08dd0d9023631c401c80030c4e3bfa08dc00721b2072c042803d007230546168165081e02d464082ad025231bc0fe905d04b643d406e8429003a46ec08d41cb8a86021401c8c2d0d1631fa094c27d11ea008c06e40b5951212cc2af407f8092436405a404980923c2c5e28f2100fe38f448e8770812f08941fa407f80922f14790807f1d263c2c1ae803f02523bb400882a5010501fe0248bc500fe0e6c04b414b85720d1c328842902b1025e785835d11ba1f44812803d007234a463d847b012d01fe0248bc51dfa3c840a5894f1e6a0ab41528eed066a34a4863807f03f2114c63d414b9e160d74094803912c631ea094c2b90c761944214843302b23cca04bc2a504a5016e6b4833c8093012402d814b0a8604a45e08e8f06ba00fc1ec87d1057234941cd8651012e0e4477440979df208e40fc8093034a025c8504129839604a47108e890fc63a1a0e5c39306ba072c01f8553071638ca0e5ce2103961dc20a5ce8b1c6a139c783405b8092016c0a58d2106663a2a02dc05b1e0e2f04747835d1df200fc3e8839d07420e6c0b986dd0532408434782b90ca218ec5678ad30a860aac11c8b4f123207e40ff8ee901da024c04a8f25012e053c217823f003208b408c84bd0621016e02d82450727296c5d342458a861da401f80e79b42047474a405b9d1600fc52986cd0dba150c77a823905562d3c0fc8241221a3b92024c05b009102d62a1830518e5012602480e7016a3be47748e39002223ec79340b5816a00444a78a8907262ee205ac0b517762f2c5dc88fb173902d62a180b481cf150c0738ef9178238e46de8245078f253c544839387360e1c832424586ba3c9c15685430592077c329825b22522d0a073c0b5171229445ce40b586ba02d41e68d8c816b0d7421688648093150c7838e35009202d44a740499e0e38d477a85431e2223ec77280e718e6258c1cd8895009105a60b2917f21e9016e02d8343000e035c122839b07ca2a24259839300c205a41e343e5814a0c2c1ae88dd0fa21c0401e903d1a4a239c66d430b97962dd40658bba848b253c052814b8a86051c6928b7519b604961ae83cc814b3bd478880cb1a41016e02d814b00fe0e6c0a5832108f6150c09284770a86046c05284291776091421e90f4824b0c847838ee51dea3c346dc8f11023607f412682ad08520c2c82c40a58a8612da03fd0d702ca02548848059014a01fc092414b8016435a02dc1650a86021401c83e500b60e6c0a58f0708ef2f04791811d1b79052e190811b085210cc2ef8dc51e6e11dc08e8bc880b7435c190910900b60dfc24480751e0e052c5e0447b951212cc01943e598e62dac1f2839b096d0f960b28095221246841f286ba88ef3c1c2198f0e88eb0f9427e910888d7115420240e7855a00e439580e688cb07a466d445380720eb2228c881051d111e21f82c8888b0c14622443f80721caa210c3a509ed107600885451e3910461da8ee287ff151477943b5876a00441f5c5451e050f862358626854b15142a18f348423095c8388435054a08421edc48902310f661d2803b0fa10f5e1ad83cd881e15821e4d1a122110ed677b8efb10be3bd21c8c01107223c9a013c02709ba0e021d9c51f04ad0e5e1b0863a871f088c11f405f84ce017a11dc1ef04750e26124847e86f3051c6a14261858209820f3c1ef03cd0dc612582fa86cf2fbc703431b84920de2187c40f1bb10c2e12d90f48607265c14742cd855a0aac71742cb8596092416642639e8e))))) (q (q (q (ReplayFast.packedGroup 6 0xe1c0308127029e02340d4825b06a22e7c8328e5082d7001c009800b01263acc755811301ed02d60f88007002602d402c8cff041d02d602c81f1000e002c10a8093840a12cc05a822502d60a541de809b012617c210ac0070026083e24a85431d8203bc6d741f1800e004c0f4c07f01963c5a08bc9590732122408b41e781963c820efc0cb1e1504860658f34822f0014158803f0dd60b5408b4059804a016206cc2ad0a8a01d204ac20f16b6276c1e2809502422cb406c4109807e04220edc2ad01f9072e009800682d33fb45af8bfa81bb01fc78940a58a8a397203ac03901b9016659f805880e3093c1d54059800e004c0388a25014a08b4003801300e2029402c80bf000e004c51281691bba3e54756849300ea103c7be416988ae076c01f8da880e301c4003801312ca046403f416388ae36ac1c58e068233099c122407180b2001c009807f00e204642a281df02d104667d68e1b01de3f52038c059000e004c03f80710a86072c164826b0d2641c4810909f03be079c01f84930562440437583af022e04642f080c9111e07b40b184c30bf5079e7588da507ae3aaa0efc08308b6043c01f82d2839f2f9c86c8ca28397150c14781cb05e23ae20e5c54308ae0e2c6d9412d84920eaa07ec03903cd03760f78302817b15147d640a5814a3c5a02fc545200d0166003801300b2017c78b8fe71f1e3fc46fe82ad049208fc36a904d032627bc0f78bf721b232da02fc059000e01fc05e80fd00be381c0968f9880bf05a40e590d912b212240e7805f1be102f603f805902d203740da8489017a381c4b28fff083e39e205ec0bd03ae272c16f8b0306b60e6c49341d78a8a3f520e5c1cb01de075a0e5ccab04be3f5206ec05901ba05a67cc8fad1bc63e0c7d0840f0a8a165206ec07f00b20374703812d92ca115a06ec07f00b2037486c896312b20e6c1e1848902d2096c11a80ef1c36151410a40dd82ca01fc02c8007001604b406e84890956128c12d802701e60a2421483f50e5e1b7c37891350492385a07ec1cb01f9075e70d825f1875073e12486f10e5e0fd453b84351d0106d609681d7070903be124840f01af1bc4351405f972a366c4718e1680270f14107801321b501662ae80cb01ae016451289590912222402f810f1f15017e2ae8a250369016606580d721b2150c02c80fd12c625641cd8489043207a410b8fc11bda39844658bea80b3016406b90d9019603bc02f89590912077c7c58fe5039e3f8a0efc55d144a077c7c98ff51c020ab435041df850241b43ac861d1b29017e7be8fb51bd63efc5f48e5f00be3ef2077d0d901962564244854304a6409405e82551efe2f747ce8e5506ba03ba02cc0d721b2032c0038059091212ac0b4825b12c60e6c2a181f103be08b67c584571bf1077e140906d03be09c46ee41df88ae077c1568e0283e3032c2a1822d03e23e5c42e8bdc84e318747be422d84a6409410a919b17ca23747c34215850241b4129902508ae0fd42198b9911ba37d20dac075021e22ec7be40d78196035c44483ab009d035e065855d01ae08b40da8965042909860be8648842b0a3c1338260836b0e6c10c81e9091204b41c1814f011a0e1c0d4825b06a2085430581b484c30fc464c422d8aba035c0658385070212241c3826112ca08b4133c4570e8a043a130c21907e60fd421a860a84ab115c0f88e0b04ce365a05ec25720e202f20f8c45701c6383205ec32d07ea07c405e41d782d6023422740d7819615740038165025a122425584a301ae072c06e825b004e03cc144842904320fd44b281d7048b3e5c11ccf7f02fa1652116cf97022a3dfa10cd0710591075e07d81df055a075a10bc3e304a611a45fe42159cd6038c72841f184ae41c403a840f07ea10d46cf409385ba165a009c093002606920f4c3f31606182a096c12d024e0b6c17a82ba829312d428983c32345032e2ae80cb04ea05220e3c0b108d5032e0f4814900222cfc0f881c71dc6085477480cb0402095421182cb131907c659f81f11e0e0b1469241f183e23bd446788631dfd07c62a181f1119e0c8458f41f1967e3484100803d07160ec474582a304a6253c2598765073615d430085f283d301fc7898f050a8636ec20788cf0a9a01d20e4c4f51a3d071e0088d1c830b004477440fd82ca09f42ef827101f9052603f80a500c63bdc78e81851d1a052415780631b760e2c77388fb050e2d3c71b8f1b0d9a02c4235869321b212248398c74830b02940a4807f00c602cc86c8c7511aa3c120a4c07f014a018c782814914b63a320a4c0a5217e002c08e80a4819736d42078ee4814b052403f81c7014a3be46db8ef504c2347a052c07f038e072405280cb1a4a061466d41c99e4e34bc78882611b8d071e77b8f1d1e0a348c15681c882932cfc0a44185881e05d658f82b2829301fc1528f05008e052486c830518e9052603f8f051e26011c00381491dee0ab46dd840f0016256424481c30645052678e8f271e221dcc6e341298792431a080c47d0b7101e605990d908aa2afc0b28078809b177c070804d030901fe00b804980fe01240808f0b060e2cec20384290c823ca2080c07f054a04040bd8d28820301fc02482a51e1604a4408803f007207c47498c7b178a12bc1ae8405089a100c21484410202101c1bf839b048504a67858f33010600fc0f88e93178a) (ReplayFast.packedGroup 6 0x12fc12488dd0c760e8c1cf8467023d06261dc8ff882eb00ec49a86dd05ae1cbc385833305e60aac12b823f04821514124825b025e00ec2ac8b211fa62c940ba8fd9195a06247eb41b58a8a095a0bfc02b026724d436e813282eb00ec0bf919b22ee1e842468491073e0d7c20d413384460f72029c24919dd00b6600835d1f8900ae01680531dee00ac78e80731a45014e016805302ea00b401580bb054a04cc065845e82eb00b401580bb024101de0ff8498805b00b403b802b1f2a15140a38d4480ef00b401580771ad60ab42a2831b19c5057e0ed81ef20f1055626c87a51191054e01e8424813f15142284077805600b404f815f00ee054c1cc87870895054e016802b02be05547f08fbb1176266203bc02b005a057c0e1815300ed057e0da8ff2813f00ac016803d067232f41f38e02805b00b404f802b00c6351c6a880bb1a96350c66f840f00c605d46a340ab86da306204fc2eb007a00b40158fa7013e328c7c480631f3e011c86c8be70e6237a204fc1ef01760c5c7d6402d8156027c2a28063021e02ec19c8039026e011c4608c1121b2116401641378a8a0c5204fc0ab0056018c6ba809f1abd04ce01e8498815700ac27a803d01560ce403180bb2002230470d40ab807a0ce405d8fd4813f2304677409b86ca01960dd803500c9014e05d809a8057014c0158ef70176072477e405380a600ac6a28f8d1efa00f4023809f21b2057a04fc02b00a6351401e8c9703de3e4421d8ddc80a700ac04f80631a8e02ec7cc854306d209ac321876708c607ac0f78c990266258c1cc8cff07363abc27b83290b0e39542ad85250156014a04fc0bb0056027c6a681371a95068e0e08c18826f181c6a1409f8056027c01e8173059211c47d4409f807a024e0db808280cf326c64f8ca101262db202cc60d04b201640df849f00cd00ae015809f1a4600946b3824b020635846a980b58602189a04fc0250056027c05a81031e2502d678c80cf1e09027e04f802b020602d486c8136816b00f4081850b17e60ee47ee40658132019204fc09f005602d412590d90de2068c3138ca483470dc405ac0b51f7504be0f786b10d9a1b7444281e1048206ac0d1409f805600f40b982c10d62027c45d86a2819f0b04313402b804a00ac0678063017635bc2a18d25021f115c67240cf8056033c69080bb1a52150c0978d2a819f00ac05d80cf0a86174c08740cf9ab2268c6bf402b819e00ac0e5c0bb00c6079a015c0cf0176018c01590d903963f0c66081ef1ffa073c544838706cd073e2988ed48397033c01590d90396150c22d41cb80c6097466141b5807a1202015c0bb007a018c01584811ff900ae031854308b63f147fc8c0106663b5c5448cff070e00ac66140cf836a02ec01e80cb1e16033c79841b5807a0e2401e8173090202ec6f988cf1c2d00b601681a882d7011c6a14163808e2f620afcf7d17b6102c0dd83d5054246f46ee412d9f023e8c1f08eb0824f032c6e0409f97d23edc4558fba8113022413a80128113005c04a80e90026082c04f849d094a009c30c85210882040404441198832426a07cc0631c0503a60098275004a03a205ec543017903a608c80e9012a004c03180f9025a049c7c98fab1f663e1c75b854105921464158828f17ca190c86c80fd1941049e04a806302c61514031809502c6057c7c780bf06da049c15e415f851e190c136904d04ae057c1278da5056203f40b590d91861057e0c9819103de06ac0d281f90e063aac28c815e82d7093c11185191bb5058e7d68f951f12150c164836907e214640e74153a0861514140412d81d2046400980f9025a092c2a2810e825b092c009809500c6043c512824b021e02541258543005e075c76f82ab01aa15640f78c0d21b23342093c48912b2325a08cc02501d20254009806301f204647c28eb5024a3ec47c8826b04ae1464158902117c603f486c8c9e823303a400980f9012a0464092c5430a8a402208cc35308dd03e601984af036903a60748095812a072a074c01300c607a2009cb3f0025026e0658efc812710341ef4013804a004a046c1ab11e9018615a809b04e61d2202cc5fd0f59004e03080591f163e5c00380131f32150c11c405980c20164285800700263f7c06e8fdd0a860a3c1d586b309b2054a02cc0070026018406e8059000e004c04690d919fe024a036c23700d9035e0c784ff0325024e0b185431f862ffc286802f0ab10236003800b00b2004c04981190a8633047fe890f1da901c6186910e80c307c4003801300b201840388f8f1efa02340d78ddd081e22243da8f8c811b150c1f886271f2101c6003801300e2023405ac8891176035a046cfb90a8633fc1a98eba80e3001c0098071058e32e419b8fee80e3329400380131f7204b46f54061800e004c030808d00e2436405a81b712b2258c244839b02fa0fcc394902511ba031e2a18be0816b03e46ed895909122a92038c08d03e2001c0098071036e05f435186b30a86378c64e89b51f5101c6046806103e2001c00980ff022627cc7c18ddb192a01c47c2408d80c207c40038013011a43641a98543007e03a407785591729023600983530a860aac04680ef1c2e074461d408d9fa607446554061800e004c02c80b502d6018467f80c680c301640b590d900c22eac75581251b49018686c80070966253c544847b0736)) (q (ReplayFast.packedGroup 6 0x309c0f78053020d019e033805500520064015806f1a260aac04bcd7101aa04343ec406f808e43640378c1303de346468a824b081a0d6c193406f808e436401f8081055601bc125840d01aa41240f786d50a6e3082037c55d14d229946818c251af20a7c097835b1b0a1c2437e9071067e0cf42198a610812025a033c0550052006402390d9005e150c68b8d7f121e308a02ac0290056350c02a805b826e357a02ac05519fe306c21f805a80ab04cc687402980aa1284014405d9f0a32547c48ddb03de151424b402980de0154014805d0056019c01e800311da03b40414067807a019a037c02b00aa00a402e8eab0076019c0828f8880cf12b400b8405080610a4239902d02a214ea014c06700aa01740158019001a00a405e8ac880530654256895910a63e840148c9a80cf01747c1802b00ba3aac01d8143085224d436683a500aa0fb40a083291f1229f459d405580ba00ac02a89391efd015602a805d005601bc01e800311da019a037cddb007a01bc395839b0d62258c0b78c94811b0a7c0468e5b05ce395a046c9c313523e8a037c0030e16466c7c3808312f21514728829f1f11015602e802b003200f403780030dfe1cac01290d900aa0b247d082e71f5101be01e872b0a5d019e7cb86271f45017602e802b007a1cac35886dd0d9e0ba4068405d805600f4395805b8d621b7428086cf126100a60f7846300de00a436386c506b61d9482684210326063c14681bc80ab3e6412e8c98805f116c1a98d18805b00fc02e4019805e0064016802b16ee45ec6a1805501d6354202ac05b1a8501361828c18803300b4250802b005a00bc02680c700aa00ac017802d00ce0f1c1ae817502361954091813f003215147cf401986ba00d404c8aeb00320234052413f8a8a328a033c3c706ba05d408d865501da091c09180671931048e4b1839b04c103b62a28fa680ab01547bf8f8504ae0a3c10887090dfa1acc72881bf11ea06ac10f405580aa15147c440559efe253c5448cff07360e1c64a803d013207bc4bc80551ca2195c32c829f204a1be40df40c797b22f740678be2809b00bc016802b009a031c08d80c700563dfc7c183a501fe084412b8e51148e1c241a6919b08523e1c2ef827d01da059c8d440c7805606dc1ae83c702ea19540918f991f52031c023828b11c61bdc72c902522c20562091c3a50a82192418e8fb0818f3e647d481231f55016e28488dd0e0240f402d404d80562f740b180c717c20e941088257173e1c248cd834d17ca10a413e80ed0626013208fc429048503ae2a2811a80cb1514606402f805a00ac01784af00ca047c4ac824b0b1a04fc0a580eb06021bfa0a5cb8302322da209fcd5f0232306a08fc58d1702361c6ad80eb0a8a250a04dc94301d5019608e803d00ca1cac1144065807a1634160872b01361bfc366806501d70d7419e83870f0d02d61ae90f90f0e0e6c1c383f8805f00b4015802f016a065408f813f01d605e46ba40eb81d605e45c1413f96f2357c2a284371aad047e6ad85d31ae20c0414186a2816b2a241c3811f049604fc05a8b7d06ba0c0437f833c816b092c05a413f85f633fc60d411f95120e1c5c08d5b0e3600e467f8c24805f00ac4b4802e823315140af40eb86ba092c168828b081a238c09190e903761bfc37d842b0dbe1d6c824826f226900be01e802f00560b04395870b0dfe1b7408c811f0d7e04fc80182ad047e03ac3a2413f8e360e1c1ae8047027e103c1c08aeb073636740a58e1c823f00f439586dd181e0ab41c74119820a3f6204dcb6f01b2303a032cfd9023e32b2017c02b12d200b45448387005633fc01e802f04761c6c656402f97e22504068402d805a00bc5d58d0d007a00ac00186ff02e63ad4755828b11d21afc7578a29080e0c1c0bf8eb8805f00b4015802f00ca2ddc6a1803f00060a6438d9021070e29b46a886eb0232026a032c02d00ca00aa096c2470f4a443a032c065124a04b408cc70b0686258c1cd8118825b24d4358803f01360bfc27f818e813707bc027406597b215945ef402f807e00b4015802f1a9a351c8bd815d1a8500be016802b005e3dfc0328bdc805f00fc0c4802f12c60e6c1a4812c805f00fc1a184190136057464a802f1f01026e7d18f850136327a0dfc343037e10648bb41bf9f0e0a2c7d741b586ba05720c4c9250dfe2f8c5ec82e717bd01be1d2820100de118a0bac35d0e161bfc28a88dc82bb0ff44be406580ca249437f406582fa1afa017c36100c900b6015802d02ea00bc6898d190496057468d854502be304c0868d0e82bb343c4298d14805f3464125815d005e08cc0e990490dbe189c6874175805a00ac0c48133007e0bcc0b98b810e360e1c5368174831304cc17982f117021bfc14186be82eb06d46c3413385e6356a016c133005a00ac0ba803d052205cc82181890496412417f81d513e5062601e8bb70e360e1c5368ee102ff15141064175807a0a848268bad1d8622ac75f415d84960ea417f81d5010504ce016802b0266057401d871b070e29b41f6803b0e360b5c37f86bf097e0d7417989350dba1c2c0da83dd11ba0d2c5b28b6104920e8c1cf82b682bb24d417986b1036a3f6425689591f9a09e4027402d805a00f4150904d0522410c0ae8500823f15140ed402d805605fc0ba82f305ae1bfc385803b005a3f1414d86bf0312) (ReplayFast.packedGroup 6 0x20547c64093878a08242c14067881a213202ecef7009b01741da804d0082095c37e8011012605f435f84c702fa2f745c68be700ce2f8a049c04d051e047406d84c705e22eaa026c093028e0132049c0110156024c182817d1946327c6188067193102ae08989f28127094c809826d209a095c37e8679095e00cc4ed8305193e30c42ff8c49193a0cbc2f48413217a03c4060815b13c206b40f68092814b00f401f8d1a812709a4149405d86f202ac77a805d1efa024c01f8a470072325406d80a517b1024e00880930a7a01d464a83ef07d23e0a049c0ff015a12244ed809280bb01747bf40ad8192291a055cef51efa036c18281b8814b000412981ab204a29342914027804e12740b0405d80ba02cc2728eaa80bb004405290d900ba0ed2052c0111f123bd47c28bd91bb60f4c0d8891080930124782409b864a35aa04cc24d008e104c1a086170dfe122433d86df0185024602a89db21b60d8c26684f10291023601e898480cf151403383d313ae41f42b086750e9610c4215848b079e0604236871481130fdc080842680ef011c014402d807a00b2039c03f00723182025c455009501561e290db13b60154094406f800a040a033c3d3082619aa02dc0391281016686c8bf480ab148423a40238162008a019c0af006501460098ee88057022400b402181d2005a009c013002d005600b80151a3a004400a8d2f1a56151468f82ad08c9005600a801700423b9c06580bb1dd900860088021002a3bdc05d802a8043005401080bb066a0482010c3351e39005600a8017004206140288017007a3bbc77289ad1dd501460088021802a005c0108051002e015477280ad1de50156010803d066a3c4479c80030dfe0b9c79740519dd20cd47934021802e0d0c208401580c607a400b8063002a3b9c02d81fb007a061c77b401580aa009401e8015026a0244010401580aa009401e8063002a07ec208818709423a641558b1b20ba390412d8455157e0144294401580c63bcc77280150a8a039a02ac06300aa3b9c78d805900b7004478e405980c63b9c1848ef680ab01540088ee510a63baa02ac063082201542a28ef31e223cec79781fb04ca262c1ad8e9910b227aa02ac0630822015401e81fb07a2061c79d4055851e1b7c03184111de63b947788015055a461c71880b101cd014e71c80631c6d00ae15281468053150c0eb40198a86151476f4017802e00ac00c802902f6347a00bc029003200ac029805507d612b400b8405060e10a420386411df5015600c80291de9014e00c80291a3e00ac02a80531e05015601480191dea3be468f802b05821c2c39786ff00aa3c04046807e80ab112477d4029803200a402a80671a5e016400c8545008e436403b40598052006401580671a5e151402a8b7500b2026c014801900ce34bc02a8b750a8a349466d801900560d74207887319e6011c351838d110e1954696839b00b5019e02a8029003200ac03f806f00e634942568067002e100c2028d2d080e10a46938d2b06b60cc2039c06f00aa00a400c802b008e43640ff8cdb081e15ac67980290056006403f8d2b053e349c20686691a5901be02a8029003200ac5ba835d00de34942c684ad002e100c684840705e2172a037c01900560154014806f129e2a241cd838706a901be02a802b005200645ba835d09e605746954059803213cc19c4055805200646904029805600a4029c54502f500a6015801900aa014c3c3838721f20e6c0148f1115863cba029c02b00320154014801700a63a2c160802f1d21014e16b801700a600bc02c405b823e056202ac02b00320154014805b007a0b0437f805905ce020c2a28f3880b70bac793405980e63cba02ac0190052014e0398f10805f1bfc3858526805300ac014803d0a9e00a4015801900fe005c59d830708e610a42c6815100a646241be40298056006403f8029005e2a241908387007a2e440018f070a2e016478740538e0e410c029402f807a00ac00c872b0dba014c0178e9112ce3caa017c003005d014e00c8e8b1e1a24ec6dc402980560064014894f073600f41a187d1045e156447b40298056006401e82c10e561c2c36e802900a63c7c5e181b51e55014e01e82c10e161cac36e8029005f1bfc05b402980fe3c1c7458f09177a0aac1b08397048245dc214825b214e3c3a00cc019005600a40298055005e35442a2820d04d61a4c810805b1a1a2674055405b8a8a0ac407e8c19022e4362017c02b002e0064014805300aa016c01790d900de1e1c1c38545184e361c677809783de2fba037c0550052151468d8c27121e361a017c06f133a00ba037c457051e0fc4608405b80aa00a402d40678c1a00942c684ad1676191c24d405580561054029c0290032019c0b580531aa2151486c81a280a700a4033816b00a6015400c8a8921b2337c1c38c1903de2fbc6a6406780aa00a400c806f00ce35d42a2810e80cf011c07790d900cd01be014805500a601bc672845715120e1c04b81d517de35c2037c0ef058e33aa033ccef01b23042029c0550052006401580531a8e05ac686806700de354424990d9183200fc2a281ef0192171c31b8cf704fa353a037cd0d1a8e35342068d4905de0d6c67b8111053e353a033cd0d007e03dc6a5405380aa00a400c8067008e43640298c1306da346a029c047007e077486c82ab0a8a))) (q (q (ReplayFast.packedGroup 6 0xa4004800500aa00dc1c0839b11ba010c385403780120d7400280550089001e0028055001200a40038063144a0d7401b8045870e0cf437f80438a8615141788ede806f0014004800700c62894058802907020e0c35d839b0a7e234c221918e800f00140148055001201dc0038043070e0e54022805b054a06c40378a2513e200dc25a406f80120d742b1833c808b010c1cc800500522cfc51285430a8a02340644043800a259401480090702438c1cd8a2511a61034092403787760be201ac443157e0cac243400f812a005a002c005001e01bc009400f86d6004a002c19d000a0154008809300be003c1538070801f004402f807d01260024007895907060b941c38071006e150c38d86271eba0b5c1df8d3a801f1224008805f01260024038840d07e61c9c81e810b0a863dba002c01f0012003400283990015001601a80550012003486d838105c6021c0e280050ab60dd42bb85ed001e03d40a28202801f00d40218011001d0016004800d008601541c08383038a436c1718087078200442a385e50b02022c319800508f2003a002c005014e039414b813d05fa09fa021c4ad016201142028403013a0f041db80430552156a049c5431ecd01f62a18ea480e3150c7a8405f8a863dd201ac055033a017c113823103e607ac2a18013002201c401a8ea5018a3d4201ac013002202ec04984df002a02b401a80090192321c7ad812d1a6901c60098011001201447b38f4f01763d640388f6480bf0674008805500be258c4ac80130736122403e80b50176031c75080e91eb1031e02a8009018e3a7475388f91d3d031e01f89f9082d02d60ce801300aa02d2062c2f101961a8a05ac0110a8634ec6e98ea51ea20d3c7b3407d802206744b180b5077e150c0098dd31ea23d9c7ae840f00f902b60398f4d018e3d3a02fc1eb002201540628009001a07dc17082d900be02c400989f90be2122406686b101ae004c0088015016a02b2066c69320e20fcc7508f4113fa3224155907280bf017c00340b58aae436a02fc009001a002a02ac00900be02ec02a80cd002a02d40088a8919fe0e1c0518d330476321205ac05f00aa005406680bb0012151404d8d411ec600f42ac8f56813700240d8854501b6026a02fc05f00d600a202fc05f00d700442c68cff002601aa02fc0b50026017c02d40b58012018c05a8a2480bf0a942f7805e80ab002400683ef00a90336066801681bf15147a540cf801200442c68cff00263cf41e3806b01763cfa066c86b0041023601c808d012a3342064c559001101f603e8008818f15447aa40a38b1a00241e38f59019234d2035c58d0a863d447b380cb01cd01a62a28f5680cb15147b6405b8a8615147bc400f8012003405d8373084627e4007869512d500be017851b0805011e22180de805f100c202850f0085002601780110012011c2a28fd8808f00bc023805b001217bc068405b80c615142a1805a8013011c03185450a8600bc06380650012016e79a8015083a0fbc86d8c81070e016c79740098a8a150c03580cd1b06228c12782fb19a200241cc8959217e028c03440cd8a8a150c066839b21f23b7c17980bc819b00f40318a250e561af489f825b043a40b40a78429019a43dc4e5406b8a8a17bc0678d7d03f600f415c865f01da0bec17f8ccd03d600244b1839900d60e6c36040ed84963e9a067c3ef21b633341c38e1500720942063c0470a8a3c442508ec705e63e22023c545005e01940238f11008e129c2a28cb103163f42023c5450a86011c15280bd00ee436466883e71145011e2a280471e4e005451f8dc6808f031c07680470316436409f40c7808e151486c80c7199a06641158c40818f062c1f38e1480cb1514017806517963024061818b064a2dc41f78b82813307540c9402f805e004c13a802f0026005c04a80630056289202fc54300bd01962a18064812f018c009402f8a8a031c01780970132033c74e80eb8b1a3d3a067c0bb019e3a7c75088531d45033e05d858d129e2a247ac839b070e2b0c7b240999eda12847544097805e151406380971eae031c0178097013233fc74e4099818e00bc04b8c851e7a372c1f38ee4812f02642a28f7b012e019c6a040998132019c4418ea68133025c69e8d0b15120e1c698809919b9025e1f682c113f21a8a017c02f012e031c28880cf07da27b46ea86a300ce249466e40cf81763732064c0cf1ebd025e7a98ee505e63cf2017c0c7017615140178f4f1ea63d347ab84ad074e372c4ed8c851a6624d435889b5002900be0638025019200bc7b4809701d334dc7b48dcf126a1b7449d8f40812f436c1f783871b9e322404b8050805f040c2a28f73007e0fec01740c9817615147b181031eb1031e063854301923d9c7a8804701964364073cc8d1ba63bb435186b3136a3dd2065c40d1ee903262a185451ef23d44256858d1d4a00fc03185331eb9031e2a18bd2818706cc0d88c08818315147ca40b780223fb2057c199020902b60658eec8157391472380ab0176392a055c543167e2b2467a40358156342c01a8c5c815700dc18c405d809a02ac057804700ba15ec18280ad186243645c640af80ba013403180bb1f320b3c64c81470f2a351a056c1b10bb902ae1bc804d0f2a017464a81831f01017602681cb00ba02ec2bd812680bb02ec0ef404d809a017414786b31112) (ReplayFast.packedGroup 6 0x3b9401b8eea804f12940134029894e014c1d38065005e02a401480150182054c6e540a9805e02a4055c3ef00fd02a6029802f074e019404180c12086136c6e54053874e01941568bb91716066c01f811d175100be0318053005e001a029c063190e018c773806303de01d405a82ad1d3e16347b1403d8186006600c801500a6006401e405381ae0066029802b00a6006413a80a9078a43e405582cd1cce022c71a40ab818201c41788b9a815309d40298019015201fc0608ba502f22e8a054ce4504ea014c00c807f01522e941e58e8481530ab40458e6680a7018c0298e72812306c402bc001000d014e031805304ea39d2029c063013e09346ca401981aa00640318e7107da39cc2508053001e389c12580ab007e024200cc0d50056006472580111d0a0ab402a84a700ad006601580191c62129c06f8c470152046200cc019002a004401e8e6b016633e200cc071094e276c257801905e202e206ac06301aa0fb402984a704ea313406c8e7481bf09d4032403d80be00f4018824919ad035e0358cf881ab1574253802b00fe035412483ab02ae312a06acd8f059e30a2063c02d1e7901be031806e811b0994046400b8d32002a023c429080e031a012c025008d0166012805880930094024404b804a012a067c025033d033601281ae8197009454240c9804a0382063c025080101960328055192501960638f6300ca3d5a063cf57094e03045eb406580c63db40328063061e3db2061c139005902ee00880c281670cd4016409d805a098a04dc099013d00160028e9c81030aac040409783f20272048c01105da39d2046c249011901b6124809e807739540318e52805f00fc08e8e9e800b00ec4808011000a00ec1a1802f1e7a00a461580708077163401d4061880e026a01dc00500760044048403b800a00442598a8919fe0e5403080bb00d600a401d814d1c8900ee54483870076024c10d4061800a0044544838701d6024c7b2402f99fe00bc0278063012e27e421182cb15122cfc2ab88d1002900be0488013016601b403080c714d600ba030c1eb0aaa004c01091a50962462c20385f10bd61dd415185b71522018444481e901aa3eec5fc87b51fd1031e0098021002e42fc005812b040a0182036d1a50f52462a017c013004202cc8d284b12316110401784270ab61dd426a806c812302442c68f58812337347a68a89070e103c04840c59b9200ac6ee40999b9a092479f406f805a3cfa02bcc9d0132314a026ceef009a3dd4037804300e2196c160802907de276c86d8c8f095e0e1c6ea81ef00ae3a9a037cf531ed201bc0268f75078a221c6ea404d80123d4c753804d018a3da40318f5f018226745ea40c59ea602861f689f9007501360508c8e8007000c0264075800601d2060c003023502f600182068177000c10840b580060422058c003026102b600185608003000c00040a780060fc2052c00306dd028e0018284813b000c1d6409b8006165204cc00306f5024e00181148123000c09d408d800603ea045c00302e1021e00186368107000c1404081800640ba03ec00303c501ee00181cc80ef000c0b8826d010641340e990bc80e3000c147406f805201ae01e800680d30bdc25c82ba80cb000c19d405f800627ca02ec0031199016e207803a805300a469940558072001a022c00304d9010e0018256805300a469b8cdd081e000c01483771a6d00ee0018376806f000c42f402d80060172014c00300c634d4699885f1a7100660018810801300fc003c0830007000c04b8003000e09d40094007800600ac0078a24800b16340094003800e001400180bb00b601ac0028003017601f400280030176150c7768f450556066c6e94003800a000c79f8ee700123a7c1798f5e801300142a28f630a863d7444180a31e99000e014802d001200dc00280030a8a393c779801919260f9c6ec4037800a15147544009800a0024743872b0d623a9c1258099075100260028003001216344a783c71e9e0e6c4bc8e44805b001406f80cf1d3500a60048005000600a472180df057240947a38f3d11ba1c6c471839b070e0df47a04029800a000c0148e3105560ea47264029800a00a415583ff000a0ea42a28f7a80530aac002802900fe0ea402f4029801205cc15c86dd204a090412d802906ba2374040871b0c760e6c1c3842906fa429c3744029800a3b941798f52800f001c002803d007e00e40148c1718ba220c1724029800a33fc4b1807d078a342a003c00500b6151401e800707de350200cc00512c60e644ac839b0f0e12245818064800f00142a28039192500160148011000e15147018005003100a600480190362004405d8b3f064a1b4a003c007003300642a2813900223c0a00cc0030a8a00447204007800600240088007139602ec06d8a18800f001c0048011017a02ec06d80c0800f251c004400581b60022001c00500120034001800707de0062003c015002e001c00180bb000a026c03440078006001c014800500aa004c86d80bb002a00b42a280a4805b026c03281770a8a3762014c003000e436c03d844301620e041e08055150a029a003c009000600140068399000e0066048800b06d5001e001839900aa00b41c38009000a1c6c05d83fd001200342a281688007001401b8a2500c6259402a80190052001c369803b0006189c0924037800a)) (q (ReplayFast.packedGroup 5 0x9d4031800b0042036405b81b3094202fc051402180de018c7b180990231002e001800f00de005c55f840704ea018c00d800b1eb6018c2538bcf01321ed2005c06304ea000c007806f0036005c55f8407001602dc25380f917f609243da400b8006003c0378017038e018c05980af0016358a00dcc87197a02bc65a40199dce3c7415f8f1a801f000c03180210046005c7c6800300c6008401180171dee3df41f6803b032a003c02080cd018a22240aa400f8006018c0108023002e3bdc7be8c97014e003c14e8f8e8007000c00c8015002e006c00589da80070064031800300563b8a00cc019005a005c00c8025005200cc01ac07100be424418081d916fd00ce13a853d00d600cc6af40298116009413a80d10bde3f62012c2ad015e022c06840198056006479e80710d6600ac0608bcd094e027200fc221013d002e013800b003e436c04a838700de00b479e80931e85007e2448027001600cc00f8275004200940168f4a804b00b474d8f4503ca3d2200fc49d094a009c2218275157e032c064827b0c320222005c03f21b60e1c04a83ef003e002c12d82750066010c03886fd0dbe00a4120823d0a7a03048b1834100ba07d4203835901e600d40b680248053018c014403f806609d4031801b005302fc03886df0a59006e03f802b0032005c019801a803b0664003401b80fe0074014803f008201c402286b32122006c0d9851d006e2524449401b9c263f3c00d80ce807f099400380b1011a230a014c00700e600a40468037118500a601f803918d90076014804700fe004400e8017157e101c277804e803b005c011845500f242fc0b290f50512012c13d801d011e01a4109831f22d1013e03181fd014a02140cc8ebf18ce02b4253852a808f005c011801900fd00a600b802900463d4400b8abf0052008c0308f6e8047008c1b5402980fe0044014824900ee027c804402980fe004406d80551c1e02bc60684a719a10066026824b013e037a00bc0290056005c0148063001e07a200bc01700c6070a00bc02900c6005c01c81ef0baa1e7c06c80870546096c5078ecf02563fca00bc0630032005c65c8fbb094e2fe46ff81551fd1005e0148019002e096c0d381a9035607e402384a703221ac4357867920864124156827500c62fec26888f11c05011e03181910d5a1abc81090430102412463182a3055a04ac65e4017802e129c0274017a26a1b6481086df0052005c00c80630de606ac82781a503f202040238be9053a2fda023d1350dae19f402985af008e034a029c063094236a201ec01513b601fa014c03d005100be0558014805300bc014805301be0ab403a804e80a7) (q (ReplayFast.packedGroup 4 0x2c120400d801a00240018cb109b630ca000c007001e000c00280bb0001003e0048003004a0012005c18d001500360088004801300b4002c01d000a000e001800900263b94001801300a2016c6da40098006002478380030396003400784a701822f02007c0030396037401680111e4e0ab400a8c7700720d5c0078e388013005459f8003005a00240088f11055a00540068049007a00bc2448c73034200e471a800f812e0d8a004c0150012003403f803700ce0342004c08320da0efc540835900ba0e1c3128a82800b003c00280710602092c0264005803e01940048004801f031c05080031e82000c6e780031e9e09240ab400d8006004c006800f1e99003600680170006008200bc091002200b45fd82ad01162fe2006c01900220034016801b1e2a016400b401b8006004400d80af004300547828dbb03d20f144438f128037065478e818b094e006a00cc019003b000c00940199e9a000c007c00f1eb1005e02a8cbd00da30d2007c0030026016c6e6400b832e01f2001c003001e09d4031800b1f7e3edc78280af1e99002e001800f00de09d4031800b0032005c04d8f62802f005c00e80b6802f0ab4057807b1fd5002e0318003001e01bc00b8275038e2afc203800b1e3a005478a80e3017a096c5df8699004d002e001800f00de) (ReplayFast.packedGroup 0 0x42538003000a015c0048003000a015403886430dbe001c00680350062)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31756 : (runProg 6 (evenMask 217) (s31756,get4 s31756 0) p31756).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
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
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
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
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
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
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1052 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1058 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1062 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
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
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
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
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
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
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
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
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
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
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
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
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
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
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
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
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3107 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3114 := (m.upC 60 0 [61, 52, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3120 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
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
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3465 := (m.bitC 14 4 (by decide))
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
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z4007 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 44] [32] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 28] [32] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 28] [32] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 44] [32] 0 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 44] [32] 0 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4271 := (m.poolC true [19, 28] [32] 0 0 (by decide))
  have Z4371 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4379 := (m.poolC true [22, 28] [32] 0 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4403 := (m.poolC true [22, 44] [32] 0 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4427 := (m.poolC true [25, 28] [32] 0 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4471 := (m.poolC true [26, 28] [32] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4515 := (m.poolC true [28, 35] [32] 0 0 (by decide))
  have Z4519 := (m.poolC true [28, 37] [32] 0 0 (by decide))
  have Z4523 := (m.poolC true [28, 38] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [28, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [28, 42] [32] 0 0 (by decide))
  have Z4535 := (m.poolC true [28, 44] [32] 0 0 (by decide))
  have Z4539 := (m.poolC true [28, 55] [32] 0 0 (by decide))
  have Z4543 := (m.poolC true [28, 59] [32] 0 0 (by decide))
  have Z4551 := (m.poolC true [28, 62] [32] 0 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4707 := (m.poolC true [44, 62] [32] 0 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [63] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6157 := (m.poolC false [6, 57] [15] 0 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6159 := (m.poolC false [6, 57] [63] 0 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [15] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6223 := (m.poolC false [9, 57] [63] 0 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6305 := (m.poolC false [12, 24] [15] 0 0 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6307 := (m.poolC false [12, 24] [63] 0 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6375 := (m.poolC false [17, 40] [63] 0 0 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6387 := (m.poolC false [17, 54] [63] 0 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6395 := (m.poolC false [17, 58] [63] 0 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6522 := (m.poolC false [24, 57] [15] 1 0 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [63] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 40] [63] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [15] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 57] [15] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 57] [63] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6638 := (m.poolC false [40, 54] [15] 1 0 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6641 := (m.poolC false [40, 57] [15] 0 0 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6643 := (m.poolC false [40, 57] [63] 0 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [15] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6705 := (m.poolC false [57, 60] [15] 0 0 (by decide))
  have Z6706 := (m.poolC false [57, 60] [15] 1 0 (by decide))
  have Z6707 := (m.poolC false [57, 60] [63] 0 0 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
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
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 60] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h2 h3 h9 h21 h50 h51 h57 h67 h69 h74 h85 h89 h101 h114 h115 h118
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u101 := posOk (f:=f) (i:=101) ((cell (p:=z) (x:=36) (s:=1) (by decide) (by decide)).mpr h101)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u32 := Z1625
  have u96 := Z1626
  have u37 := (R u101 Z1871 101)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u117 := (R u114 (R u113 Z2507 113) 114)
  have u121 := (R u114 (R u113 Z2508 113) 114)
  have u97 := (R u114 (R u113 Z2509 113) 114)
  have u81 := (R u114 (R u113 Z2510 113) 114)
  have u116 := (R u118 (R u114 (R u113 Z2549 113) 114) 118)
  have u122 := (R u118 (R u114 (R u113 Z2553 113) 114) 118)
  have u98 := (R u118 (R u114 (R u113 Z2554 113) 114) 118)
  have u82 := (R u118 (R u114 (R u113 Z2555 113) 114) 118)
  have u54 := (R u118 Z2734 118)
  have u17 := (R u49 (R u21 (R u1 Z849 1) 21) 49)
  have good : Claims4 f s31756 := ⟨⟨⟨⟨⟨⟨(R u1 Z14 1),Z4271,Z7829,(R u1 Z14 1)⟩,⟨(R u21 Z1164 21),Z5966,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R (R Z2133 u97 97) u121 121),(R Z6866 u122 122),(R (R Z2133 u97 97) u121 121),(R (R Z2133 u97 97) u121 121)⟩,⟨Z3211,(R Z7263 u74 74),Z3211,Z3211⟩⟩,⟨⟨(R Z321 u3 3),Z4904,(R Z321 u3 3),(R Z321 u3 3)⟩,⟨(R Z1409 u89 89),(R (R Z6196 u74 74) u98 98),(R Z1409 u89 89),(R Z1409 u89 89)⟩,⟨(R u112 Z2285 112),(R Z6958 u82 82),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3428,(R Z7392 u122 122),Z3428,Z3428⟩⟩,⟨⟨Z620,Z5152,Z620,Z620⟩,⟨(R u96 Z1605 96),(R (R Z6522 u89 89) u122 122),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2457 48),Z7064,(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3642,(R (R Z7520 u82 82) u89 89),Z3642,Z3642⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5430,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R (R u101 (R (R Z1920 u69 69) u97 97) 101) u117 117),(R Z6745 u122 122),(R (R u101 (R (R Z1920 u69 69) u97 97) 101) u117 117),(R (R u101 (R (R Z1920 u69 69) u97 97) 101) u117 117)⟩,⟨(R (R Z2835 u115 115) u117 117),Z7168,(R (R Z2835 u115 115) u117 117),(R (R Z2835 u115 115) u117 117)⟩,⟨Z3850,(R (R (R Z7691 u89 89) u98 98) u116 116),Z3850,Z3850⟩⟩⟩,⟨⟨⟨Z180,Z4523,Z180,Z180⟩,⟨(R u32 Z1216 32),Z6038,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R (R Z2185 u74 74) u122 122),(R Z6895 u116 116),(R (R Z2185 u74 74) u122 122),(R (R Z2185 u74 74) u122 122)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z7293 u82 82),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z379,Z5002,Z379,Z379⟩,⟨(R u96 Z1458 96),Z6266,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u101 Z2329 101),(R Z6990 u89 89),(R u101 Z2329 101),(R u101 Z2329 101)⟩,⟨Z3460,Z7416,Z3460,Z3460⟩⟩,⟨⟨Z657,Z5217,Z657,Z657⟩,⟨(R u96 Z1650 96),(R (R Z6557 u98 98) u122 122),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2481 112),(R (R Z7085 u82 82) u98 98),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3684,(R Z7548 u82 82),Z3684,Z3684⟩⟩,⟨⟨Z967,Z5580,Z967,Z967⟩,⟨Z1994,(R Z6769 u98 98),Z1994,Z1994⟩,⟨Z3005,(R (R Z7188 u74 74) u82 82),Z3005,Z3005⟩,⟨Z3874,(R (R Z7719 u89 89) u116 116),Z3874,Z3874⟩⟩⟩,⟨⟨⟨Z247,Z4647,Z247,Z247⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z6096,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨Z2218,(R Z6916 u74 74),Z2218,Z2218⟩,⟨Z3327,(R Z7319 u82 82),Z3327,Z3327⟩⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z5065,(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,⟨(R (R Z1517 u85 85) u89 89),Z6346,(R (R Z1517 u85 85) u89 89),(R (R Z1517 u85 85) u89 89)⟩,⟨(R u48 Z2360 48),Z7018,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3510,(R Z7449 u98 98),Z3510,Z3510⟩⟩,⟨⟨Z695,Z5263,Z695,Z695⟩,⟨(R (R Z1737 u2 2) u50 50),Z6638,(R (R Z1737 u2 2) u50 50),(R (R Z1737 u2 2) u50 50)⟩,⟨(R u49 Z2692 49),Z7106,(R u49 Z2692 49),(R u49 Z2692 49)⟩,⟨Z3737,(R Z7581 u89 89),Z3737,Z3737⟩⟩,⟨⟨Z1023,Z5636,Z1023,Z1023⟩,⟨(R u101 Z2017 101),(R Z6799 u82 82),(R u101 Z2017 101),(R u101 Z2017 101)⟩,⟨(R (R Z3051 u115 115) u121 121),(R (R Z7211 u74 74) u82 82),(R (R Z3051 u115 115) u121 121),(R (R Z3051 u115 115) u121 121)⟩,⟨Z4019,(R (R Z7748 u98 98) u116 116),Z4019,Z4019⟩⟩⟩,⟨⟨⟨Z291,Z4774,Z291,Z291⟩,⟨Z1372,(R Z6148 u116 116),Z1372,Z1372⟩,⟨Z2238,(R Z6936 u98 98),Z2238,Z2238⟩,⟨Z3385,(R Z7355 u98 98),Z3385,Z3385⟩⟩,⟨⟨(R Z562 u67 67),Z5116,(R Z562 u67 67),(R Z562 u67 67)⟩,⟨(R u96 Z1560 96),(R (R Z6392 u82 82) u122 122),(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2405 48),(R (R Z7043 u74 74) u98 98),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3572,(R Z7487 u122 122),Z3572,Z3572⟩⟩,⟨⟨Z748,Z5331,Z748,Z748⟩,⟨Z1828,(R Z6705 u122 122),Z1828,Z1828⟩,⟨Z2790,Z7138,Z2790,Z2790⟩,⟨Z3794,Z7603,Z3794,Z3794⟩⟩,⟨⟨(R u21 (R Z1063 u17 17) 21),Z5770,(R u21 (R Z1063 u17 17) 21),(R u21 (R Z1063 u17 17) 21)⟩,⟨(R u112 Z2065 112),(R Z6835 u89 89),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R Z3130 u57 57),(R (R (R Z7242 u74 74) u89 89) u116 116),(R Z3130 u57 57),(R Z3130 u57 57)⟩,⟨Z4167,(R Z7779 u122 122),Z4167,Z4167⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z4387,(R Z7850 u122 122),(R u65 Z62 65)⟩,⟨Z1184,Z5980,Z1184,Z1184⟩,⟨Z2138,(R Z6873 u116 116),Z2138,Z2138⟩,⟨Z3235,(R (R Z7275 u74 74) u122 122),Z3235,Z3235⟩⟩,⟨⟨Z334,Z4924,Z334,Z334⟩,⟨(R u32 Z1419 32),(R (R Z6210 u74 74) u116 116),(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2295,Z6964,Z2295,Z2295⟩,⟨Z3437,(R (R Z7400 u82 82) u89 89),Z3437,Z3437⟩⟩,⟨⟨Z628,Z5173,Z628,Z628⟩,⟨(R u32 Z1627 32),(R Z6533 u98 98),(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u48 Z2466 48),(R Z7068 u82 82),(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3649,(R (R (R Z7525 u82 82) u98 98) u116 116),Z3649,Z3649⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5487,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R (R Z1945 u37 37) u54 54),(R (R Z6750 u74 74) u82 82),(R (R Z1945 u37 37) u54 54),(R (R Z1945 u37 37) u54 54)⟩,⟨(R Z2864 u54 54),Z7172,(R Z2864 u54 54),(R Z2864 u54 54)⟩,⟨Z3855,(R (R Z7696 u89 89) u98 98),Z3855,Z3855⟩⟩⟩,⟨⟨⟨Z187,Z4539,Z187,Z187⟩,⟨(R u96 Z1232 96),Z6050,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2189,(R Z6901 u74 74),Z2189,Z2189⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z7301 u116 116),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z403,Z5015,Z403,Z403⟩,⟨Z1482,(R Z6305 u89 89),Z1482,Z1482⟩,⟨(R u101 Z2335 101),(R (R Z6995 u98 98) u116 116),(R u101 Z2335 101),(R u101 Z2335 101)⟩,⟨Z3488,Z7422,Z3488,Z3488⟩⟩,⟨⟨(R Z668 u69 69),Z5235,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u96 Z1654 96),(R Z6564 u98 98),(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2485 112),(R Z7091 u82 82),(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3699,(R (R Z7553 u82 82) u116 116),Z3699,Z3699⟩⟩,⟨⟨(R (R (R Z988 u67 67) u81 81) u115 115),Z5586,(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨(R Z1998 u37 37),Z6780,(R Z1998 u37 37),(R Z1998 u37 37)⟩,⟨(R (R Z3020 u51 51) u57 57),(R Z7193 u74 74),(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩,⟨Z3878,(R (R Z7727 u89 89) u122 122),Z3878,Z3878⟩⟩⟩,⟨⟨⟨Z257,Z4691,Z257,Z257⟩,⟨Z1315,Z6106,Z1315,Z1315⟩,⟨Z2225,(R Z6921 u89 89),Z2225,Z2225⟩,⟨Z3335,(R Z7326 u116 116),Z3335,Z3335⟩⟩,⟨⟨Z519,Z5070,Z519,Z519⟩,⟨(R u32 Z1522 32),(R (R Z6364 u82 82) u98 98),(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u48 Z2364 48),(R (R Z7024 u116 116) u122 122),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3521,Z7454,Z3521,Z3521⟩⟩,⟨⟨(R Z720 u74 74),Z5267,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R (R Z1788 u3 3) u51 51),(R Z6643 u122 122),(R (R Z1788 u3 3) u51 51),(R (R Z1788 u3 3) u51 51)⟩,⟨(R u118 (R u114 Z2772 114) 118),(R (R Z7122 u89 89) u116 116),(R u118 (R u114 Z2772 114) 118),(R u118 (R u114 Z2772 114) 118)⟩,⟨Z3760,(R Z7586 u89 89),Z3760,Z3760⟩⟩,⟨⟨(R Z1040 u116 116),Z5658,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨(R u48 Z2032 48),(R Z6804 u82 82),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R (R Z3099 u116 116) u122 122),(R (R Z7216 u74 74) u89 89),(R (R Z3099 u116 116) u122 122),(R (R Z3099 u116 116) u122 122)⟩,⟨Z4039,(R Z7753 u98 98),Z4039,Z4039⟩⟩⟩,⟨⟨⟨(R Z295 u69 69),Z4792,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z1377,(R Z6159 u122 122),Z1377,Z1377⟩,⟨(R u48 Z2247 48),Z6942,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3392,(R Z7360 u98 98),Z3392,Z3392⟩⟩,⟨⟨Z567,Z5128,Z567,Z567⟩,⟨(R u32 Z1576 32),(R Z6400 u82 82),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2411 48),(R Z7049 u74 74),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3615,(R Z7494 u82 82),Z3615,Z3615⟩⟩,⟨⟨Z763,Z5368,Z763,Z763⟩,⟨Z1840,Z6713,Z1840,Z1840⟩,⟨Z2797,Z7143,Z2797,Z2797⟩,⟨Z3823,(R Z7615 u122 122),Z3823,Z3823⟩⟩,⟨⟨(R u21 (R Z1068 u17 17) 21),Z5832,(R u21 (R Z1068 u17 17) 21),(R u21 (R Z1068 u17 17) 21)⟩,⟨(R u112 Z2074 112),(R Z6839 u98 98),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z3147,(R (R Z7247 u74 74) u89 89),Z3147,Z3147⟩,⟨Z4195,(R (R Z7784 u116 116) u122 122),Z4195,Z4195⟩⟩⟩⟩,⟨⟨⟨⟨Z159,Z4411,Z159,Z159⟩,⟨(R Z1195 u85 85),Z5994,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z2146,(R Z6884 u74 74),Z2146,Z2146⟩,⟨Z3250,(R (R (R Z7280 u74 74) u116 116) u122 122),Z3250,Z3250⟩⟩,⟨⟨(R (R Z348 u67 67) u69 69),Z4942,(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,⟨(R u32 Z1431 32),(R (R Z6223 u74 74) u122 122),(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2308,Z6969,Z2308,Z2308⟩,⟨Z3446,(R (R Z7405 u82 82) u116 116),Z3446,Z3446⟩⟩,⟨⟨Z638,Z5184,Z638,Z638⟩,⟨(R u32 Z1642 32),(R Z6541 u98 98),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2473 112),Z7073,(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3656,(R (R Z7530 u82 82) u98 98),Z3656,Z3656⟩⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z5547,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨(R u118 (R u101 Z1953 101) 118),(R Z6757 u74 74),(R u118 (R u101 Z1953 101) 118),(R u118 (R u101 Z1953 101) 118)⟩,⟨Z2959,(R (R Z7177 u74 74) u89 89),Z2959,Z2959⟩,⟨Z3861,(R (R Z7702 u89 89) u122 122),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R Z191 u67 67),Z4567,(R Z191 u67 67),(R Z191 u67 67)⟩,⟨(R u96 Z1242 96),Z6066,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2200,(R (R Z6906 u74 74) u89 89),Z2200,Z2200⟩,⟨Z3319,(R Z7307 u82 82),Z3319,Z3319⟩⟩,⟨⟨(R u65 Z447 65),Z5020,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u21 Z1486 21),(R Z6312 u98 98),(R u21 Z1486 21),(R u21 Z1486 21)⟩,⟨Z2340,(R Z7000 u98 98),Z2340,Z2340⟩,⟨Z3495,(R (R Z7438 u89 89) u116 116),Z3495,Z3495⟩⟩,⟨⟨Z676,Z5241,Z676,Z676⟩,⟨(R u96 Z1658 96),(R Z6578 u116 116),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨Z2645,(R Z7096 u89 89),Z2645,Z2645⟩,⟨Z3708,(R (R Z7561 u82 82) u122 122),Z3708,Z3708⟩⟩,⟨⟨Z992,Z5601,Z992,Z992⟩,⟨Z2002,Z6786,Z2002,Z2002⟩,⟨Z3031,(R (R Z7199 u74 74) u122 122),Z3031,Z3031⟩,⟨Z3884,(R (R Z7731 u89 89) u122 122),Z3884,Z3884⟩⟩⟩,⟨⟨⟨Z267,Z4744,Z267,Z267⟩,⟨(R (R (R Z1354 u74 74) u82 82) u89 89),Z6118,(R (R (R Z1354 u74 74) u82 82) u89 89),(R (R (R Z1354 u74 74) u82 82) u89 89)⟩,⟨Z2229,(R Z6926 u116 116),Z2229,Z2229⟩,⟨Z3352,(R (R Z7343 u89 89) u98 98),Z3352,Z3352⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z5078,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨(R u32 Z1532 32),(R Z6374 u82 82),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u112 Z2385 112),Z7033,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3528,Z7460,Z3528,Z3528⟩⟩,⟨⟨Z735,Z5287,Z735,Z735⟩,⟨(R (R Z1812 u97 97) u115 115),(R (R Z6664 u116 116) u122 122),(R (R Z1812 u97 97) u115 115),(R (R Z1812 u97 97) u115 115)⟩,⟨(R u118 Z2776 118),(R Z7127 u89 89),(R u118 Z2776 118),(R u118 Z2776 118)⟩,⟨Z3764,(R Z7593 u98 98),Z3764,Z3764⟩⟩,⟨⟨(R u21 Z1046 21),Z5720,(R u21 Z1046 21),(R u21 Z1046 21)⟩,⟨(R u48 Z2044 48),Z6811,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z3107,(R (R Z7221 u74 74) u116 116),Z3107,Z3107⟩,⟨Z4083,(R (R Z7758 u98 98) u116 116),Z4083,Z4083⟩⟩⟩,⟨⟨⟨Z300,Z4852,Z300,Z300⟩,⟨Z1394,(R Z6174 u74 74),Z1394,Z1394⟩,⟨(R u48 Z2261 48),(R (R Z6948 u82 82) u89 89),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3397,Z7366,Z3397,Z3397⟩⟩,⟨⟨Z591,Z5140,Z591,Z591⟩,⟨(R u32 Z1581 32),(R Z6428 u116 116),(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2431 112),Z7053,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3619,(R Z7499 u82 82),Z3619,Z3619⟩⟩,⟨⟨Z771,Z5380,Z771,Z771⟩,⟨(R Z1866 u98 98),Z6730,(R Z1866 u98 98),(R Z1866 u98 98)⟩,⟨(R Z2808 u51 51),(R Z7155 u122 122),(R Z2808 u51 51),(R Z2808 u51 51)⟩,⟨Z3829,(R (R Z7620 u116 116) u122 122),Z3829,Z3829⟩⟩,⟨⟨(R Z1121 u54 54),Z5870,(R Z1121 u54 54),(R Z1121 u54 54)⟩,⟨(R (R Z2107 u9 9) u57 57),(R (R Z6845 u98 98) u122 122),(R (R Z2107 u9 9) u57 57),(R (R Z2107 u9 9) u57 57)⟩,⟨(R (R Z3156 u117 117) u121 121),(R (R Z7253 u74 74) u98 98),(R (R Z3156 u117 117) u121 121),(R (R Z3156 u117 117) u121 121)⟩,⟨Z4215,Z7793,Z4215,Z4215⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z164 u2 2) u3 3),Z4471,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨(R Z1200 u85 85),(R Z6008 u116 116),(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨Z2159,(R Z6890 u89 89),Z2159,Z2159⟩,⟨Z3261,(R Z7288 u74 74),Z3261,Z3261⟩⟩,⟨⟨Z354,Z4981,Z354,Z354⟩,⟨(R u96 Z1446 96),(R Z6238 u82 82),(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R Z2319 u37 37),(R Z6985 u89 89),(R Z2319 u37 37),(R Z2319 u37 37)⟩,⟨Z3454,(R Z7410 u82 82),Z3454,Z3454⟩⟩,⟨⟨(R Z644 u9 9),Z5198,(R Z644 u9 9),(R Z644 u9 9)⟩,⟨(R u96 Z1646 96),(R (R Z6546 u98 98) u116 116),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2477 112),(R Z7079 u122 122),(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3675,(R (R Z7536 u82 82) u122 122),Z3675,Z3675⟩⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z5568,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨(R u118 (R u101 Z1960 101) 118),(R Z6762 u74 74),(R u118 (R u101 Z1960 101) 118),(R u118 (R u101 Z1960 101) 118)⟩,⟨(R (R Z2968 u50 50) u57 57),(R (R Z7182 u74 74) u116 116),(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩,⟨Z3869,(R Z7714 u89 89),Z3869,Z3869⟩⟩⟩,⟨⟨⟨(R u21 (R u1 Z200 1) 21),Z4619,(R u21 (R u1 Z200 1) 21),(R u21 (R u1 Z200 1) 21)⟩,⟨Z1255,(R Z6080 u116 116),Z1255,Z1255⟩,⟨Z2209,(R (R Z6911 u74 74) u116 116),Z2209,Z2209⟩,⟨Z3323,(R Z7313 u82 82),Z3323,Z3323⟩⟩,⟨⟨Z472,Z5061,Z472,Z472⟩,⟨(R (R Z1513 u85 85) u89 89),(R Z6326 u116 116),(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨(R u48 Z2350 48),(R Z7006 u122 122),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3501,(R Z7443 u89 89),Z3501,Z3501⟩⟩,⟨⟨Z680,Z5258,Z680,Z680⟩,⟨Z1723,Z6594,Z1723,Z1723⟩,⟨(R (R Z2649 u50 50) u51 51),(R Z7101 u116 116),(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,⟨Z3719,(R (R Z7565 u82 82) u122 122),Z3719,Z3719⟩⟩,⟨⟨Z1001,Z5618,Z1001,Z1001⟩,⟨(R u101 Z2007 101),(R Z6793 u82 82),(R u101 Z2007 101),(R u101 Z2007 101)⟩,⟨(R (R Z3046 u115 115) u121 121),(R (R (R Z7205 u74 74) u82 82) u98 98),(R (R Z3046 u115 115) u121 121),(R (R Z3046 u115 115) u121 121)⟩,⟨Z3983,(R Z7737 u98 98),Z3983,Z3983⟩⟩⟩,⟨⟨⟨Z284,Z4761,Z284,Z284⟩,⟨(R (R (R Z1359 u74 74) u82 82) u122 122),(R Z6132 u98 98),(R (R (R Z1359 u74 74) u82 82) u122 122),(R (R (R Z1359 u74 74) u82 82) u122 122)⟩,⟨Z2233,Z6931,Z2233,Z2233⟩,⟨Z3375,(R Z7349 u89 89),Z3375,Z3375⟩⟩,⟨⟨Z550,Z5100,Z550,Z550⟩,⟨(R u96 Z1547 96),(R Z6386 u82 82),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2390 112),(R Z7038 u74 74),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3557,(R Z7475 u116 116),Z3557,Z3557⟩⟩,⟨⟨Z739,Z5304,Z739,Z739⟩,⟨Z1818,(R Z6692 u122 122),Z1818,Z1818⟩,⟨(R u118 Z2780 118),(R Z7133 u98 98),(R u118 Z2780 118),(R u118 Z2780 118)⟩,⟨Z3771,Z7598,Z3771,Z3771⟩⟩,⟨⟨(R u21 Z1056 21),Z5745,(R u21 Z1056 21),(R u21 Z1056 21)⟩,⟨(R u48 Z2050 48),(R (R Z6829 u89 89) u98 98),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z3115,(R Z7226 u74 74),Z3115,Z3115⟩,⟨Z4123,(R (R Z7767 u98 98) u122 122),Z4123,Z4123⟩⟩⟩,⟨⟨⟨Z309,Z4862,Z309,Z309⟩,⟨Z1404,(R Z6184 u74 74),Z1404,Z1404⟩,⟨(R u112 Z2275 112),(R (R Z6953 u82 82) u116 116),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3418,Z7379,Z3418,Z3418⟩⟩,⟨⟨(R Z614 u74 74),Z5145,(R Z614 u74 74),(R Z614 u74 74)⟩,⟨(R u96 Z1601 96),(R (R Z6496 u89 89) u98 98),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2435 112),(R Z7058 u98 98),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3635,(R (R Z7515 u82 82) u89 89),Z3635,Z3635⟩⟩,⟨⟨Z775,Z5416,Z775,Z775⟩,⟨(R (R Z1870 u98 98) u116 116),(R Z6738 u98 98),(R (R Z1870 u98 98) u116 116),(R (R Z1870 u98 98) u116 116)⟩,⟨Z2822,(R (R Z7160 u116 116) u122 122),Z2822,Z2822⟩,⟨Z3842,Z7629,Z3842,Z3842⟩⟩,⟨⟨Z1148,(R Z5887 u74 74),Z1148,Z1148⟩,⟨Z2116,(R Z6853 u122 122),Z2116,Z2116⟩,⟨(R Z3182 u54 54),(R Z7258 u74 74),(R Z3182 u54 54),(R Z3182 u54 54)⟩,⟨Z4231,(R (R Z7820 u116 116) u122 122),Z4231,Z4231⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17),Z4371,(R Z7831 u122 122),(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17)⟩,⟨Z1167,Z5970,Z1167,Z1167⟩,⟨(R (R Z2134 u97 97) u121 121),(R Z6870 u116 116),(R (R Z2134 u97 97) u121 121),(R (R Z2134 u97 97) u121 121)⟩,⟨Z3222,(R Z7264 u74 74),Z3222,Z3222⟩⟩,⟨⟨(R Z322 u3 3),Z4910,(R Z322 u3 3),(R Z322 u3 3)⟩,⟨(R Z1410 u89 89),(R Z6198 u74 74),(R Z1410 u89 89),(R Z1410 u89 89)⟩,⟨(R u112 Z2286 112),(R Z6960 u89 89),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3430,Z7393,Z3430,Z3430⟩⟩,⟨⟨Z621,Z5158,Z621,Z621⟩,⟨(R u96 Z1606 96),(R (R Z6524 u89 89) u122 122),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2458 48),(R Z7065 u122 122),(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3644,(R (R Z7521 u82 82) u89 89),Z3644,Z3644⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5436,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R (R u101 (R (R Z1922 u69 69) u97 97) 101) u117 117),Z6747,(R (R u101 (R (R Z1922 u69 69) u97 97) 101) u117 117),(R (R u101 (R (R Z1922 u69 69) u97 97) 101) u117 117)⟩,⟨(R (R Z2836 u115 115) u117 117),Z7169,(R (R Z2836 u115 115) u117 117),(R (R Z2836 u115 115) u117 117)⟩,⟨Z3852,(R (R Z7693 u89 89) u98 98),Z3852,Z3852⟩⟩⟩,⟨⟨⟨Z181,Z4527,Z181,Z181⟩,⟨(R u32 Z1218 32),Z6042,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R (R (R Z2186 u74 74) u98 98) u122 122),Z6897,(R (R (R Z2186 u74 74) u98 98) u122 122),(R (R (R Z2186 u74 74) u98 98) u122 122)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z7296 u89 89),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z380,Z5007,Z380,Z380⟩,⟨Z1466,(R Z6282 u122 122),Z1466,Z1466⟩,⟨(R u101 Z2330 101),(R Z6991 u89 89),(R u101 Z2330 101),(R u101 Z2330 101)⟩,⟨Z3462,(R Z7417 u116 116),Z3462,Z3462⟩⟩,⟨⟨Z660,Z5224,Z660,Z660⟩,⟨(R u96 Z1651 96),(R (R Z6558 u98 98) u122 122),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2482 112),(R Z7086 u82 82),(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3686,(R (R Z7549 u82 82) u122 122),Z3686,Z3686⟩⟩,⟨⟨(R (R Z984 u81 81) u115 115),Z5581,(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,⟨Z1995,(R Z6776 u122 122),Z1995,Z1995⟩,⟨Z3006,(R Z7189 u74 74),Z3006,Z3006⟩,⟨Z3875,(R (R (R Z7720 u89 89) u116 116) u122 122),Z3875,Z3875⟩⟩⟩,⟨⟨⟨Z249,Z4651,Z249,Z249⟩,⟨Z1307,Z6098,Z1307,Z1307⟩,⟨Z2219,Z6917,Z2219,Z2219⟩,⟨Z3328,(R Z7321 u89 89),Z3328,Z3328⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z5067,(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,⟨(R (R Z1518 u85 85) u89 89),(R Z6352 u82 82),(R (R Z1518 u85 85) u89 89),(R (R Z1518 u85 85) u89 89)⟩,⟨(R u48 Z2361 48),(R Z7019 u122 122),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3515,(R (R Z7450 u98 98) u122 122),Z3515,Z3515⟩⟩,⟨⟨Z697,Z5264,Z697,Z697⟩,⟨Z1765,Z6640,Z1765,Z1765⟩,⟨(R u49 (R u21 Z2694 21) 49),(R (R Z7118 u89 89) u98 98),(R u49 (R u21 Z2694 21) 49),(R u49 (R u21 Z2694 21) 49)⟩,⟨Z3756,(R (R Z7582 u89 89) u116 116),Z3756,Z3756⟩⟩,⟨⟨(R Z1036 u82 82),Z5649,(R Z1036 u82 82),(R Z1036 u82 82)⟩,⟨(R u101 Z2018 101),(R (R Z6800 u82 82) u116 116),(R u101 Z2018 101),(R u101 Z2018 101)⟩,⟨Z3052,(R (R (R Z7212 u74 74) u82 82) u122 122),Z3052,Z3052⟩,⟨Z4027,(R Z7750 u98 98),Z4027,Z4027⟩⟩⟩,⟨⟨⟨Z292,Z4775,Z292,Z292⟩,⟨Z1374,Z6154,Z1374,Z1374⟩,⟨Z2240,Z6937,Z2240,Z2240⟩,⟨Z3386,(R (R Z7356 u98 98) u116 116),Z3386,Z3386⟩⟩,⟨⟨(R Z563 u67 67),Z5117,(R Z563 u67 67),(R Z563 u67 67)⟩,⟨(R u96 Z1561 96),(R Z6395 u82 82),(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2406 48),(R Z7044 u74 74),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3579,(R (R Z7490 u82 82) u89 89),Z3579,Z3579⟩⟩,⟨⟨Z749,Z5336,Z749,Z749⟩,⟨Z1830,(R Z6706 u122 122),Z1830,Z1830⟩,⟨Z2791,(R Z7139 u116 116),Z2791,Z2791⟩,⟨Z3799,Z7604,Z3799,Z3799⟩⟩,⟨⟨(R u21 (R Z1064 u17 17) 21),Z5785,(R u21 (R Z1064 u17 17) 21),(R u21 (R Z1064 u17 17) 21)⟩,⟨(R u112 Z2067 112),(R (R Z6836 u89 89) u122 122),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R Z3131 u57 57),(R (R Z7244 u74 74) u89 89),(R Z3131 u57 57),(R Z3131 u57 57)⟩,⟨Z4171,Z7780,Z4171,Z4171⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z87 u74 74) u82 82) u98 98),Z4395,Z7851,(R (R (R Z87 u74 74) u82 82) u98 98)⟩,⟨Z1191,(R Z5986 u89 89),Z1191,Z1191⟩,⟨Z2141,(R Z6878 u122 122),Z2141,Z2141⟩,⟨Z3236,(R Z7276 u74 74),Z3236,Z3236⟩⟩,⟨⟨Z336,Z4926,Z336,Z336⟩,⟨(R u32 Z1420 32),(R (R Z6212 u74 74) u116 116),(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2301,(R Z6965 u116 116),Z2301,Z2301⟩,⟨Z3439,(R (R Z7401 u82 82) u98 98),Z3439,Z3439⟩⟩,⟨⟨Z632,Z5178,Z632,Z632⟩,⟨(R u32 Z1628 32),(R Z6534 u98 98),(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2468 48),Z7069,(R u48 Z2468 48),(R u48 Z2468 48)⟩,⟨Z3651,(R (R Z7527 u82 82) u98 98),Z3651,Z3651⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5511,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R Z1946 u37 37),(R Z6751 u74 74),(R Z1946 u37 37),(R Z1946 u37 37)⟩,⟨(R Z2866 u54 54),(R Z7173 u74 74),(R Z2866 u54 54),(R Z2866 u54 54)⟩,⟨Z3856,(R Z7698 u89 89),Z3856,Z3856⟩⟩⟩,⟨⟨⟨(R Z188 u67 67),Z4543,(R Z188 u67 67),(R Z188 u67 67)⟩,⟨(R u96 Z1235 96),(R Z6058 u89 89),(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2191,(R Z6902 u74 74),Z2191,Z2191⟩,⟨(R u112 (R u96 Z3310 96) 112),Z7303,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z404,Z5016,Z404,Z404⟩,⟨(R u21 Z1483 21),(R Z6306 u89 89),(R u21 Z1483 21),(R u21 Z1483 21)⟩,⟨(R u101 Z2336 101),(R Z6997 u98 98),(R u101 Z2336 101),(R u101 Z2336 101)⟩,⟨Z3489,(R (R Z7434 u89 89) u98 98),Z3489,Z3489⟩⟩,⟨⟨(R Z669 u69 69),Z5236,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u96 Z1655 96),(R Z6566 u98 98),(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2487 112),(R (R Z7092 u82 82) u122 122),(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3703,(R (R (R Z7554 u82 82) u116 116) u122 122),Z3703,Z3703⟩⟩,⟨⟨Z989,Z5591,Z989,Z989⟩,⟨(R Z1999 u37 37),(R Z6782 u89 89),(R Z1999 u37 37),(R Z1999 u37 37)⟩,⟨(R (R Z3021 u51 51) u57 57),(R Z7195 u74 74),(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩,⟨Z3879,(R Z7728 u89 89),Z3879,Z3879⟩⟩⟩,⟨⟨⟨Z261,Z4707,Z261,Z261⟩,⟨Z1316,Z6110,Z1316,Z1316⟩,⟨Z2226,(R Z6922 u98 98),Z2226,Z2226⟩,⟨Z3337,Z7328,Z3337,Z3337⟩⟩,⟨⟨Z522,Z5071,Z522,Z522⟩,⟨(R u32 Z1523 32),(R Z6366 u82 82),(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u112 Z2375 112),(R Z7025 u116 116),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3522,(R Z7455 u116 116),Z3522,Z3522⟩⟩,⟨⟨Z721,Z5271,Z721,Z721⟩,⟨(R (R Z1789 u3 3) u51 51),(R Z6644 u122 122),(R (R Z1789 u3 3) u51 51),(R (R Z1789 u3 3) u51 51)⟩,⟨(R u118 (R u114 Z2773 114) 118),(R Z7124 u89 89),(R u118 (R u114 Z2773 114) 118),(R u118 (R u114 Z2773 114) 118)⟩,⟨Z3761,(R Z7587 u89 89),Z3761,Z3761⟩⟩,⟨⟨(R (R Z1041 u82 82) u116 116),Z5712,(R (R Z1041 u82 82) u116 116),(R (R Z1041 u82 82) u116 116)⟩,⟨(R u48 Z2035 48),(R Z6805 u82 82),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R Z3101 u122 122),(R (R Z7217 u74 74) u98 98),(R Z3101 u122 122),(R Z3101 u122 122)⟩,⟨Z4051,(R (R Z7755 u98 98) u116 116),Z4051,Z4051⟩⟩⟩,⟨⟨⟨(R Z296 u69 69),Z4816,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z1380,(R Z6160 u122 122),Z1380,Z1380⟩,⟨(R u48 Z2249 48),(R Z6943 u122 122),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3393,(R Z7361 u98 98),Z3393,Z3393⟩⟩,⟨⟨Z573,Z5133,Z573,Z573⟩,⟨(R u32 Z1578 32),(R Z6410 u98 98),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2428 112),(R (R Z7050 u74 74) u122 122),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3616,(R (R Z7495 u82 82) u116 116),Z3616,Z3616⟩⟩,⟨⟨Z764,Z5375,Z764,Z764⟩,⟨Z1851,(R Z6717 u82 82),Z1851,Z1851⟩,⟨Z2801,Z7144,Z2801,Z2801⟩,⟨Z3824,Z7616,Z3824,Z3824⟩⟩,⟨⟨Z1095,Z5836,Z1095,Z1095⟩,⟨(R u112 Z2076 112),(R Z6841 u98 98),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R (R Z3152 u117 117) u121 121),(R (R Z7248 u74 74) u98 98),(R (R Z3152 u117 117) u121 121),(R (R Z3152 u117 117) u121 121)⟩,⟨Z4199,(R Z7785 u116 116),Z4199,Z4199⟩⟩⟩⟩,⟨⟨⟨⟨Z160,Z4427,Z160,Z160⟩,⟨(R Z1196 u85 85),Z5996,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨Z2156,Z6886,Z2156,Z2156⟩,⟨Z3255,(R (R Z7281 u74 74) u116 116),Z3255,Z3255⟩⟩,⟨⟨(R (R Z349 u67 67) u69 69),Z4945,(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,⟨(R u32 Z1432 32),(R (R Z6224 u74 74) u122 122),(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2314,Z6970,Z2314,Z2314⟩,⟨Z3447,(R Z7407 u82 82),Z3447,Z3447⟩⟩,⟨⟨(R Z639 u9 9),Z5185,(R Z639 u9 9),(R Z639 u9 9)⟩,⟨(R u96 Z1643 96),(R Z6542 u98 98),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2474 112),Z7075,(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3660,(R Z7532 u82 82),Z3660,Z3660⟩⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z5548,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨(R u101 Z1954 101),(R (R Z6758 u74 74) u116 116),(R u101 Z1954 101),(R u101 Z1954 101)⟩,⟨Z2962,(R (R Z7178 u74 74) u98 98),Z2962,Z2962⟩,⟨Z3864,(R Z7703 u89 89),Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R Z192 u67 67),Z4575,(R Z192 u67 67),(R Z192 u67 67)⟩,⟨(R u96 Z1244 96),Z6068,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2203,(R (R Z6907 u74 74) u98 98),Z2203,Z2203⟩,⟨Z3320,(R (R Z7309 u82 82) u89 89),Z3320,Z3320⟩⟩,⟨⟨(R u65 Z450 65),Z5022,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1489,Z6314,Z1489,Z1489⟩,⟨(R u101 Z2341 101),Z7002,(R u101 Z2341 101),(R u101 Z2341 101)⟩,⟨Z3496,(R Z7440 u89 89),Z3496,Z3496⟩⟩,⟨⟨Z677,Z5247,Z677,Z677⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6580 u116 116),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2646,(R Z7097 u98 98),Z2646,Z2646⟩,⟨Z3710,(R Z7562 u82 82),Z3710,Z3710⟩⟩,⟨⟨Z993,Z5602,Z993,Z993⟩,⟨(R Z2003 u37 37),(R Z6787 u116 116),(R Z2003 u37 37),(R Z2003 u37 37)⟩,⟨Z3032,(R Z7201 u74 74),Z3032,Z3032⟩,⟨Z3885,(R Z7732 u89 89),Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R Z269 u2 2),Z4751,(R Z269 u2 2),(R Z269 u2 2)⟩,⟨(R (R (R Z1356 u74 74) u89 89) u122 122),Z6120,(R (R (R Z1356 u74 74) u89 89) u122 122),(R (R (R Z1356 u74 74) u89 89) u122 122)⟩,⟨Z2230,Z6928,Z2230,Z2230⟩,⟨Z3357,(R Z7344 u89 89),Z3357,Z3357⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z5083,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u32 Z1533 32),(R Z6375 u82 82),(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u112 Z2386 112),(R Z7034 u122 122),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3531,(R Z7468 u116 116),Z3531,Z3531⟩⟩,⟨⟨Z736,Z5293,Z736,Z736⟩,⟨(R (R (R Z1814 u67 67) u97 97) u115 115),(R Z6668 u116 116),(R (R (R Z1814 u67 67) u97 97) u115 115),(R (R (R Z1814 u67 67) u97 97) u115 115)⟩,⟨(R u118 (R u114 Z2777 114) 118),(R Z7128 u98 98),(R u118 (R u114 Z2777 114) 118),(R u118 (R u114 Z2777 114) 118)⟩,⟨Z3765,(R (R Z7594 u98 98) u122 122),Z3765,Z3765⟩⟩,⟨⟨(R u21 Z1050 21),Z5733,(R u21 Z1050 21),(R u21 Z1050 21)⟩,⟨(R u48 Z2045 48),Z6814,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z3108,(R Z7223 u74 74),Z3108,Z3108⟩,⟨Z4091,(R (R Z7763 u98 98) u122 122),Z4091,Z4091⟩⟩⟩,⟨⟨⟨Z302,Z4854,Z302,Z302⟩,⟨Z1395,(R (R Z6178 u74 74) u82 82),Z1395,Z1395⟩,⟨(R u112 Z2269 112),(R (R Z6949 u82 82) u98 98),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3399,(R Z7367 u122 122),Z3399,Z3399⟩⟩,⟨⟨Z600,Z5141,Z600,Z600⟩,⟨(R u32 Z1582 32),Z6436,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2432 112),(R Z7054 u82 82),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3620,(R Z7500 u82 82),Z3620,Z3620⟩⟩,⟨⟨Z772,Z5381,Z772,Z772⟩,⟨(R (R Z1867 u98 98) u116 116),Z6733,(R (R Z1867 u98 98) u116 116),(R (R Z1867 u98 98) u116 116)⟩,⟨(R Z2810 u51 51),Z7156,(R Z2810 u51 51),(R Z2810 u51 51)⟩,⟨Z3830,(R Z7622 u116 116),Z3830,Z3830⟩⟩,⟨⟨(R u118 Z1137 118),Z5871,(R u118 Z1137 118),(R u118 Z1137 118)⟩,⟨(R (R Z2108 u9 9) u57 57),Z6849,(R (R Z2108 u9 9) u57 57),(R (R Z2108 u9 9) u57 57)⟩,⟨(R (R Z3157 u117 117) u121 121),(R (R (R Z7254 u74 74) u98 98) u122 122),(R (R Z3157 u117 117) u121 121),(R (R Z3157 u117 117) u121 121)⟩,⟨Z4219,(R Z7795 u122 122),Z4219,Z4219⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z165 u2 2) u3 3),Z4511,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨(R u32 Z1209 32),Z6014,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2162,(R Z6891 u98 98),Z2162,Z2162⟩,⟨Z3262,(R Z7289 u74 74),Z3262,Z3262⟩⟩,⟨⟨Z360,Z4984,Z360,Z360⟩,⟨(R u96 Z1452 96),(R Z6250 u89 89),(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R Z2321 u37 37),(R (R Z6986 u89 89) u116 116),(R Z2321 u37 37),(R Z2321 u37 37)⟩,⟨Z3455,(R Z7412 u89 89),Z3455,Z3455⟩⟩,⟨⟨Z645,Z5203,Z645,Z645⟩,⟨(R u96 Z1647 96),(R (R Z6548 u98 98) u116 116),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2478 112),Z7081,(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3679,(R Z7537 u82 82),Z3679,Z3679⟩⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z5569,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z1977,Z6764,Z1977,Z1977⟩,⟨(R (R Z2970 u50 50) u57 57),(R Z7184 u74 74),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩,⟨Z3870,(R (R Z7715 u89 89) u122 122),Z3870,Z3870⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4627,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨(R (R Z1275 u9 9) u17 17),Z6088,(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,⟨Z2210,(R Z6913 u74 74),Z2210,Z2210⟩,⟨Z3324,(R (R Z7314 u82 82) u116 116),Z3324,Z3324⟩⟩,⟨⟨Z475,Z5062,Z475,Z475⟩,⟨(R (R Z1514 u85 85) u89 89),Z6334,(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨(R u48 Z2351 48),Z7007,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3503,(R Z7444 u98 98),Z3503,Z3503⟩⟩,⟨⟨Z692,Z5259,Z692,Z692⟩,⟨(R Z1734 u2 2),Z6600,(R Z1734 u2 2),(R Z1734 u2 2)⟩,⟨(R (R Z2650 u50 50) u51 51),Z7103,(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,⟨Z3721,(R Z7566 u82 82),Z3721,Z3721⟩⟩,⟨⟨Z1005,Z5632,Z1005,Z1005⟩,⟨(R u101 Z2014 101),(R (R Z6795 u82 82) u89 89),(R u101 Z2014 101),(R u101 Z2014 101)⟩,⟨(R (R Z3047 u115 115) u121 121),(R (R Z7206 u74 74) u82 82),(R (R Z3047 u115 115) u121 121),(R (R Z3047 u115 115) u121 121)⟩,⟨Z3995,(R (R Z7738 u98 98) u122 122),Z3995,Z3995⟩⟩⟩,⟨⟨⟨Z286,Z4763,Z286,Z286⟩,⟨Z1360,Z6136,Z1360,Z1360⟩,⟨Z2235,(R Z6932 u82 82),Z2235,Z2235⟩,⟨Z3378,(R (R Z7350 u89 89) u122 122),Z3378,Z3378⟩⟩,⟨⟨Z557,Z5104,Z557,Z557⟩,⟨(R u96 Z1548 96),(R Z6387 u82 82),(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2401,(R (R Z7039 u74 74) u82 82),Z2401,Z2401⟩,⟨Z3559,(R (R Z7476 u116 116) u122 122),Z3559,Z3559⟩⟩,⟨⟨Z740,Z5305,Z740,Z740⟩,⟨Z1821,Z6696,Z1821,Z1821⟩,⟨(R u118 (R Z2784 u117 117) 118),(R (R Z7134 u98 98) u122 122),(R u118 (R Z2784 u117 117) 118),(R u118 (R Z2784 u117 117) 118)⟩,⟨Z3773,(R Z7599 u116 116),Z3773,Z3773⟩⟩,⟨⟨(R u21 Z1057 21),Z5746,(R u21 Z1057 21),(R u21 Z1057 21)⟩,⟨(R u112 Z2058 112),(R Z6830 u89 89),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z3120,(R (R (R Z7238 u74 74) u89 89) u98 98),Z3120,Z3120⟩,⟨Z4147,(R Z7768 u98 98),Z4147,Z4147⟩⟩⟩,⟨⟨⟨Z310,Z4863,Z310,Z310⟩,⟨Z1405,(R (R Z6190 u74 74) u89 89),Z1405,Z1405⟩,⟨(R u112 Z2279 112),(R Z6955 u82 82),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3420,(R Z7380 u122 122),Z3420,Z3420⟩⟩,⟨⟨Z616,Z5146,Z616,Z616⟩,⟨(R u96 Z1602 96),(R Z6498 u89 89),(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2436 112),Z7059,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3637,(R (R (R Z7516 u82 82) u89 89) u116 116),Z3637,Z3637⟩⟩,⟨⟨Z777,Z5417,Z777,Z777⟩,⟨(R u101 Z1899 101),Z6739,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2823,(R Z7161 u116 116),Z2823,Z2823⟩,⟨Z3847,(R Z7631 u122 122),Z3847,Z3847⟩⟩,⟨⟨(R u21 Z1160 21),Z5954,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨Z2122,Z6855,Z2122,Z2122⟩,⟨(R Z3184 u54 54),(R (R Z7259 u74 74) u116 116),(R Z3184 u54 54),(R Z3184 u54 54)⟩,⟨Z4235,(R Z7822 u116 116),Z4235,Z4235⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4379,(R Z7838 u116 116),(R u65 Z21 65)⟩,⟨Z1180,(R Z5974 u82 82),Z1180,Z1180⟩,⟨(R (R Z2135 u97 97) u121 121),(R (R Z6871 u116 116) u122 122),(R (R Z2135 u97 97) u121 121),(R (R Z2135 u97 97) u121 121)⟩,⟨Z3225,(R (R Z7272 u74 74) u116 116),Z3225,Z3225⟩⟩,⟨⟨(R Z323 u3 3),Z4911,(R Z323 u3 3),(R Z323 u3 3)⟩,⟨(R Z1412 u89 89),(R Z6200 u74 74),(R Z1412 u89 89),(R Z1412 u89 89)⟩,⟨(R u112 Z2287 112),(R Z6961 u98 98),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3433,Z7394,Z3433,Z3433⟩⟩,⟨⟨Z622,Z5160,Z622,Z622⟩,⟨(R u96 Z1607 96),(R Z6530 u89 89),(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2461 48),Z7066,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3645,(R (R Z7522 u82 82) u98 98),Z3645,Z3645⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5459,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R (R u101 (R (R Z1923 u69 69) u97 97) 101) u117 117),(R Z6748 u74 74),(R (R u101 (R (R Z1923 u69 69) u97 97) 101) u117 117),(R (R u101 (R (R Z1923 u69 69) u97 97) 101) u117 117)⟩,⟨(R (R Z2839 u115 115) u117 117),(R Z7170 u122 122),(R (R Z2839 u115 115) u117 117),(R (R Z2839 u115 115) u117 117)⟩,⟨Z3853,(R (R (R Z7694 u89 89) u98 98) u122 122),Z3853,Z3853⟩⟩⟩,⟨⟨⟨Z183,Z4531,Z183,Z183⟩,⟨(R u32 Z1221 32),(R Z6046 u82 82),(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R (R (R Z2187 u74 74) u98 98) u122 122),(R Z6898 u122 122),(R (R (R Z2187 u74 74) u98 98) u122 122),(R (R (R Z2187 u74 74) u98 98) u122 122)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R Z7297 u98 98),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z382,Z5012,Z382,Z382⟩,⟨Z1476,Z6290,Z1476,Z1476⟩,⟨(R u101 Z2332 101),(R Z6992 u98 98),(R u101 Z2332 101),(R u101 Z2332 101)⟩,⟨Z3463,Z7419,Z3463,Z3463⟩⟩,⟨⟨(R Z665 u69 69),Z5225,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u96 Z1652 96),(R (R Z6559 u98 98) u122 122),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2483 112),(R Z7088 u82 82),(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3688,(R Z7550 u82 82),Z3688,Z3688⟩⟩,⟨⟨(R (R (R Z985 u67 67) u81 81) u115 115),Z5584,(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨Z1996,Z6778,Z1996,Z1996⟩,⟨Z3009,(R (R Z7191 u74 74) u89 89),Z3009,Z3009⟩,⟨Z3876,(R (R Z7721 u89 89) u116 116),Z3876,Z3876⟩⟩⟩,⟨⟨⟨Z251,Z4663,Z251,Z251⟩,⟨Z1309,Z6100,Z1309,Z1309⟩,⟨Z2223,(R Z6918 u82 82),Z2223,Z2223⟩,⟨Z3331,(R Z7322 u98 98),Z3331,Z3331⟩⟩,⟨⟨Z512,Z5068,Z512,Z512⟩,⟨(R u32 Z1520 32),(R (R Z6358 u82 82) u89 89),(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u48 Z2362 48),Z7020,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3517,(R Z7451 u98 98),Z3517,Z3517⟩⟩,⟨⟨(R Z718 u74 74),Z5265,(R Z718 u74 74),(R Z718 u74 74)⟩,⟨Z1770,(R Z6641 u122 122),Z1770,Z1770⟩,⟨(R u49 (R u21 Z2699 21) 49),(R Z7119 u89 89),(R u49 (R u21 Z2699 21) 49),(R u49 (R u21 Z2699 21) 49)⟩,⟨Z3758,(R Z7584 u89 89),Z3758,Z3758⟩⟩,⟨⟨(R (R Z1038 u82 82) u116 116),Z5650,(R (R Z1038 u82 82) u116 116),(R (R Z1038 u82 82) u116 116)⟩,⟨(R u101 Z2019 101),(R Z6802 u82 82),(R u101 Z2019 101),(R u101 Z2019 101)⟩,⟨Z3054,(R (R Z7213 u74 74) u82 82),Z3054,Z3054⟩,⟨Z4031,(R (R Z7751 u98 98) u122 122),Z4031,Z4031⟩⟩⟩,⟨⟨⟨Z293,Z4779,Z293,Z293⟩,⟨Z1375,(R Z6157 u122 122),Z1375,Z1375⟩,⟨Z2242,Z6939,Z2242,Z2242⟩,⟨Z3388,(R Z7358 u98 98),Z3388,Z3388⟩⟩,⟨⟨(R Z564 u67 67),Z5120,(R Z564 u67 67),(R Z564 u67 67)⟩,⟨(R u32 Z1573 32),(R Z6396 u82 82),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2407 48),(R Z7046 u74 74),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3591,(R (R Z7491 u82 82) u98 98),Z3591,Z3591⟩⟩,⟨⟨Z761,Z5337,Z761,Z761⟩,⟨Z1834,(R Z6707 u122 122),Z1834,Z1834⟩,⟨Z2795,Z7141,Z2795,Z2795⟩,⟨Z3820,(R Z7612 u116 116),Z3820,Z3820⟩⟩,⟨⟨(R u21 (R Z1065 u17 17) 21),Z5787,(R u21 (R Z1065 u17 17) 21),(R u21 (R Z1065 u17 17) 21)⟩,⟨(R u112 Z2071 112),(R Z6837 u89 89),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z3134,(R (R (R Z7245 u74 74) u89 89) u122 122),Z3134,Z3134⟩,⟨Z4179,Z7781,Z4179,Z4179⟩⟩⟩⟩,⟨⟨⟨⟨Z141,Z4399,Z141,Z141⟩,⟨Z1192,(R Z5990 u98 98),Z1192,Z1192⟩,⟨Z2144,Z6880,Z2144,Z2144⟩,⟨Z3248,(R Z7277 u74 74),Z3248,Z3248⟩⟩,⟨⟨Z346,Z4927,Z346,Z346⟩,⟨(R u32 Z1424 32),(R Z6218 u74 74),(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2302,Z6967,Z2302,Z2302⟩,⟨Z3443,(R Z7402 u82 82),Z3443,Z3443⟩⟩,⟨⟨Z633,Z5181,Z633,Z633⟩,⟨(R u32 Z1632 32),(R Z6535 u98 98),(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u48 Z2471 48),(R Z7071 u89 89),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3652,(R (R (R Z7528 u82 82) u98 98) u122 122),Z3652,Z3652⟩⟩,⟨⟨Z894,Z5514,Z894,Z894⟩,⟨(R (R Z1948 u37 37) u54 54),(R (R Z6753 u74 74) u89 89),(R (R Z1948 u37 37) u54 54),(R (R Z1948 u37 37) u54 54)⟩,⟨(R u118 Z2869 118),(R (R Z7174 u74 74) u82 82),(R u118 Z2869 118),(R u118 Z2869 118)⟩,⟨Z3857,(R (R Z7699 u89 89) u116 116),Z3857,Z3857⟩⟩⟩,⟨⟨⟨(R Z189 u67 67),Z4551,(R Z189 u67 67),(R Z189 u67 67)⟩,⟨(R u96 Z1236 96),(R Z6062 u98 98),(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2193,(R (R Z6903 u74 74) u82 82),Z2193,Z2193⟩,⟨Z3317,(R Z7304 u122 122),Z3317,Z3317⟩⟩,⟨⟨Z405,Z5017,Z405,Z405⟩,⟨(R u21 Z1484 21),(R Z6307 u89 89),(R u21 Z1484 21),(R u21 Z1484 21)⟩,⟨(R u101 Z2338 101),(R (R Z6998 u98 98) u122 122),(R u101 Z2338 101),(R u101 Z2338 101)⟩,⟨Z3491,(R Z7435 u89 89),Z3491,Z3491⟩⟩,⟨⟨(R Z670 u69 69),Z5237,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u96 Z1656 96),(R Z6568 u98 98),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u49 Z2500 49),(R Z7093 u82 82),(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨Z3704,(R (R Z7555 u82 82) u116 116),Z3704,Z3704⟩⟩,⟨⟨Z990,Z5593,Z990,Z990⟩,⟨(R Z2000 u37 37),(R Z6783 u98 98),(R Z2000 u37 37),(R Z2000 u37 37)⟩,⟨(R (R Z3023 u51 51) u57 57),(R (R Z7196 u74 74) u116 116),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩,⟨Z3880,(R Z7729 u89 89),Z3880,Z3880⟩⟩⟩,⟨⟨⟨Z262,Z4727,Z262,Z262⟩,⟨Z1317,(R Z6114 u82 82),Z1317,Z1317⟩,⟨Z2227,Z6923,Z2227,Z2227⟩,⟨Z3339,(R Z7329 u122 122),Z3339,Z3339⟩⟩,⟨⟨Z531,Z5072,Z531,Z531⟩,⟨(R u32 Z1530 32),(R Z6368 u82 82),(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u112 Z2376 112),(R Z7026 u116 116),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3524,Z7457,Z3524,Z3524⟩⟩,⟨⟨(R Z723 u74 74),Z5272,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R (R Z1791 u3 3) u51 51),(R Z6658 u116 116),(R (R Z1791 u3 3) u51 51),(R (R Z1791 u3 3) u51 51)⟩,⟨(R u118 Z2774 118),(R (R Z7125 u89 89) u122 122),(R u118 Z2774 118),(R u118 Z2774 118)⟩,⟨Z3762,(R Z7588 u98 98),Z3762,Z3762⟩⟩,⟨⟨(R u21 Z1044 21),Z5715,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R u48 Z2039 48),(R Z6807 u89 89),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R (R Z3104 u116 116) u122 122),(R Z7218 u74 74),(R (R Z3104 u116 116) u122 122),(R (R Z3104 u116 116) u122 122)⟩,⟨Z4055,(R (R (R Z7756 u98 98) u116 116) u122 122),Z4055,Z4055⟩⟩⟩,⟨⟨⟨(R Z297 u69 69),Z4831,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z1381,Z6168,Z1381,Z1381⟩,⟨(R u48 Z2255 48),Z6944,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3394,Z7363,Z3394,Z3394⟩⟩,⟨⟨Z588,Z5138,Z588,Z588⟩,⟨(R u32 Z1579 32),(R Z6412 u98 98),(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2429 112),(R Z7051 u74 74),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3617,(R Z7497 u82 82),Z3617,Z3617⟩⟩,⟨⟨Z767,Z5378,Z767,Z767⟩,⟨Z1853,(R Z6720 u89 89),Z1853,Z1853⟩,⟨Z2802,(R Z7152 u116 116),Z2802,Z2802⟩,⟨Z3825,Z7617,Z3825,Z3825⟩⟩,⟨⟨(R u21 Z1100 21),Z5847,(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨Z2083,(R (R Z6842 u98 98) u116 116),Z2083,Z2083⟩,⟨(R (R Z3153 u117 117) u121 121),(R (R Z7250 u74 74) u98 98),(R (R Z3153 u117 117) u121 121),(R (R Z3153 u117 117) u121 121)⟩,⟨Z4203,(R Z7786 u116 116),Z4203,Z4203⟩⟩⟩⟩,⟨⟨⟨⟨Z161,Z4431,Z161,Z161⟩,⟨(R Z1197 u85 85),Z6002,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨Z2157,(R Z6887 u82 82),Z2157,Z2157⟩,⟨Z3258,(R (R Z7282 u74 74) u116 116),Z3258,Z3258⟩⟩,⟨⟨(R (R Z352 u67 67) u69 69),Z4956,(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,⟨(R u96 Z1444 96),(R Z6230 u74 74),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R Z2316 u37 37),(R (R Z6982 u89 89) u98 98),(R Z2316 u37 37),(R Z2316 u37 37)⟩,⟨Z3451,(R (R Z7408 u82 82) u122 122),Z3451,Z3451⟩⟩,⟨⟨(R Z640 u9 9),Z5186,(R Z640 u9 9),(R Z640 u9 9)⟩,⟨(R u96 Z1644 96),(R Z6543 u98 98),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2475 112),(R Z7076 u116 116),(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3672,(R (R Z7533 u82 82) u116 116),Z3672,Z3672⟩⟩,⟨⟨Z936,Z5550,Z936,Z936⟩,⟨(R u118 (R u101 Z1958 101) 118),(R Z6760 u74 74),(R u118 (R u101 Z1958 101) 118),(R u118 (R u101 Z1958 101) 118)⟩,⟨Z2965,(R Z7179 u74 74),Z2965,Z2965⟩,⟨Z3866,(R Z7704 u89 89),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4579,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u96 Z1245 96),Z6074,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2204,(R Z6908 u74 74),Z2204,Z2204⟩,⟨Z3321,(R (R Z7310 u82 82) u98 98),Z3321,Z3321⟩⟩,⟨⟨(R (R Z455 u74 74) u89 89),Z5056,(R (R Z455 u74 74) u89 89),(R (R Z455 u74 74) u89 89)⟩,⟨Z1502,Z6322,Z1502,Z1502⟩,⟨Z2344,(R Z7003 u116 116),Z2344,Z2344⟩,⟨Z3498,(R (R Z7441 u89 89) u122 122),Z3498,Z3498⟩⟩,⟨⟨Z678,Z5248,Z678,Z678⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6588,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2647,Z7098,Z2647,Z2647⟩,⟨Z3715,(R Z7563 u82 82),Z3715,Z3715⟩⟩,⟨⟨Z996,Z5603,Z996,Z996⟩,⟨(R u101 Z2004 101),Z6789,(R u101 Z2004 101),(R u101 Z2004 101)⟩,⟨Z3035,(R (R Z7202 u74 74) u82 82),Z3035,Z3035⟩,⟨Z3886,(R Z7734 u98 98),Z3886,Z3886⟩⟩⟩,⟨⟨⟨(R Z270 u2 2),Z4757,(R Z270 u2 2),(R Z270 u2 2)⟩,⟨(R (R (R (R Z1357 u74 74) u82 82) u89 89) u122 122),(R Z6126 u89 89),(R (R (R (R Z1357 u74 74) u82 82) u89 89) u122 122),(R (R (R (R Z1357 u74 74) u82 82) u89 89) u122 122)⟩,⟨Z2231,(R Z6929 u122 122),Z2231,Z2231⟩,⟨Z3359,(R Z7346 u89 89),Z3359,Z3359⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z5091,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u32 Z1534 32),(R Z6376 u82 82),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u112 Z2387 112),(R Z7035 u122 122),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3553,Z7470,Z3553,Z3553⟩⟩,⟨⟨Z737,Z5298,Z737,Z737⟩,⟨(R (R (R Z1815 u67 67) u97 97) u115 115),(R Z6670 u116 116),(R (R (R Z1815 u67 67) u97 97) u115 115),(R (R (R Z1815 u67 67) u97 97) u115 115)⟩,⟨(R u118 (R u114 Z2778 114) 118),(R Z7130 u98 98),(R u118 (R u114 Z2778 114) 118),(R u118 (R u114 Z2778 114) 118)⟩,⟨Z3767,(R Z7595 u98 98),Z3767,Z3767⟩⟩,⟨⟨(R u21 Z1051 21),Z5743,(R u21 Z1051 21),(R u21 Z1051 21)⟩,⟨(R u48 Z2047 48),(R Z6815 u122 122),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z3109,(R (R Z7224 u74 74) u122 122),Z3109,Z3109⟩,⟨Z4111,(R Z7765 u98 98),Z4111,Z4111⟩⟩⟩,⟨⟨⟨Z303,Z4859,Z303,Z303⟩,⟨Z1396,(R (R Z6180 u74 74) u82 82),Z1396,Z1396⟩,⟨(R u112 Z2273 112),(R Z6950 u82 82),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3412,Z7369,Z3412,Z3412⟩⟩,⟨⟨Z601,Z5143,Z601,Z601⟩,⟨(R u96 Z1599 96),Z6444,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2433 112),Z7055,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3632,(R (R (R Z7512 u82 82) u89 89) u98 98),Z3632,Z3632⟩⟩,⟨⟨Z773,Z5399,Z773,Z773⟩,⟨(R (R Z1868 u98 98) u116 116),(R Z6734 u82 82),(R (R Z1868 u98 98) u116 116),(R (R Z1868 u98 98) u116 116)⟩,⟨(R Z2813 u51 51),Z7157,(R Z2813 u51 51),(R Z2813 u51 51)⟩,⟨Z3831,(R Z7627 u122 122),Z3831,Z3831⟩⟩,⟨⟨(R u118 Z1141 118),Z5872,(R u118 Z1141 118),(R u118 Z1141 118)⟩,⟨(R (R Z2109 u9 9) u57 57),(R Z6850 u116 116),(R (R Z2109 u9 9) u57 57),(R (R Z2109 u9 9) u57 57)⟩,⟨Z3158,(R (R Z7255 u74 74) u98 98),Z3158,Z3158⟩,⟨Z4223,Z7796,Z4223,Z4223⟩⟩⟩⟩,⟨⟨⟨⟨Z178,Z4515,Z178,Z178⟩,⟨(R u32 Z1212 32),Z6030,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R (R Z2183 u98 98) u122 122),Z6892,(R (R Z2183 u98 98) u122 122),(R (R Z2183 u98 98) u122 122)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R (R Z7290 u74 74) u122 122),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z377,Z4985,Z377,Z377⟩,⟨(R u96 Z1456 96),(R Z6254 u98 98),(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u101 Z2326 101),(R Z6988 u89 89),(R u101 Z2326 101),(R u101 Z2326 101)⟩,⟨Z3456,(R Z7413 u98 98),Z3456,Z3456⟩⟩,⟨⟨Z648,Z5211,Z648,Z648⟩,⟨(R u96 Z1648 96),(R Z6554 u98 98),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2479 112),(R Z7082 u82 82),(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3680,(R Z7538 u82 82),Z3680,Z3680⟩⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z5570,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z1983,(R Z6765 u82 82),Z1983,Z1983⟩,⟨(R (R Z2971 u50 50) u57 57),(R (R Z7185 u74 74) u122 122),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩,⟨Z3872,(R Z7716 u89 89),Z3872,Z3872⟩⟩⟩,⟨⟨⟨(R u21 (R u1 Z206 1) 21),Z4635,(R u21 (R u1 Z206 1) 21),(R u21 (R u1 Z206 1) 21)⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),(R Z6090 u122 122),(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨Z2211,(R (R Z6914 u74 74) u122 122),Z2211,Z2211⟩,⟨Z3325,(R Z7316 u82 82),Z3325,Z3325⟩⟩,⟨⟨Z478,Z5063,Z478,Z478⟩,⟨(R Z1515 u89 89),(R Z6338 u122 122),(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨(R u48 Z2352 48),Z7008,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3505,(R Z7446 u98 98),Z3505,Z3505⟩⟩,⟨⟨Z693,Z5260,Z693,Z693⟩,⟨(R (R Z1735 u2 2) u50 50),(R Z6630 u116 116),(R (R Z1735 u2 2) u50 50),(R (R Z1735 u2 2) u50 50)⟩,⟨(R (R Z2651 u50 50) u51 51),(R Z7104 u122 122),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,⟨Z3733,(R (R Z7578 u89 89) u98 98),Z3733,Z3733⟩⟩,⟨⟨Z1014,Z5634,Z1014,Z1014⟩,⟨(R u101 Z2015 101),(R (R Z6796 u82 82) u98 98),(R u101 Z2015 101),(R u101 Z2015 101)⟩,⟨(R (R Z3049 u115 115) u121 121),(R (R Z7208 u74 74) u82 82),(R (R Z3049 u115 115) u121 121),(R (R Z3049 u115 115) u121 121)⟩,⟨Z4007,(R Z7739 u98 98),Z4007,Z4007⟩⟩⟩,⟨⟨⟨Z288,Z4769,Z288,Z288⟩,⟨Z1362,Z6142,Z1362,Z1362⟩,⟨Z2236,Z6933,Z2236,Z2236⟩,⟨Z3382,(R Z7352 u89 89),Z3382,Z3382⟩⟩,⟨⟨(R Z559 u67 67),Z5105,(R Z559 u67 67),(R Z559 u67 67)⟩,⟨(R u96 Z1549 96),(R Z6388 u82 82),(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2403 48),(R Z7040 u74 74),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3560,Z7484,Z3560,Z3560⟩⟩,⟨⟨Z742,Z5306,Z742,Z742⟩,⟨Z1822,Z6700,Z1822,Z1822⟩,⟨Z2787,(R Z7135 u98 98),Z2787,Z2787⟩,⟨Z3774,Z7601,Z3774,Z3774⟩⟩,⟨⟨(R u21 Z1058 21),Z5764,(R u21 Z1058 21),(R u21 Z1058 21)⟩,⟨(R u112 Z2061 112),(R Z6832 u89 89),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z3121,(R (R Z7239 u74 74) u89 89),Z3121,Z3121⟩,⟨Z4151,(R Z7776 u116 116),Z4151,Z4151⟩⟩⟩,⟨⟨⟨Z314,Z4867,Z314,Z314⟩,⟨Z1406,(R (R Z6192 u74 74) u89 89),Z1406,Z1406⟩,⟨(R u112 Z2280 112),(R (R Z6956 u82 82) u122 122),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3424,(R Z7384 u116 116),Z3424,Z3424⟩⟩,⟨⟨(R Z617 u74 74),Z5147,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R u96 Z1603 96),(R Z6506 u89 89),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2437 112),Z7061,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3639,(R (R Z7518 u82 82) u89 89),Z3639,Z3639⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5423,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R (R u101 (R Z1918 u97 97) 101) u117 117),Z6741,(R (R u101 (R Z1918 u97 97) 101) u117 117),(R (R u101 (R Z1918 u97 97) 101) u117 117)⟩,⟨Z2833,(R Z7162 u116 116),Z2833,Z2833⟩,⟨Z3848,(R (R Z7688 u89 89) u98 98),Z3848,Z3848⟩⟩,⟨⟨(R u21 Z1161 21),Z5958,(R u21 Z1161 21),(R u21 Z1161 21)⟩,⟨(R (R Z2130 u97 97) u121 121),(R Z6863 u116 116),(R (R Z2130 u97 97) u121 121),(R (R Z2130 u97 97) u121 121)⟩,⟨(R u118 Z3193 118),(R Z7261 u74 74),(R u118 Z3193 118),(R u118 Z3193 118)⟩,⟨Z4243,(R Z7827 u122 122),Z4243,Z4243⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u67 67) u69 69) u81 81) u97 97),Z4383,(R Z7839 u116 116),(R (R (R (R (R u65 Z34 65) u67 67) u69 69) u81 81) u97 97)⟩,⟨Z1181,(R Z5976 u82 82),Z1181,Z1181⟩,⟨Z2136,(R Z6872 u116 116),Z2136,Z2136⟩,⟨Z3234,(R Z7274 u74 74),Z3234,Z3234⟩⟩,⟨⟨(R Z326 u3 3),Z4916,(R Z326 u3 3),(R Z326 u3 3)⟩,⟨(R u32 Z1414 32),(R Z6206 u74 74),(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2292,Z6962,Z2292,Z2292⟩,⟨Z3434,(R Z7398 u82 82),Z3434,Z3434⟩⟩,⟨⟨Z627,Z5167,Z627,Z627⟩,⟨(R u96 Z1608 96),(R Z6532 u89 89),(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2462 48),Z7067,(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3647,(R (R Z7524 u82 82) u98 98),Z3647,Z3647⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5484,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1924,(R Z6749 u74 74),Z1924,Z1924⟩,⟨Z2840,(R Z7171 u122 122),Z2840,Z2840⟩,⟨Z3854,(R (R Z7695 u89 89) u98 98),Z3854,Z3854⟩⟩⟩,⟨⟨⟨Z186,Z4535,Z186,Z186⟩,⟨(R u96 Z1229 96),(R Z6048 u82 82),(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R (R (R Z2188 u74 74) u98 98) u122 122),Z6900,(R (R (R Z2188 u74 74) u98 98) u122 122),(R (R (R Z2188 u74 74) u98 98) u122 122)⟩,⟨(R u112 (R u96 Z3306 96) 112),Z7298,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z401,Z5014,Z401,Z401⟩,⟨(R u21 Z1480 21),(R Z6294 u82 82),(R u21 Z1480 21),(R u21 Z1480 21)⟩,⟨Z2333,(R Z6994 u98 98),Z2333,Z2333⟩,⟨Z3465,(R Z7420 u122 122),Z3465,Z3465⟩⟩,⟨⟨(R Z666 u69 69),Z5230,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u96 Z1653 96),(R (R Z6560 u98 98) u122 122),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2484 112),(R (R Z7089 u82 82) u116 116),(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3697,(R Z7551 u82 82),Z3697,Z3697⟩⟩,⟨⟨(R (R (R Z986 u67 67) u81 81) u115 115),Z5585,(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨Z1997,(R Z6779 u82 82),Z1997,Z1997⟩,⟨Z3018,(R (R Z7192 u74 74) u98 98),Z3018,Z3018⟩,⟨Z3877,(R (R Z7722 u89 89) u116 116),Z3877,Z3877⟩⟩⟩,⟨⟨⟨Z256,Z4671,Z256,Z256⟩,⟨Z1312,(R Z6102 u74 74),Z1312,Z1312⟩,⟨Z2224,Z6919,Z2224,Z2224⟩,⟨Z3333,Z7323,Z3333,Z3333⟩⟩,⟨⟨Z518,Z5069,Z518,Z518⟩,⟨(R u32 Z1521 32),(R (R Z6362 u82 82) u98 98),(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u48 Z2363 48),(R Z7023 u116 116),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3519,(R Z7452 u98 98),Z3519,Z3519⟩⟩,⟨⟨(R Z719 u74 74),Z5266,(R Z719 u74 74),(R Z719 u74 74)⟩,⟨(R Z1787 u3 3),(R Z6642 u122 122),(R Z1787 u3 3),(R Z1787 u3 3)⟩,⟨(R u118 (R u114 Z2771 114) 118),(R Z7121 u89 89),(R u118 (R u114 Z2771 114) 118),(R u118 (R u114 Z2771 114) 118)⟩,⟨Z3759,(R (R Z7585 u89 89) u122 122),Z3759,Z3759⟩⟩,⟨⟨(R (R Z1039 u82 82) u116 116),Z5652,(R (R Z1039 u82 82) u116 116),(R (R Z1039 u82 82) u116 116)⟩,⟨Z2028,(R (R Z6803 u82 82) u122 122),Z2028,Z2028⟩,⟨Z3077,(R (R Z7214 u74 74) u82 82),Z3077,Z3077⟩,⟨Z4035,(R Z7752 u98 98),Z4035,Z4035⟩⟩⟩,⟨⟨⟨(R Z294 u69 69),Z4789,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z1376,(R Z6158 u122 122),Z1376,Z1376⟩,⟨(R u48 Z2243 48),(R Z6940 u116 116),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3390,(R (R Z7359 u98 98) u122 122),Z3390,Z3390⟩⟩,⟨⟨Z565,Z5127,Z565,Z565⟩,⟨(R u32 Z1575 32),(R Z6398 u82 82),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2410 48),(R (R Z7047 u74 74) u116 116),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3613,(R Z7492 u82 82),Z3613,Z3613⟩⟩,⟨⟨Z762,Z5342,Z762,Z762⟩,⟨Z1839,(R Z6708 u122 122),Z1839,Z1839⟩,⟨Z2796,(R Z7142 u122 122),Z2796,Z2796⟩,⟨Z3821,Z7614,Z3821,Z3821⟩⟩,⟨⟨(R u21 (R Z1067 u17 17) 21),Z5788,(R u21 (R Z1067 u17 17) 21),(R u21 (R Z1067 u17 17) 21)⟩,⟨(R u112 Z2073 112),(R Z6838 u89 89),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z3141,(R (R Z7246 u74 74) u89 89),Z3141,Z3141⟩,⟨Z4187,(R Z7783 u116 116),Z4187,Z4187⟩⟩⟩⟩,⟨⟨⟨⟨Z158,Z4403,Z158,Z158⟩,⟨Z1193,(R Z5992 u98 98),Z1193,Z1193⟩,⟨Z2145,(R Z6882 u122 122),Z2145,Z2145⟩,⟨Z3249,(R (R Z7279 u74 74) u116 116),Z3249,Z3249⟩⟩,⟨⟨(R (R Z347 u67 67) u69 69),Z4932,(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,⟨(R u32 Z1430 32),(R (R Z6222 u74 74) u122 122),(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2305,(R Z6968 u122 122),Z2305,Z2305⟩,⟨Z3445,(R Z7404 u82 82),Z3445,Z3445⟩⟩,⟨⟨Z634,Z5183,Z634,Z634⟩,⟨(R u32 Z1633 32),(R Z6536 u98 98),(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u112 Z2472 112),(R Z7072 u98 98),(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3654,(R (R Z7529 u82 82) u98 98),Z3654,Z3654⟩⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z5543,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R Z1950 u54 54),(R (R Z6754 u74 74) u98 98),(R Z1950 u54 54),(R Z1950 u54 54)⟩,⟨(R Z2891 u116 116),(R Z7175 u74 74),(R Z2891 u116 116),(R Z2891 u116 116)⟩,⟨Z3860,(R Z7701 u89 89),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R Z190 u67 67),Z4559,(R Z190 u67 67),(R Z190 u67 67)⟩,⟨(R u96 Z1241 96),(R Z6064 u98 98),(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2197,(R Z6904 u74 74),Z2197,Z2197⟩,⟨Z3318,Z7306,Z3318,Z3318⟩⟩,⟨⟨(R u65 Z443 65),Z5019,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1485,(R Z6310 u98 98),Z1485,Z1485⟩,⟨(R u101 Z2339 101),(R Z6999 u98 98),(R u101 Z2339 101),(R u101 Z2339 101)⟩,⟨Z3493,(R Z7437 u89 89),Z3493,Z3493⟩⟩,⟨⟨Z671,Z5240,Z671,Z671⟩,⟨(R u96 Z1657 96),Z6574,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u57 57),(R Z7094 u82 82),(R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u57 57),(R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u57 57)⟩,⟨Z3706,(R (R Z7556 u82 82) u116 116),Z3706,Z3706⟩⟩,⟨⟨Z991,Z5598,Z991,Z991⟩,⟨(R Z2001 u37 37),Z6784,(R Z2001 u37 37),(R Z2001 u37 37)⟩,⟨(R (R Z3025 u51 51) u57 57),(R Z7198 u74 74),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩,⟨Z3881,(R (R Z7730 u89 89) u122 122),Z3881,Z3881⟩⟩⟩,⟨⟨⟨Z263,Z4741,Z263,Z263⟩,⟨Z1327,(R Z6116 u82 82),Z1327,Z1327⟩,⟨Z2228,Z6925,Z2228,Z2228⟩,⟨Z3351,Z7331,Z3351,Z3351⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z5077,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨(R u32 Z1531 32),(R Z6373 u82 82),(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u112 Z2378 112),Z7032,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3525,(R Z7458 u122 122),Z3525,Z3525⟩⟩,⟨⟨Z724,Z5280,Z724,Z724⟩,⟨Z1796,(R Z6660 u116 116),Z1796,Z1796⟩,⟨(R u118 Z2775 118),(R Z7126 u89 89),(R u118 Z2775 118),(R u118 Z2775 118)⟩,⟨Z3763,(R Z7590 u98 98),Z3763,Z3763⟩⟩,⟨⟨(R u21 Z1045 21),Z5716,(R u21 Z1045 21),(R u21 Z1045 21)⟩,⟨(R u48 Z2041 48),Z6809,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z3105,(R Z7220 u74 74),Z3105,Z3105⟩,⟨Z4079,(R (R Z7757 u98 98) u116 116),Z4079,Z4079⟩⟩⟩,⟨⟨⟨(R Z298 u69 69),Z4839,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1385,(R Z6170 u74 74),Z1385,Z1385⟩,⟨(R u48 Z2260 48),(R Z6946 u82 82),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3395,(R Z7364 u116 116),Z3395,Z3395⟩⟩,⟨⟨Z590,Z5139,Z590,Z590⟩,⟨(R u32 Z1580 32),Z6416,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2430 112),(R Z7052 u74 74),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3618,(R (R Z7498 u82 82) u122 122),Z3618,Z3618⟩⟩,⟨⟨Z768,Z5379,Z768,Z768⟩,⟨(R (R Z1865 u98 98) u116 116),(R Z6728 u122 122),(R (R Z1865 u98 98) u116 116),(R (R Z1865 u98 98) u116 116)⟩,⟨Z2807,Z7154,Z2807,Z2807⟩,⟨Z3827,(R Z7619 u116 116),Z3827,Z3827⟩⟩,⟨⟨(R u21 Z1101 21),Z5852,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨(R Z2105 u9 9),(R Z6844 u98 98),(R Z2105 u9 9),(R Z2105 u9 9)⟩,⟨(R Z3155 u117 117),(R (R (R Z7251 u74 74) u98 98) u116 116),(R Z3155 u117 117),(R Z3155 u117 117)⟩,⟨Z4211,(R Z7791 u122 122),Z4211,Z4211⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z163 u2 2) u3 3),Z4459,(R (R Z163 u2 2) u3 3),(R (R Z163 u2 2) u3 3)⟩,⟨(R Z1198 u85 85),(R Z6006 u116 116),(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨Z2158,Z6888,Z2158,Z2158⟩,⟨Z3260,(R (R Z7287 u74 74) u122 122),Z3260,Z3260⟩⟩,⟨⟨Z353,Z4980,Z353,Z353⟩,⟨(R u96 Z1445 96),Z6234,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R Z2317 u37 37),(R Z6983 u89 89),(R Z2317 u37 37),(R Z2317 u37 37)⟩,⟨Z3452,(R Z7409 u82 82),Z3452,Z3452⟩⟩,⟨⟨(R Z643 u9 9),Z5197,(R Z643 u9 9),(R Z643 u9 9)⟩,⟨(R u96 Z1645 96),(R Z6544 u98 98),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2476 112),Z7078,(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3674,(R Z7535 u82 82),Z3674,Z3674⟩⟩,⟨⟨Z941,Z5563,Z941,Z941⟩,⟨(R u101 Z1959 101),(R (R Z6761 u74 74) u122 122),(R u101 Z1959 101),(R u101 Z1959 101)⟩,⟨(R (R Z2967 u50 50) u57 57),(R Z7181 u74 74),(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩,⟨Z3868,(R (R Z7712 u89 89) u116 116),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4587,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u96 Z1247 96),Z6076,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2205,(R Z6910 u74 74),Z2205,Z2205⟩,⟨Z3322,(R Z7311 u82 82),Z3322,Z3322⟩⟩,⟨⟨Z471,Z5058,Z471,Z471⟩,⟨Z1508,Z6324,Z1508,Z1508⟩,⟨(R u48 Z2349 48),Z7005,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3500,(R Z7442 u89 89),Z3500,Z3500⟩⟩,⟨⟨Z679,Z5253,Z679,Z679⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6592 u122 122),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2648,Z7100,Z2648,Z2648⟩,⟨Z3716,(R (R Z7564 u82 82) u122 122),Z3716,Z3716⟩⟩,⟨⟨Z999,Z5610,Z999,Z999⟩,⟨(R u101 Z2006 101),(R Z6790 u122 122),(R u101 Z2006 101),(R u101 Z2006 101)⟩,⟨Z3044,(R (R (R Z7204 u74 74) u82 82) u89 89),Z3044,Z3044⟩,⟨Z3979,(R (R Z7735 u98 98) u116 116),Z3979,Z3979⟩⟩⟩,⟨⟨⟨(R Z272 u2 2),Z4758,(R Z272 u2 2),(R Z272 u2 2)⟩,⟨(R (R (R (R Z1358 u74 74) u82 82) u89 89) u122 122),(R Z6130 u98 98),(R (R (R (R Z1358 u74 74) u82 82) u89 89) u122 122),(R (R (R (R Z1358 u74 74) u82 82) u89 89) u122 122)⟩,⟨Z2232,Z6930,Z2232,Z2232⟩,⟨Z3373,(R (R Z7347 u89 89) u116 116),Z3373,Z3373⟩⟩,⟨⟨Z545,Z5097,Z545,Z545⟩,⟨(R u32 Z1535 32),(R (R Z6380 u82 82) u116 116),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 Z2389 112),(R Z7037 u74 74),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3555,(R Z7471 u122 122),Z3555,Z3555⟩⟩,⟨⟨Z738,Z5303,Z738,Z738⟩,⟨(R (R (R Z1817 u67 67) u97 97) u115 115),(R Z6672 u116 116),(R (R (R Z1817 u67 67) u97 97) u115 115),(R (R (R Z1817 u67 67) u97 97) u115 115)⟩,⟨(R u118 (R u114 Z2779 114) 118),(R (R Z7131 u98 98) u116 116),(R u118 (R u114 Z2779 114) 118),(R u118 (R u114 Z2779 114) 118)⟩,⟨Z3769,(R Z7596 u98 98),Z3769,Z3769⟩⟩,⟨⟨(R u21 Z1052 21),Z5744,(R u21 Z1052 21),(R u21 Z1052 21)⟩,⟨(R u48 Z2048 48),Z6817,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z3114,(R Z7225 u74 74),Z3114,Z3114⟩,⟨Z4119,(R (R Z7766 u98 98) u122 122),Z4119,Z4119⟩⟩⟩,⟨⟨⟨Z308,Z4861,Z308,Z308⟩,⟨Z1403,(R Z6182 u74 74),Z1403,Z1403⟩,⟨(R u112 Z2274 112),(R Z6952 u82 82),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3417,(R Z7377 u116 116),Z3417,Z3417⟩⟩,⟨⟨(R Z612 u74 74),Z5144,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨(R u96 Z1600 96),(R (R Z6494 u89 89) u98 98),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2434 112),(R Z7057 u89 89),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3633,(R (R Z7513 u82 82) u89 89),Z3633,Z3633⟩⟩,⟨⟨Z774,Z5414,Z774,Z774⟩,⟨(R Z1869 u116 116),(R Z6737 u89 89),(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨Z2821,(R Z7159 u116 116),Z2821,Z2821⟩,⟨Z3832,Z7628,Z3832,Z3832⟩⟩,⟨⟨(R (R Z1142 u82 82) u85 85),Z5879,(R (R Z1142 u82 82) u85 85),(R (R Z1142 u82 82) u85 85)⟩,⟨Z2110,Z6852,Z2110,Z2110⟩,⟨Z3181,(R (R Z7256 u74 74) u98 98),Z3181,Z3181⟩,⟨Z4227,(R Z7819 u116 116),Z4227,Z4227⟩⟩⟩⟩,⟨⟨⟨⟨Z179,Z4519,Z179,Z179⟩,⟨(R u32 Z1215 32),(R Z6034 u74 74),(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R (R Z2184 u74 74) u98 98),Z6894,(R (R Z2184 u74 74) u98 98),(R (R Z2184 u74 74) u98 98)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R (R Z7291 u74 74) u122 122),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z378,Z4992,Z378,Z378⟩,⟨(R u96 Z1457 96),Z6258,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2327,(R (R Z6989 u89 89) u122 122),Z2327,Z2327⟩,⟨Z3458,Z7414,Z3458,Z3458⟩⟩,⟨⟨Z651,Z5213,Z651,Z651⟩,⟨(R u96 Z1649 96),(R Z6556 u98 98),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2480 112),(R (R Z7084 u82 82) u89 89),(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3683,(R (R Z7546 u82 82) u116 116),Z3683,Z3683⟩⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z5571,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z1984,(R Z6768 u89 89),Z1984,Z1984⟩,⟨Z2999,(R Z7186 u74 74),Z2999,Z2999⟩,⟨Z3873,(R Z7717 u89 89),Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u21 (R u1 Z211 1) 21),Z4639,(R u21 (R u1 Z211 1) 21),(R u21 (R u1 Z211 1) 21)⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),(R Z6092 u122 122),(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨Z2217,(R Z6915 u74 74),Z2217,Z2217⟩,⟨Z3326,(R (R Z7317 u82 82) u122 122),Z3326,Z3326⟩⟩,⟨⟨(R (R Z481 u2 2) u9 9),Z5064,(R (R Z481 u2 2) u9 9),(R (R Z481 u2 2) u9 9)⟩,⟨(R Z1516 u85 85),(R Z6340 u122 122),(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨(R u48 Z2359 48),(R Z7016 u116 116),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3506,(R (R Z7447 u98 98) u116 116),Z3506,Z3506⟩⟩,⟨⟨Z694,Z5261,Z694,Z694⟩,⟨(R (R Z1736 u2 2) u50 50),(R Z6632 u116 116),(R (R Z1736 u2 2) u50 50),(R (R Z1736 u2 2) u50 50)⟩,⟨(R (R Z2652 u50 50) u51 51),Z7105,(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,⟨Z3735,(R Z7579 u89 89),Z3735,Z3735⟩⟩,⟨⟨Z1021,Z5635,Z1021,Z1021⟩,⟨(R u101 Z2016 101),(R Z6797 u82 82),(R u101 Z2016 101),(R u101 Z2016 101)⟩,⟨(R Z3050 u115 115),(R (R (R Z7209 u74 74) u82 82) u116 116),(R Z3050 u115 115),(R Z3050 u115 115)⟩,⟨Z4011,(R Z7740 u98 98),Z4011,Z4011⟩⟩⟩,⟨⟨⟨Z289,Z4773,Z289,Z289⟩,⟨Z1371,(R Z6146 u116 116),Z1371,Z1371⟩,⟨Z2237,(R Z6935 u89 89),Z2237,Z2237⟩,⟨Z3384,(R Z7353 u98 98),Z3384,Z3384⟩⟩,⟨⟨(R Z560 u67 67),Z5110,(R Z560 u67 67),(R Z560 u67 67)⟩,⟨(R u96 Z1559 96),(R (R Z6390 u82 82) u122 122),(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2404 48),(R (R Z7042 u74 74) u89 89),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3561,Z7485,Z3561,Z3561⟩⟩,⟨⟨Z747,Z5330,Z747,Z747⟩,⟨Z1827,(R Z6704 u122 122),Z1827,Z1827⟩,⟨Z2789,(R Z7136 u98 98),Z2789,Z2789⟩,⟨Z3793,(R Z7602 u122 122),Z3793,Z3793⟩⟩,⟨⟨(R u21 Z1062 21),Z5767,(R u21 Z1062 21),(R u21 Z1062 21)⟩,⟨(R u112 Z2064 112),(R (R Z6833 u89 89) u116 116),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R Z3126 u57 57),(R (R Z7241 u74 74) u89 89),(R Z3126 u57 57),(R Z3126 u57 57)⟩,⟨Z4159,Z7778,Z4159,Z4159⟩⟩⟩,⟨⟨⟨Z320,Z4889,Z320,Z320⟩,⟨(R Z1408 u89 89),(R (R Z6194 u74 74) u98 98),(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨(R u112 Z2281 112),(R Z6957 u82 82),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3427,(R (R Z7385 u116 116) u122 122),Z3427,Z3427⟩⟩,⟨⟨Z618,Z5148,Z618,Z618⟩,⟨(R u96 Z1604 96),(R Z6508 u89 89),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2456 48),(R Z7062 u116 116),(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3641,(R (R (R Z7519 u82 82) u89 89) u122 122),Z3641,Z3641⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5427,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u101 (R (R Z1919 u69 69) u97 97) 101),(R Z6742 u116 116),(R u101 (R (R Z1919 u69 69) u97 97) 101),(R u101 (R (R Z1919 u69 69) u97 97) 101)⟩,⟨(R (R Z2834 u115 115) u117 117),(R Z7167 u122 122),(R (R Z2834 u115 115) u117 117),(R (R Z2834 u115 115) u117 117)⟩,⟨Z3849,(R (R Z7690 u89 89) u98 98),Z3849,Z3849⟩⟩,⟨⟨(R u21 Z1163 21),(R Z5962 u74 74),(R u21 Z1163 21),(R u21 Z1163 21)⟩,⟨(R Z2131 u97 97),Z6865,(R Z2131 u97 97),(R Z2131 u97 97)⟩,⟨(R Z3207 u122 122),(R (R Z7262 u74 74) u122 122),(R Z3207 u122 122),(R Z3207 u122 122)⟩,⟨Z4251,Z7828,Z4251,Z4251⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31756 ok31756)
