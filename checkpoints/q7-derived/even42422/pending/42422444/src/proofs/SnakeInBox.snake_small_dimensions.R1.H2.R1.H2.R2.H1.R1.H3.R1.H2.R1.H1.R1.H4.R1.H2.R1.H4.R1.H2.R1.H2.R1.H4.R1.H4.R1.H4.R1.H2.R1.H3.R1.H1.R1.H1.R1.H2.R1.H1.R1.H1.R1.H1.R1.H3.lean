import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s21095 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 8855419025868775440412) (lf 57349) (lf 57349)) (node (lf 1378133375436881971) (lf 17247289370) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 14564384969) (lf 9224470996535902896148) (lf 14564384969) (lf 14564384969)) (lf 3457297)) (node (node (lf 43432789794827) (lf 8043618178033072422952) (lf 43432789794827) (lf 43432789794827)) (node (lf 4094124085) (lf 1157536168196784198) (lf 4094124085) (lf 4094124085)) (node (lf 892965) (lf 6979731482) (lf 892965) (lf 892965)) (lf 3260747)) (node (node (lf 1253401) (lf 8043618184630142189620) (lf 1253401) (lf 1253401)) (node (lf 1630279) (lf 1107960283042971656) (lf 1630279) (lf 1630279)) (node (lf 16577896691) (lf 1126015363751493668) (lf 16577896691) (lf 16577896691)) (lf 3539327)) (node (node (lf 29140078338053) (lf 9298239994716249522262) (lf 29140078338053) (lf 29140078338053)) (node (lf 5436465225) (lf 78072305451022) (lf 5436465225) (lf 5436465225)) (node (lf 140204578660539) (lf 111057654333508) (lf 140204578660539) (lf 140204578660539)) (lf 9298113859841822457880))) (node (node (node (lf 4764803079) (lf 8043564129339985739806) (lf 4764803079) (lf 4764803079)) (node (lf 1098981675520925844) (lf 17247289380) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 67626072694811) (lf 1125982378402283542) (lf 67626072694811) (lf 67626072694811)) (lf 3293467)) (node (node (lf 82209907429036952849072140) (lf 9372026945722454507560) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 1564735) (lf 1157555960211685458) (lf 1564735) (lf 1564735)) (node (lf 1941613) (lf 130849266532378) (lf 1941613) (lf 1941613)) (lf 3424599)) (node (node (lf 50031738707979) (lf 9298276005921082507318) (lf 50031738707979) (lf 50031738707979)) (node (lf 40136939708425) (lf 639588117464072204) (lf 40136939708425) (lf 40136939708425)) (node (lf 136905641074869) (lf 108856349327398) (lf 136905641074869) (lf 136905641074869)) (lf 7895963147455695224848)) (node (node (lf 11812544648) (lf 74775448027144) (lf 11812544648) (lf 11812544648)) (node (lf 185823505580115) (lf 81366276587540) (lf 185823505580115) (lf 185823505580115)) (node (lf 114852675792886373586534460) (lf 1126030756914511940) (lf 114852675792886373586534460) (lf 114852675792886373586534460)) (lf 8855148809891132719132))) (node (node (node (lf 110512261177481) (lf 8043618172535514284062) (lf 110512261177481) (lf 110512261177481)) (node (lf 1107989974287310998) (lf 141300532297766) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 8389369933) (lf 1071939182068793366) (lf 8389369933) (lf 8389369933)) (lf 3244331)) (node (node (lf 46732801187861) (lf 8855256906177794457646) (lf 46732801187861) (lf 46732801187861)) (node (lf 17114325167) (lf 1157560360137310318) (lf 17114325167) (lf 17114325167)) (node (lf 1135039063399170220) (lf 115454224252964) (lf 1135039063399170220) (lf 1135039063399170220)) (lf 3457393)) (node (node (lf 103364831715468) (lf 9150566947541339553850) (lf 103364831715468) (lf 103364831715468)) (node (lf 13826097355) (lf 891789696731480076) (lf 13826097355) (lf 13826097355)) (node (lf 140204444672231) (lf 137447141605414) (lf 140204444672231) (lf 140204444672231)) (lf 6715317487938654404632)) (node (node (lf 103365905588364) (lf 88520216051726) (lf 103365905588364) (lf 103365905588364)) (node (lf 134704470319253) (lf 81368424169492) (lf 134704470319253) (lf 134704470319253)) (node (lf 2105473) (lf 1071967769371410506) (lf 2105473) (lf 2105473)) (lf 8855220867485170778140))) (node (node (node (lf 1155085) (lf 9298140884738121613342) (lf 1155085) (lf 1155085)) (node (lf 16711622809) (lf 141303082745906) (lf 16711622809) (lf 16711622809)) (node (lf 729121) (lf 9076897045045469675542) (lf 729121) (lf 729121)) (lf 3375425)) (node (node (lf 47832447000599) (lf 8855364992568851546158) (lf 47832447000599) (lf 47832447000599)) (node (lf 1548449) (lf 666607514997129224) (lf 1548449) (lf 1548449)) (node (lf 131407143362735) (lf 945864778902454308) (lf 131407143362735) (lf 131407143362735)) (lf 3244411)) (node (node (lf 104464343359630) (lf 9372026963314640552008) (lf 104464343359630) (lf 104464343359630)) (node (lf 61028197556295) (lf 78068681310222) (lf 61028197556295) (lf 61028197556295)) (node (lf 2039929) (lf 1107996566926999602) (lf 2039929) (lf 2039929)) (lf 6715425574329711493144)) (node (node (lf 3288719405) (lf 1125988427461771284) (lf 3288719405) (lf 3288719405)) (node (lf 119311441649815) (lf 945837291111743508) (lf 119311441649815) (lf 119311441649815)) (lf 3293443) (lf 9297996768450533867548)))) (node (node (node (node (lf 1409359877) (lf 9298239962830412316700) (lf 1409359877) (lf 1409359877)) (node (lf 1482805) (lf 17247535130) (lf 1482805) (lf 1482805)) (node (lf 14564368537) (lf 82470351618070) (lf 14564368537) (lf 14564368537)) (lf 3277077)) (node (node (lf 95668115996815) (lf 7896107275837910876200) (lf 95668115996815) (lf 95668115996815)) (node (lf 4094074909) (lf 1157559257941311558) (lf 4094074909) (lf 4094074909)) (node (lf 16577847527) (lf 111055641018394) (lf 16577847527) (lf 16577847527)) (lf 3359055)) (node (node (lf 84122774184073) (lf 7896044233139708969014) (lf 84122774184073) (lf 84122774184073)) (node (lf 1468220762757849094) (lf 891787497708077064) (lf 1468220762757849094) (lf 1468220762757849094)) (node (lf 16577880275) (lf 135247849914404) (lf 16577880275) (lf 16577880275)) (lf 7895891089861657165840)) (node (node (lf 30239724199943) (lf 9372026973210245202010) (lf 30239724199943) (lf 30239724199943)) (node (lf 7583965257) (lf 7748542316153569624078) (lf 7583965257) (lf 7583965257)) (node (lf 1144052860663316666) (lf 115455700910148) (lf 1144052860663316666) (lf 1144052860663316666)) (lf 9372080980121890029592))) (node (node (node (lf 2617434119) (lf 7896017198347805163550) (lf 2617434119) (lf 2617434119)) (node (lf 1499191) (lf 141300532297764) (lf 1499191) (lf 1499191)) (node (lf 137453652033738) (lf 82470351716374) (lf 137453652033738) (lf 137453652033738)) (lf 3440925)) (node (node (lf 7674638256168252850316) (lf 8043618180232095678508) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 8523341883) (lf 141303082745960) (lf 8523341883) (lf 8523341883)) (node (lf 68727060930605) (lf 3355754532) (lf 68727060930605) (lf 68727060930605)) (lf 3375457)) (node (node (lf 1286173) (lf 9298059835337991585850) (lf 1286173) (lf 1286173)) (node (lf 114912455614601) (lf 9002677717688710758412) (lf 114912455614601) (lf 114912455614601)) (node (lf 9298276040563618382004) (lf 130849266237478) (lf 9298276040563618382004) (lf 9298276040563618382004)) (lf 8043618164838932889616)) (node (node (lf 3959808045) (lf 725160913262510092) (lf 3959808045) (lf 3959808045)) (node (lf 133605361377491) (lf 81366410887188) (lf 133605361377491) (lf 133605361377491)) (node (lf 2089087) (lf 8781560015069509140550) (lf 2089087) (lf 2089087)) (lf 7379454319987958022172))) (node (node (node (lf 109962438246537) (lf 9371783745845017919518) (lf 109962438246537) (lf 109962438246537)) (node (lf 8120639543) (lf 141303082745894) (lf 8120639543) (lf 8120639543)) (node (lf 8523604059) (lf 7453376400973216923670) (lf 8523604059) (lf 8523604059)) (lf 3457325)) (node (node (lf 10537345173) (lf 8043618181331607306286) (lf 10537345173) (lf 10537345173)) (node (lf 1056831) (lf 1157562559697469558) (lf 1056831) (lf 1056831)) (node (lf 62129856700463) (lf 135247849472036) (lf 62129856700463) (lf 62129856700463)) (lf 3211639)) (node (node (lf 52228882915351) (lf 9372026955618059157562) (lf 52228882915351) (lf 52228882915351)) (node (lf 59928551710789) (lf 666610813532012558) (lf 59928551710789) (lf 59928551710789)) (node (lf 136905775440055) (lf 6979878962) (lf 136905775440055) (lf 136905775440055)) (lf 8043483061248158040088)) (node (node (lf 1433647) (lf 88520216346638) (lf 1433647) (lf 1433647)) (node (lf 134154915848340) (lf 1098959680723795988) (lf 134154915848340) (lf 134154915848340)) (node (lf 1056881) (lf 9076897073632771997770) (lf 1056881) (lf 1056881)) (lf 9371756723147742019612))) (node (node (node (lf 42334217805837) (lf 7379481348182792060968) (lf 42334217805837) (lf 42334217805837)) (node (lf 4228341811) (lf 141300532297796) (lf 4228341811) (lf 4228341811)) (node (lf 1777825) (lf 108856349065242) (lf 1777825) (lf 1777825)) (lf 3506497)) (node (node (lf 10256777044239291965446) (lf 7896161322331974303790) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 2105529) (lf 675614713312362504) (lf 2105529) (lf 2105529)) (node (lf 1144046262788145326) (lf 1098987168514752548) (lf 1144046262788145326) (lf 1144046262788145326)) (lf 3375485)) (node (node (lf 270361) (lf 9372081008709192351820) (lf 270361) (lf 270361)) (node (lf 61028197523471) (lf 945833992576598030) (lf 61028197523471) (lf 61028197523471)) (node (lf 113643749955257345633878072) (lf 129749620686898) (lf 113643749955257345633878072) (lf 113643749955257345633878072)) (lf 9297978751853001097240)) (node (node (lf 3288670225) (lf 1157533965952270358) (lf 3288670225) (lf 3288670225)) (node (lf 1108004270019068102) (lf 1107966880113000468) (lf 1108004270019068102) (lf 1108004270019068102)) (lf 3416479) (lf 7896107269240841109532)))) (node (node (node (node (lf 2483134469) (lf 7895963155152276619294) (lf 2483134469) (lf 2483134469)) (node (lf 64324987412517) (lf 10805379098) (lf 64324987412517) (lf 64324987412517)) (node (lf 1794139) (lf 82467935780886) (lf 1794139) (lf 1794139)) (lf 3293463)) (node (node (lf 113261375897743) (lf 9371864816135868874792) (lf 113261375897743) (lf 113261375897743)) (node (lf 8389107741) (lf 111061479784522) (lf 8389107741) (lf 8389107741)) (node (lf 8121098345) (lf 130849266237466) (lf 8121098345) (lf 8121098345)) (lf 3293523)) (node (node (lf 7969822190145161576596) (lf 8855337975369133785142) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 127008023109831) (lf 909801896486141960) (lf 127008023109831) (lf 127008023109831)) (node (lf 68727597867061) (lf 1126029657402867748) (lf 68727597867061) (lf 68727597867061)) (lf 6862891436130552741904)) (node (node (lf 1324087980348203014) (lf 9372081028500401651824) (lf 1324087980348203014) (lf 1324087980348203014)) (node (lf 14027448521) (lf 1071934784022577166) (lf 14027448521) (lf 14027448521)) (node (lf 68727732084845) (lf 1126015363751493700) (lf 68727732084845) (lf 68727732084845)) (lf 6641539521041959993372))) (node (node (node (lf 13745036271623) (lf 7600878300367170224158) (lf 13745036271623) (lf 13745036271623)) (node (lf 30239992635415) (lf 17247830052) (lf 30239992635415) (lf 30239992635415)) (node (lf 137453652033738) (lf 945838390623223830) (lf 137453652033738) (lf 137453652033738)) (lf 3408159)) (node (node (lf 1728661) (lf 9371864818334892130348) (lf 1728661) (lf 1728661)) (node (lf 8523341871) (lf 137449758998632) (lf 8523341871) (lf 8523341871)) (node (lf 68726792233005) (lf 6979633188) (lf 68726792233005) (lf 68726792233005)) (lf 3490145)) (node (node (lf 33537051025421) (lf 9298086856935755857978) (lf 33537051025421) (lf 33537051025421)) (node (lf 118761216090248) (lf 76969169682444) (lf 118761216090248) (lf 118761216090248)) (node (lf 2023543) (lf 108858631045158) (lf 2023543) (lf 2023543)) (lf 7896107262643771342864)) (node (node (lf 163831125213194) (lf 1157554856002420748) (lf 163831125213194) (lf 163831125213194)) (node (lf 51132995625029) (lf 909808493555646484) (lf 51132995625029) (lf 51132995625029)) (node (lf 115457138711704186097745982) (lf 1062958370959196230) (lf 115457138711704186097745982) (lf 115457138711704186097745982)) (lf 8043537106642709839900))) (node (node (node (lf 1812045835) (lf 8043699237328807100446) (lf 1812045835) (lf 1812045835)) (node (lf 8120639529) (lf 137449758998566) (lf 8120639529) (lf 8120639529)) (node (lf 6376054815) (lf 8781559988681230073878) (lf 6376054815) (lf 6376054815)) (lf 3277107)) (node (node (lf 14295474325) (lf 9371783754641110941742) (lf 14295474325) (lf 14295474325)) (node (lf 96718788214909369626001440) (lf 9002641686692668473352) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 140203907735783) (lf 115454224400420) (lf 140203907735783) (lf 140203907735783)) (lf 3408249)) (node (node (lf 34636696838159) (lf 7822347338732888768584) (lf 34636696838159) (lf 34636696838159)) (node (lf 130306155323595) (lf 675618011847245838) (lf 130306155323595) (lf 130306155323595)) (node (lf 140204310323415) (lf 137447141310514) (lf 140204310323415) (lf 140204310323415)) (lf 7379409281792660979736)) (node (node (lf 7449468967) (lf 1157560353694859278) (lf 7449468967) (lf 7449468967)) (node (lf 65426781003847) (lf 945837291111596052) (lf 65426781003847) (lf 65426781003847)) (node (lf 2105585) (lf 1108000964973756498) (lf 2105585) (lf 2105585)) (lf 7379535384781250838556))) (node (node (node (lf 94568470151309) (lf 9150368779262130241576) (lf 94568470151309) (lf 94568470151309)) (node (lf 67623924949019) (lf 17247830084) (lf 67623924949019) (lf 67623924949019)) (node (lf 1990887) (lf 130849265975322) (lf 1990887) (lf 1990887)) (lf 3342661)) (node (node (lf 100615985504407) (lf 8855419035764380090414) (lf 100615985504407) (lf 100615985504407)) (node (lf 9445588753034933305504) (lf 74770146426888) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 111225898279995991998988336) (lf 1071967769371164708) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (lf 3473789)) (node (node (lf 1319065) (lf 8855401042256591503444) (lf 1319065) (lf 1319065)) (node (lf 131405532717255) (lf 1107963581577854990) (lf 131405532717255) (lf 131405532717255)) (node (lf 1153058410180837560) (lf 909835981346619460) (lf 1153058410180837560) (lf 1153058410180837560)) (lf 7822320290746845429784)) (node (node (lf 11879702697) (lf 1157554856673509398) (lf 11879702697) (lf 11879702697)) (node (lf 5973401685) (lf 9002902902068126203924) (lf 5973401685) (lf 5973401685)) (lf 3547567) (lf 8043699236229295472668)))) (node (node (node (node (lf 4630814725) (lf 9371720695450234617886) (lf 4630814725) (lf 4630814725)) (node (lf 93091568025198314593222676) (lf 141303216979994) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 52232909840411) (lf 82470351699990) (lf 52232909840411) (lf 52232909840411)) (lf 3490073)) (node (node (lf 44531361882121) (lf 9298113868637915480104) (lf 44531361882121) (lf 44531361882121)) (node (lf 12685058221) (lf 1157560357721391178) (lf 12685058221) (lf 12685058221)) (node (lf 66528037642313) (lf 111057654333466) (lf 66528037642313) (lf 66528037642313)) (lf 3424597)) (node (node (lf 50031738724379) (lf 8855401025763917086774) (lf 50031738724379) (lf 50031738724379)) (node (lf 126458200178887) (lf 945830695518486536) (lf 126458200178887) (lf 126458200178887)) (node (lf 139104664576213) (lf 1126034055449444388) (lf 139104664576213) (lf 139104664576213)) (lf 7379409277394614468624)) (node (node (lf 57727112241161) (lf 141303082745889) (lf 57727112241161) (lf 57727112241161)) (node (lf 16174948557) (lf 675621311321653268) (lf 16174948557) (lf 16174948557)) (node (lf 114852675792889672658419804) (lf 135247849914436) (lf 114852675792889672658419804) (lf 114852675792889672658419804)) (lf 7600770212876601507868))) (node (node (node (lf 40134926016521) (lf 7527109338470707314718) (lf 40134926016521) (lf 40134926016521)) (node (lf 93696104730989123407855638) (lf 137449758998564) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 6241869853) (lf 891795194289618966) (lf 6241869853) (lf 6241869853)) (lf 3260711)) (node (node (lf 29139004497941) (lf 9372080991117006307372) (lf 29139004497941) (lf 29139004497941)) (node (lf 12819325087) (lf 1157560360003092588) (lf 12819325087) (lf 12819325087)) (node (lf 139104127393965) (lf 137447141064740) (lf 139104127393965) (lf 139104127393965)) (lf 3244399)) (node (node (lf 85837127663781805736280076) (lf 9150548933142830039098) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1486230763086635018) (lf 1098955282677268492) (lf 1486230763086635018) (lf 1486230763086635018)) (node (lf 69826975031351) (lf 1126010965704917030) (lf 69826975031351) (lf 69826975031351)) (lf 9298239956233342550032)) (node (node (lf 7315234853) (lf 141296773840910) (lf 7315234853) (lf 7315234853)) (node (lf 64327135043605) (lf 1071938082556903444) (lf 64327135043605) (lf 64327135043605)) (node (lf 140204578824383) (lf 945866979402203210) (lf 140204578824383) (lf 140204578824383)) (lf 9297933718055750565916))) (node (node (node (lf 5033287691) (lf 8043744273325080887326) (lf 5033287691) (lf 5033287691)) (node (lf 16711622839) (lf 141300800766002) (lf 16711622839) (lf 16711622839)) (node (lf 778329) (lf 1071939182069088278) (lf 778329) (lf 778329)) (lf 3424565)) (node (node (lf 1237015) (lf 8855337970971087274030) (lf 1237015) (lf 1237015)) (node (lf 1564833) (lf 639585916427550728) (lf 1564833) (lf 1564833)) (node (lf 140203907735727) (lf 134148203773988) (lf 140203907735727) (lf 140203907735727)) (lf 3506553)) (node (node (lf 86441664369572614550765582) (lf 8855392028460266979400) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 129756332400842) (lf 78067741704206) (lf 129756332400842) (lf 129756332400842)) (node (lf 9372063017957968363702) (lf 1107994367903711282) (lf 9372063017957968363702) (lf 9372063017957968363702)) (lf 9297870665461944008728)) (node (node (lf 104465417232526) (lf 909815645347594260) (lf 104465417232526) (lf 104465417232526)) (node (lf 103367511432038939215151126) (lf 1107966880112853012) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3227907) (lf 7896044218846057807900))) (node (node (node (lf 1171471) (lf 7896026211044618059816) (lf 1171471) (lf 1171471)) (node (lf 137451705696443) (lf 141303619682372) (lf 137451705696443) (lf 137451705696443)) (node (lf 860229) (lf 4563714074) (lf 860229) (lf 860229)) (lf 3342663)) (node (node (lf 14429708439) (lf 9372026949020989390894) (lf 14429708439) (lf 14429708439)) (node (lf 5704884293) (lf 945830694041714696) (lf 5704884293) (lf 5704884293)) (node (lf 132507191877809) (lf 115455700910116) (lf 132507191877809) (lf 132507191877809)) (lf 3383707)) (node (node (lf 3020234789) (lf 9372026969911710318676) (lf 3020234789) (lf 3020234789)) (node (lf 1071971074416656582) (lf 78069889384462) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 68727731871803) (lf 1071965570347876420) (lf 68727731871803) (lf 68727731871803)) (lf 7822347312344609701912)) (node (node (lf 11879686289) (lf 1157560354231730198) (lf 11879686289) (lf 11879686289)) (node (lf 8120901717) (lf 9076707892761608142868) (lf 8120901717) (lf 8120901717)) (lf 3293455) (lf 8043735265026314502172))))) (node (node (node (node (node (lf 90117) (lf 9150566931048665137180) (lf 90117) (lf 90117)) (node (lf 168228903354419) (lf 17247387674) (lf 168228903354419) (lf 168228903354419)) (node (lf 16711885015) (lf 82465788215318) (lf 16711885015) (lf 16711885015)) (lf 3490065)) (node (node (lf 43433863667727) (lf 8855274917277769089064) (lf 43433863667727) (lf 43433863667727)) (node (lf 4094124077) (lf 141300532576326) (lf 4094124077) (lf 4094124077)) (node (lf 958533) (lf 134148203626522) (lf 958533) (lf 958533)) (lf 3293515)) (node (node (lf 84628054252200188107210772) (lf 9372026952319524274228) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 1468220762757857351) (lf 1125974681820889096) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 16846332147) (lf 129749620686884) (lf 16846332147) (lf 16846332147)) (lf 5756068777307456864272)) (node (node (lf 3557138469) (lf 9372026971011221946454) (lf 3557138469) (lf 3557138469)) (node (lf 7583965263) (lf 1071934784022282254) (lf 7583965263) (lf 7583965263)) (node (lf 1144052860663513306) (lf 1071967769371164740) (lf 1144052860663513306) (lf 1144052860663513306)) (lf 8855401009271242670104))) (node (node (node (lf 1543626759) (lf 8855220868584682405918) (lf 1543626759) (lf 1543626759)) (node (lf 134152768102548) (lf 17247387684) (lf 134152768102548) (lf 134152768102548)) (node (lf 67626072629275) (lf 82467935797270) (lf 67626072629275) (lf 67626072629275)) (lf 3326235)) (node (node (lf 82209907429036952849072136) (lf 9372080988917983051816) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 4228341815) (lf 1157559258746617938) (lf 4228341815) (lf 4228341815)) (node (lf 7584194637) (lf 137447141605402) (lf 7584194637) (lf 7584194637)) (lf 3539287)) (node (node (lf 10404224882845128286218) (lf 9372062982216054931510) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 57729259986953) (lf 666609713080860684) (lf 57729259986953) (lf 57729259986953)) (node (lf 139104664330421) (lf 111055641018406) (lf 139104664330421) (lf 139104664330421)) (lf 9297915697060171284496)) (node (node (lf 12349415560) (lf 141296371531784) (lf 12349415560) (lf 12349415560)) (node (lf 185823505596499) (lf 81368424071188) (lf 185823505596499) (lf 185823505596499)) (node (lf 139105067245805) (lf 1108019656671526980) (lf 139105067245805) (lf 139105067245805)) (lf 9150296715071022415900))) (node (node (node (lf 110512261243017) (lf 8855274911780210950174) (lf 110512261243017) (lf 110512261243017)) (node (lf 135252279746710) (lf 141300800765990) (lf 135252279746710) (lf 135252279746710)) (node (lf 8389369885) (lf 1098960780235669526) (lf 8389369885) (lf 8389369885)) (lf 3260715)) (node (node (lf 46732801122309) (lf 9150404811357684154414) (lf 46732801122309) (lf 46732801122309)) (node (lf 17114325151) (lf 1126030759531855982) (lf 17114325151) (lf 17114325151)) (node (lf 1957999) (lf 6979731492) (lf 1957999) (lf 1957999)) (lf 3482023)) (node (node (lf 1302559) (lf 9298140900131284402234) (lf 1302559) (lf 1302559)) (node (lf 14631403723) (lf 76972793823244) (lf 14631403723) (lf 14631403723)) (node (lf 140204444672215) (lf 108856349327410) (lf 140204444672215) (lf 140204444672215)) (lf 6862891440528599253016)) (node (node (lf 129754989985965) (lf 141296774184974) (lf 129754989985965) (lf 129754989985965)) (node (lf 118761551708308) (lf 909808493555662868) (lf 118761551708308) (lf 118761551708308)) (node (lf 1056895) (lf 1098989367538286666) (lf 1056895) (lf 1056895)) (lf 9371729701549977747484))) (node (node (node (lf 24740957921293) (lf 9371927861033094037534) (lf 24740957921293) (lf 24740957921293)) (node (lf 1531963) (lf 141303619682354) (lf 1531963) (lf 1531963)) (node (lf 106390194915959185433296928) (lf 2550431770) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3408193)) (node (node (lf 47832447049751) (lf 9150512897748741242926) (lf 47832447049751) (lf 47832447049751)) (node (lf 2105533) (lf 666607516205088776) (lf 2105533) (lf 2105533)) (node (lf 140203773255855) (lf 108858631045156) (lf 140203773255855) (lf 140203773255855)) (lf 3277179)) (node (node (lf 1318945) (lf 9372081006510169096264) (lf 1318945) (lf 1318945)) (node (lf 43435743043599) (lf 78069889269774) (lf 43435743043599) (lf 43435743043599)) (node (lf 66528440393833) (lf 115455700910130) (lf 66528440393833) (lf 66528440393833)) (lf 7896017195049270280216)) (node (node (lf 3288719401) (lf 88520752660502) (lf 3288719401) (lf 3288719401)) (node (lf 135804116164807) (lf 81370840334356) (lf 135804116164807) (lf 135804116164807)) (lf 3318163) (lf 9371783744745506291740)))) (node (node (node (node (lf 2483101701) (lf 9372026939125384740892) (lf 2483101701) (lf 2483101701)) (node (lf 31339638579221) (lf 141300532297754) (lf 31339638579221) (lf 31339638579221)) (node (lf 16711885001) (lf 1098960780235325462) (lf 16711885001) (lf 16711885001)) (lf 3293461)) (node (node (lf 113260302041231) (lf 8855337967672552390696) (lf 113260302041231) (lf 113260302041231)) (node (lf 8389107765) (lf 1126008769299300422) (lf 8389107765) (lf 8389107765)) (node (lf 16040911047) (lf 115454224400410) (lf 16040911047) (lf 16040911047)) (lf 3195219)) (node (node (lf 119307280507017) (lf 8043618185729653817398) (lf 119307280507017) (lf 119307280507017)) (node (lf 118211393167559) (lf 74773770420232) (lf 118211393167559) (lf 118211393167559)) (node (lf 16846315731) (lf 137447141605412) (lf 16846315731) (lf 16846315731)) (lf 9297843639466133225488)) (node (node (lf 10846928735012546469894) (lf 9298276025712291807322) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 5436416017) (lf 909805197034340366) (lf 5436416017) (lf 5436416017)) (node (lf 1135045111048782010) (lf 1071972167417741380) (lf 1135045111048782010) (lf 1135045111048782010)) (lf 6198817663272125448220))) (node (node (node (lf 4764917767) (lf 8043591150937750011934) (lf 4764917767) (lf 4764917767)) (node (lf 31339772796951) (lf 141300800765988) (lf 31339772796951) (lf 31339772796951)) (node (lf 14698561738) (lf 1098960780235423766) (lf 14698561738) (lf 14698561738)) (lf 3473693)) (node (node (lf 7674638256168252850312) (lf 9371783753541599313964) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 4228309023) (lf 141303216980072) (lf 4228309023) (lf 4228309023)) (node (lf 62129722466349) (lf 4563714084) (lf 62129722466349) (lf 62129722466349)) (lf 3408225)) (node (node (lf 15944730714125) (lf 8043699252721969889338) (lf 15944730714125) (lf 15944730714125)) (node (lf 119310502125705) (lf 675616912335618060) (lf 119310502125705) (lf 119310502125705)) (node (lf 1117027414004367540) (lf 134148203773990) (lf 1117027414004367540) (lf 1117027414004367540)) (lf 9371783738148436525072)) (node (node (lf 3959808011) (lf 141296639623180) (lf 3959808011) (lf 3959808011)) (node (lf 14698602707) (lf 81367216193556) (lf 14698602707) (lf 14698602707)) (node (lf 69827243729007) (lf 9076707920249398837318) (lf 69827243729007) (lf 69827243729007)) (lf 7600815248872875294748))) (node (node (node (lf 109962438312073) (lf 7600959365160463040542) (lf 109962438312073) (lf 109962438312073)) (node (lf 3825639449) (lf 141303216980006) (lf 3825639449) (lf 3825639449)) (node (lf 6376087583) (lf 891795196571336726) (lf 6376087583) (lf 6376087583)) (lf 3506479)) (node (node (lf 12147957909) (lf 8855274920576303972398) (lf 12147957909) (lf 12147957909)) (node (lf 466993) (lf 5239505895649074839560) (lf 466993) (lf 466993)) (node (lf 69826438094895) (lf 137447141163044) (lf 69826438094895) (lf 69826438094895)) (lf 3252619)) (node (node (lf 34636696870927) (lf 9298276008120105762874) (lf 34636696870927) (lf 34636696870927)) (node (lf 44535388872717) (lf 666610814739972110) (lf 44535388872717) (lf 44535388872717)) (node (lf 136905775308983) (lf 130849266237490) (lf 136905775308983) (lf 136905775308983)) (lf 6198817661073102192664)) (node (node (lf 3288719399) (lf 141296774479886) (lf 3288719399) (lf 3288719399)) (node (lf 1761367) (lf 81368424267796) (lf 1761367) (lf 1761367)) (node (lf 2105599) (lf 9224471026222716846154) (lf 2105599) (lf 2105599)) (lf 6863008536317934354460))) (node (node (node (lf 81000833945388945089052676) (lf 7600842277067709333544) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 67624193450011) (lf 141300800766020) (lf 67624193450011) (lf 67624193450011)) (node (lf 2105553) (lf 111055640756250) (lf 2105553) (lf 2105553)) (lf 3522881)) (node (node (lf 10671562903) (lf 8855401021365870575662) (lf 10671562903) (lf 10671562903)) (node (lf 1450145) (lf 675614713446580232) (lf 1450145) (lf 1450145)) (node (lf 1144045712428351662) (lf 1107994367903711268) (lf 1144045712428351662) (lf 1144045712428351662)) (lf 3391869)) (node (node (lf 270353) (lf 8855392031758801862734) (lf 270353) (lf 270353)) (node (lf 100949364644900102929432590) (lf 78072305188878) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 136905775554777) (lf 130849266532402) (lf 136905775554777) (lf 136905775554777)) (lf 9371765728147973521432)) (node (node (lf 7583703081) (lf 88520753217558) (lf 7583703081) (lf 7583703081)) (node (lf 1108004270019068054) (lf 1125981278890917908) (lf 1108004270019068054) (lf 1108004270019068054)) (lf 3449251) (lf 8043681221830785957916)))) (node (node (node (node (lf 4630618117) (lf 8043537107742221467678) (lf 4630618117) (lf 4630618117)) (node (lf 64324987412501) (lf 17247830042) (lf 64324987412501) (lf 64324987412501)) (node (lf 51133398278171) (lf 891795194289356822) (lf 51133398278171) (lf 51133398278171)) (lf 3326231)) (node (node (lf 1187857) (lf 8855364989270316662824) (lf 1187857) (lf 1187857)) (node (lf 12685107381) (lf 141300801011786) (lf 12685107381) (lf 12685107381)) (node (lf 7584161833) (lf 134148203773978) (lf 7584161833) (lf 7584161833)) (lf 3342675)) (node (node (lf 7969822190145161560200) (lf 9150485880549023481910) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 117661570236615) (lf 74773770567688) (lf 117661570236615) (lf 117661570236615)) (node (lf 66528305913909) (lf 1108016358136594468) (lf 66528305913909) (lf 66528305913909)) (lf 7379400270195359711248)) (node (node (lf 1384489) (lf 9372081032898448162936) (lf 1384489) (lf 1384489)) (node (lf 16174948559) (lf 1107963581578412046) (lf 16174948559) (lf 16174948559)) (node (lf 68727732084797) (lf 129749620686916) (lf 68727732084797) (lf 68727732084797)) (lf 6715326497336932417564))) (node (node (node (lf 13745036271621) (lf 8043600158137004769310) (lf 13745036271621) (lf 13745036271621)) (node (lf 65424633258023) (lf 141303216980004) (lf 65424633258023) (lf 65424633258023)) (node (lf 6241869909) (lf 82470351814678) (lf 6241869909) (lf 6241869909)) (lf 3522847)) (node (node (lf 1728663) (lf 7896161321232462676012) (lf 1728663) (lf 1728663)) (node (lf 8523341855) (lf 141304022384744) (lf 8523341855) (lf 8523341855)) (node (lf 139104396091597) (lf 130849265991716) (lf 139104396091597) (lf 139104396091597)) (lf 3514795)) (node (node (lf 51129237069837) (lf 9371873833230728282170) (lf 51129237069837) (lf 51129237069837)) (node (lf 1663051) (lf 76970377641996) (lf 1663051) (lf 1663051)) (node (lf 69827109511255) (lf 111057654333478) (lf 69827109511255) (lf 69827109511255)) (lf 8855337954478412857360)) (node (node (lf 163831125229578) (lf 1157560353560641548) (lf 163831125229578) (lf 163831125229578)) (node (lf 64327135158341) (lf 945837291111481364) (lf 64327135158341) (lf 64327135158341)) (node (lf 115457138711701987074490430) (lf 1071965570348154950) (lf 115457138711701987074490430) (lf 115457138711701987074490430)) (lf 9297915703657241051164))) (node (node (node (lf 106507) (lf 8043708244528061857822) (lf 106507) (lf 106507)) (node (lf 8120639513) (lf 141304022384678) (lf 8120639513) (lf 8120639513)) (node (lf 8523604047) (lf 9002920917566147346454) (lf 8523604047) (lf 8523604047)) (lf 3309875)) (node (node (lf 14295670933) (lf 7600959373956556062766) (lf 14295670933) (lf 14295670933)) (node (lf 1564861) (lf 9224002615577585745928) (lf 1564861) (lf 1564861)) (node (lf 132507192058063) (lf 6979878948) (lf 132507192058063) (lf 132507192058063)) (lf 3424633)) (node (node (lf 86440483642843358226989070) (lf 8855365006862502707272) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 114912724082829) (lf 675618011981463566) (lf 114912724082829) (lf 114912724082829)) (node (lf 140204310323383) (lf 108858631045170) (lf 140204310323383) (lf 140204310323383)) (lf 7600770210677578252312)) (node (node (lf 7449468943) (lf 1157562552718147598) (lf 7449468943) (lf 7449468943)) (node (lf 47834326425623) (lf 81370840186900) (lf 47834326425623) (lf 47834326425623)) (node (lf 3162371) (lf 9003083080138081812562) (lf 3162371) (lf 3162371)) (lf 7527109337371195686940))) (node (node (node (lf 112160656195725) (lf 9371729708147047514152) (lf 112160656195725) (lf 112160656195725)) (node (lf 8254873627) (lf 141303082745924) (lf 8254873627) (lf 8254873627)) (node (lf 1982694) (lf 134148203511834) (lf 1982694) (lf 1982694)) (lf 3211591)) (node (node (lf 118208171548823) (lf 9371927869829187059758) (lf 118208171548823) (lf 118208171548823)) (node (lf 5167980613) (lf 74771354386440) (lf 5167980613) (lf 5167980613)) (node (lf 111225898279995991730552880) (lf 1098989367538040868) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (lf 3506557)) (node (node (lf 1319057) (lf 9298122900026426048596) (lf 1319057) (lf 1319057)) (node (lf 113813078204559) (lf 1125977980355772430) (lf 113813078204559) (lf 113813078204559)) (node (lf 2056315) (lf 945864778902454340) (lf 2056315) (lf 2056315)) (lf 7896107267041817853976)) (node (node (lf 11879702673) (lf 1071945232067444758) (lf 11879702673) (lf 11879702673)) (node (lf 8120901719) (lf 7748542319452104507412) (lf 8120901719) (lf 8120901719)) (lf 3383707) (lf 9371864809538799108124)))) (node (node (node (node (lf 1006706695) (lf 6862972508620426952734) (lf 1006706695) (lf 1006706695)) (node (lf 134702859460757) (lf 141303619682330) (lf 134702859460757) (lf 134702859460757)) (node (lf 67626341195803) (lf 1071939182068531222) (lf 67626341195803) (lf 67626341195803)) (lf 3522841)) (node (node (lf 44533509398537) (lf 8855401018067335692328) (lf 44533509398537) (lf 44533509398537)) (node (lf 12685058205) (lf 1157562556744679498) (lf 12685058205) (lf 12685058205)) (node (lf 66528037642281) (lf 1098989367538040858) (lf 66528037642281) (lf 66528037642281)) (lf 3490133)) (node (node (lf 32437673615371) (lf 9371909859828724056118) (lf 32437673615371) (lf 32437673615371)) (node (lf 1646665) (lf 1071931485487693832) (lf 1646665) (lf 1646665)) (node (lf 139104664576181) (lf 4563812390) (lf 139104664576181) (lf 139104664576181)) (lf 8043492064049366286352)) (node (node (lf 57727112224777) (lf 141303619682337) (lf 57727112224777) (lf 57727112224777)) (node (lf 14027432081) (lf 675621312529612820) (lf 14027432081) (lf 14027432081)) (node (lf 114852675792889672658419772) (lf 137447141605444) (lf 114852675792889672658419772) (lf 114852675792889672658419772)) (lf 7822131141761518780444))) (node (node (node (lf 40134926082057) (lf 7600896314765679738910) (lf 40134926082057) (lf 40134926082057)) (node (lf 93696104730989123407757334) (lf 141304022384676) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 6241820749) (lf 909809593067536406) (lf 6241820749) (lf 6241820749)) (lf 3309863)) (node (node (lf 46731190542357) (lf 6863008546213539004462) (lf 46731190542357) (lf 46731190542357)) (node (lf 17114325179) (lf 1126029660020228204) (lf 17114325179) (lf 17114325179)) (node (lf 138554573168844) (lf 4563812388) (lf 138554573168844) (lf 138554573168844)) (lf 3285391)) (node (node (lf 85837127663781805736230924) (lf 9298122885732774887482) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1486237360156401674) (lf 1107962482066227212) (lf 1486237360156401674) (lf 1486237360156401674)) (node (lf 1684412239320891446) (lf 115455700910118) (lf 1684412239320891446) (lf 1684412239320891446)) (lf 9372026932528314974224)) (node (node (lf 90673421238059478307602444) (lf 88520215805966) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 102762974726248130400632852) (lf 1098959680723779604) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1153061709118619838) (lf 8781596046065551425610) (lf 1153061709118619838) (lf 1153061709118619838)) (lf 9371720694350722990108))) (node (node (node (lf 221195) (lf 9298122870339612098590) (lf 221195) (lf 221195)) (node (lf 12416622761) (lf 141301337702450) (lf 12416622761) (lf 12416622761)) (node (lf 778321) (lf 1098960780235964438) (lf 778321) (lf 778321)) (lf 3359031)) (node (node (lf 17044108140551) (lf 9150485876150976970798) (lf 17044108140551) (lf 17044108140551)) (node (lf 2105535) (lf 639585918440816648) (lf 2105535) (lf 2105535)) (node (lf 132507191861423) (lf 135247849619492) (lf 132507191861423) (lf 132507191861423)) (lf 3539321)) (node (node (lf 105014031999119) (lf 9298113886230101524552) (lf 105014031999119) (lf 105014031999119)) (node (lf 114362968260748) (lf 78069889187854) (lf 114362968260748) (lf 114362968260748)) (node (lf 9372063017957968232630) (lf 945866977925742642) (lf 9372063017957968232630) (lf 9372063017957968232630)) (lf 9371657641756916432920)) (node (node (lf 130854635831471) (lf 141297177133076) (lf 130854635831471) (lf 130854635831471)) (node (lf 119311441748167) (lf 1125981278890770452) (lf 119311441748167) (lf 119311441748167)) (lf 3252619) (lf 8043618171436002656284))) (node (node (node (lf 25840603766799) (lf 8855256902879259574312) (lf 25840603766799) (lf 25840603766799)) (node (lf 137451705696443) (lf 141303753916484) (lf 137451705696443) (lf 137451705696443)) (node (lf 860197) (lf 6979633178) (lf 860197) (lf 860197)) (lf 3490121)) (node (node (lf 14429905047) (lf 9372062977818008420398) (lf 14429905047) (lf 14429905047)) (node (lf 5167947781) (lf 1062924286098178056) (lf 5167947781) (lf 5167947781)) (node (lf 9445818464107209818288) (lf 1071972167417741348) (lf 9445818464107209818288) (lf 9445818464107209818288)) (lf 3408255)) (node (node (lf 29139809902597) (lf 9372081013107238862932) (lf 29139809902597) (lf 29139809902597)) (node (lf 936862535504150670) (lf 891790796243107854) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 69827243499579) (lf 1107994367903711300) (lf 69827243499579) (lf 69827243499579)) (lf 8855364980474223640600)) (node (node (lf 16174686381) (lf 1125988427595989014) (lf 16174686381) (lf 16174686381)) (node (lf 5973385241) (lf 945837292588253204) (lf 5973385241) (lf 5973385241)) (lf 3326223) (lf 8855392004271011168284))))) (node (node (node (node (node (lf 141837671120900) (lf 9298140883638609985564) (lf 141837671120900) (lf 141837671120900)) (node (lf 168229171789875) (lf 10805084186) (lf 168229171789875) (lf 168229171789875)) (node (lf 14564368585) (lf 82465922433046) (lf 14564368585) (lf 14564368585)) (lf 3522833)) (node (node (lf 81605370723237347941498886) (lf 9150422822457658785832) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 4094124061) (lf 1157554859894734918) (lf 4094124061) (lf 4094124061)) (node (lf 958501) (lf 135247849472026) (lf 958501) (lf 958501)) (lf 3342667)) (node (node (lf 84628054252200188107210760) (lf 9372080995515052818484) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 1468216364308684806) (lf 74771354402824) (lf 1468216364308684806) (lf 1468216364308684806)) (node (lf 16443662547) (lf 130849266532388) (lf 16443662547) (lf 16443662547)) (lf 7379382255796850196496)) (node (node (lf 3020201989) (lf 9372081014206750490710) (lf 3020201989) (lf 3020201989)) (node (lf 5436465169) (lf 1107963581578117134) (lf 5436465169) (lf 5436465169)) (node (lf 1144052860663513274) (lf 1098989367538040900) (lf 1144052860663513274) (lf 1144052860663513274)) (lf 9298239960631389061144))) (node (node (node (lf 2617368583) (lf 6715425577628246376478) (lf 2617368583) (lf 2617368583)) (node (lf 134153036538004) (lf 10805084196) (lf 134153036538004) (lf 134153036538004)) (node (lf 104576584825608357357895706) (lf 909809593067290646) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3375389)) (node (node (lf 82209907429036952849055752) (lf 7379535393577343860780) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 4228341807) (lf 1157560358258262098) (lf 4228341807) (lf 4228341807)) (node (lf 7584194605) (lf 1126034055449444378) (lf 7584194605) (lf 7584194605)) (lf 3359067)) (node (node (lf 10404369013426366930954) (lf 7527172404258653405242) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 57729259970569) (lf 666609714020384780) (lf 57729259970569) (lf 57729259970569)) (node (lf 1135043461982863572) (lf 115454224400422) (lf 1135043461982863572) (lf 1135043461982863572)) (lf 7379481334988652527632)) (node (node (lf 101166882300040) (lf 1157533965012746248) (lf 101166882300040) (lf 101166882300040)) (node (lf 120410953392339) (lf 909808493555564564) (lf 120410953392339) (lf 120410953392339)) (node (lf 1153060609606910140) (lf 1126035154961088580) (lf 1153060609606910140) (lf 1153060609606910140)) (lf 9297870667660967264284))) (node (node (node (lf 92369178460297) (lf 9150422816960100646942) (lf 92369178460297) (lf 92369178460297)) (node (lf 135252682399894) (lf 141301337702438) (lf 135252682399894) (lf 135252682399894)) (node (lf 6376087639) (lf 1107967979624628246) (lf 6376087639) (lf 6376087639)) (lf 3309867)) (node (node (lf 10182981046451145187332) (lf 7527109347266800336942) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 516153) (lf 1157562559160598638) (lf 516153) (lf 516153)) (node (lf 69826572574799) (lf 130849266090020) (lf 69826572574799) (lf 69826572574799)) (lf 3506545)) (node (node (lf 17044242358287) (lf 9371927876426256826426) (lf 17044242358287) (lf 17044242358287)) (node (lf 14631420107) (lf 5534689832924518449166) (lf 14631420107) (lf 14631420107)) (node (lf 140204444672183) (lf 111055641018418) (lf 140204444672183) (lf 140204444672183)) (lf 7822122132363240767512)) (node (node (lf 1062952877965025420) (lf 891801246435426318) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 1098997070630109332) (lf 945837291111497748) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 1056893) (lf 1107996566927245386) (lf 1056893) (lf 1056893)) (lf 6862999529118679597084))) (node (node (node (lf 42333143965709) (lf 9372026940224896368670) (lf 42333143965709) (lf 42333143965709)) (node (lf 4094124059) (lf 141303753916466) (lf 4094124059) (lf 4094124059)) (node (lf 1777873) (lf 3355738138) (lf 1777873) (lf 1777873)) (lf 3440961)) (node (node (lf 10256632915856673923078) (lf 9298086850338686091310) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 1515697) (lf 666607518621007880) (lf 1515697) (lf 1515697)) (node (lf 1144046262788341966) (lf 1062958370958917668) (lf 1144046262788341966) (lf 1144046262788341966)) (lf 3309947)) (node (node (lf 270367) (lf 9372026965513663807564) (lf 270367) (lf 270367)) (node (lf 61028197556239) (lf 891790796242845710) (lf 61028197556239) (lf 61028197556239)) (node (lf 113643749955258445950812216) (lf 1071972167417741362) (lf 113643749955258445950812216) (lf 113643749955258445950812216)) (lf 7379517368183718068248)) (node (node (lf 3288719377) (lf 141297310810134) (lf 3288719377) (lf 3288719377)) (node (lf 118211661586583) (lf 1071938082557165588) (lf 118211661586583) (lf 118211661586583)) (lf 3326211) (lf 7600959364060951412764)))) (node (node (node (node (lf 4630585349) (lf 9372080982320913285148) (lf 4630585349) (lf 4630585349)) (node (lf 33538661834773) (lf 141300800765978) (lf 33538661834773) (lf 33538661834773)) (node (lf 14564270233) (lf 82465922514966) (lf 14564270233) (lf 14564270233)) (lf 3211543)) (node (node (lf 113261375783055) (lf 9298059825442386935848) (lf 113261375783055) (lf 113261375783055)) (node (lf 4094009373) (lf 1157562556476244038) (lf 4094009373) (lf 4094009373)) (node (lf 16577781959) (lf 6979878938) (lf 16577781959) (lf 16577781959)) (lf 3227987)) (node (node (lf 119307280490633) (lf 8855274924974350483510) (lf 119307280490633) (lf 119307280490633)) (node (lf 127007486189767) (lf 1098953083654127624) (lf 127007486189767) (lf 127007486189767)) (node (lf 2007157) (lf 1071986461069115428) (lf 2007157) (lf 2007157)) (lf 5829873768000938803216)) (node (node (lf 1324083581899038726) (lf 9372063002007264231514) (lf 1324083581899038726) (lf 1324083581899038726)) (node (lf 7583965201) (lf 945833994053369870) (lf 7583965201) (lf 7583965201)) (node (lf 1144052310303523002) (lf 1098993765584617540) (lf 1144052310303523002) (lf 1144052310303523002)) (lf 6346391615862070296604))) (node (node (node (lf 4765048839) (lf 6863008537417445982238) (lf 4765048839) (lf 4765048839)) (node (lf 34638307680295) (lf 141301337702436) (lf 34638307680295) (lf 34638307680295)) (node (lf 16779010258) (lf 82467935895574) (lf 16779010258) (lf 16779010258)) (lf 3490077)) (node (node (lf 7674638256168252833928) (lf 7527172396562072010796) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 8523341879) (lf 141303619682408) (lf 8523341879) (lf 8523341879)) (node (lf 8389501005) (lf 111055640772644) (lf 8389501005) (lf 8389501005)) (lf 3440993)) (node (node (lf 33537051025429) (lf 9298077849736501100602) (lf 33537051025429) (lf 33537051025429)) (node (lf 118761216090310) (lf 675616912469835788) (lf 118761216090310) (lf 118761216090310)) (node (lf 1135041812513849524) (lf 135247849619494) (lf 1135041812513849524) (lf 1135041812513849524)) (lf 7600959357463881646096)) (node (node (lf 1342104577880981514) (lf 141296639967244) (lf 1342104577880981514) (lf 1342104577880981514)) (node (lf 1089990970954121427) (lf 81368424153108) (lf 1089990970954121427) (lf 1089990970954121427)) (node (lf 115457138711704186634747966) (lf 945864780378947654) (lf 115457138711704186634747966) (lf 115457138711704186634747966)) (lf 7822176177757792567324))) (node (node (node (lf 900812294652559497) (lf 7822320294045380313118) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 8120639541) (lf 141303619682342) (lf 8120639541) (lf 8120639541)) (node (lf 6376054863) (lf 7748542320551616135190) (lf 6376054863) (lf 6376054863)) (lf 3195187)) (node (node (lf 14295441557) (lf 9150422825756193669166) (lf 14295441557) (lf 14295441557)) (node (lf 1056825) (lf 630578719186059272) (lf 1056825) (lf 1056825)) (node (lf 1648379043718479918) (lf 108856349327396) (lf 1648379043718479918) (lf 1648379043718479918)) (lf 3309943)) (node (node (lf 52228882915343) (lf 9372062984415078187066) (lf 52228882915343) (lf 52228882915343)) (node (lf 100344827939109294114947140) (lf 666610817155891214) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 140204310421719) (lf 134148203774002) (lf 140204310421719) (lf 140204310421719)) (lf 6641539518842936737816)) (node (node (lf 4228243495) (lf 1157555955648282638) (lf 4228243495) (lf 4228243495)) (node (lf 48934106587207) (lf 891794094777843732) (lf 48934106587207) (lf 48934106587207)) (node (lf 2105597) (lf 1071972167417921618) (lf 2105597) (lf 2105597)) (lf 7896026204447548293148))) (node (node (node (lf 112711552868493) (lf 7895990182247599030312) (lf 112711552868493) (lf 112711552868493)) (node (lf 3959840795) (lf 141301337702468) (lf 3959840795) (lf 3959840795)) (node (lf 1712289) (lf 115454224138266) (lf 1712289) (lf 1712289)) (lf 3547567)) (node (node (lf 12282175639) (lf 9150548926545760272430) (lf 12282175639) (lf 12282175639)) (node (lf 2105521) (lf 74769206820872) (lf 2105521) (lf 2105521)) (node (lf 1974385) (lf 945866977925742628) (lf 1974385) (lf 1974385)) (lf 3416479)) (node (node (lf 1319071) (lf 9298239990318203011150) (lf 1319071) (lf 1319071)) (node (lf 114912858300615) (lf 1071934784022020110) (lf 114912858300615) (lf 114912858300615)) (node (lf 9445854497302812229816) (lf 135247849914418) (lf 9445854497302812229816) (lf 9445854497302812229816)) (lf 8043618169236979400728)) (node (node (lf 7583703057) (lf 141297311350806) (lf 7583703057) (lf 7583703057)) (node (lf 1108004270018969750) (lf 7748524305053594992660) (lf 1108004270018969750) (lf 1108004270018969750)) (lf 3482023) (lf 8855337961075482624028)))) (node (node (node (node (lf 2483200005) (lf 6862963501421172195358) (lf 2483200005) (lf 2483200005)) (node (lf 64324987297813) (lf 129753177489434) (lf 64324987297813) (lf 64324987297813)) (node (lf 67626206978075) (lf 909809593067274262) (lf 67626206978075) (lf 67626206978075)) (lf 3408153)) (node (node (lf 44531361898509) (lf 9298086847040151207976) (lf 44531361898509) (lf 44531361898509)) (node (lf 12685107373) (lf 1157554860163170378) (lf 12685107373) (lf 12685107373)) (node (lf 8121032777) (lf 137447141310490) (lf 8121032777) (lf 8121032777)) (lf 3375445)) (node (node (lf 32437673631771) (lf 7896134305132256542774) (lf 32437673631771) (lf 32437673631771)) (node (lf 126457663258823) (lf 1125974681821151240) (lf 126457663258823) (lf 126457663258823)) (node (lf 68727329169461) (lf 1126030756914511908) (lf 68727329169461) (lf 68727329169461)) (lf 8043483056850111528976)) (node (node (lf 22542605918217) (lf 88520216551438) (lf 22542605918217) (lf 22542605918217)) (node (lf 14027448465) (lf 675621310382129172) (lf 14027448465) (lf 14027448465)) (node (lf 68727732019261) (lf 130849266532420) (lf 68727732019261) (lf 68727732019261)) (lf 6862900449926877265948))) (node (node (node (lf 22541666230281) (lf 9297978755151535980574) (lf 22541666230281) (lf 22541666230281)) (node (lf 65424633258007) (lf 134151224066084) (lf 65424633258007) (lf 65424633258007)) (node (lf 6241869901) (lf 1071939182068645910) (lf 6241869901) (lf 6241869901)) (lf 3211559)) (node (node (lf 14094090388) (lf 9371927868729675431980) (lf 14094090388) (lf 14094090388)) (node (lf 12819325111) (lf 1157555961956515948) (lf 12819325111) (lf 12819325111)) (node (lf 139104396091565) (lf 134148203528228) (lf 139104396091565) (lf 139104396091565)) (lf 3539297)) (node (node (lf 51131384569883) (lf 8043735281518988918842) (lf 51131384569883) (lf 51131384569883)) (node (lf 50033081294923) (lf 891789696731217932) (lf 50033081294923) (lf 50033081294923)) (node (lf 69827109511223) (lf 1071967769371164710) (lf 69827109511223) (lf 69827109511223)) (lf 9371864802941729341456)) (node (node (lf 1417261) (lf 1125988426924900364) (lf 1417261) (lf 1417261)) (node (lf 46734814781461) (lf 81370840072212) (lf 46734814781461) (lf 46734814781461)) (node (lf 140204578889967) (lf 1098987168515031110) (lf 140204578889967) (lf 140204578889967)) (lf 6862963500321660567580))) (node (node (node (lf 1812062219) (lf 7896161313535881281566) (lf 1812062219) (lf 1812062219)) (node (lf 12416639157) (lf 17247535154) (lf 12416639157) (lf 12416639157)) (node (lf 6375989279) (lf 9076707893861119770646) (lf 6375989279) (lf 6375989279)) (lf 3326259)) (node (node (lf 117110136316053) (lf 7822320302841473335342) (lf 117110136316053) (lf 117110136316053)) (node (lf 1564857) (lf 5534662808028219293704) (lf 1564857) (lf 1564857)) (node (lf 132507192058031) (lf 129749620391972) (lf 132507192058031) (lf 132507192058031)) (lf 3449251)) (node (node (lf 86441664234464075638292494) (lf 9371873840927309676616) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 130305886871693) (lf 675618013994729486) (lf 130305886871693) (lf 130305886871693)) (node (lf 135805189939383) (lf 1071965570347876402) (lf 135805189939383) (lf 135805189939383)) (lf 7822131139562495524888)) (node (node (lf 61026049777679) (lf 88520618442772) (lf 61026049777679) (lf 61026049777679)) (node (lf 65426781003799) (lf 1062930883168059412) (lf 65426781003799) (lf 65426781003799)) (node (lf 3195139) (lf 9224471030620763357266) (lf 3195139) (lf 3195139)) (lf 7600896313666168111132))) (node (node (node (lf 112161729937549) (lf 6863008542915004121128) (lf 112161729937549) (lf 112161729937549)) (node (lf 12752224443) (lf 141303216980036) (lf 12752224443) (lf 12752224443)) (node (lf 893033) (lf 135247849357338) (lf 893033) (lf 893033)) (lf 3227975)) (node (node (lf 118209782161559) (lf 9150666020136072118318) (lf 118209782161559) (lf 118209782161559)) (node (lf 5704851525) (lf 891787497707962376) (lf 5704851525) (lf 5704851525)) (node (lf 111225898279994892218925104) (lf 1107996566926999588) (lf 111225898279994892218925104) (lf 111225898279994892218925104)) (lf 3539325)) (node (node (lf 29140078370853) (lf 9371909876321398472788) (lf 29140078370853) (lf 29140078370853)) (node (lf 131405532717199) (lf 78069889286158) (lf 131405532717199) (lf 131405532717199)) (node (lf 69827377979483) (lf 108858631045188) (lf 69827377979483) (lf 69827377979483)) (lf 8855337958876459368472)) (node (node (lf 16174686383) (lf 1157555956185153558) (lf 16174686383) (lf 16174686383)) (node (lf 5973401625) (lf 909808495569223700) (lf 5973401625) (lf 5973401625)) (lf 3178765) (lf 8043708243428550230044)))) (node (node (node (node (lf 1543577607) (lf 7379481342685233922078) (lf 1543577607) (lf 1543577607)) (node (lf 103366442524820) (lf 141303753916442) (lf 103366442524820) (lf 103366442524820)) (node (lf 67626072694859) (lf 1098960780235407382) (lf 67626072694859) (lf 67626072694859)) (lf 3244315)) (node (node (lf 82208726765350394861289480) (lf 9298122875837170237480) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 16980091061) (lf 141301337882706) (lf 16980091061) (lf 16980091061)) (node (lf 62129453998121) (lf 1098993765584617498) (lf 62129453998121) (lf 62129453998121)) (lf 3539285)) (node (node (lf 50029859659787) (lf 9150666024534118629430) (lf 50029859659787) (lf 50029859659787)) (node (lf 44535120453701) (lf 1107960283043528712) (lf 44535120453701) (lf 44535120453701)) (node (lf 139104933028053) (lf 111055640870950) (lf 139104933028053) (lf 139104933028053)) (lf 7379454313390888255504)) (node (node (lf 57727649128457) (lf 137449759055994) (lf 57727649128457) (lf 57727649128457)) (node (lf 1728595) (lf 7453160227091591118868) (lf 1728595) (lf 1728595)) (node (lf 114852675792889672658288700) (lf 1108015258624950340) (lf 114852675792889672658288700) (lf 114852675792889672658288700)) (lf 7895918118056491204636))) (node (node (node (lf 92919001391241) (lf 7822257243650597011486) (lf 92919001391241) (lf 92919001391241)) (node (lf 104465954168982) (lf 17247387686) (lf 104465954168982) (lf 104465954168982)) (node (lf 8389369941) (lf 945838390623371286) (lf 8389369941) (lf 8389369941)) (lf 3326247)) (node (node (lf 46732801155093) (lf 7600878309163263246382) (lf 46732801155093) (lf 46732801155093)) (node (lf 17114325175) (lf 1157562559026380908) (lf 17114325175) (lf 17114325175)) (node (lf 138554573168812) (lf 108856349179940) (lf 138554573168812) (lf 138554573168812)) (lf 3309935)) (node (node (lf 87971467526284) (lf 9371909862027747311674) (lf 87971467526284) (lf 87971467526284)) (node (lf 1486237360290619402) (lf 1125976880844144652) (lf 1486237360290619402) (lf 1486237360290619402)) (node (lf 1684415537855774774) (lf 130849266532390) (lf 1684415537855774774) (lf 1684415537855774774)) (lf 9372080975723843518480)) (node (node (lf 130304007577741) (lf 141296773939214) (lf 130304007577741) (lf 130304007577741)) (node (lf 102762974726248130400518164) (lf 1107966880112738324) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 1153061709118554302) (lf 9002956974950468698186) (lf 1153061709118554302) (lf 1153061709118554302)) (lf 6862972507520915324956))) (node (node (node (lf 5033385995) (lf 8855419026968287068190) (lf 5033385995) (lf 5033385995)) (node (lf 16711622837) (lf 10805379122) (lf 16711622837) (lf 16711622837)) (node (lf 761945) (lf 1107967979624923158) (lf 761945) (lf 761945)) (lf 3522871)) (node (node (lf 30238650343447) (lf 9371846805035894243374) (lf 30238650343447) (lf 30238650343447)) (node (lf 1548473) (lf 666607514057605128) (lf 1548473) (lf 1548473)) (node (lf 140203773452495) (lf 137447141310500) (lf 140203773452495) (lf 140203773452495)) (lf 3187075)) (node (node (lf 87971601760398) (lf 8855401035659521736776) (lf 87971601760398) (lf 87971601760398)) (node (lf 129756332400780) (lf 1098956382188814350) (lf 129756332400780) (lf 129756332400780)) (node (lf 9372063017957162926262) (lf 111057654333490) (lf 9372063017957162926262) (lf 9372063017957162926262)) (lf 6715371531134182948888)) (node (node (lf 1071961176731410574) (lf 1062938032678469652) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 135804250415315) (lf 891794094777991188) (lf 135804250415315) (lf 135804250415315)) (lf 3260675) (lf 8855274910680699322396))) (node (node (node (lf 43432789811215) (lf 9150404808059149271080) (lf 43432789811215) (lf 43432789811215)) (node (lf 16778756283) (lf 137449758998596) (lf 16778756283) (lf 16778756283)) (node (lf 958573) (lf 134148203528218) (lf 958573) (lf 958573)) (lf 3195211)) (node (node (lf 118209782210711) (lf 9372080992216517935150) (lf 118209782210711) (lf 118209782210711)) (node (lf 5704818693) (lf 1071931485487136776) (lf 5704818693) (lf 5704818693)) (node (lf 1153054011731607728) (lf 1098993765584617508) (lf 1153054011731607728) (lf 1153054011731607728)) (lf 3441023)) (node (node (lf 3557105701) (lf 9298140915524447191126) (lf 3557105701) (lf 3557105701)) (node (lf 1071971074416656526) (lf 909805195021025294) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 1702428837122097210) (lf 1126008766681628740) (lf 1702428837122097210) (lf 1702428837122097210)) (lf 7896161310237346398232)) (node (node (lf 11879653521) (lf 1157562553255018518) (lf 11879653521) (lf 11879653521)) (node (lf 8120901657) (lf 1071938082557460500) (lf 8120901657) (lf 8120901657)) (lf 3408145) (lf 8855401011470265925660))))) (node (node (node (node (node (lf 872488965) (lf 9371927859933582409756) (lf 872488965) (lf 872488965)) (node (lf 168229171806259) (lf 8657600538) (lf 168229171806259) (lf 168229171806259)) (node (lf 16711885013) (lf 82467935698966) (lf 16711885013) (lf 16711885013)) (lf 3178773)) (node (node (lf 81605370723245044522893318) (lf 7600959370658021179432) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 8389107771) (lf 1157555959406379078) (lf 8389107771) (lf 8389107771)) (node (lf 565285) (lf 108856349327386) (lf 565285) (lf 565285)) (lf 3391821)) (node (node (lf 84628054252200188107194376) (lf 7379535399074901999670) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 1468220762355195910) (lf 74771354501128) (lf 1468220762355195910) (lf 1468220762355195910)) (node (lf 16846348531) (lf 134148204068900) (lf 16846348531) (lf 16846348531)) (lf 7600743184681767469072)) (node (node (lf 3557072901) (lf 9298239996915272777818) (lf 3557072901) (lf 3557072901)) (node (lf 5436448785) (lf 7748524301755060109326) (lf 5436448785) (lf 5436448785)) (node (lf 9372081034555501002938) (lf 1126010965704917060) (lf 9372081034555501002938) (lf 9372081034555501002938)) (lf 9372026936926361485336))) (node (node (node (lf 4764852231) (lf 6862999530218191224862) (lf 4764852231) (lf 4764852231)) (node (lf 1098981675520925844) (lf 17247535140) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 138003407855819) (lf 945838390623125526) (lf 138003407855819) (lf 138003407855819)) (lf 3391773)) (node (node (lf 79724190736521) (lf 7527109346167288709164) (lf 79724190736521) (lf 79724190736521)) (node (lf 4228341791) (lf 1157562557281550418) (lf 4228341791) (lf 4228341791)) (node (lf 68727060930637) (lf 1126035154961088538) (lf 68727060930637) (lf 68727060930637)) (lf 3318163)) (node (node (lf 10404369013426501148682) (lf 8043681238323460374586) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 99135754527527676485877768) (lf 666609715228344332) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1135043461982863540) (lf 6979878950) (lf 1135043461982863540) (lf 1135043461982863540)) (lf 7895990169053459496976)) (node (node (lf 101166882300040) (lf 141296371826696) (lf 101166882300040) (lf 101166882300040)) (node (lf 14698586323) (lf 1098959680723697684) (lf 14698586323) (lf 14698586323)) (node (lf 1153060609204256956) (lf 909835983359918150) (lf 1153060609204256956) (lf 1153060609204256956)) (lf 9371657643955939688476))) (node (node (node (lf 109961364504713) (lf 9297996769550045495326) (lf 109961364504713) (lf 109961364504713)) (node (lf 3825655833) (lf 17247830054) (lf 3825655833) (lf 3825655833)) (node (lf 6376087631) (lf 1125982378402545686) (lf 6376087631) (lf 6376087631)) (lf 3326251)) (node (node (lf 10182981059645553156100) (lf 7600896323561772761134) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 516145) (lf 1157560360539963508) (lf 516145) (lf 516145)) (node (lf 69826572574767) (lf 134148203626532) (lf 69826572574767) (lf 69826572574767)) (lf 3539313)) (node (node (lf 34636696870935) (lf 9298239979323086733370) (lf 34636696870935) (lf 34636696870935)) (node (lf 1679437) (lf 666610812592488462) (lf 1679437) (lf 1679437)) (node (lf 136905775440087) (lf 115454224400434) (lf 136905775440087) (lf 136905775440087)) (lf 7895909108658213191704)) (node (node (lf 1062952877965025420) (lf 1157533965415399438) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 134154714497172) (lf 81370840088596) (lf 134154714497172) (lf 134154714497172)) (node (lf 1056889) (lf 9224444004624952574026) (lf 1056889) (lf 1056889)) (lf 8043591149838238384156))) (node (node (node (lf 42334217707533) (lf 9372080983420424912926) (lf 42334217707533) (lf 42334217707533)) (node (lf 67624059232283) (lf 141304022384690) (lf 67624059232283) (lf 67624059232283)) (node (lf 2105561) (lf 4563697690) (lf 2105561) (lf 2105561)) (lf 3473729)) (node (node (lf 10256777044238889312262) (lf 9371873826633658515502) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 1515681) (lf 9002677715489687502856) (lf 1515681) (lf 1515681)) (node (lf 1144046262788341934) (lf 1071965570347876388) (lf 1144046262788341934) (lf 1144046262788341934)) (lf 3342715)) (node (node (lf 270365) (lf 9372062994310682837068) (lf 270365) (lf 270365)) (node (lf 52232104501263) (lf 909805195020763150) (lf 52232104501263) (lf 52232104501263)) (node (lf 113643749955258445145505848) (lf 1108000964973576242) (lf 113643749955258445145505848) (lf 113643749955258445145505848)) (lf 7600878297068635340824)) (node (node (lf 3288702993) (lf 141297310908438) (lf 3288702993) (lf 3288702993)) (node (lf 135804116066455) (lf 1098959680724041748) (lf 135804116066455) (lf 135804116066455)) (lf 3350935) (lf 7822320292945868685340)))) (node (node (node (node (lf 1409392645) (lf 6715371534432717832222) (lf 1409392645) (lf 1409392645)) (node (lf 29140480991253) (lf 141301337702426) (lf 29140480991253) (lf 29140480991253)) (node (lf 16711884953) (lf 82466727821334) (lf 16711884953) (lf 16711884953)) (lf 3277079)) (node (node (lf 927837191354318991) (lf 9371846801737359360040) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 8389107757) (lf 1157540566511796298) (lf 8389107757) (lf 8389107757)) (node (lf 135255904018630) (lf 129749620391962) (lf 135255904018630) (lf 135255904018630)) (lf 3277139)) (node (node (lf 6789122479188201341064) (lf 9150422830154240180278) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 127008023060679) (lf 891787497708224520) (lf 127008023060679) (lf 127008023060679)) (node (lf 68727597867093) (lf 1108015258624950308) (lf 68727597867093) (lf 68727597867093)) (lf 6198808649475800924176)) (node (node (lf 1324087979945549830) (lf 9372063014101892137072) (lf 1324087979945549830) (lf 1324087979945549830)) (node (lf 14027448525) (lf 9002956941965119864846) (lf 14027448525) (lf 14027448525)) (node (lf 2072701) (lf 1108000964973576260) (lf 2072701) (lf 2072701)) (lf 6420178592157042720796))) (node (node (node (lf 1122313) (lf 7379517371482252951582) (lf 1122313) (lf 1122313)) (node (lf 34638307680279) (lf 10805379108) (lf 34638307680279) (lf 34638307680279)) (node (lf 16779010250) (lf 909809593067388950) (lf 16779010250) (lf 16779010250)) (lf 3359007)) (node (node (lf 1237141) (lf 8043699245025388494892) (lf 1237141) (lf 1237141)) (node (lf 4228243487) (lf 141303753916520) (lf 4228243487) (lf 4228243487)) (node (lf 7315497005) (lf 115454224154660) (lf 7315497005) (lf 7315497005)) (lf 3473761)) (node (node (lf 51129237069845) (lf 8043708259921224646714) (lf 51129237069845) (lf 51129237069845)) (node (lf 972891882211819656) (lf 76970377560076) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 1135043461982617780) (lf 137447141310502) (lf 1135043461982617780) (lf 1135043461982617780)) (lf 7822320286348798918672)) (node (node (lf 163830319906826) (lf 141296640262156) (lf 163830319906826) (lf 163830319906826)) (node (lf 1744981) (lf 891794094777729044) (lf 1744981) (lf 1744981)) (node (lf 115457138711704186634616894) (lf 9002956972751445442630) (lf 115457138711704186634616894) (lf 115457138711704186634616894)) (lf 7895963154052764991516))) (node (node (node (lf 1006739467) (lf 8855337962174994251806) (lf 1006739467) (lf 1006739467)) (node (lf 3825541145) (lf 141303753916454) (lf 3825541145) (lf 3825541145)) (node (lf 8523604055) (lf 909809595080851478) (lf 8523604055) (lf 8523604055)) (lf 3227955)) (node (node (lf 12147990677) (lf 9297996778346138517550) (lf 12147990677) (lf 12147990677)) (node (lf 1056817) (lf 630578721601978376) (lf 1056817) (lf 1056817)) (node (lf 1648386740299874350) (lf 111055641018404) (lf 1648386740299874350) (lf 1648386740299874350)) (lf 3375481)) (node (node (lf 52231030431771) (lf 9371864833728054919240) (lf 52231030431771) (lf 52231030431771)) (node (lf 100344827939109294114947084) (lf 9002677718788222386190) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 135805995245751) (lf 135247849619506) (lf 135805995245751) (lf 135805995245751)) (lf 6862900447727854010392)) (node (node (lf 3154436111) (lf 1107974028549603342) (lf 3154436111) (lf 3154436111)) (node (lf 52232641470535) (lf 909808493555761172) (lf 52232641470535) (lf 52232641470535)) (node (lf 2105593) (lf 1098993765584797778) (lf 2105593) (lf 2105593)) (lf 8043600157037493141532))) (node (node (node (lf 112711552966797) (lf 8855220874082240544808) (lf 112711552966797) (lf 112711552966797)) (node (lf 8254873651) (lf 10805379140) (lf 8254873651) (lf 8254873651)) (node (lf 140751985574048) (lf 6979616794) (lf 140751985574048) (lf 140751985574048)) (lf 3293509)) (node (node (lf 14429659287) (lf 9371909855430677545006) (lf 14429659287) (lf 14429659287)) (node (lf 2105505) (lf 74773770223624) (lf 2105505) (lf 2105505)) (node (lf 62129856946281) (lf 111057654333476) (lf 62129856946281) (lf 62129856946281)) (lf 3441021)) (node (node (lf 1319069) (lf 9372026966613175435342) (lf 1319069) (lf 1319069)) (node (lf 114912858300559) (lf 1098956382188896270) (lf 114912858300559) (lf 114912858300559)) (node (lf 1153058410315055288) (lf 1126035154961088562) (lf 1153058410315055288) (lf 1153058410315055288)) (lf 7600959361861928157208)) (node (node (lf 11879702701) (lf 1062938032812687382) (lf 11879702701) (lf 11879702701)) (node (lf 1777753) (lf 891794097059708948) (lf 1777753) (lf 1777753)) (lf 3514795) (lf 9298059818845317169180)))) (node (node (node (node (lf 4630683653) (lf 8043555122140730982430) (lf 4630683653) (lf 4630683653)) (node (lf 93091568025198314593337364) (lf 141303082745882) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 52232909905947) (lf 945838390623109142) (lf 52232909905947) (lf 52232909905947)) (lf 3424537)) (node (node (lf 44531361898505) (lf 7896161319033439420456) (lf 44531361898505) (lf 44531361898505)) (node (lf 16980091067) (lf 1157555959674814538) (lf 16980091067) (lf 16980091067)) (node (lf 7047028777) (lf 108858631045146) (lf 7047028777) (lf 7047028777)) (lf 3391829)) (node (node (lf 50029859676187) (lf 9150512902146787754038) (lf 50029859676187) (lf 50029859676187)) (node (lf 126458200129735) (lf 909801898499457032) (lf 126458200129735) (lf 126458200129735)) (node (lf 7852433461) (lf 1108019656671526948) (lf 7852433461) (lf 7852433461)) (lf 6862900443329807499280)) (node (node (lf 57727112241189) (lf 88520619204628) (lf 57727112241189) (lf 57727112241189)) (node (lf 14027432137) (lf 675621310516346900) (lf 14027432137) (lf 14027432137)) (node (lf 68727329366109) (lf 134148204068932) (lf 68727329366109) (lf 68727329366109)) (lf 7379409283991684235292))) (node (node (node (lf 40133852274697) (lf 7379535385880762466334) (lf 40133852274697) (lf 40133852274697)) (node (lf 65424633159703) (lf 141303619682340) (lf 65424633159703) (lf 65424633159703)) (node (lf 8389369947) (lf 1107967979624480790) (lf 8389369947) (lf 8389369947)) (lf 3227943)) (node (node (lf 1220629) (lf 9372026947921477763116) (lf 1220629) (lf 1220629)) (node (lf 12819325103) (lf 1157559260491448428) (lf 12819325103) (lf 12819325103)) (node (lf 132507057627309) (lf 135247849373732) (lf 132507057627309) (lf 132507057627309)) (lf 3211631)) (node (node (lf 85837127663781805736280084) (lf 8043744288718243676218) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1486237360290627659) (lf 76972793561100) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 66528440148023) (lf 1107996566926999590) (lf 66528440148023) (lf 66528440148023)) (lf 8855391997673941401616)) (node (node (lf 3020201997) (lf 1157507577135939598) (lf 3020201997) (lf 3020201997)) (node (lf 64327135158293) (lf 1062930883167944724) (lf 64327135158293) (lf 64327135158293)) (node (lf 140204578889919) (lf 1107994367903989830) (lf 140204578889919) (lf 140204578889919)) (lf 8043555121041219354652))) (node (node (node (lf 122891) (lf 8043735266125826129950) (lf 122891) (lf 122891)) (node (lf 12416639145) (lf 141300532297778) (lf 12416639145) (lf 12416639145)) (node (lf 8523603999) (lf 945838392099880982) (lf 8523603999) (lf 8523603999)) (lf 3391797)) (node (node (lf 954862087519273109) (lf 7896107279136445759534) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 1564849) (lf 639585916293333000) (lf 1564849) (lf 1564849)) (node (lf 140203907735759) (lf 130849266237476) (lf 140203907735759) (lf 140203907735759)) (lf 3473785)) (node (node (lf 86441664369572614550798358) (lf 7896161336625625464904) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 130306155323533) (lf 675618016410648590) (lf 130306155323533) (lf 130306155323533)) (node (lf 9372063017957968363734) (lf 1098987168514752562) (lf 9372063017957968363734) (lf 9372063017957968363734)) (lf 8043492068447412797464)) (node (node (lf 91277957943850287122137102) (lf 88520618557460) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 65426780905495) (lf 1071938082557018132) (lf 65426780905495) (lf 65426780905495)) (node (lf 3219847) (lf 1108019656671527016) (lf 3219847) (lf 3219847)) (lf 7822257242551085383708))) (node (node (node (lf 918828892453732493) (lf 7379517376979811090472) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 137451705696443) (lf 134151224066116) (lf 137451705696443) (lf 137451705696443)) (node (lf 958569) (lf 137447141048346) (lf 958569) (lf 958569)) (lf 3293511)) (node (node (lf 12282224791) (lf 9298239972726016966702) (lf 12282224791) (lf 12282224791)) (node (lf 4899512325) (lf 909801896485879816) (lf 4899512325) (lf 4899512325)) (node (lf 132507192107185) (lf 1126010965704917028) (lf 132507192107185) (lf 132507192107185)) (lf 3359103)) (node (node (lf 24741763391493) (lf 9298239993616737894484) (lf 24741763391493) (lf 24741763391493)) (node (lf 131405532684431) (lf 909805195020779534) (lf 131405532684431) (lf 131405532684431)) (node (lf 69827377979451) (lf 1062958370958917700) (lf 69827377979451) (lf 69827377979451)) (lf 9298059816646293913624)) (node (node (lf 11879686313) (lf 1157559254720086038) (lf 11879686313) (lf 11879686313)) (node (lf 5973385289) (lf 8781559987581718446100) (lf 5973385289) (lf 5973385289)) (lf 3244303) (lf 8855364982673246896156)))) (node (node (node (node (lf 2617319431) (lf 7895990176750040891422) (lf 2617319431) (lf 2617319431)) (node (lf 134153036562613) (lf 141304022384666) (lf 134153036562613) (lf 134153036562613)) (node (lf 50033349713947) (lf 1107967979624366102) (lf 50033349713947) (lf 50033349713947)) (lf 3277083)) (node (node (lf 82209907356971112272592904) (lf 9298239969427482083368) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 12684992669) (lf 1157554860700041298) (lf 12684992669) (lf 12684992669)) (node (lf 66527500509225) (lf 129749620686874) (lf 66527500509225) (lf 66527500509225)) (lf 3359063)) (node (node (lf 50031738740763) (lf 9372026953419035902006) (lf 50031738740763) (lf 50031738740763)) (node (lf 57729259987013) (lf 639588115316588556) (lf 57729259987013) (lf 57729259987013)) (node (lf 139104933028021) (lf 6979731494) (lf 139104933028021) (lf 139104933028021)) (lf 7600815242275805528080)) (node (node (lf 12349472937) (lf 1157502079175065608) (lf 12349472937) (lf 12349472937)) (node (lf 185823237144659) (lf 675621314945531924) (lf 185823237144659) (lf 185823237144659)) (node (lf 114852675792889672121417788) (lf 1108016358136594500) (lf 114852675792889672121417788) (lf 114852675792889672121417788)) (lf 8043492070646436053020))) (node (node (node (lf 110511187435657) (lf 7896044219945569435678) (lf 110511187435657) (lf 110511187435657)) (node (lf 135252682408119) (lf 17247535142) (lf 135252682408119) (lf 135252682408119)) (node (lf 6241820701) (lf 82470351962134) (lf 6241820701) (lf 6241820701)) (lf 3195179)) (node (node (lf 46731190509573) (lf 7896026214343152943150) (lf 46731190509573) (lf 46731190509573)) (node (lf 12819226783) (lf 1157559260625666158) (lf 12819226783) (lf 12819226783)) (node (lf 138554371571884) (lf 111055640870948) (lf 138554371571884) (lf 138554371571884)) (lf 3342703)) (node (node (lf 103364831715476) (lf 8855419042361449857082) (lf 103364831715476) (lf 103364831715476)) (node (lf 120410416455883) (lf 1098955282677383180) (lf 120410416455883) (lf 120410416455883)) (node (lf 136905775538391) (lf 134148204068902) (lf 136905775538391) (lf 136905775538391)) (lf 5829873772398985314328)) (node (node (lf 130304812884109) (lf 141296774037518) (lf 130304812884109) (lf 130304812884109)) (node (lf 134704738771155) (lf 1125981278890655764) (lf 134704738771155) (lf 134704738771155)) (node (lf 1153061708850118846) (lf 9076743951245441122378) (lf 1153061708850118846) (lf 1153061708850118846)) (lf 8043564128240474112028))) (node (node (node (lf 614411) (lf 9150566932148176764958) (lf 614411) (lf 614411)) (node (lf 16711622825) (lf 17247830066) (lf 16711622825) (lf 16711622825)) (node (lf 1056857) (lf 1125982378402840598) (lf 1056857) (lf 1056857)) (lf 3350935)) (node (node (lf 47830836387863) (lf 7896134300734210031662) (lf 47830836387863) (lf 47830836387863)) (node (lf 1548465) (lf 666607514191822856) (lf 1548465) (lf 1548465)) (node (lf 140203773452463) (lf 909835981346619428) (lf 140203773452463) (lf 140203773452463)) (lf 3219847)) (node (node (lf 104464343359638) (lf 9298239987019668127816) (lf 104464343359638) (lf 104464343359638)) (node (lf 1695823) (lf 78067876003854) (lf 1695823) (lf 1695823)) (node (lf 9372058511608756486326) (lf 1071967769371164722) (lf 9372058511608756486326) (lf 9372058511608756486326)) (lf 7895963151853741735960)) (node (node (lf 1071961176731410574) (lf 1157559254585868308) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 135804250415303) (lf 909808493555908628) (lf 135804250415303) (lf 135804250415303)) (lf 3285391) (lf 9150422815860589019164))) (node (node (node (lf 43433863553039) (lf 7379535391378320605224) (lf 43433863553039) (lf 43433863553039)) (node (lf 16778772667) (lf 141304022384708) (lf 16778772667) (lf 16778772667)) (node (lf 892997) (lf 4563812378) (lf 892997) (lf 892997)) (lf 3244363)) (node (node (lf 963870386419859607) (lf 7896026217641687826484) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 11953868503918762827780) (lf 1098953083654012936) (lf 11953868503918762827780) (lf 11953868503918762827780)) (node (lf 1153054011597390000) (lf 1108000964973576228) (lf 1153054011597390000) (lf 1153054011597390000)) (lf 3506559)) (node (node (lf 2751766533) (lf 9371927891819419615318) (lf 2751766533) (lf 2751766533)) (node (lf 1071971074416623758) (lf 945833992576860174) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 1702429936633724986) (lf 945866977925742660) (lf 1702429936633724986) (lf 1702429936633724986)) (lf 8855392002071987912728)) (node (node (lf 16174686377) (lf 17247272986) (lf 16174686377) (lf 16174686377)) (node (lf 14564384981) (lf 1107966880113295380) (lf 14564384981) (lf 14564384981)) (lf 3440913) (lf 9298122869240100470812))))))
set_option maxRecDepth 524288 in
private def p21095 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x268c18f89a69d4712644914a8f88462a3a750c1ed071a13d274fc291088615a42d086d11d3b1bb4375491f923e248e518848714e119be353866e8c3717c430d491f8b96173c49185d1123d13062e885cd08d60bb417181c106b6130274dc1191d3315e450f4e9785c60b6c28982789d2b016419c4e8b951a0d845624e8184de38922d9c9990b662a524ccc5d10b9a12ea2d9ce871d162a7c02f89991d0216ca742c3a30d1f001434786bb0bb93a062e885cd0b961394238842b0b0526662e885cd0b96104420e8abd09ca11c42c145df891213922d9cabd085216ca2edc48b063116ce2b989990ba2173c2e585c105c60b6c50b827b04e606cc4a28941127e24ac320864308a60e0c22085db0bbe1a3430f83a3024e14cc74282b31d0216ca749c1b31bda1a32748c26f12693a3e5548a7388f229ca745c5d10b9a3a3c24584bb150a3a2c05989f094c718f453183069d1f17442e584e49d1b108c4854e8b805629245308a1704da3a261188a569d0f29d4519c48714651ee62e5846e8f6b1ed414382830f711ed63da828f0fc13a162e383f3089e118a741c2db02c139b62318e6d07793a0637b86a885370a6c0b780cf027d39fe0f881a49cfb05bc09f4e7b8a0611ca73cc29304e939de283824089ff174427f4e698cc60b42425c4ef09992076425807f00fa2072425c84b00f6234a2aece6905a105760b6815c8ab7156c238855c9ceb09bc1034e738be21ad2738c5eb0da539be0b7806f028139b635586978dda1a5a358c5ef0d62118a735c6490d861bc2734c6610def1be437b4e67867e10aa306c6df0c193406680841f19ed195e37686569ccb10841d08e63824e1a3430ec6cb0c3928ee5138a2505e107de0fb8299038128e651c8a3b05e1196636a86589c73141c239421f8532087a087c171021d175e2eb8e38957f2afc3064e618c3e397e35d86429c030ce470081b09cbb19fc3464e5b8c421b9635386e48ceb394433a4e59891611ca72bc2911c8939560438e538c6e394636585f69c9f12242394e4d8b6a12242af4e4b89163412724c5f70bb618dc0c64e478b8616ca722c5c508860b4409d86630dda189a721c5c909e6390616886c10d86199a71fc003024e187c2ef8681067938f634686e18d961b8234fc6f90d3d1a2637c86889c7738047024e398c7e06ba71bce070c7d221631c860f8d76183a441c2ef05b610b4059815e90ff17442e7888510fe12644414e358d4e19da719c33d1c0206ca718c057039e06ca70dc00f15120014323ce0b0c39179e2f38646954711dc5514df98c8a2b1e00285e18bc6178255bc33d1c0237ca550cdf906092a762f3863c94db18f41848a638bce19e2289c5cd0b960b8c16d85130a0e389a52bce1b0321144e16d85130ba217342e582e314ae2a8252dca1308ea285a52bc2db0b9a172c1718ab706be295c16d82e9047e144c2e885cd0822298c2138371067e12ec718802d14da2a9454e85d70ce60c1452d8aae953b173c2e6868b07420ebc53d83b3158e140c2924a6d805a17442e685cb046638cc2eb864d040e098c2c2847109ce07240c8863b0bc619dc184830507a229b454e4e33805a18d4339818f06120c141e8891d153938c654284751505298e16d85cd0b960b8c531842a94b70c7c53d491d8ba2173c24e849f1239295e2e685cb05c60b6c52b8a5b14c7142c7134a5794ca144c7188a63073a104452b842a9c6317442e685cb05c60b6c550caa109c9295e1af837506e226fc52b80251c570f44714c309074637ae3398abf8dbe1a2a531c5cd0b96298a55bc2750b1119fe365867e8a2717342e5851314c737d42c44a37890e28da36ec233040d144e2898e290a06298c23b8a5e8c0f1b7430345138b9a172c17182db0a262a862388e2694db0c7c5364a898256049248fc491123d26b611983d11c49246e288850f122f081471183a08d231a9c34849158d761a3a289ce1f08560ba416d8e290a06141c11f8513154a2a845518233122e24542b18a9c922f17442e6833f097637aa48ac5d10b9e172c491891d098a245a289c2db05d208fc21584110ba21734715851314362afc4d68ab709760cfc48a8e31123309b47124915958e17442e5846707d22a241e889191236131448a4e3187960c624d6c4751559144e2158e2b05b60ba411f84110a26177c321847708fa120c53a89ad155138be016818e935b17442e684bb097a0d540da8a09135a0144716c1d1035d144e2e785cd0ca21a3c1018513074138ae1198ac7090629ea714c5cd0b962482713c2750b0938961d182071c471a4435386529c4300940ea81909c3f17342e5850b124337d42c245158256003c06345138a2614544904e1d831e386e31a85d70c9a081a70ccde10c99385e012802d138d385611889f89c27084410245f58dba17d21e0c5cf0b9a0f042924e118d761942707c33b1c1b001433f8e0b8d961762704c0a70119381e6f0818c8a7314e447d4e0580be0cea701cdff067938063228dff8d4e1a0a515ca2b032e2a4a6fec05d067937ee19e83091bf337bc33e4df7952a11fc5354df585b60b8c13a4df380b606ca6f8c645036537be36f86729bdb1b2c3204deb88fa2a7a6f4c029005a27a26f3c1d11bbe37960c88de38c7e378636f863493eb07444fa4ddf80b607440d94ddd83a22aaa6edc02d0321376617682e9033d) (ReplayFast.packedGroup 6 0x44407580d513ee25e41fc80430492247c12085010a49010e17782e908ce044407589f705b6172c2e785d1131e17042b285310482247c07b8505078100f6368809d0b96173c2e8898f0b8211ac17782ed01ea260c1f980430e7602b41e28109007a228412889af13b6159c09581548087172c2e785d1131e03d44c183f301de240c35586310b9a26442218167013a170409f80ed058a094412488a1123e010c078810910ca11442318159012e02544cf40ed8da2172c2e880ef1206173c4c780f513060fcc09f86630b9a264414881670b820b8c16d82d101da03ac2b28537123e03c443282a71d8503b636882e90b96173c2e8898f07e6170417180ed044214342b2404385de0ba42338113005e172c2e785d1131e0fcc35585fd0b9a264422181670b82010c4b0838b08c6028c22880791d06219209fc5d10b960ba417181e91142087408489a481eb172c2e886630b9a26441488167013a173c4c785c108d60bbc17680f301ea219448f824905560b4409f8109015a1cec0f489a5114104fe2e585d101de240c3188167013a173c4c7846b08ce0bbc17682e9022604fc39d80a9078a01e44ed89af0256054a09fc09d0ba2172c0f481e7114207dc45b40ef8c2a172c2e885cf131e04fc3c3819d07e60fe44c1897908ce0bbc17480ef019a04420cec5cb0ba2173c4c78615027e1e1c12685cd1322144436885c108ce0bbc1748565033a02dc0768110878b00f401f888e82ab1aac31885cd0b9617444c8844302ce02742e7898f0b8211ac17782ed0a6e247c078886508a2118c0aa8079012a02a439d40ed8b96173c2e880ed131d06762e585cf0ba2263c2e689910a22185409f87870412067475689de81db03bc07689830a6e247a0cec5cd0b9617444c885cf131e144410480af13ee0334297413f849a059c1fe80b9020504e608b8e9881f30ba4171821c81ef172c2e785d1131e119c4fc83eb12cd032636a8616813f1994168409d8ba2172c2e7898f013a027c43280f701f2247c4c1855b0a6e28745278a650a263a5c56482711291027e2e685cb0ba22644171809d05de02bc09f880b052203243c3809f0a1a03642e7898f04a60ff40b485c105da0ba416d81390bd2185433186d1020a15a42b2802f0a62069411f88a1123e06744d341398b9a172c2e8899105c6027417780af027e202c148844301921e1c04f850d016605a403085c10c4e1bac09c859d022e15cc2168988813f17342e585d11322173c4c7846705de0ba417180af016608841e2813f120625e43e4851113bd0276064809d0b9617443c385d10b960bbc17482db02be219406e823d123d027604e89e50ba2172c04f89b70bc623e44fa837709d1178e4f2809f136e172c2e882ed05b6076c1bb848b09c9027e2e885cb05da0b6c03c809e813b27942e885cb05da0b6c04e89b7013f0764369409d93ca27a46f480c9013a072432e80790b96173c2e8898f01921e1c12983fd02d2018401780a7020a1cec02280470c2e064c18d85eb031a17fc31d809f0bc60e1433b8304813b172c2e880c911f2197403c85cb0b9e17444c780c90f0e094c1fe816900c200bc05381050e76185c0f285eb0bfe0272369c1cf11f11a6e0b48107014a186630b86d50bfd05460b486d30db217ac2f785ff0cca186405082d102a2040a32ec46b08ce0bb417481a5065e22c211dc5ef0d350326064899a81d717342e585d11322173c4c7850f0a2225e406a8902819303642e885cb0b9a26442e7898f0b8203ac06480ef01da02cc432880b1306247c2ad83f30a6e09241558a1d154a299408b8115123625242b28e970db608ec2f8865c8df309ec4a4465b8df2196a761c2751291032617782e3019204fa4cdc06105de0ba42338111016e17342e585d11322173c4c785c105b602c406680cb0192057c4bc89030a5e202c432843d0a1e0a2c4cd89a3143618b408b85ef13121bcc21685730b393b06250835c9d7f1acc30c4ddd9bba291a75eca7503a228fa75dca8315260d8455549a785560b424d1c2910275253e4a789a314d20c8c538488f8ba2172c4478499134d223e2e885cb111e258275cc5d10b9a12f2300c62f0d5117b62f686008c5f1be43174eb7884210745064eb58a7a3ace32686c98dbe1b22758c5cf0b9a172c28085570ab2149c1e5822904120e7c71182029333173c2e5899893e327c453082e905b6090455c8e8f846a247a4d8c5cf0b9612342ac499987ce155a4b2c6391c22080a068c735133226c40688e8e929f268c192894e81a317442e685cb01a225944c84eaf883a3a0270ac4211d01269e24f88a0934b0bb417481a6911f126c44749698b9a172c2e789930ba2264423584670662258c24c8037134d259e29b898292cb12ac45c40d18ba2172c068494f86422a0a458c5d10b9e172c4c787871142258424f803b134d22465328e15149d1fce23584670659034625384b1116d033e2e785cd01a2033c29746058be2181239ac999136226642e585cf12ce17344b485d112ca0bbc17682e905c622c42548aa90932126c4a78891034e010439a89a50fe601d40a04ead8b9e173423385270a5e14141e14eab88d60bbc176804101593aa6119891e9d4f161455946c18bda1b02752c2ed05c607024d8c2ed05c6070a4d2c129036a12a403180771361268e4d189a48f9302f405d87c89347)) (q (ReplayFast.packedGroup 6 0x11ac1f98359085e17342358467065a06a41a584ab07f22a4c5408a9514d60c7c45284b112510fe61fc84ac8957173439a892d0aea24aa1fcc5d10b9e0fe4211893f1282249c255849915510d2e233846b065a2a6c5598a8d157a29fc1a4831f124906a621781a9099209cc5068a1714120d241a587348993119c235832d15362acc5468abd14fe0d2418f88ac87e706d40e485d10b9613a41af80f107e637dc256c05f078a06c432286a70d06109619e842307f3285c1a48a0887e72a6c55e83c5069229fa1e2c05f1c010f062e5806f11e615e446843a78b9a2b141288396874b074c7434397919215d4467434b914e15ec45743319c7606c204bc333085e381419c8279012e027626584c9006d025e2e8809d098a232c3e0857b012d09e650c84231589094650c82731589092603e807f10410906235819d09160dea110c8d312aa131c4a941dd828a008c0e2c087000a382c2fb419d8ba2172c17682db03b213a20aac1670176093c08341538a3211ca0a8c5c903d6127427a413f899a0ce46ff86bc8277230c29c88ec82730e5c23741238b9213ca07cc2910b3d03be231860102b1034e10882151799034600286470245033e531818e80df17342e585cf132600dc037849b1bb2228a037c06f155a121451840cd85de3a0a065c6b30c0502860f6838d014101be2e585cd0196241403780f8819701bc1048eac80df17342e5806f019e173c4c9803708d6119c1968ea312c501be75280d1016e14342e685cb0b9e264c01b82ef05b60184036806f0e7a20340f6838d016202bc0af886702a61404066897b0a520fe4065878904a603ba066c0af0162054c2988037071a07b405b85cd0b96173c4c985c101a603344828789049a0a241fe81510ac903be34d802f12d1033e286803d016e01842e685cb0b820bbc17182db019e02c4057815f1d7204e445c87bb0522059c221813b0c5a17bc379859d0ae609e421680ee82730b6c177815f006e17342e581390952203443381530a0204fa0a9c5cd0b96173c4c9846705d20b6c1f58241130a247c29b80e313f104fe2e685cb05b60bbc0af80370952219c2e7848d0ab2155c11483cb02a604fc0dc8a2c82a706e4511413f827e06e44ff413f822e045471241398b9e17344f88a61153e14042468138826f110c4d181370b4104e675883af0a4904de37986b30c59044e2808472821317442e6848b097a042201ecdf5007904265258a4709de2922075c0eb100e1f8c08f87a681d703ac42481171289010e50c84ef142500f62e785cd007a010c2168505074e1492021c5cd0b96140c2c2403d807a17342e585030b0d00f617182ef0282172c23582ed05b604240788945008602a4741872b1092045c4d589b900ca01f403d8735126602740ee83710079010e02180f786e60d12078c0f104e603da084c5cd0b96203440387e30af203c407bc26d14cd03d62f8863281e3287c1378a0281df17342e588b9103222d409c88aa81db390427a40eb82320454431409d8b9602743e140d584e606c204ec5cd0b9623f44798e9b11a1025e08c8a1e812b09cc4684069948e2abc1198a5e806f17442e582ef05c6027401b8141101500de01b809d008711ac1ad80d0807f0ba416d823c806f0ccc01b80d90ba217342e582ef05d20b6c0af8865007e262408b80690f0e037448f8043143e39dc2c140438b9a172c2e8899105c60b6c02140698b96174416d803701b20bbc0af88650896045c2e689910522110c0b3846705d20b8c08880b7026e18942f986a5084a010e2b985790df100fe01b80d90b9a172c2e889910522110c0b3809d0b8211ac23382ef05d200fc0218787022202dc07581370c5a03442f786f31d821682021c03f0b96174416d803701b20bbc0af88650b9a26442e7898f08ce037c06e8983123e010c0348979074a10b41f5854f0b0901a612983fd0522110c0b385c105d20b6c28780bb026e189c0348240808700dc2e585d105b60364177815f10ca037406f85cf131e0ff401f84110b9a2644148844302ce098c02189790a1e02ec09b8629140617ac71286990775010e2e585d105b600dc06c82ef02be219423380df01ba260c48f83a507d61554021403f8b96174416d803701b20bbc0af8865022a25240a485cd13220a4422185cf131e170423382e304f215cc21380b5016e00fc4bc80d3019a240c3c38511049a0ff406f859d13061bac1f580698bd214c43688564807f17342e585d113220a442218167013a173c4c785c108d60bbc176850f07f2167437586ef0de617a42f585ef0c2a1aac34c862d08c60ef44d1834b0e6a0cfc4b7838507021cec4b080ad1d5600fc01788a10f0e094408340438a9e11ca01ec46b06b500de2e885cb0b9a26442e7898f052200dc2f486eb0886170401e84a10b42143c4bc859f0ae61434313816708ce0b8c16d83c9016e09dc09b8273129100f604e846b06ba17442e585cd1322173c4c782e905c600f428685111206010c05b82208087172c2e885cd132200dc2f487350c4e110c0b3809d05da0b8c4d18069038a22da01ec5cd0b9617444c88735052200dc2f486eb0886170425685a0806f172c2e88167013a173c4c7846b08ce0bbc1768615007a1e1c1fe8253020a00bc056873b006e0cc44b0403d8b96174407789030da2173c4c785cd08ce0bbc17482db007a) (q (ReplayFast.packedGroup 6 0x2abc2d58513156506a611f813a834b2a0c1b48aaa815711c42e685cb05c60b6c71382e305b609dc02180ab09120e9403c82ed03be11ac1bf80f1085a231c1a2830e833b173c0d240ab891e0b6c174823f08ce0fa4021807908e217342e582ed03b209040ce8df50b0a06a41a580ab039e04ec07e826f14c906a62e584710b9a37d42c282db05d208fc23383e90b9e172c078842d127a24e448481a90a6a2b221a5ca8d07ca2b22055c5c1149d025652083691495010603c85d10b9e172c177846b05da237c47588ef11da207c262807d15561c9c04a84990156010446b430f87f20c3c54341a5834a0d2c438849910d1170652083d1148916ce0e78a4689eb0b6c171827a87f30d941b48a8087cb0f44553430f86c62a5a084c48d05b60ba411f848b061e0f941d384f507f204222c3ceb7151e283a2adc5d10b9a00dc4c38577127d08862e885cb044106a62e685cb035201bc49e85751275156636586b88aab383419e452f8a5e28822a7c5ab0afd14e60288a888a5f121c51f452980ba143e211833c835317342e581a9126d06962e885cf034913d65298ab309560fe2279c19109c300142f0863a8957299c11889fc884b09c47444279805a09e21f9c5ab0d961ae426740438b9611c42e6892100850eae2e584710b9a24821d3c4ab13ca224411a8a3c812b17442e780948697126c24e88da834b23d4437849f11b104261d38aae812b23b4436849b11d5010e0d280950086042417682db03b60b8c13d85cf0b9a172c078834b119e23442ba88c9085a0eac059803f0ab50d2e0d2809508f23af2084c48d05da0b6c0ed82e304f6287c5628a5306962a3401680f10ba2173c46688cb1bbe126c71b404385da0b6c0d281db05c609ec02185cb091e04244e989cd07e626e2084c373068a220c048409585c60b6c13d81a50ba2173c2e582ed03b602542468ab31556284c6ee8a47150609cc6f98425005a2344465863f0452131436f855b0ce6042204ac2ed05b606940ed82e304f62acc2e58aab1426377455785ab0129132618484a7800a19cc36f85d481fb0b6c174823f0ba217342e588d1119e232c45d857511920cfc25d88c5094e03f2258c5d10b9e172c46388d1119a232c45d8535098a2b021f9c273137a27440e885ab11a1069602181a507e50fe62e885cf07f22474488849b122512b623c8a7e884b2acc5418a13005a09cc6f28df2834b0dd41a282db09120ba411f82e304ee17442e584e90392122c23885cf0b9a10b40788425034a12b45008a3d1be61904365864f040a11dc1048527149906962e885cf05da0ba4486890f0936126443a8907034a220c020808a895b122405984ab912208cc11b89e6884b291c541806914be00b452b43f3891612244e589bd138e385c1f943f98ba2173c43d887d093221da1f9c9bd13a2274c2e885cf05d20b8c16d8277137e08fc119826f121a243c48f849b093214cc06743c58b56133a09dc5cf0b9604ea1e0c5d10b9e238c470849911a50e9e55589ed14be16ac747439788ea2ae209dc13b072e14d429988be872f172c2e7813b123e14dc47743598dbe1ada19ac90d121e126c43a427994da06420d4c97d0aee25fa084c3cb061103f65248ab904662982037c57b0af201ba04bc47514e5010e084842f05c60b6c13d85cd0352010c54d8a0d04e6025c1cb83c0812f0bb416d81da808706a417182db04f617442e682ed00be025c07e81a9085e0b8c16d827b0ba20bb4021848d03b60f041d385ab15722abc50e84ef04e60fe2021c0fd035210bc17182db04f611ac1bc804307e609e423a8eba84f32ad41b08a84808709441398a1714160d84021827881fb017c0d482e305b609ec2e885cd05da03f455e8097897612f41a38e6f036a06bc32286a70d06076c04b40fd83522b1417182db04f6174417680fd1566076c27788ca81fb06a45628a1f085e17442e782ef05da0b6c19a848d1566076c56484ef11e200dc47a811f0a6614d441188eb118203f40af4335958a11ac1bc8e8b04f213bc559427980be17442e684cd027e25b435b84b10bad06a6244848b03522a6c5068a4315322a04139805b005a06cc31f86df0c6a06441198a58835317442e6805f035209e425d84bd068e06d40d786450d4e1a0c7028423142611e45044279885e06a402f84c305c60b6c13d85d10b9a09e40d986450d4e1a0c52d842311922adc702893f128613841a384a70b6509e61398a5a8353017c24584890ba217345298a8d159200b40d484bd036a06bc31f86df0c6a06441198a6683532acc23a8abc8213072417182db04f617442e681a904f2017c08484bb097a0d1c73781b5012e1a0c353864501e206c213cca9703a2290a084c1a9085e0b8c16d827b0ba211ac19a8359078a09e40e8809d07e60de40848a0107f3108c49f42798ba2173455a8279115224fc254894287e717342e5892f126615d449843c584a209cc0e88a00866b017c0d481c9085e0b8c16d827b036a0d6407881b10c8a1a9c3418335012e39bc255433580be10942e885cd0b960cd44a2893f1286132c2538ab486b306a41a5cac503a2294a0d4c1c905c60b6c13d85d10b9a172c235846705da0ba424584e906be06a425d84bd068e06d4196819f06962a6c5068a93148628ac139887e869703c41e241a9839217442e584e906be122c17182db04f6) (ReplayFast.packedGroup 6 0x16ee01f85d10b96139a165c16b0b7616cc2f680c901460b2c08346bb9382270c23746b9894e0c120f9c1f30159190613686408d6f27b44f582f08d6b167474e8e688d6737e40d846af846a081a356c15f012107be14c81ef05e11aae24583148d5308cc10146a7873213fa352ce710ad11a86014818e8cbf0f5411b865e8cab0f44318455d883e2462257c55d0b61129632a868484a309b412844a380be129425184af099a06bc2f386be8d33384407d46878d0e00340048bac8d0f2bcc00b8adc852f16342c182970ac51a0e12c84aa848b06c4120c2410409090e12282d5048519ee13686dc8cef005c5d5467388220d1c70246178392185a336c015178119ae2c5856305a613a2334c33d0ccf39741d046658b5214f2305c41f0c15010e02186448cc71a3c1cf44a580be1292330c47519a5197e01480e88cbb08dc0148190894b0ce409f8685094a19562f381ae8ca3074c0d746498d16191e30680e88c8308cc128463d86be050c0484635839e00940c846339bca06ba318c02d060d18b61088202893f14ec24f818e8c53073c0d7462780362b1a312cac70ca6080a311c02b060d185623a86148c432ba40068c108c3f0f441ea8c128c2f16a42754615890211fc6694613867a18461e5835f0631182e19e8e5d0c01180e02f86028c131ac437f40cd819a0c1a2fec0270bf9180e20f826d067a081c2f486848c03107c1d145fd86c60c222fdc4f10bf31b042dd413782ce04da2fbc5c51d3d17ce0b38e448be3059c72b415587f6055207cc5c501f117be0b389a28ad3171c2b445678b8e159a2d7c5c30b5d16c62e185b08b5b170c2d645658b8e15922cdc5c50b3502960b580a4820f05a4083410382d2040a082c169020916762e2859c8b4317142d045998b8a16622cfc5c50b3d13c62e484f08bd71acc33d456f8cbe15ba2f4c65f0ca9179632f86228bc7197c30945e18d4e18822eec6a70c211766353860a8baf1b0c32445d58daa1a822e9c6d50d31170637686868b7f1aec30f45bd8d761822231c6b508c516ee35784628b671ab423145a78d56118a2d2c6a908c50b4633482d08ae3199c16840058ba600122b7c5e500090e262ea800482af05940ab40a382d6028a0acc16502b105461c48150814305ac050456d8b923a8212dc03f1331087e12d821e815b05cc05640a982e602a209ec16f027905060b7814082bf05b40af44fd8ba213f227dc5d109f504460b881108ac717342d345358b9e15c2274c5cb0b7d12c62e7856e8957173c2b6416182da05821fcc5cb0b790f962e585ba875717342d243a5853e39ba19ac207048206c2186c2d108c639cc33542ef8cc20b4213dc2d10cda19aa128c2070366090672f865083bb122c1bb831880eb029c03a41d988f211ec0d2c47519a9067602a81dc819f00b4067413b8a1611ca084c0271bf503f62bf86e50d0503ee2ee8004819b37bc326409588420e82040c65f0bf5010e35385f8808310841d1403f85da0ba417182db008601e401f848b091a077c020823f074e0eac1d2827501e222ea01fc0cd0326010c03c846b05da0b8c16d81d9075609dc02080fb007e0dfc1d280fd012a0094040818c81fb17342e588c711ce239445e85770956294a07dc3ab00820b8c16d8277091203ec07880fc808302cc02040fd85b60ba411f85cf08ce0e9c1f6891f121214cc48740cd8082010c03c82ed05d20b6c0ec80fd075604ec245848d02120e94066413b85c60b6c13b804302760e94235807906fe0bb40ec80f1034a231a09dc2ed05b6010c03c81d90ba2172c174848909d203ec52385b3150601a411f835f04f20f2c09d40818c6a1b7c31f8081151a0da4562408185c60b6c13d82ef00f23a0c040825104e60da45054081874a0bb416d807903b2206c04081b281fb0bb416d804300f2076417482e3066a03ec1d2819d01fa0c342468a4f047e2994289827707ca2b2207ec2ed05b6010c03c81d9066a03ec1d287f3033903ee17682db008601e40ec85d10b9612242748241149e29946fa80fb039e2b2413780fc866b14c416d82e9047e010423885d10b9e17342e582e301660e9c13a858501e20cd21cbc5d900090d2e2b1853a861f2abc23c8a7a81f7010423885cd0b96109c2c140ab8d761b8a020c04300f217442e682ed05b602ac245848d03be01041e583a501f6064c187813b149e2abc0128057031a18d436f863f035e06d425e8396861f02ac24681a985d20b6c11f40fb808602ac24583a5008201e416d82ed03be123417480fb061e0d2c0d48513159208fc6fa8a6507cb09bc25841a981561234021807905b60bb424581df00820e941e582e903510d2e2e785cb148e293c1fc83e506950fe62e885cf10d6238c24d88e087cb17442e78533098a23d21a5c03711f6126c439430f81f6010c055848b074a01041e5807905b60bb40ef848d08e217342e5835f061a06745238aaf004a04ec11481910c7a18d432f86df0d7e18fc2678e310b56098c75340fb808602ac24583a500820f2c03c82db05da077c24682e903522b02066c1a9155d0106021807901560b6c176848b03be123423885cd0b96119c17183a5019a010418883eb01f609d42c280f109610106021848b074a01e416d82ed03be0104021807905b60bb424581df0b960e9447785cf11da1744475848d061a235c24c8a471556)))) (q (q (ReplayFast.packedGroup 6 0x1d3a162c2c7058a0b2420d841502da058c0b7846d05d60ff435886d90d8a13fc2b2859109e2210c08b87dc84d715cc16c846707f2130c1f2853105c20eac0b9816d02c611b4175817109fe208c13588410e52250c3b68941127e1714148825307fa07b41c686c70c0a186c13d814b028e207e050812b020509ae0b9816d02c6099c1358609022a217c430871b103e2172411c17302c605bc0b887db100a200c38a87491002099c135881f8b8a094c1fe81ed071a09ec363c6db0d8e15942c884f0902f200c08a885e8eaf045422188608c1305b40b781710eae04543a443378b8e094c1fe83370acd119e1708573075605cc0b6816f08da0bac075880d0aea1ca4233860903da2062304c16f0fb60b842b983ab1286110c148816d1082115c15985c302c611b4175860904f61c047238531102e206627f893e902f058c0b8876d02e61ca423482e7071a0c341fe84b1128118260b6884108ae0acc0b8876d02e61ca42e1846905ce058c12382530496242c4a08901098e24fc1c684b10d5614c42a589351c8e24dc1f88608898f11b417584fe88cf0b842b983ab02da05bc075880d0aea11b417584c309f624fc2638467102b0bac16c81da8bdb028c2f68570901b05b40b7857b0aee12922bac16d02de15d4235c46b108d143e0e8864081fb017413884230a1e16ac07e43058f9200b433c8304901710441a241df8582137c0ef4807900e2eec1da8cd8900f0ecc1db8bac8c53015c31447f383a61332355c25d0a4214d22edc0550add10062ed84010d551f8e02d856e8f9300b42b7460b80ba182a3e1c36d06890e4618b839106311f0614c821c8087010c0d947bb8082108473147a786860e3c1a2478d8a06168c2c544d389a60e4c27e45bd81f616f470880c7023208123c4c3b507411e1e1d08e3d0af9177e2da85de8e8f121c51a474182e605b439ec37301151cee502847f14291cd6064809e8e570a442ce47278d32081a37cc1ed071a048a376c25307fa041430cc61901451bae03d82af02b110ee1c3843b0b65095e12b8e7e8dcb094c2b246e3885a0d0a36fc37306811b561ba83408b1b0f4c1cf4161858605822c0c58107c913962c4858d0a06158a15ec2bd07c907d627284eb03ea13fa18ac31508020c62334c41d0cd11b2e034859c8d87354c1908d488d7f10741d14401880204e235dc36506791ad6211857e85e3123417845d18d260e7a2e7c0570add17361c984db03ea13f22e5c4bf097a0e6427e45bb81d20c242c3c5e30cf10ffe1ff827e8ab711e45da4537884e0d0a297cde11bde00b43188537031d144e11884e1031d0a7e053807500e60a7c73e45118a961a0a27ac4030961118622e845f08c215dc15486b484bf097c29a424d849a14442b2446f9cf6158a178c3e706310b4e28d847283df141c7274037806e07ba09cc037027109fe01b846e84fb00dc178422584fa0b4c13f4223844a0b7411144c582160e9a260c027060912b6208835f0689129619c886088d7045c3f04467919e23442ba88c8885f0acc2d844298f3a03743a343eb8f26037c3a043c18f1a205c08c8814874f029c023437d846200a452b40cf84e606ca04bc3d7046e033a01bc037012e2aa423f8a7086f308c410143399286045440243379ce216ca187c14303920242021c043010d0ba641f882d01c21d3a171c57510910b6e1b1802715423a5213bc50707d5025e01b809684b7065c0c64037806e248a01ec05f1c6500de12d8277006e017c01e81c90ba217342e58477097a12ec0da8347035e19146ff8e050822107c2c18503143501be02f806e806f00dc2564277806e12b412d8e1f154600f40e485d10b9a172c2818eb90976160c0da83470822381402f84a484b71b2c23c8a6a80df129419c40378ae61b2c21784f5006e01bc2ad849104ed01be2e885cf0b9a01bc2ba89470922252a01bc57309ea1b2c217825b006d09de2e785cd131615dc4a0425b8922173c2e5898d00de253211ec145010d06a61b9822081e3065c350403d8d9600f204ec1d5004a063201ec03d0a2614ba01ec03d14fe11e4559403d8b7600f453a85bb146501a674e85a6807b01a401e830e80db380c32240698a6216ac0d4891f074e02cc2b982e305b609dc2e5842901e2161c4a2403d85d200f404e89b105b6096c11e403f80be0ce201ec03f007a01b201fc03d098a0cdc280803f00d229ea19bc03d14f101b62428a26807f140c280803f14fd01a651f82e905b608fc7548a54807f16ac53d403d807a120c51b403d8ba2173425e84bb013a16ec01f846b08ce0b6c2828501007a0d6c0368069015e0fac0af831901120df2034c2e905c60874756403d8b9a174425d83550a02140c26284bd036a027423c806908f2297c23c8ab30d8626cc2d5803c85db0d7c19b409d8d7e1b2c233846b065a16ec1bc84c5013a13041b083c114e2121c17644c195262a0418f8a6a8783119c235832d0b761b2c1bc84c5013a253c1e084c108ce11ac19685bb0d960de4262809d03a61b5435d831f13951b56233846b065a16ec3658379098a02744a781d3138e130670484c0898b16ec74342ed85da0ba417182db146228ec18f8a2884430d541a0409d8ba2172c110809d11b2131446e46d380a606ba35fc6bf15051b2e17185d10b9a12f417684bb06aa0702361c05304de0cd235fc47914d1) (ReplayFast.packedGroup 6 0x1d0c26c82490f961f6406e83f501dd040e1fe8102828f05bc170843708661f843eb813382a6158a081c17302de1c441c681ed0b9211a40b1846d0d62169423186c50d121814091836b01461264180802f065e1f42018c17302de032408b8711023a0b2404d816d058e0acc0a58147055e0aac07587bd0f96119c26c87dd0e860e343768031006a00cc563863b0316205452885b5047d0326064846d05d6040c40c413188ae10ba081c17101921db40e3894107fa094c11c816f0fb605cc394816d10820b9c0b182eb03da0e3408180a1025a04c434d802f006a069c440410382e21db40b9872902da21040a58147055e0aac37688c9121600bc01a8257110102860a4838d03da0c34168812f0266032c75f80a1028a040a0a4c1ed029e05340a482d101963afc40f41c7847203240b8876d02de05cc394816d1082026c23482a3038e093c123824b1102242c48084c709b224fc075838d08ae097c0b8876d02de1f6c0b6884102c61434290851f126a0ce421f83fb0d9508e6064816d1082026c0b782e108da0bac2e485c30b8a267449f80eb067213ec268846e838f032416282a3038e05c43b6816f0fb605cc394816d1082026c23482e702c60b447348ebf1d3a09ac440803502aa24d411c853484d7032416282a3038e05cc394809b098e09ac1c6893e858b05b4420816f05660aac07584d912150a8e0b780c90fb605b442082e105120a444808545067109ae0b8876d02de1f6c0b6884108d2058c1688e691d7e3a7412f8239126a10fc1fd80bb061a052408142398a1a147419c84430b39071e0b9872903da131c49f40c9813605cc0b6816302de18240648115050a1c6c0e3845908be11741fd83f507fa215c42c885f044e0924075826b054608e413d42a388d205b4127824b102620ac290825e84d711a4173816d0e021bd42d785310956143428e83d8849311a417385430961089e0b6816f05460aa441984d901d5071e0b680c9022a05cc38d82850c12026c173816302de0b841628813006a07a4127845b01d6092442e85c9071a09ac151883309b2217c24d81c70d36029405b80b90bfe20ac73885690a1a089a0e3c16d02de0b84175806100c6071c1e0426b849e07a401a82d105d2032c135424982e605b438d816308da0bac27d84d708ce214c0478821070a092415289950bd9116e304824f02e605b408a871b03d200d4142816308da0bac2e182a905d209ec168812b0e02032c052845b071a16c442e84c309f5151628f856289b711a417384b089b311a41738545096108fe17382d9047d119e23682eb09b213ea11cc1ed04710f662ce886084d704ac0524239898e2172064c60905ce05cc0b6816302de0b8417581710f3e1c541538239100a158c135851f0a3a1f1c06b87f90502092c05e83fb132e0ba43d884c7100207b404f80c9020e00bc0d342e9806a07a439a810684d70b840b78239100a158c0b6879f054e182423682eb100613fc400826b05061edc17082eb038509ae0b781730e2a07b41fe82530b8e14340b1826a858b0b9c175819e84d709ec36d84910ad108e60b6816f0f3e0a9c30482870472200c2c7825307fa09ac2c485c502de05cc38a816308da0bac16c84ff100207b41c6827b0db60b142b38e430a62130c27442c582de0bac23684ff09222002135c5c502de05cc38a816d0f3e026c0b1846d05d60b6455d826b07ca03ac22b82c509fe20040f684ef095d0b160b6816f0f3e115c2e281730e2a058c162880103da0e3413d830d0db6165c2b442c582da05bc3cf84570b8a05cc38a816308da0bac27d84c30b621bf437f87011ce209ec2b481e50b2e1efc35884db070a1fd2135c53101362aec2e2816f02e61c540b1846d05d613fc558880103da126c254827b0f621edc36d8565049a143410f87c684730a1c2e2858f02da05bc3cf82a702e61c54304809b08d20b9c0b1846d05d608e42c480eb157613fc258853515622004298850d09de07b42d686fb0e023a7413d859d049610f43e385210ff108e62c7846905ce0b6411c83e50956140c2c54239850e17140b6816f0f3e0a9c0b987150c12026c0b1846d05d605c429885450a861f3c07f80dd048e27ec2da84fb100207b413682ef0cb608e204dc2d90ae6119c1f2826b0a8a150c04d827302da05c41708573075605cc0b1816f08da0bac420872912861f6c3b6893712161714221829107ea114412382ab09fe24fc0f6838d0619026e2b982d907ca14c41fc82e1075605b40b18171082a108420d82c5059211ac2e2809b022e1644174883f07ea16cc2ea83d8813717140b6817101fe05cc0b1816f0f2a1c443e587d901ba091c15583f507b227bc351869f0b2a186c17785a501360412162c16d02de164a135c46705c215cc1d5816d02de09ac1628593823e04642bc87a4858b15cc16c83e50a620fe40b9816f0e860b142c98591022e1c441c683850fba135c3ea459385920ff412982e10ae60eac23585c5083610540b9816302de11b417586b10db213fc2b28593061a1b1c08b871103da1f72363c17302da1c5c0f68842858b0b842b983ab08d60b2416c83f909860f9429886c705891d0e0b6816f108a045c3ef446b82da05bc23546c782e605bc2c88117055e1c443de838d09b21f722c8c17302da1c5c1c683851086135c41d42c982da05bc0b88743022e)) (q (ReplayFast.packedGroup 6 0x3fc44080df092627aa0a4c2d907ca15040894103811e040c4a04147811e05b40b784a48267017420f8e84824714543038004820705b40b7881681b7036c3a38a7681b711dc2418a6e8193122408940a586ea0d1204dc1ed09e1025e0f6838d0bf5023e5088479140901ee2d5853c80df0d541a1403386ca074c0374031806215e42bb886280630b8c420402f8e7611a4173817302da058c0b782e102e2026c0648031023e046439f870d098e1e842e4838d005e01ec261803301d6040c15483ab0b621e9437d86f7086e0a1c74e85a50b3a0ff428685350f4500ce03d84c3005e05bc0648031023e05cc0b681190e1a131c3d0838d0b9204840b182e1014a00cc04786f90d8a1ac421b84330f4a04cc3cd408f819200c408f8119014a01ec017816f02e605b438684c70f420e342e4809b08d20b9c0b182e1011e14c42da83ab15761e9421b82870952169c2d983c11d3a39c42ce850d0a6a1e8c24d824d0f16087c3c8408f82de05b423482e7096212443d1403382de05cc0b6870d071a07b40b8873f08d20b9c245848909be1374258878f011e1e643d1807f139e27144e489bb0932126c016852f012e0e2401986ec80f705b40b780c90062047c08c84c70f4205c439f82d900f6036c27485510aa603fc3ce879301c227cc4f784ef13d5036e0b780c90062047c0b68119098e1e8404d82e109ca036a03dc02f02de0324018811f02e605b408c870d098e1e841c681ed0b9205c439f809b08d20b9c170807b0ac61e9421b8287024603ac154814707ea0ff43ce87a3095614fc239414782da05c40b7873f08d2058c2d2830d0dee091c12985af0f261e8c2988682824705bc0648031023e05b408c82e10ac61e941438437005e05cc38684c70f420e342e4809b02c60bac05285a71d3a167c25481c3078102960b7816d02e21cfc1fa83fd0f3a09243d1407b805e05bc0648031023e05cc0b681190e1a131c3d0838d03da17240b8873f0136058c286807b0f4a10dc143859d0de61ac41fd83f507fa1e6c3ce87a30a4209243c880eb0496118203dc2e11cf60eaa017c0c90062047c0b7816d02320b6422284490f3a03ac0a7816f019200c408c811f02da111c3cc844901d60b8426e802f050e0a043d2879105a6158a017c0310192047c08c816d02de112407584470f32138c3c782a5098605c439f84450f3a09243d1825308b205cc38684c70f420e340f685c90242026c234816308da390c168849901963afc3cb830b065e062c0178a8b014a041c181800f14a21f2433c403182e605b423682eb00621c5c0a484c701920b2403d874307fa058c0b6816f00621e5421c8147024603ac22486b10d8a1b6412981730e2e210c0a5856908fa15b20a5c16d0062032403d87430922210a091c0c9059201ec3a1816d02de00c43ca843902c611b417582d90296048c27d84e9108614c42488336824711b417584ff02da00c4261814701920b2403d874307fa05bc3ca843902c6052c35886c510861b1c24881228297032403d874302da00c416c84450832111c41f883b0296210c0a984dd034e062c0a683e4831716d40c541a782da0c2c1b8883709322a420c5c46907d202cc1f6415385b2053e2748551029b1534239414b88da0bac26b84fa80f7051c0b68031019205bc0a5814d00f61114224883f049203aa0a3c16d006211b417585c9028d05360b6803102de1e5406482c908d20b9c1fd83f5107a20fc12480eb098e1b1c0a684b10a6a1aac2a5851d104e20b4235828b0172092c15685f2829b05b40b9871702de1e54236806100ca0d7441c414b82da05cc38b846d05d605261c6814680f703240b6816f00621e5421c81630d62169c379869700f5051e27f884280f703240b6816f00621e5421c82c9013611a4173807b0a1a14d203dc16d02de1e5417081710e56211c2b1851d0a3e20f406b80bb077a11fc4ee403185c201ec01884e5075500c6018816f0192045c26387dd00f6026c2c480db95762b0c2778ab0806305cc0b780c9022e1c4426387dd071a05b403d80eb0b8600c422582c9013611a4173816305c2130c2d886ff02060eac23584370d620ff43a180db0a69040e17084e481b7143437d8e9d0dfe058c0b784370b3a1ac414583fb0f8a14843eb407b82de032408b846d05d601ec27f87dc80f700c40b780c9022e0b2404d846905ce05b40b88103029201ec3a184d904921f2c07f80dd13f616d4258407b898605cc0b781170e221ef403d838d03da172408e844b0592058c1fe81470d621694231864b0d8a18bc30281d702461bac051849b01ba036c350803309c1051e0b7846902e605b423681470916137404789c909320cb43e841498192045c0b781030f7a05cc388844b05920b8416c84e9029214c43a183fd029610dc3f085630a1a051c37285510aa61b3c3ec87cb0c5e038c3754103806203242258117059205bc17082eb05b2040c274853102921d0c1fe814b086e1f842b1850d028e1b942a881df0aa61b3c3ec80790f9618bc07181588297032416483fd04a605cc0b781170e220e340f685c90062112c0b182e105d60c3435886d90aca14342b181c30f69052616c816f022e0b24173816d05c20bac0b884d904921f2c07f80dd13de27cc27786b6820705cc0b781170e220e342e4844b0592058c26184df09c61f5403e81470206) (q (ReplayFast.packedGroup 6 0x2e60d182e5034102862838e4c813f00b40c64099888603e2047c4430bdd01de201851080cf0aec2c04065872a02a2031c3d7060d00c622185a0805f023c017817302da058c0b7817101b614343c680990062040c2e380b900ca21043b6872900ce0ff4075845700c60a341448135025a0a4445489011286148c25c893512560be421d85d30779018e018816d00ca21040b7808f005e036c3c6806701d60acc04c810302e21db412983fd02e61ca405c85c70a1a12840b180771152079c031809f0ae239c42eb856908f606ea03bc03100ca058c047816d108205cc39480b902e21db404c81030b8e094c0b7802f01b61e3403380eb05660ff4050893f08ae143425084b5096e051c49584430b420e1c03440658172026401881030b8e00bc06d878d0a1a023c250817302da058c0b7846d05d6182408a828504a61c6c03380eb055202f40a98065028e20343ab872b0dd21bd427e86f704f6130c0f285b11042114c2e6885280cb023c0188163005e128404c810301720a14304825302e605b408a871b02de036c3c6806701d60aa405e8153096612d4428807700ca09cc4da40bd8b8e12440f6838d01d902e604c80310206171c01780db0f1a1434047817302da058c0b781710fb61c543a4879f07fa094c03380eb08ae02e4141828705021edc40287c7097212d429187f102a61fe421d84910d4902e605c816d02de00c43cf808f005e036c3c6806701d6115c3ed82a70132040c0b8874904a60ff40b987150b8e14342508163017a079c0f680d70f6e054c0a384b70b361fc474e83870882169a05ec5c702c611b4175809f05de39c437b85690b6212442618116817305b40b7808f005e036c3c6803100ce03ac3ed879f054e026408181710e92094c1fe85c70a1a058c23682eb04ce09c440680bd0172035c04f8e710ad2124408bc4fd02a5035e0b781730e2a1f6c047802f03ce07b43db84b502a502f60b8816f0e92146428d87f90f8e035c05e89d6817300c40b78099020611a42368473091602e424a832d0fd502e6047803102de1f6c1388a5c80cf0b6405c4031805e036c3c6808f02da05bc16c803100ce15ec07580b987f203241f24067805e036c3c680b9156100c604c802f01b61e34286808f094205cc0b782c90e860ff412980310e22019c08b87d3017215a436886d71d3a1b042b687dd096611ac21b8598822f05b40b78795089605cc38882c904a60ff42e38163070e10d435886d9017215a2033c16d02de00c43ca844b02e61c4404782c901321d0c12983fd0b8e036c286802f0942058c211841500ce1f4c1c386b10b4e1b642e0856908f20d32033c08f082a05b40b780310f2a112c0b98711059202643a183fd0b8e036c286802f0942058c03386d10db23a74358838d0fba12cc25b846b0f6a1682033c031011e0b2404c874304a60ff401780db0f1a14340b6816f05b215942b4853109220f943ee80eb096615d2018c08f059202643a1825307fa171c01784a102e605b40b1811708721c5c018846b00ce108c20d8119107212cc4218491071a17e42b64119870e01942d385c1069d019e0b681730e2e00bc06d878d0a1a023c250816f017215a436b86c10ada210c25984b500ee20e41e08067136902e623c8a7c806305b40b9808f022e1c5c21c82c901321d0c12983fd0b8e00bc06d878d0a1a12840b1816f08da0bac16c82910b4217dc37486ef0de6124437b8e711086159427e853109860f940758031089216c435882b1070a206c2e6883a813300bc06d878d0a1a023c25082e702da05bc17082eb05b2052c08c82c9029e045c21c814901d6026423585750522166437786590ba602e441e83fb01760ef42438a38817314340b68521104e02e41258219090e29f204cc16d02de023c017878d0232053c08b814901d611242e181730e2e10e4164850d02c605c428e851f01ae20f441383fb0176092c04c414f811e0464164802f0f1a1434250817302da058c0b781710e221e540a4844b01d6170c0a7851d0a3e035c3eb87c508660fec12580bd01332784211842113b20eec037869d0d2e26a430d85a70132041a0a7c16d02de1e54159844b08d20b9c2358575086e062c2cc4119805e1e34286808f094211a4173816d02de046408f814901d615ec22482a9029e1e94143859b03171ba437b85af0a6212c20a7c16d02e205bc39f851d0a3e035c3cd8791017a27820a5c46905ce12c4047814b029e054c2e48609005e036c3c6850d02e605b40b1816f034e0454142871b044e07b40a480eb03862034138851d0a3e215c41580bb0496062a0e1c16d02de023c017878d022a05240758227050a14c4304850d0942058c0e181470eae168437486f50dee09ec2d78247089e20cc2a58858838705b40b781710a3a147c06b8857017627820d3c0db0a62023c0a5814f02a61724304802f0f1a12840b9816d02de1c543cf814903da0a9c0758457034e16bc37d87011d3a0994286816302de166c13d88050496147c3e341a782da05bc047802f0f1a0524075879f054e1824286816304ce2034138851d0a3e1fe43e3824b017a062e7348657042d053e06d814f09b5054e0b6816f1002045442e414b81b6136c280814b08e5053e23682eb029b140472784fc82970bac23680db0a02393c27e893f02e21db40b6884105ce151c2a4819f126e) (ReplayFast.packedGroup 6 0x199c0b642ed891a38e42638cf31a3232c411882ec898f123471c80c9196208c421d8cf105da345225cc479090e126c11f805b04da12d465844a788fe340a1d9c4a7076609c4569402f805e09fa1d9c4a715962b4456981450766399225ac02904621c9a253c3550dc512960e981b28937121c1fec47918dd0cbe0148231065d0f9623c8c9886e3132c2bf432f84de0f92151c479194508fe11f8019002e0bbc11f848d08e6140419780af09060a8a197c371047e12342398507065d0dc611f8017091a11cc28084a6865f005c009800308fe0bf4241847918be09c421080950f0e1a342e280d70c3a0492132c41d04de00f211fc48706e2123425982f106be08fc23985070a020cbc1fe8265062a12b42418b8e87fb120c6ea432f89060cba132c265090636f2132c5290d0a179c252423f891a12cc178835f015e0dc423985070a0208fc18a8265078e108424183fd0f121a4c20c8b6e87fb12b45a743c789063462132c315096e120c2568b5c847f02bc1e3843104ca0ff4210823f076a1e2408c868d042619fc2948cf2847f120c11f43fd89360ff42418dca8937120c6004265896e099424d84b484cb02bc5d28265083a0ecc1128e90896f120c65244b58906326a259c479183112b6012826f00ae106a254c0b70169129e2418264894b17a402f826f0ade081c0c481b2892b11e464f437188de11e424a84a5195e1234057853108e6140425383b51a8204641098370894f120c5e444a5891a044c2418c7c893710743c4868d0cfe126602f833c892b11e461444938906316a248c05f193111f6109811888df123471c440788fe327a1e1c4070785033e02d80ce88db09cc718446b891609da230c0550046051423080fa84cb0994605428b80ae0a2a1fdc055004605141fd80fa88d3344c65b843b08bd119e5ec80af186d094e1298c34858b004c162446398ba02bc5ff44618c1e03a222fcbbd015e307a22ecb57015e2d320dfc3d5037e1aba1b8ccb70a0232d20acce4702b203d607a870084ef0dc40b1831908e6075c234827685db107413782ec889f0ccc2278247015e278c0b142ed840e389432983cb1bfe0bb418c445b8a06345a133c26718050cee211833a88b308dc0c7444f93aa2ec40b18bb88893160c223c2bb09d1111612e84f48883163c104852c887700a413682311bcd10e6014823109e510de02d8ddf005237e221ac21319d110be0cb802508090a2e012828a883737e47184419804a176a20ac2310c490dae1f681d506d618da206c1cf0339010e0a2826d00850d5e1ab827e837306e40d7440589c20272159c2b3040d100620f86930d0a18041e5831906be37f21fec41f1bfa39743c4428b958e0a2a1fdc5bf024d0fe634886cc87eb09b46ef43df87be0cac18b43158dbe0dcc3a0831487db08c471043e9839e295a1f2c1d114ad0f6661680af17950f066ad80b1179d05b602e816c874f33040598c0e872b30cc0598d62870f30bc0578bce86f3096429a436b8ab2212a1a9cd6301622f4a170c2e1016602c45cc410986c604221a7cc6d0166300a1a6ccd10166304219cc34700e90cde19b80b3015e2f1219bcc2701622e5a183c307016602c45cf433197ea02bc627432f993a02cc605432d839218f2142c285040d0c2e1d1830981d2047c103430798ae02bc5fd426b80b609aa181c0af18990bbe17780b1015e305a177cb9501662eca175cbb5016233e2174cbb1015e3052173c02b094e0442172cbb1016233b2171c2d916650b4e00982d2854f051415342e1986202bc5e842d98022003c5d642d3802e2c8a091c051042a048a168c0510add07f60888deb0b190196023804b03fa0192164c61b0de90b1e1078b2880930c6c02442c580a22b1a027c04f158d052e0a58e1901e10aae6a380b105550afe633801517450ace09385e10ca50ac62028409074d0ab61eb823501d90aae65d801517950aa600c8676854f0f5c07442a58032005c5d442a38032005c5dd40498126012214bc3bf07590a2e32286288513009c02a8ac6850f32541368d5081e308c407842858c8e1932141c8850cbd0a0613887ba808b029c022427b976a02bc60c426b84da06c2133c0af174108fe11f8bba84cb02bc5d341498cf21a4c0a4425f832e38ba12bcc33015e2f4a129c0af17ad093666181991951092e62c80af17f9091e1238c1a84930ed456e4247815e2ee211fc0af183908e63458e250c1a046c0744227846a3ad2111c5e90dcd087e2b785bd0d260e82081c41f00ba040a087c10f00890866005801515c5085e1e9802b061107b60538e090116079e15f815e82230f4c311410f821e0444206804883cb39f403841df834e09fc1b6834083af10b41a241c787a600ac71441c38162088a0dfce23073d06f615a827c834f0d4c13f41a384da08120d0c7a704fd062e47f882501be1d820b9c173105203743b1417381c603843a64171837e06f413e416f883e09b448b416d883e0cea0b1c37108020d020a9c1d104b5053e1398dde829708441bc4149861212b41d14147883e0174707413780b609b434c8e12826b081c2bf82290b52157a08cc2710842245a08bc42700de0a5a08ac02b07a61f8c2e841038d1e0e8204bc16b012d010e02b804281f300a428940ed805616ea075c05b0c81036e02d850e81af0a4409b40bd80be0cc204dc38d0135))))) (q (q (q (ReplayFast.packedGroup 6 0x197c187865c899b074420944bf958e194c357449f84de104a214c4290f9911f621383448883142c1d6441586c214a21e1c2371c5d0ede1db83c288272b1c6f841ad84da06b21efc3650a4d0f161e28e3081d7073c07543cf9c9202121e6c699040902f61a380bc878b378c31a406d80da06ba1e1ca2508f629ba1dbc48708f228ba1bec1cf013d0c8600180010c650c763488dff0c260e8a12ac27304de3192027c025009d06f612a81bc848309b4120826a831b07440c6430d88561e3217fc26d0c8a194c13582f58306081216cc6c91bc237bc01683d10466127c32a42d18cf6016c34c418b876e11f20b9c1730315049e02a8126851b0a3414ac295083e10846c342959b22108c6bf428d992a322c20e8c88850b0a1463b8c6d083a31aa142cd0108461084676427b8cfa099e1ac83c48113057c04442618a0614b4292840b04ba12c2128c40f04c212c211cc48d1a11042602c8108812f172404b41178a16045a06bc5c501ad08be24683de837f004c16c4115822a08bc0df801908f232c451782310876392c68284d702c633ba117c1bf0032110210fc1cf06f9083614a82748417168c2c141bf84ee1442090c4791a81047601583d30462082c0df8121023a0a12105c23100560f4c07d8e85045e12d208dc3d5005209ec28f86530d5e046c090860d0d160e8a08dc0290cbe046c28f41fd80ba09420f0c029082907360068b028397168c25f41ab846618d2002c479000a0782096c4791ab9031624384b2800b0014278408f8b4612f2035c50307850016271808f076a121c002847919c6005c288802d020633ba002c48708f232c4136805b08f211fc2a18487011e0ed400b802d0f92340c10f8ac7000a198c34986710416083432285f50c0e0f3c1e687891be607f42088413039607341a1806f068e2cdc17f812b00d60c6c190831d018a024c1868101008e268208cc4870881023e243808f04cd044628184f4811f044404784e4822311e40478c7b025a08c408881190c76194c0d58dda83771b24332412d8376023e08a808e823304b401583d30232198a117c60f023e03a20dfc02b07a608e41d1408f811e138c23f848308f20a340df83af1b6e0f546da8db11aa6140c11a85a3045d06fe271808f08f20a346a98db704da06fa146c1ef1a6236cc21d8d52845f14b429282090ac2080c759853a845707440c6849d099907f60b38169018907862438c6e81cb05940b480e4811f11e4243808f18dd044671a869102220bd42c641bb89c611e464b408f811e121c28a4115822a04b617e82f703f9045602d811502330bd4173408f8a860464047847904ae120c23f8487076a04b2047c27300b610841ce80d907a600ac05a8041016e1a34349861d1bda1b843f182d1024a37cc06a857d00320784146808f0c56175c23f81ba8233121c1158267076a0464109822e845708ac2a1422f88fe04b2097c12f01f508ae02d827108420e7406c83d3005602d41d18e811d0a02dc346822b045e004c30e8ded0dc204946f980d50afa07842f842d180260b422a1c48709c6110623c8ce2825f38440558205088215f206ac05b01a904b602d8421012a09cc34687870c3a37b429c8125019e06c4097812d03c2168473581ba89c70e74271453f8c76027229ec5a3097509ee014827b158d14d62418487198d14be2418c828a4f107c6fe452388e214862d185850b960b5c274451388f23022278c479090e330a272c4791901138e243802f08d711e46614223844615fa1e1c5a3078511a634c86dc88bf11e469d4247887633ea017c487005e08fa0c4c479060d00be288802f0312121c28d83fd08f2036c7254189848e1444017818887d3036405a4189890e06241fe848307d2117c329867a88bf0ed434884e3012a144a1f4c23309ad062600b8c75031233d4272831509e22dc20c4c26d00b60ed400b841f09ae040c3c481891d25091e243824684f70f542ee86910cbe04741d1427780b609b425a42478a2200bc123827684cf11e413d42478916091c014823104ce0f541fe845f087633c41f4826d06e6202c712445f87aa1572133c46918e9091e133845f01b6091a227c00d160109de288802f089e08c429083d504ee385424184d70a2608c401480d908d60c5421d83e996da09b41f442778a2200bc290844f07aa08c406c848318e639ec63b832f1d5e31c413b8c6a8a43113c11880d918ea10ec26b8d1304ee33d2227c26708be09b433d82330c9e135c6f682e91bbe113a1e1c52d0786149a28fc3d5046a03ec742860f1c2203a408f86ae873f1a2c1cf451d890e146e23c8d088a33074c067451588f2342a289ccf71cf633ca271c3b5002e19bc34884e28a23121c287c479196113fe012805509c2388227dc4791a7911262d184490f1913d62d1852c89e708cc71044f1804a173a0d5c1ab040d13be2f4867a89cb0ed400b86930ce2138e3c4839f08220f2c1a18317068e0c6c17f44df88f234ca26dc47918f5136671186dc89af107c13686030c223892265c483098f11e468344b988f22daa1d9c47919dd0db602e80551711049e0a28126805f00bc176c487047f11e467c41d7890e31b2017c23f0936123425c8003002600341768e39098e044c18a81d707660db41ef8225085a00ba263c479090e129a176c49b09720bec23c8483090e0bb411f416d883e) (ReplayFast.packedGroup 6 0x1d143bf87810efa1de42e48069889a01a201cc38b02d600e43c28783012e1dea01cc039071607a40b585c9093a054458e8b1915de2c4c36283b1019617ac35880a3064e105c01383671c5500d61d28035041a1dc43bb87730eea1dbc0b5809a815307e4054827d0586024203ec1110a06168c292825d00ce1194071835b057605c201ac169074a053401a808d02c100d601a89590e5e255c4a8895b11aa21342e4844300f900d621f80bb006a1ccc4ae895f12a6236442785c500fb0abc06f807c806b172401a87250e5a1c641c182af01061cc40b4844d01be03ba01ac1eb049e00d440e838d020d053638987ed0fca1fa43f787e701370e3404bc44d029900c614780310e3a2234444888b110e110c04b4031843608ec1c585c5006201a437886c10136226c226889284371c8438f821b0e450a3e3d587a90e1e1eb43d787b3089a0e040b580fe8477226444e8895113e10fc04bc44d012d083638487030e0e1c1410d870a83ff168c28184bb03fe162c19f80e38222019c14c85030b46149412e821d0162038a0ffc1310a06050415d84e909ba11ca098c5a30a06161425d80670262168c281820b0222019c14c852504ba07041aa87c1016210aa0a0c5a30976044403382990a0614942b5814106ad06f65be80051711067e1a8827e82cb0c942b285448283140c0a0854a829b0fc407fc5c5087a03fa0a0c06702630b5c10640ff8b4e3a742cc4037858200da071c42b0b15038621483eb01c6038439f40678396019c07f85a3097a0e64281852502220974258814d05ae39e42c240ff83fe072c033820b082204442d185030b0a0a4c1318141073a12f41cc852504ba1284286857307de103c20584030ad6001414d85231cce130c27b848b09aa06f413e82a1057203fc05a80b7033e0ad41478165047604c41de42b5985a14ec61c89ad184509d66168479186507fe0e58067041604442d185030b0a0a4c0a0839d03fe12f2033c1cb0b4612f41cc85030a4a044413a827f0ad6019c73d42758396168c25e839904ba140c3c682bb052609f427b827f0ad611220a0c1411cf507fe1cc82751cce148c15b84ea83c711ec6d641418b46140c29281410b1616142a080668283140c2d18525097a072c1cc8111052605042ba82508283078c28181ff0162044414985a30a4a12f40e5839904ba12842b9845105ae0aec15c814d09a6082c258842b06aa050415a83cb01fe0b7c1dd44519cf204421ddcc1708f6315a16fc3ef08160a3a0ffc1110a06168c292829303fd0a3e14780e301c21d4c3a8873f04361d62147c3eb051e114406f85630eca1d9c3b485c3070201a2147c831105e20d410dc44d0702171403441e38396168c25e83990a0604440f182df052613f42c284d108e5078e08885030b4614940f181ff84ba08720f1c1e307de072c2d1854d0979078e088821b016e072c2d184bd0732140c292825d094214342b9857704fe103c201856b016211cc03385850856148c1aa84c309ee13540a081ff04fa0a8415c816503c608ee21f843d0ffd078e09883ba82cb23a40b2897310aa25d444b877d1166078c1478457049e12ba098c69504761bdc379859910b604c44c245238ab213f2033c5a3097a019c26885228aef044410d85a3097a140c292825d04161e3415d827d09ee13a42a084728aeb15640a6457183322c4c0cb8b0489eb075427a422384461aba1c8c2c70426084459142678722074c133863e81ab0354139852c8adb30a423c8c22854b0a943368caa83cf073c31480251c6d063e119818e8373015c0dc408b8116079c04645698a12393a2b3c00b0c4d15960ca819b178d158e3b580e30eb505960b281690ea907fe0ff819e83332bcc669819919550c96572832515b912be2e184ae8ac335d423d8ccc8abb06540cb8b1a8ab30b5c13a44c7898e3362163cb39058e2cfa2a8c46b197515361cc827e8a97168c73d85850a821492105c5030415018e01580628a57014470d42fd88e214aa0b6c2fb05fa05b227cc00304de0912273c017001a11e457244d780b21aea255c23507aa19241d141bd852606f21c7c38f04fd129620584aa88ab11e469f42cd89120b321c8c05709490e160e886d283eb16d42ef81f509f21a9a167c39109ad057e161815e859b16d427342cb841e084c6394291846618920b3c2cb059a0b3c083c619020d00fe01f805f1c1900c6148803080d3059c2218069013101f60b2838500fa115407740dd8a9603743af80e30eb9037606e80df10f1152e408874b01c2203a2a4c1d10079151e02f8632844f089c3574371883a09bc33483a10d1a37b437083710365093612681950336347a2a2cba903322ed2192c19715bd0c8e5838b09063e2c2a134c6c306460c946a141579a4e11ec65540f584d2115c136826f02ae03d42d74543890a318229dcc1f08f631721dcc80719a233f41dc8bb2842b0854592452d8c8a1784092451f85ae0702287c50f19550d5e1ab81c089eb009432e81451ca9138e0148191110a03a213dc36504f60cf21dbc3b715e22bfc1098adc876f0edc586821515c10ede108820f15cd027e536809e83430edc0d041bd876e06f21abc3b706ad077e1db81de834f0edc0d34163876e058a0b8c3b702e100de1db803682730edc09c44d7876e1ee213fc3b704fd09f61db827c87ff0edc1ff8312861f)) (q (ReplayFast.packedGroup 6 0x82623d8b42832b0f5c14c418d884e0c043d3834503de0dfa0bcc3d11d090586243847b0902364a065c47b170101ce02a8404800f0f9400381df00e60064005825902c608bc04d80cb1706367c0758d4a819711ec6cc80db1a9101ce1f2800703be058c039809b090e066c065847b1b29032e04b801f04b1025e02d8ac70c760632039c3e5000e077c0b1809700e6121c0b0817901962e0a0bcc01f15b5058602d8025039e2b1c31d825b16260ef46ca407382c608bc002807317062e1406d8b7880e7016c0128073032e056c6ca40cb80b6056a04dc37306560972003c3e502c2001c0b1847b0136007c065409b80b62b1c31d864502f2063404d40078032001a0bcc1950aba05e4567416187ca058c04b82090dbe0dcc07b8411009a09fc195831302c20f2c1f0835d006211ec1f8805b06510fc600c801116850ca67428029092630fa104c48708f62d0c5c08011036e0a2a0f1c19700e501f600f8b0e80d70824035807c82f306dc1c2415b958e18ec322818d02f238b2079c025051605e4039409783c60f22046c019055501361b9832907360c4c39e808b011a03cc0ad809700990fbe6e680db1ba10fae23d8d62879311ec2438d8884bb13140f641e383c60f9429b8471091a122c0d081f3084e02cc12180f7068a1e9c0588311075a05741e4840906ba019405c848704ba0a5e0cd80dc83e7109c08b806f03e50686238842703420f6c14b43e5890e11ec6ba43c588e208041c743bd832a159c29f41e3877a04ec0f18315078a0f3e23d8b8c878b38e4239850308f637446b18dcf046613cc70c862c877b39ec09d83bd02c612146e943bd9cf612146d7416783aa059a1ddc00518cd0ec618f801706090eae23c8c66874b017c0e884388733302423b8c0a86b7121c1ad4391836a0724091438d846a008c3124045832601121c5c1d100be127a0ebc1d719150e0e1e882d90d161afa1bcc17d0c490dc6059824286df0fcc31b436789360d421adc47b19190d5e1fe8c6686a3323423d8c6684a30094128433f875e00c219dc3e519110c9e3088e84864b11ec6c04317841e0f3217fc41104de26b217ec23105bd0bae0c2818709f10b7e0168a6d1c5d0b5e2438d448597074c20941b380be06ca164c55706f2157a163c27104090b0e1b7827e8583051411882b2853b11c417e8525053a0eaa0cfc12b01a901961b9833f06aa067c195831708e20eb4204806483e7111c33540ad811602b40f982d70d590aee11b8266819f09cc0678e61024d0ae61e98108856f120c22a42b588f22d5a12cc47b1625066e2b8819904b2066c69342af80b6104a153cd9b08f6337213ec27d19250a8623d8c1085370b2c1264287850e09cc1378c7e843f09bc10f4299846e1182003c2990022001c57942999666002c566429380ae016c5ac4259832a066203bc07704b2129418b428f88ea323a13ec477191909ee21680a484cf05140e784e284c30f442fe425d987e11dc621425180b22b1a031c063046e161c0b8424f846609bc1e2423d87a2052211dc1d507da087672981f084370f4c0744215802e00645db40bd86aa1b52039c057039e381c1c4407180e201cc0da80bc841b0d940e9803c83ff00ac18f86b883ef334c637800503ee33e41758ce30166005c6618c19005607fc682848919620b446844201877e0f741d641ff800a33e40598c19198610ec65841f782c607dc6828cc318de036c65841fb99b611fc68741f7847207dc67c8d090a1211ca0fcc27304cd07de0028cd283e30154011823c803b07c4014801c83e307c45a9801f15a907c6012802303e107ae2ee81ea83eb074c02141f180362baa00ec023003a2b620f5c3d5046a03a2021c023008507a60088b20820f08c408340df83d2037c5ba41e9839e074c69441db891639ea0e0c05f06e106be01283ce82e300ac15340d580b603520b5c05509e905a624481f482cf016413d416186e60ffa0aac05d0675038e05b80e282a300a422c414d80ae1942091c05f035d003e0078122828309b41004107846a34b2010cdef0042041c318413180b61242088c0051b01041e6f0860d01ce00ec3504105800a352207fc05b04da14b46f940ef84da104a071c015002e0b8a06fc1d11705034e2438b8280db017c036409f805a027a065c487162501f603e8d5701a632f205dccc9090e353a054c391058e085459840a39a26121c6cf409b890e365204cc61515f5025e0f881da80ff11ec619407d80fa083c1088bf080fb10d45d7406980b600b4033cac705fd00e62a18c1e806f32dc2438d2c806b316423d8c1a8063019c01881fb006a134c73d403580ce044414c85030b46149412e803103f609f401b85b9041600d43e0403780ce00c408882990a06168c292825d03f609f427e8465096216dc105821d006b0a6405881c1044210aa018c5a30976044403382990a06149412e84a10a1a15cc0a084b104a21114130846507de04c401b81ff00fa0d5423e83a5015200d40fb80310986147c2744035874a064c0268035007205a401d809700d2026c04c844d070203fc03f873881331fdc04c896c80ff05a422680ff101223dc21f80bb00fe059a04dc7fd130202660aa82c9013101a639b87fb12ee25c44b5838b0b8a01a204bc03b049e12740a88b1915de2c2c58986c5022a3afc082403983260134106838b0072) (q (ReplayFast.packedGroup 6 0x8604c804f084e0d141af80b10166011c003805101ee00845b18cbb1822051411d82ad0479008600380210132013c02380b1084e014407b813b03ee0d141af806f002e085418f82ef168e2eac1b58063177207bc5de40f7975e005c66640518132109c1a2835f0166001c028810d16c632ec608823b0291014604c804f084e0d141af80b3008e001c5b2840d1825013e04c800702360264213804f068a04ec1a180a501ee001c24783c5016208ac059810d166632ec66c8c11175a014410981e082370434633404f809e001c633800707f9013e04c8007023604e4027802d000e0b4404c818d021a336a027c099000e013c08dc0b10455013e09c80070132142c08d82d1058604e40038b33009e33320e2c31106fd04e60038139197505260ca823c8273001c235410d8a16043208ec47f1a19046e012802901662d42086c47903c5031e00b8cd0813711e46684099800e00846688021000e08fa023c13b0a16058c23781a103e5001e003835a80430084023835680d7121c5bc404d80ae00940e781c4808f00841ad404580ae0b2a010c007008e0aec026816900d6000404c809b008a188408a823107a62bcc0a480210bc617a4345830a808b0e740f6835f000a02d4608810d07a6011417e409b800e011c026806b015e1a1c002829f19a60d540d2409981361a1c057813906e60c5411081d903ed01ae02382bb000e01ac04c8139023a0a2204cc39d018e00bc66d811b182101ae15d800700b601ac016821904d101ae15d826d00b6011c02680af02d2001c04d806b05c6074404c841280d70e741aa806f05321b7c208806b122d0f860ec8d0285c7185467281631a19026e04d82df800a3332026c2df009a0aec003821903be08ac05782e31656045459942e3815e001c0098c1108760ee216fc04d005a0aec003805b05a209a6563864507ea09a411e42c5880611e4253428989663042026c007073a011c0268289057604e4063816303be00bc06d8cd6851302bc115c2d305c5013602382bb000e09dc0268c1302c6031c60d80db183d013602382bb000e01341158163018e0a24162847919b50b1616880db003e2bf2144c28901b63422115c007166a333457a801f058a0b4432283f505bd04e666681151825026600f8098809b011c003804d0a62141c06382c31999031e2468314809b011c05780c702c61b7c1b9813906260f84026827e82730cac09c40c78576001c59a8ccd175e33ac0958233018e08ac10140c7999a2ebc1da86530bb2031c115c47f00d633920d7c47716d5011e02382bb000e06bc202826d04320ffc11581ef081f001466b4405800a2d8a201c66119a90ffe0028cda835f00b4003805b04da08643f18ac70292191432983cb07ea081c1148e31035d0ee60f78cd6845700b46ef83690c7e37bc6f0835909820bdc1158cd286472d8c0098b1e83bf336c0098b3a835f2db40508b708333335c23c8d048217146c66d409389722d8a023c2bb000e0ee40028b63199a01540b181df19ae07540cc804706463042023c3e1015e1a1c085832b0096011c189819301260d7c0d74199804a13fc039823319b608bc0cc43f180b60f0e13684cc87730aec0038005199a2ccc02782e3064602bc608432382c610ec66b404f800e2d8c0b18cd7009e19141fa42df85be058c2378d1285cf2d940b18b6c85bf33ac0f78ce6858711e423982398472338a15dc0070aa10a661d78031077109a623c82688513338c0b18d0484d334140f78d08847b335c0f78cda83c707dc23941b999a6004623b8cd8800f0044003842700de05820d3c23707ae0b7a0b4c2c3034e0d020adc4870195001e00383c8813f37440f78dcc810f11ec1f8407f88f63522003c00700fe021c05781e30371021e04f8007002201fc0f18087043209b402d802d02b62b1c3298205041e00145f4816917c9086601684ef0479078e016811d04620f4c0a48a9d0bd21a840bd8202810f021c03f8007015e06e6034801902a711ec61f408780fe001c043809f803200541ff408784da016c01687e302b60b4456381490ca60f2c1028207041e08a400281e301422f92040c019043101fe003807f07a600441e18081015e00b402d80870032002c6a48b07032e07b41af8375013e07446a5408787a60c0417384c904d20d7c0f6832280ff0f0c057807e8103004400382890806006414c802d080a2a7404380811702054c0f78b828103179c54e8081039e07c412d81b906be08846c9429987a60a6415d81971701100e01687e308090a261e182890032100a144c289000d021e2f3808100b62e140a281cf010e06e41af82211b3910161e9802d0291100e0578c2c8787100c1e18015090e0044003802d00b61f8c1c4823d1bc20ca40b48d4b02a635220b4c0bd02d1100e00383c3002a0a2624380cb005a0a2431d81cf04b635220f1cd9903c62e121ffc47b17c50fce24384811b390fc62438d48878711ec2438be2870b11fc5ea4209841e0a420d6c1ef17fd05a636a837502d100460088487041100460d68007005a0f0c24381b700a200445638645070a09ac6a38d4b084e02921e1c007005a004402887c9047a2b1c3228487065211ec0db838503de3652194c47b1b310a66016823d153a0f0a0d6c4870196121c0d6425d83de35b20d6c05b0412073c008847b036e013c6a486450359) (ReplayFast.packedGroup 6 0xee2091c00500ce3332088c067069e0444670811b805e3342088c05d00ce00b40878cfb06c20ec4668410f80ce07bc082c2d119fd02de03383e9016d026e033809a81f32ecc0028bac816f0e9c043c0051975019e23d8067020a021c00a801901622f8a043c0191b11019e082800708f6019c6dc8087005202cc627408780ce11ec00381051b7202c4033847b000e04146dc80b3010e11ec003806717ea083c627823106ce04c434c814080cf021c05b802d00ce0d9a05bc0f9016e11ec043810506ce019c014830681f303e423d8087020a0d9c24280b31b5a373c73d81db091a0fba07cc47b010e03e40148c4b06ce121462d8e7b03b6123462c80db18b903e6043847b06ce017c1368ac70c8a06c4087820f02ea03e45cf410f80be2b1c32981a28113029c08782d505ba02241c881e4820b0d9c08d810502220084118841f00ba09b40fe8603065a0aca08dc47b020a04441b38005187e02bc5f1820f090a12040b78d97067e364a082c47b0209044623d80070221045e0f8836681e301741b340ef883e0d9a076cbed005e2f8204ec0150aa902661ea86010c161a2c1af860d1bc20c3a047c0f902fa0782046c36103a209e2033c05d00cd0216200801f0add01ce0da812280db073c1198185064101ae23d811a80c7072c047834709da04fa028c78d0ce6072a010c02106cd012627687f28043001c010839d016602c402880630092006400a806b1696005423d8363060e097c0f181ad17f901ae00a8117031a2e745fc81ef02d22fda024c02d00920174563863b0ca604dc15d847b041e2d5c118814080c7018c00a83c116920d4c1708363032e02140d38bd703de2f62031c2d700d6018c23d83951ad6065412e4051804202c4003805100da006400a8bdf169602c412d406d816202cc09b811700ba11ec5a68b57041e00a4148843b01310146010839d000e023403582d700c611ec6a9829f1ad500860038051004201cc04e806d079e005420f813908f6117404c809f86c2071a036c09d002a01cc036847b06c60c1c12f81e3013d01b620f806c813b00b402e87c90d0a027423d8b8d02660bf41e88098813b04dc039c07300d600541b1809d05c20d4c0a2819701da02146b281ef1acd02761b18015005a107c07782b91c56094a039c073079e017401687c90d0a107c17e817908f602665c881ef172501ce1f5806300ba1f2433c800504c2352c0f78328804301cc0f3802080e7008400a8019000e01440398099013a097c6c4814b01e2362c2458e7b1b1903c600c82cc813b11ec183409988f6107c02e80990462051413682b2813303bc00a824b03de03ac23140738042006403982aa810b0d940ea821d013901ce01080150032001c02880ef00e6065c1ec8145013202142378d4e810b35540f78d5880e70084003805101de005400c8257028a01cc1ea865f157e1802039c25d1b29018e02e80250ade1a141ef842f06ca07540ce839480a3018c02881bd002a01cc07880851b722fcc6dd80af03de31346df823102e1021600a808500e503c600a807306d208ec078830317e503c600a80858032099a039c15f1aba0f041c381ef032e05140a8405180c60b5c024c117005a0154024805103de08f40578208809300b402a83971ca20a5c039836903aa064c18280490109018e03180191a8a06f400c80151afe00041858283028a08a46c181ef091639ec6c080f1029618ec0f58dc8845303646d4822903de18ec0f58daa86170054141823107da18e4708818704050a0e23d833082a3358404cc28302a1018e16b8117004a0154563863b061601440f78063091639ec04c430b804a01541e142fd86c2149a177cc45015e2fa2129c25303de119a133cbdf015e30ec1e9823104cd057e6af83c1070e0da40af42e38ade1a1429342cd802a00946b98bdd083e03bc0578d79187207bc0a284ab1af50b2e5c5847916f90aee5a28b4901e22d32158c485090e3612156cd4b08f235aa14fc48b02750a5e1de842f162d09a61c48de104660de40c7425b804a073c13681b30c7e378412d8be284bf0d9411d413780aa009409b423d80aa00941c48de1047a06540788dc4847b313c62a823304bd08ae62880f11b81082623d8bf504123712114cc4901e2369a031cdab00c6369a10cc019002a2f7a100c12d1a8903b61eb823701d9047e02a8025023d07ce23d8bee823f073c0268413023e155209cc3d1027218020f8c185030e09020f3c0190195078e0a282ac80db0d8c0e7806c831b08cc00a8bf5173a05c6078888502e105a61b4823a82bf07540f88675042d05260c2817f03cd01b6036849902ee19f46f0837c82731a4c2f4868b1bc200040c7817b0d5103be1ef867d1bc205fc04e40a1814208a46ed81c9059a13ac1c9837a804303bc01083ce81df001c010836d004a073c07783ea8043056c0108055004a2b1c31d848100aa00940e7825b01de35a209bc26d0835008600383e5026e11ec0108485090e365a010c025004104de02a8025158e191431d8025039e096c6ae83f5026e37040ed8dc28237121c6c0411788f62e2a04cc4851b863724031c197031d014623d8dc0809f11ec6cb402180620ebc0814007800e026402780210235013e04c804f000e04ec21380b3008e142c0b480a5091e0f7410083ad022e0ac4204815f0aa602e408682971821)))) (q (q (ReplayFast.packedGroup 6 0x11c00780230042345465980a90166306a054c301043e0b9a010c0930152034401080b309660754012823114ae09c424d402181a202c4059847f18c630340bc802081a30e74655802503aa02c4059834d18ce038406840d384e2319a054ccdd1972075405880b3177e31dc61080170151008e007802301a602cc05880f1090e34a45f28c9118820054068c05504e212d2011c15b016602c400780d1090e037401140e1857e109408840dd83aa00941438a570462301c0888064804731e461182a5178201541388023062d034605980b1090e34bc6238c9517d6075402a8015087102e60af8b808153015421c4061846613fa010c02300aa0514138806107f600840688411177a343c095806f1675018603080df042a16ac0378411044501961368044808f003c00180b101660d9c10081870596011c656821f19ed011e011805504320e2407d8de11c22011c13884b5040a083c5e140479a720fb46e34021804612fa00ec26f0089003e1ce80470042001c21380b301620d143e18537027611bc0ae81c503420dc422081c3075e0e3c1ae813d0812019400e80a9066e2cb46068c05001e30aa054c0b901ba05cc0708165076e02a4095829a8347137c69141338766333a023c047004311bc1ce8003016206941b3802100aa02cc0d38023158e18ec0d18133197e0fb4656413380ce34dc68e81331785069e60a806718490696152806705ca005c667402196ee00845b341a39a6a357c1158cf0831f003457b4187989e11e461d417f98a611dc627404381620182001c00308de010a0aaccd7001a2bf20a4c213196904de5d48211179104460888019002e2e5206fc0df0032005c5de4111982200545cd40df99b600545f4408f9b3211dc6d1404380060a7c047804301be02cc0888019199232a46628137181d044665d80211a35037e5b0801916f1010e001829f011e02cc021817f00ce0d9c5b880db16d9010e04783670222006401080df184634a41b28042822304442b680eb183d0446088825f01d6344a088ccb306ca07d2001c08f000612341f1831906be02c4284839d06ce044415580ab19ba00545f541118032005c15480ab177d038e2738b0700122f2a06bc0810d0d01b623c8bc6800702cc0014061837e038c0888b268017002c00c800d15e1002e65d800b160d000e03681a3011e01b40a4836700c2000c0c38b6316c22dcc5b8801704e2108c35786530c9e17846ff86e1024a05542be8349035e035a0c3c06d011e00640f88b7882ff2d7c00c8b7482930c8c00c81e8822f136c63c406d811e01b408b8c0f003230b2000c001046605fc0c38965031d045e08b828880ef113c66d406d80da023c03b81a5198a332c0a48cc8834b00646a58d4f1aa205261b281f906cd01de036808f022e01dc68a836503ea0d9a03bc00306ce0514138842301d238fc11a83651a2501b60478077034a01b40a48cba80db01b410f8cdc80db087c0368da4834b01dc121808f003206946658cc9046e0d9c112815d028a09cc41641a58032122c0ba821f078d03a60a28271034901de0b8848b034e05d403b8cdb1b4a368c1378e130ca617841b38423024d01de2458235011e00041b3822502ba0a1c0a286af105a193415e80770c1a2124422853301d1069e0478019048632e465b826f046a05741b38225028a20b20d2c4230565068e15a8b54833b120c23c8dd6832b3784279416b86be02aa08fcd4d08ee3522047c14b011e019c08f8092826f0d940b58366823f052c0ca808f00ce0d9c09b8cc506ca047a0cac29f011d06361f981fa811f023c0bcc48d02f1058630a816107c1023e047817189e2352423d8cba811f023c0ad8092811f052c047847b08f233741278cda811f052c1808179011e392c0b88238811f016404780b3004a09a462e417982de05d6282847282e3342c1b281d506de13ca0b7c04f02d3131c23b848319a5013e2428487009d04d623c82a08157108c29482710d023844055813482bf11e423d8b6282a3347c23c8d1a829714440ab413f8a2204e623d8d268267083c1c6413187760d3a091c495191d044600c82d2816f02dc655410f99ba11fc68840f1890e368205bc4851a55027e245840081370174171409988f23332008c067000e02dc03380f1002202bc1b3809b000a027c6088231021e335c12f846f16c6026466d410f800a07bc0ed8cdb19b20f541a583f90c01027e00883670136107c00280af00ce043c6668c11013e335a087c09b000a00441b380af01e2019c0f78cdb083e08cc30f8918802303c4008802f021e019c2378cdb08ee33641dd841f02620692087c0f1002200bc07cc06719a10046033801101f200141dd8ccd19ae107c17e868103b2245414c83a081f3019c0788011000a03e41dd8ccd05b20f4408740f983de001407c410f8d161802063c2d9073d00460088067018e2eca07cc06719b503c6033808700ce3302008c011000e019c05bcced000a333a008c067002202bc1b380b7000a03c413b8c1081e300140338cba816f00441b380af00ce330460b8029021e091a008c06701f202dc1f4811101e200140338c110776107c0088cd708ee33640918cdb03b204c6033800705320c341d0826309b1048e178835f04da1522008c00500ce076c00840f18222048c078802d000a019c3e483890d0a0b641dd8cdb05fa) (ReplayFast.packedGroup 6 0x2a401f80ad084202dc02d80d7016a030c2b786930f120072061c01b003e2d7a05bcadd01822b5a05ac065168d02b65ac8aed1742095414981d3003602da01fcb03007e31dc5b9806580360192054c02301522bc40718c6504aa031465440a9819601cc01180b506ce09c406b803d015202b205ac0cb0236032c1b9802301a21084061827106e602d401782f1175a2ccc66d85391cb6153a068c02f18cd02b60568af7018a32b2060c4210a32074c322864301fe1a4470883a101820b1a065c03d013103160e8801f055d02a60e080c50152092457940c597520ed465540ad99be2ec4007800915ed02360e68cdc807f02b4581403d811a00f4062819901620e7401f83a718ca0aa402d810d197e0d840ff8cc2807f02cc058839d01960d9c21d810d054a10ec015803f1959032e1a7811101d23032062c03d073a335c065834c807b03c401e8005011500f604680c5199e00f466840c5800e32aa046c08d033203ec05980b1018a303c6658c65055200ac3f18685082a32fc23c81f701bd031605880c5002e156a062c0b301a20314197851081f702cc07c408d811a03c666b800519f5023607d8cd119ba32ec13780f1011a32ac05781d118ce2eb46f984210c8a03fc34880bf012903ee00282ec81f3304465d8cdd065e32aa078ccbb06ce32ac074c02d07e1034665c802d01a1037e0ba853481a332e41f88c76811b304465d8cab07a608c4197808d19ba001c66740cb8196319a01ec361197632ac0e8803d18cd017e17c8102808f011c081403f86c2017c35c82f3007d032e65d843b1955030e1108160803b32ec66e801d16c502ee20e820c817333dc1278cf4816f0024209403d84da107c01e40ad80122efa04cc09919c502ae0db8244813b121c194813f0666003c12c801f00be027204fc3270aa90276000826880c30014030408f804a13840d540798602120c161850708b501761198eae801f0d9c02e800f199e003c1d9405d890e0c94007c17100e6003c001808f098607741e5802f00f2000c0ab805d00ce0044669405d8c16180434985e90d1a1b8420f805d054e0a1c70a857f05021b74116823108a60562047c073011e02742468511090e11e428e80db1a09027620085e70a22121c23c83f51a09023e039808f091a02b40ab803901b60ca2047c26d0802179c2f4826b040a02b40c183f51955018623c8d62808f0be40a3400f82e2003c01ac003005d003e001803508620a540b8808f00ba003c66e8b63195609c40308c11008e336c24682f1015e10041af8bad0bd2106433480c30409011e13881670dba335c2f4809e801f023c00780b9091a10042f285e9054e09c416381271c26083c0a982f1015e0f9c1af8be70a0202aa007c0cb011e011c245805d080217a404e82a7058e083c0578be9001e2f0204ec15d0486054c08381451065023e02e80031b2233445bf8d471a4a00940078d8f00c230f417880af06be02745f0406180ba08c4074400f8002003a023c2a7015a11ec6cc8b8106ca03f201ac035008e01841178507091a023c1f382cf1cf60b22047c171022a031201ac061091a00d2023c003008e022e11f8cd0808f000c243804680c301cc030808f0916022c73d84ca811f01cc243808a80c301cc045848702e2144423c851d02da34140308b6a811705c4045848b006b39ec01a408b8116336c5b18cd707be19f40ca8caa8117019c09c407380e6000c17640738006362423d8cd0808f03e469240038166000a01cccd701b6336a001c179000500de05880de806b013c0dc4021826e083c0a44003806a09d401a80bb0042058c01a8201004200d414f8151046e090c023800303ba39641d48535044a09f41438e8d1aa100d6010808b00e600d400181dd0796058c2458377007205fc119839903fa19ec0e4864d037613aa01ac03501160674047403580e6022c01b8003004207741e5848b06ee00d4136826f096e0a1a039c0730117011c0104037853e008201ac2310052089c30b8a56804300d413a8035055a00d401b8021023e0674045805b0a5d022e0e880290cba18ec0458ac68147017c02d833a81170e7400b847906a5008601b80350116028c05b8c851a9e35bc010801701622f6205bc1d10cba18dc6f680b7025a074432e86371bda18ec02f80b109ca00a40a78ac7002e2f6a05bc2871bbe31fa051c1d100ce3324033808b046e197431b8de11bda32ec65f85050052017c2a381b3036a098c29080b10712005c1c2403782a200d601b80a3006902a600f838a814700dc29d856d01b6034201bc037014602a401480b1015a11e46508bfd002e0b42056c0fb1b2902a627d8d28806f00dc039843b06cd01ce15b80b6806f01cc054803708760cbc65340a9815210ec19782a3192902a608b826d0d5e193c370808b034602a42d586b48117000c045831480e701cc01b843b00ce31d2039c505046a052c014843b03a203c40c88a571cf618dc131808b1bda1484039833a8117000c1b983410342022c1cd827f07b60efc189832b081602b4110829c81f711ec66b40f181e2101c64640f188f20a3a070c135187e121c60c40dd8a3a0ca466d40d18a26301a054c1211a5d003e138800e802733740098b3c801f00942344003801e000c0548163026502a6001800f02c60ac4023c5051cb1008e28a8cdc804309cc21b400f82e2)) (q (ReplayFast.packedGroup 6 0x2c40018c6901ee09da004c001001e00a400580b1002600545d0805b001a194c0048ac6801b002c0078013016200545d08003001a0004118867b1cea2ef40f78bbe8013003c0098015000208c4326864f1bc237b471781930012002c0588003001a000406c80d70086009c0448bb0802b003c000823106ce01a400a81410c9a193c6f08ded1c5e05dc1354015846206040bd826b1bc61a82009c007001602c4001800d0ad20054007800b000200a40588019006e005c15f826d0036125c0094019801e000413b83aa802b003c0008cd318de005c13b400f8a1e002c058800700da2f02003c487000d002e022808b03ae002c000823100ce121c143827700b6061419a400b80c2351a003c07f027e005423d8c8d04ee000607080b3000e00041e4834c8003001c0c4800b000e038405780b3002e121c0988cc1013600d40008ce108e600b42418cfd0a020412005c0e101660114003c00b01c200640b88007014602bc00780d7000a0d9c059801f012e333c57980010109007e0028367001e02bc059806700420a3404e848d003d001e07080050032001c14380af0016058c04b802317460afc107848101e6014c0918b5b03522cba011c0e1015e00140058163012e11ec6ca80e1015e001400c800b02c6025c0038287090a036c1fa86431c22081410782ef00462f9a00fc00f0102019c0028021063a027c329801f15c6010458a40218102019c5ef8b111b0e083c138801f0799006600281568017002c00c813f001600e400cc00501c20d440b88005015e00645d6806700d20bac5f5401982e209b402d802d000a02bc0598031001200f400c8ccf000e09ea00cc17100b600b41368031007a0024002841f005e26b45998cdb03de33740c5803319b2035c28080208017001407080af016605c4643805b04da011c0268049199a002c6b88019006200ac2568025168200cc056404d800a3482023c0051a420014643817101c202bc059804904da016c00280af016633340058019041e120418b84ad015209046bb8025015a2d040da8074807f058c0074031802a0c5a005cccd00ce35f2000c14b0916122406e80010232121c23c82ed0062002c6774031890e002417684790916046400380a502e20bfc68540018296058424480dd008e00c403383c908f6366c026806b02e2093c137800100c62e0405e803e809b019c23d8d9b0916158424480dd07a201740b840318916052c2b08161091203740b78cd319a20f44026805100620ebc063817080a3333c2458561091203746698cdd070605c2026c14b0012334400380a502e20bfc66e40478296122c0168072808b117c6924033814e108c13980328017002c1b3403380e204a409280d50b7e06d4340807a8057108c032402786ea07b2012c02d00f9008e2468112804315bc3498271012a10841d7812e803708c470e400b805a002a009c02b0169003601e80aa801705b402340098126006c045850f00260264004804d02d2001c007802103aa002c02283650066128c006400b800e015c0058cbf199e023c03c4021800e015c0128cf119ae05540e7839708260a2c33f8263036a014408e400b80420d9a004c04d0026002c01380230011009e0138cf08047008c043821f015e0a22022cccf001e063a005c04d0666003c022800b011a09bc02a404580b200942b78685008a107426b84ad1989011668a80451995015604680bb02a901360b481db02c6015c012801b009a33dc0e78367050a11b413980cf055e19142f08691024a025405f82e8809b058c2458169003601341b38285001e002c037808d0a0201541f3816b05e101360b48367004a051c02b80c900be01da022c365039e01640128045074a0944047804d0d7a03d4267407799b6023c65d406f801603ac03b4055801618841368054801b33540068afa804f0b7c0b1840e8027006c045850f002601bc02c8363004e03bc715855519b60bec17b82da80df004c037803d02d216d4050841104160b12050c5b5091201641b1833306020cf4084867d07963784050406f82e20d8c01181cf04c9004e00980070265004e05b817101720304013801300de0884208835f1c56042a009c0570026023c08540138026093c0ef40b7807a03240b4405580aa0b0200dc01b0ad202da060c18d049e043a05bc1710216143c0758366816b0f5c06686ae810f000c0438cc080c72b1c359865305e90126076800517b900ce1b281d300ae018c0da814d006618fc1a38359009214f200cc019002a2f72056cb87000a2dea055c00919cd01d61aa8074815309b4029409b801233ea04bc00919ad01ee19c8e04809f044c027405380a602aa039c3e5013101960db819e8083083c163403f88f6121c0298b4280730014655402186ca009404d40098986002200ec23707aa01041fc807a8013032c010800f003a0022017c41f0a5500860108af101c63194654801f049a025a010c009019601cc01783670042123408580db0a1d008613684010bce17a41fa82051cf60082017c133003b001c287401b807a006a004c03d0012006e0018098801305c4065835700460024045802f175a03045b1400981960024007837306ae00bc07c8cab05e200e2004c0a9001233045d58ccb15e2038c5b08c6500360154210856f0d261e2465d4009815200745d98af916d231b40048064803b) (q (ReplayFast.packedGroup 3 0x4003819700ce35d46cd803f1b2a323400e8d99091a013a004c171000200a400180050012019c23d8d9b191a09c400d4009800200a40018171000a0e74669801119ba034c00d400780060e7400080d9029612a40b880010462000c00280071bb638bc00486530406081c0be826d18cd00260c981c90002000c1e98171046200a40028e350bba18c410b821b01ce0c6c1af81430106040401d809100962b6a003c00100060f4c0b882310052001431d86391c6a17743488e110c62085c072821b0b1a0e8c101830907ee0e0422584330a2e281c736400382e2002c0588003001200340f98007001b0024000800f0016) (ReplayFast.packedGroup 1 0x14b02e200040038003000a0e74004819b0016334c6668011007e33741978cd68017000c00280090336))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21095 : (runProg 6 (evenMask 217) (s21095,get4 s21095 0) p21095).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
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
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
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
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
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
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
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
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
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
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2482 := (m.upC 47 1 [43, 63] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2484 := (m.upC 47 1 [39, 63] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2641 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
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
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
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
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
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
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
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
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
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
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5975 := (m.poolC false [3, 17] [63] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [15] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6311 := (m.poolC false [12, 33] [63] 0 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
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
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  intro h21 h50 h66 h67 h73 h77 h82 h83 h85 h89 h98 h110 h111 h116 h117
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := posOk (f:=f) (i:=73) ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mpr h73)
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u69 := (R u73 (R u65 Z28 65) 73)
  have u81 := (R u73 (R u65 Z31 65) 73)
  have u97 := (R u73 (R u65 Z32 65) 73)
  have u9 := (R u73 Z406 73)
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
  have good : Claims4 f s21095 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z5183,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R Z1275 u9 9) u17 17),(R (R Z6300 u77 77) u83 83),(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,⟨(R u112 Z2273 112),Z7291,(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3395⟩,⟨⟨Z315,Z5368,Z315,Z315⟩,⟨(R u32 Z1520 32),Z6572,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u50 (R u49 Z2529 49) 50),(R (R (R Z7438 u77 77) u89 89) u116 116),(R u50 (R u49 Z2529 49) 50),(R u50 (R u49 Z2529 49) 50)⟩,Z3666⟩,⟨⟨Z565,Z5603,Z565,Z565⟩,⟨Z1765,(R Z6804 u82 82),Z1765,Z1765⟩,⟨(R u113 Z2921 113),(R Z7551 u82 82),(R u113 Z2921 113),(R u113 Z2921 113)⟩,Z3886⟩,⟨⟨Z900,Z5858,Z900,Z900⟩,⟨(R u48 Z2035 48),(R (R Z7131 u98 98) u116 116),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z3147,(R (R Z7742 u98 98) u116 116),Z3147,Z3147⟩,Z5040⟩⟩,⟨⟨⟨(R u1 Z92 1),Z5230,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1356 u89 89),(R (R Z6352 u82 82) u83 83),(R Z1356 u89 89),(R Z1356 u89 89)⟩,⟨Z2314,(R Z7319 u82 82),Z2314,Z2314⟩,Z3447⟩,⟨⟨Z377,Z5414,Z377,Z377⟩,⟨Z1572,Z6640,Z1572,Z1572⟩,⟨Z2734,(R (R Z7475 u77 77) u116 116),Z2734,Z2734⟩,Z3719⟩,⟨⟨Z638,Z5705,Z638,Z638⟩,⟨Z1822,(R Z6891 u98 98),Z1822,Z1822⟩,⟨Z2988,(R (R Z7588 u83 83) u98 98),Z2988,Z2988⟩,Z4793⟩,⟨⟨(R (R (R Z1038 u82 82) u83 83) u116 116),(R Z5975 u82 82),(R (R (R Z1038 u82 82) u83 83) u116 116),(R (R (R Z1038 u82 82) u83 83) u116 116)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R Z7188 u77 77) u82 82),(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨Z3184,(R Z7765 u98 98),Z3184,Z3184⟩,Z5069⟩⟩,⟨⟨⟨Z186,Z5263,Z186,Z186⟩,⟨(R Z1409 u89 89),(R Z6416 u83 83),(R Z1409 u89 89),(R Z1409 u89 89)⟩,⟨(R u48 Z2362 48),(R Z7358 u98 98),(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3521⟩,⟨⟨Z478,Z5528,Z478,Z478⟩,⟨(R u96 Z1607 96),Z6696,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R Z2786 u114 114),(R (R Z7515 u82 82) u89 89),(R Z2786 u114 114),(R Z2786 u114 114)⟩,Z3829⟩,⟨⟨(R (R Z721 u77 77) u110 110),Z5744,(R (R Z721 u77 77) u110 110),(R (R Z721 u77 77) u110 110)⟩,⟨(R (R (R Z1920 u69 69) u97 97) u117 117),(R Z6992 u98 98),(R (R (R Z1920 u69 69) u97 97) u117 117),(R (R (R Z1920 u69 69) u97 97) u117 117)⟩,⟨Z3030,(R (R Z7622 u83 83) u116 116),Z3030,Z3030⟩,Z4909⟩,⟨⟨(R (R Z1142 u82 82) u85 85),(R Z6130 u98 98),(R (R Z1142 u82 82) u85 85),(R (R Z1142 u82 82) u85 85)⟩,⟨Z2172,(R (R Z7217 u83 83) u98 98),Z2172,Z2172⟩,⟨Z3264,(R Z7804 u116 116),Z3264,Z3264⟩,Z5111⟩⟩,⟨⟨⟨Z247,Z5305,Z247,Z247⟩,⟨(R u96 Z1458 96),(R Z6516 u89 89),(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u48 Z2467 48),Z7395,(R u48 Z2467 48),(R u48 Z2467 48)⟩,Z3614⟩,⟨⟨Z522,Z5562,Z522,Z522⟩,⟨(R u96 Z1650 96),(R Z6753 u89 89),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨Z2832,(R Z7532 u82 82),Z2832,Z2832⟩,Z3869⟩,⟨⟨(R (R Z774 u77 77) u111 111),Z5785,(R (R Z774 u77 77) u111 111),(R (R Z774 u77 77) u111 111)⟩,⟨Z1989,(R (R Z7084 u82 82) u89 89),Z1989,Z1989⟩,⟨Z3052,(R Z7710 u89 89),Z3052,Z3052⟩,Z4979⟩,⟨⟨(R u32 Z1203 32),Z6230,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2224,(R Z7250 u98 98),Z2224,Z2224⟩,Z3325,Z5146⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z5188,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1307,(R (R Z6312 u77 77) u98 98),Z1307,Z1307⟩,⟨(R u112 Z2281 112),(R (R Z7301 u77 77) u116 116),(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3417⟩,⟨⟨(R (R Z347 u67 67) u69 69),Z5376,(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,⟨(R u32 Z1531 32),Z6592,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u113 Z2612 113),(R (R Z7445 u77 77) u98 98),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3680⟩,⟨⟨Z593,Z5657,Z593,Z593⟩,⟨(R (R Z1791 u33 33) u51 51),(R Z6830 u89 89),(R (R Z1791 u33 33) u51 51),(R (R Z1791 u33 33) u51 51)⟩,⟨(R u113 Z2933 113),(R (R Z7555 u82 82) u116 116),(R u113 Z2933 113),(R u113 Z2933 113)⟩,Z4745⟩,⟨⟨Z953,Z5865,Z953,Z953⟩,⟨(R u48 Z2047 48),Z7145,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R Z3155 u117 117),(R (R Z7748 u98 98) u116 116),(R Z3155 u117 117),(R Z3155 u117 117)⟩,Z5056⟩⟩,⟨⟨⟨(R u1 Z102 1),Z5241,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1360,(R Z6368 u82 82),Z1360,Z1360⟩,⟨(R (R Z2342 u110 110) u111 111),(R (R Z7326 u83 83) u116 116),(R (R Z2342 u110 110) u111 111),(R (R Z2342 u110 110) u111 111)⟩,Z3454⟩,⟨⟨Z403,Z5459,Z403,Z403⟩,⟨(R u32 Z1576 32),(R Z6656 u116 116),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2749,(R (R (R Z7490 u82 82) u83 83) u89 89),Z2749,Z2749⟩,Z3758⟩,⟨⟨Z671,Z5715,Z671,Z671⟩,⟨Z1851,Z6914,Z1851,Z1851⟩,⟨Z2995,(R (R Z7593 u83 83) u98 98),Z2995,Z2995⟩,Z4854⟩,⟨⟨(R u21 Z1044 21),Z6034,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨Z2121,(R (R Z7202 u82 82) u83 83),Z2121,Z2121⟩,⟨Z3211,Z7772,Z3211,Z3211⟩,Z5078⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z5267,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,⟨(R u32 Z1420 32),(R Z6432 u83 83),(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u48 Z2404 48),Z7362,(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3531⟩,⟨⟨(R u73 Z486 73),Z5537,(R u73 Z486 73),(R u73 Z486 73)⟩,⟨(R u32 Z1631 32),Z6712,(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨Z2797,(R (R Z7520 u82 82) u89 89),Z2797,Z2797⟩,Z3852⟩,⟨⟨Z737,Z5749,Z737,Z737⟩,⟨Z1930,(R Z7042 u89 89),Z1930,Z1930⟩,⟨Z3034,(R (R (R Z7691 u89 89) u98 98) u116 116),Z3034,Z3034⟩,Z4916⟩,⟨⟨Z1148,(R Z6146 u116 116),Z1148,Z1148⟩,⟨(R (R Z2188 u98 98) u110 110),(R Z7224 u83 83),(R (R Z2188 u98 98) u110 110),(R (R Z2188 u98 98) u110 110)⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7815,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩,Z5126⟩⟩,⟨⟨⟨Z267,Z5330,Z267,Z267⟩,⟨(R u21 Z1477 21),(R Z6536 u98 98),(R u21 Z1477 21),(R u21 Z1477 21)⟩,⟨(R u112 Z2483 112),(R (R Z7402 u77 77) u82 82),(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3618⟩,⟨⟨(R Z538 u9 9),Z5566,(R Z538 u9 9),(R Z538 u9 9)⟩,⟨(R u96 Z1654 96),(R Z6765 u82 82),(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R Z2837 u117 117),(R Z7536 u82 82),(R Z2837 u117 117),(R Z2837 u117 117)⟩,Z3873⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5816,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1996,(R Z7088 u82 82),Z1996,Z1996⟩,⟨Z3078,(R (R Z7718 u89 89) u116 116),Z3078,Z3078⟩,Z5000⟩,⟨⟨(R u32 Z1218 32),Z6260,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R Z2236 u111 111),(R Z7255 u98 98),(R Z2236 u111 111),(R Z2236 u111 111)⟩,Z3331,Z5151⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z5202,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1316,(R (R Z6326 u77 77) u116 116),Z1316,Z1316⟩,⟨Z2295,(R (R Z7310 u82 82) u98 98),Z2295,Z2295⟩,Z3428⟩,⟨⟨(R (R Z352 u67 67) u69 69),Z5389,(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,⟨(R u32 Z1535 32),(R Z6606 u116 116),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u50 Z2639 50),(R (R Z7449 u77 77) u98 98),(R u50 Z2639 50),(R u50 Z2639 50)⟩,Z3704⟩,⟨⟨Z614,Z5668,Z614,Z614⟩,⟨Z1808,(R Z6840 u98 98),Z1808,Z1808⟩,⟨Z2959,(R Z7560 u82 82),Z2959,Z2959⟩,Z4757⟩,⟨⟨(R (R Z962 u17 17) u51 51),Z5871,(R (R Z962 u17 17) u51 51),(R (R Z962 u17 17) u51 51)⟩,⟨(R u112 Z2061 112),(R Z7159 u116 116),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z3163,(R Z7753 u98 98),Z3163,Z3163⟩,Z5060⟩⟩,⟨⟨⟨Z146,Z5250,Z146,Z146⟩,⟨Z1374,(R (R Z6380 u82 82) u116 116),Z1374,Z1374⟩,⟨(R (R Z2346 u77 77) u110 110),(R Z7346 u89 89),(R (R Z2346 u77 77) u110 110),(R (R Z2346 u77 77) u110 110)⟩,Z3462⟩,⟨⟨(R u73 (R u65 Z441 65) 73),Z5480,(R u73 (R u65 Z441 65) 73),(R u73 (R u65 Z441 65) 73)⟩,⟨(R u32 Z1581 32),(R Z6670 u116 116),(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2754,(R (R (R Z7495 u82 82) u83 83) u116 116),Z2754,Z2754⟩,Z3762⟩,⟨⟨Z679,Z5730,Z679,Z679⟩,⟨(R (R Z1870 u98 98) u116 116),(R (R Z6948 u82 82) u89 89),(R (R Z1870 u98 98) u116 116),(R (R Z1870 u98 98) u116 116)⟩,⟨Z2999,(R (R Z7599 u83 83) u116 116),Z2999,Z2999⟩,Z4862⟩,⟨⟨(R (R u21 (R Z1067 u17 17) 21) u53 53),Z6084,(R (R u21 (R Z1067 u17 17) 21) u53 53),(R (R u21 (R Z1067 u17 17) 21) u53 53)⟩,⟨Z2141,(R Z7207 u82 82),Z2141,Z2141⟩,⟨Z3235,(R Z7782 u116 116),Z3235,Z3235⟩,Z5083⟩⟩,⟨⟨⟨(R u1 Z199 1),Z5280,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u32 Z1431 32),(R Z6446 u83 83),(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u48 Z2408 48),Z7373,(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3559⟩,⟨⟨(R u73 Z492 73),Z5541,(R u73 Z492 73),(R u73 Z492 73)⟩,⟨(R u32 Z1642 32),Z6728,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨Z2818,(R (R Z7524 u82 82) u98 98),Z2818,Z2818⟩,Z3859⟩,⟨⟨Z741,Z5761,Z741,Z741⟩,⟨Z1953,(R Z7054 u82 82),Z1953,Z1953⟩,⟨Z3042,(R (R Z7696 u89 89) u98 98),Z3042,Z3042⟩,Z4927⟩,⟨⟨(R u21 Z1161 21),Z6164,(R u21 Z1161 21),(R u21 Z1161 21)⟩,⟨Z2203,(R Z7241 u89 89),Z2203,Z2203⟩,⟨(R u112 (R u96 Z3310 96) 112),(R Z7821 u116 116),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩,Z5138⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z5337,(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,⟨Z1485,(R (R Z6548 u98 98) u116 116),Z1485,Z1485⟩,⟨(R u113 Z2512 113),(R (R Z7407 u77 77) u82 82),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3641⟩,⟨⟨Z544,Z5577,Z544,Z544⟩,⟨(R u96 Z1658 96),(R (R Z6795 u82 82) u89 89),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨Z2864,(R Z7542 u82 82),Z2864,Z2864⟩,Z3877⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5839,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z2015,(R Z7093 u82 82),Z2015,Z2015⟩,⟨(R Z3104 u116 116),(R Z7733 u98 98),(R Z3104 u116 116),(R Z3104 u116 116)⟩,Z5014⟩,⟨⟨(R u96 Z1232 96),Z6276,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u48 Z2243 48),Z7262,(R u48 Z2243 48),(R u48 Z2243 48)⟩,Z3339,Z5160⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z5221,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1333,(R Z6336 u77 77),Z1333,Z1333⟩,⟨Z2310,(R (R Z7314 u82 82) u116 116),Z2310,Z2310⟩,Z3437⟩,⟨⟨Z366,Z5401,Z366,Z366⟩,⟨(R u96 Z1556 96),Z6624,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2645,(R (R Z7462 u77 77) u116 116),Z2645,Z2645⟩,Z3710⟩,⟨⟨Z628,Z5694,Z628,Z628⟩,⟨(R (R Z1817 u67 67) u97 97),(R Z6863 u116 116),(R (R Z1817 u67 67) u97 97),(R (R Z1817 u67 67) u97 97)⟩,⟨Z2978,(R Z7565 u82 82),Z2978,Z2978⟩,Z4774⟩,⟨⟨Z999,Z5934,Z999,Z999⟩,⟨(R u112 Z2070 112),(R Z7177 u89 89),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z3179,(R (R Z7757 u98 98) u116 116),Z3179,Z3179⟩,Z5065⟩⟩,⟨⟨⟨Z160,Z5259,Z160,Z160⟩,⟨Z1383,(R Z6398 u82 82),Z1383,Z1383⟩,⟨(R u48 Z2352 48),(R Z7353 u98 98),(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3503⟩,⟨⟨Z471,Z5508,Z471,Z471⟩,⟨(R u96 Z1601 96),Z6684,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z2780,(R (R Z7500 u82 82) u83 83),Z2780,Z2780⟩,Z3821⟩,⟨⟨Z695,Z5740,Z695,Z695⟩,⟨(R (R Z1894 u33 33) u53 53),(R Z6956 u82 82),(R (R Z1894 u33 33) u53 53),(R (R Z1894 u33 33) u53 53)⟩,⟨Z3018,(R Z7611 u83 83),Z3018,Z3018⟩,Z4899⟩,⟨⟨(R u21 Z1102 21),(R Z6112 u77 77),(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨Z2156,(R Z7211 u82 82),Z2156,Z2156⟩,⟨Z3252,(R Z7797 u116 116),Z3252,Z3252⟩,Z5100⟩⟩,⟨⟨⟨(R u1 Z207 1),Z5298,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u96 Z1446 96),(R Z6504 u89 89),(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u48 Z2457 48),(R Z7384 u116 116),(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3566⟩,⟨⟨Z512,Z5547,Z512,Z512⟩,⟨(R u96 Z1646 96),(R Z6735 u83 83),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2822,(R (R Z7528 u82 82) u98 98),Z2822,Z2822⟩,Z3863⟩,⟨⟨Z749,Z5770,Z749,Z749⟩,⟨(R (R Z1971 u98 98) u110 110),(R (R Z7068 u77 77) u82 82),(R (R Z1971 u98 98) u110 110),(R (R Z1971 u98 98) u110 110)⟩,⟨Z3047,(R Z7703 u89 89),Z3047,Z3047⟩,Z4935⟩,⟨⟨(R (R Z1195 u83 83) u85 85),Z6202,(R (R Z1195 u83 83) u85 85),(R (R Z1195 u83 83) u85 85)⟩,⟨Z2212,(R Z7246 u89 89),Z2212,Z2212⟩,Z3321,Z5142⟩⟩,⟨⟨⟨Z300,Z5357,Z300,Z300⟩,⟨(R (R Z1515 u77 77) u89 89),(R Z6560 u98 98),(R (R Z1515 u77 77) u89 89),(R (R Z1515 u77 77) u89 89)⟩,⟨(R u50 (R u49 Z2525 49) 50),(R (R (R Z7413 u77 77) u83 83) u98 98),(R u50 (R u49 Z2525 49) 50),(R u50 (R u49 Z2525 49) 50)⟩,Z3651⟩,⟨⟨(R u73 Z551 73),Z5583,(R u73 Z551 73),(R u73 Z551 73)⟩,⟨(R u50 Z1729 50),(R Z6799 u82 82),(R u50 Z1729 50),(R u50 Z1729 50)⟩,⟨Z2876,(R (R Z7546 u82 82) u116 116),Z2876,Z2876⟩,Z3881⟩,⟨⟨(R u50 Z896 50),Z5849,(R u50 Z896 50),(R u50 Z896 50)⟩,⟨(R Z2024 u111 111),(R (R Z7118 u89 89) u98 98),(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨Z3115,(R Z7737 u98 98),Z3115,Z3115⟩,Z5029⟩,⟨⟨(R u96 Z1241 96),Z6288,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u48 Z2254 48),Z7270,(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3388,Z5173⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z5184,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R Z6308 u77 77) u89 89),(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨(R u112 Z2274 112),(R (R Z7293 u77 77) u82 82),(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3397⟩,⟨⟨Z320,Z5369,Z320,Z320⟩,⟨(R u32 Z1521 32),(R Z6580 u116 116),(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u50 (R u49 Z2530 49) 50),(R (R Z7441 u77 77) u89 89),(R u50 (R u49 Z2530 49) 50),(R u50 (R u49 Z2530 49) 50)⟩,Z3668⟩,⟨⟨Z588,Z5649,Z588,Z588⟩,⟨(R (R Z1786 u33 33) u51 51),(R Z6805 u82 82),(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u113 Z2924 113),(R (R Z7552 u82 82) u116 116),(R u113 Z2924 113),(R u113 Z2924 113)⟩,Z4733⟩,⟨⟨(R u50 Z901 50),Z5859,(R u50 Z901 50),(R u50 Z901 50)⟩,⟨(R u48 Z2038 48),(R Z7133 u98 98),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R Z3152 u117 117),(R Z7744 u98 98),(R Z3152 u117 117),(R Z3152 u117 117)⟩,Z5043⟩⟩,⟨⟨⟨(R u1 Z99 1),Z5231,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R (R Z1357 u82 82) u89 89),(R (R Z6360 u82 82) u89 89),(R (R Z1357 u82 82) u89 89),(R (R Z1357 u82 82) u89 89)⟩,⟨Z2315,(R (R Z7322 u83 83) u98 98),Z2315,Z2315⟩,Z3449⟩,⟨⟨Z378,Z5417,Z378,Z378⟩,⟨(R u32 Z1573 32),Z6644,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u50 Z2746 50),(R (R Z7478 u77 77) u116 116),(R u50 Z2746 50),(R u50 Z2746 50)⟩,Z3724⟩,⟨⟨(R Z639 u9 9),Z5706,(R Z639 u9 9),(R Z639 u9 9)⟩,⟨Z1828,(R Z6903 u82 82),Z1828,Z1828⟩,⟨Z2991,(R (R Z7589 u83 83) u98 98),Z2991,Z2991⟩,Z4797⟩,⟨⟨(R (R (R Z1039 u82 82) u83 83) u116 116),(R Z5992 u98 98),(R (R (R Z1039 u82 82) u83 83) u116 116),(R (R (R Z1039 u82 82) u83 83) u116 116)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R Z7192 u77 77) u98 98),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨Z3189,(R Z7766 u98 98),Z3189,Z3189⟩,Z5070⟩⟩,⟨⟨⟨Z187,Z5264,Z187,Z187⟩,⟨(R (R Z1410 u83 83) u89 89),(R Z6420 u83 83),(R (R Z1410 u83 83) u89 89),(R (R Z1410 u83 83) u89 89)⟩,⟨(R u48 Z2364 48),(R Z7359 u98 98),(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3522⟩,⟨⟨Z479,Z5529,Z479,Z479⟩,⟨(R u96 Z1608 96),Z6698,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨Z2787,(R (R (R Z7516 u82 82) u89 89) u116 116),Z2787,Z2787⟩,Z3830⟩,⟨⟨Z724,Z5745,Z724,Z724⟩,⟨(R (R (R Z1922 u69 69) u97 97) u117 117),(R (R Z6995 u98 98) u116 116),(R (R (R Z1922 u69 69) u97 97) u117 117),(R (R (R Z1922 u69 69) u97 97) u117 117)⟩,⟨Z3031,(R (R Z7688 u89 89) u98 98),Z3031,Z3031⟩,Z4910⟩,⟨⟨(R (R Z1143 u82 82) u85 85),(R Z6132 u98 98),(R (R Z1143 u82 82) u85 85),(R (R Z1143 u82 82) u85 85)⟩,⟨(R (R Z2184 u98 98) u110 110),(R Z7219 u83 83),(R (R Z2184 u98 98) u110 110),(R (R Z2184 u98 98) u110 110)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z7805 u116 116),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩,Z5114⟩⟩,⟨⟨⟨Z261,Z5306,Z261,Z261⟩,⟨Z1466,(R Z6524 u89 89),Z1466,Z1466⟩,⟨(R u48 Z2471 48),(R (R (R Z7398 u77 77) u82 82) u83 83),(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3615⟩,⟨⟨Z531,Z5563,Z531,Z531⟩,⟨(R u96 Z1651 96),(R Z6754 u98 98),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨Z2833,(R (R Z7533 u82 82) u116 116),Z2833,Z2833⟩,Z3870⟩,⟨⟨Z777,Z5788,Z777,Z777⟩,⟨Z1990,(R (R Z7085 u82 82) u98 98),Z1990,Z1990⟩,⟨Z3054,(R (R Z7712 u89 89) u116 116),Z3054,Z3054⟩,Z4985⟩,⟨⟨(R u32 Z1206 32),(R Z6238 u82 82),(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z2229,(R (R Z7251 u98 98) u116 116),Z2229,Z2229⟩,Z3326,Z5147⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z5189,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1310,(R Z6316 u77 77),Z1310,Z1310⟩,⟨(R u112 Z2285 112),(R Z7304 u77 77),(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3418⟩,⟨⟨(R (R Z348 u67 67) u69 69),Z5378,(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,⟨(R u32 Z1532 32),Z6598,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u113 Z2613 113),(R (R Z7446 u77 77) u98 98),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3699⟩,⟨⟨Z600,Z5658,Z600,Z600⟩,⟨Z1796,(R (R Z6833 u89 89) u116 116),Z1796,Z1796⟩,⟨(R u113 Z2936 113),(R (R Z7556 u82 82) u116 116),(R u113 Z2936 113),(R u113 Z2936 113)⟩,Z4749⟩,⟨⟨(R Z957 u17 17),Z5866,(R Z957 u17 17),(R Z957 u17 17)⟩,⟨(R u48 Z2048 48),(R Z7146 u116 116),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R Z3156 u117 117),(R Z7750 u98 98),(R Z3156 u117 117),(R Z3156 u117 117)⟩,Z5057⟩⟩,⟨⟨⟨(R u1 Z103 1),Z5242,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1363,(R Z6372 u82 82),Z1363,Z1363⟩,⟨(R (R (R Z2343 u77 77) u110 110) u111 111),(R Z7329 u83 83),(R (R (R Z2343 u77 77) u110 110) u111 111),(R (R (R Z2343 u77 77) u110 110) u111 111)⟩,Z3455⟩,⟨⟨Z404,Z5463,Z404,Z404⟩,⟨(R u32 Z1578 32),(R Z6660 u116 116),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2750,(R (R (R Z7491 u82 82) u83 83) u98 98),Z2750,Z2750⟩,Z3759⟩,⟨⟨Z676,Z5720,Z676,Z676⟩,⟨Z1853,(R Z6918 u82 82),Z1853,Z1853⟩,⟨(R Z2996 u114 114),(R (R Z7594 u83 83) u98 98),(R Z2996 u114 114),(R Z2996 u114 114)⟩,Z4858⟩,⟨⟨(R u21 Z1056 21),(R Z6044 u77 77),(R u21 Z1056 21),(R u21 Z1056 21)⟩,⟨(R u73 Z2122 73),(R (R Z7204 u82 82) u89 89),(R u73 Z2122 73),(R u73 Z2122 73)⟩,⟨Z3222,Z7774,Z3222,Z3222⟩,Z5080⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z5269,(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,⟨(R u32 Z1425 32),(R Z6436 u83 83),(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u48 Z2405 48),(R Z7364 u116 116),(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3542⟩,⟨⟨(R u73 Z488 73),Z5538,(R u73 Z488 73),(R u73 Z488 73)⟩,⟨(R u32 Z1636 32),Z6713,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨Z2807,(R (R Z7521 u82 82) u89 89),Z2807,Z2807⟩,Z3854⟩,⟨⟨Z738,Z5750,Z738,Z738⟩,⟨Z1937,(R Z7043 u98 98),Z1937,Z1937⟩,⟨Z3035,(R (R Z7693 u89 89) u98 98),Z3035,Z3035⟩,Z4921⟩,⟨⟨(R u21 Z1149 21),(R Z6148 u116 116),(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨Z2189,(R (R Z7238 u89 89) u98 98),Z2189,Z2189⟩,⟨(R u112 (R u96 Z3300 96) 112),Z7816,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩,Z5127⟩⟩,⟨⟨⟨Z269,Z5332,Z269,Z269⟩,⟨Z1482,(R Z6540 u98 98),Z1482,Z1482⟩,⟨(R u112 Z2484 112),(R (R Z7403 u77 77) u82 82),(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3619⟩,⟨⟨(R u73 Z539 73),Z5573,(R u73 Z539 73),(R u73 Z539 73)⟩,⟨(R u96 Z1655 96),(R Z6766 u83 83),(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R Z2839 u117 117),(R Z7537 u82 82),(R Z2839 u117 117),(R Z2839 u117 117)⟩,Z3874⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5819,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z2002,(R (R Z7089 u82 82) u116 116),Z2002,Z2002⟩,⟨Z3081,(R (R Z7719 u89 89) u116 116),Z3081,Z3081⟩,Z5001⟩,⟨⟨(R u32 Z1219 32),(R Z6270 u116 116),(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R Z2238 u111 111),(R Z7256 u98 98),(R Z2238 u111 111),(R Z2238 u111 111)⟩,Z3333,Z5152⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z5203,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1317,(R (R Z6328 u77 77) u116 116),Z1317,Z1317⟩,⟨Z2302,(R Z7311 u82 82),Z2302,Z2302⟩,Z3430⟩,⟨⟨Z353,Z5393,Z353,Z353⟩,⟨(R u96 Z1546 96),(R Z6608 u116 116),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u50 Z2641 50),(R (R Z7450 u77 77) u98 98),(R u50 Z2641 50),(R u50 Z2641 50)⟩,Z3706⟩,⟨⟨Z617,Z5669,Z617,Z617⟩,⟨(R (R Z1813 u67 67) u97 97),(R (R Z6842 u98 98) u116 116),(R (R Z1813 u67 67) u97 97),(R (R Z1813 u67 67) u97 97)⟩,⟨Z2962,(R Z7562 u82 82),Z2962,Z2962⟩,Z4758⟩,⟨⟨Z989,Z5872,Z989,Z989⟩,⟨(R u112 Z2064 112),(R Z7161 u116 116),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z3165,(R (R Z7754 u98 98) u116 116),Z3165,Z3165⟩,Z5061⟩⟩,⟨⟨⟨Z152,Z5253,Z152,Z152⟩,⟨Z1375,(R Z6388 u82 82),Z1375,Z1375⟩,⟨(R u48 Z2349 48),(R (R Z7347 u89 89) u116 116),(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3467⟩,⟨⟨(R u73 (R u65 Z447 65) 73),Z5488,(R u73 (R u65 Z447 65) 73),(R u73 (R u65 Z447 65) 73)⟩,⟨(R u32 Z1582 32),(R Z6672 u116 116),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2774,(R (R Z7497 u82 82) u83 83),Z2774,Z2774⟩,Z3763⟩,⟨⟨Z680,Z5731,Z680,Z680⟩,⟨Z1871,(R (R Z6949 u82 82) u98 98),Z1871,Z1871⟩,⟨Z3005,(R (R Z7606 u83 83) u116 116),Z3005,Z3005⟩,Z4864⟩,⟨⟨(R (R u21 (R Z1068 u17 17) 21) u53 53),Z6096,(R (R u21 (R Z1068 u17 17) 21) u53 53),(R (R u21 (R Z1068 u17 17) 21) u53 53)⟩,⟨Z2144,(R Z7208 u82 82),Z2144,Z2144⟩,⟨Z3236,(R Z7783 u116 116),Z3236,Z3236⟩,Z5086⟩⟩,⟨⟨⟨(R u21 (R u1 Z200 1) 21),Z5287,(R u21 (R u1 Z200 1) 21),(R u21 (R u1 Z200 1) 21)⟩,⟨(R u32 Z1432 32),(R Z6448 u83 83),(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u48 Z2409 48),Z7374,(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3560⟩,⟨⟨(R u73 Z495 73),Z5543,(R u73 Z495 73),(R u73 Z495 73)⟩,⟨(R u96 Z1643 96),Z6730,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2819,(R (R (R Z7525 u82 82) u98 98) u116 116),Z2819,Z2819⟩,Z3860⟩,⟨⟨Z745,Z5764,Z745,Z745⟩,⟨Z1954,(R Z7055 u83 83),Z1954,Z1954⟩,⟨Z3043,(R (R Z7699 u89 89) u116 116),Z3043,Z3043⟩,Z4929⟩,⟨⟨(R u21 Z1164 21),Z6168,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨Z2204,(R (R Z7242 u89 89) u116 116),Z2204,Z2204⟩,⟨Z3317,Z7827,Z3317,Z3317⟩,Z5139⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z5339,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨(R u21 Z1486 21),(R Z6552 u98 98),(R u21 Z1486 21),(R u21 Z1486 21)⟩,⟨(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114) u117 117),(R (R Z7408 u77 77) u82 82),(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114) u117 117),(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114) u117 117)⟩,Z3644⟩,⟨⟨Z545,Z5580,Z545,Z545⟩,⟨(R u50 Z1724 50),(R (R Z6796 u82 82) u98 98),(R u50 Z1724 50),(R u50 Z1724 50)⟩,⟨Z2865,(R Z7543 u82 82),Z2865,Z2865⟩,Z3878⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5841,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z2016,(R Z7094 u82 82),Z2016,Z2016⟩,⟨Z3105,(R Z7734 u98 98),Z3105,Z3105⟩,Z5015⟩,⟨⟨(R u96 Z1235 96),Z6278,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u48 Z2248 48),Z7265,(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3341,Z5164⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z5224,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1352,(R Z6340 u77 77),Z1352,Z1352⟩,⟨Z2311,(R Z7316 u82 82),Z2311,Z2311⟩,Z3439⟩,⟨⟨Z372,Z5404,Z372,Z372⟩,⟨(R u96 Z1557 96),Z6628,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2646,(R Z7465 u77 77),Z2646,Z2646⟩,Z3713⟩,⟨⟨Z632,Z5697,Z632,Z632⟩,⟨Z1818,(R Z6870 u116 116),Z1818,Z1818⟩,⟨Z2979,(R (R (R Z7578 u83 83) u89 89) u98 98),Z2979,Z2979⟩,Z4779⟩,⟨⟨Z1005,Z5942,Z1005,Z1005⟩,⟨(R u112 Z2071 112),(R Z7178 u98 98),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z3180,(R (R Z7758 u98 98) u116 116),Z3180,Z3180⟩,Z5066⟩⟩,⟨⟨⟨Z161,Z5260,Z161,Z161⟩,⟨Z1385,(R Z6400 u82 82),Z1385,Z1385⟩,⟨(R u48 Z2359 48),(R Z7354 u98 98),(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z3505⟩,⟨⟨Z472,Z5521,Z472,Z472⟩,⟨(R u96 Z1602 96),Z6686,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R (R Z2781 u114 114) u117 117),(R (R (R Z7512 u82 82) u89 89) u98 98),(R (R Z2781 u114 114) u117 117),(R (R Z2781 u114 114) u117 117)⟩,Z3823⟩,⟨⟨Z697,Z5741,Z697,Z697⟩,⟨(R (R Z1896 u33 33) u53 53),(R Z6957 u82 82),(R (R Z1896 u33 33) u53 53),(R (R Z1896 u33 33) u53 53)⟩,⟨(R (R Z3023 u51 51) u57 57),(R (R Z7612 u83 83) u116 116),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩,Z4900⟩,⟨⟨Z1121,(R Z6118 u83 83),Z1121,Z1121⟩,⟨Z2159,(R Z7212 u82 82),Z2159,Z2159⟩,⟨(R Z3260 u111 111),Z7799,(R Z3260 u111 111),(R Z3260 u111 111)⟩,Z5101⟩⟩,⟨⟨⟨(R u21 (R u1 Z211 1) 21),Z5301,(R u21 (R u1 Z211 1) 21),(R u21 (R u1 Z211 1) 21)⟩,⟨(R u96 Z1450 96),(R Z6508 u89 89),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u48 Z2458 48),(R Z7385 u116 116),(R u48 Z2458 48),(R u48 Z2458 48)⟩,Z3572⟩,⟨⟨Z517,Z5548,Z517,Z517⟩,⟨(R u96 Z1647 96),(R Z6738 u98 98),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨Z2823,(R (R Z7529 u82 82) u98 98),Z2823,Z2823⟩,Z3864⟩,⟨⟨Z767,Z5772,Z767,Z767⟩,⟨(R (R Z1972 u98 98) u110 110),(R (R Z7072 u77 77) u98 98),(R (R Z1972 u98 98) u110 110),(R (R Z1972 u98 98) u110 110)⟩,⟨Z3048,(R Z7705 u89 89),Z3048,Z3048⟩,Z4936⟩,⟨⟨(R (R Z1196 u83 83) u85 85),(R Z6212 u116 116),(R (R Z1196 u83 83) u85 85),(R (R Z1196 u83 83) u85 85)⟩,⟨Z2217,(R Z7247 u89 89),Z2217,Z2217⟩,Z3322,Z5143⟩⟩,⟨⟨⟨Z308,Z5359,Z308,Z308⟩,⟨(R (R Z1516 u77 77) u85 85),(R Z6564 u98 98),(R (R Z1516 u77 77) u85 85),(R (R Z1516 u77 77) u85 85)⟩,⟨(R u50 (R u49 Z2526 49) 50),(R (R (R Z7417 u77 77) u83 83) u116 116),(R u50 (R u49 Z2526 49) 50),(R u50 (R u49 Z2526 49) 50)⟩,Z3658⟩,⟨⟨(R u73 Z554 73),Z5585,(R u73 Z554 73),(R u73 Z554 73)⟩,⟨(R u50 Z1731 50),(R Z6801 u82 82),(R u50 Z1731 50),(R u50 Z1731 50)⟩,⟨Z2890,(R Z7548 u82 82),Z2890,Z2890⟩,Z3882⟩,⟨⟨Z897,Z5852,Z897,Z897⟩,⟨(R Z2025 u111 111),(R Z7128 u98 98),(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨Z3121,(R Z7739 u98 98),Z3121,Z3121⟩,Z5032⟩,⟨⟨(R u96 Z1242 96),Z6290,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u48 Z2255 48),(R Z7272 u116 116),(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3390,Z5174⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),Z5185,(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33)⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R Z6310 u77 77) u98 98),(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨(R u112 Z2279 112),(R (R Z7294 u77 77) u83 83),(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3399⟩,⟨⟨Z323,Z5370,Z323,Z323⟩,⟨(R u32 Z1522 32),Z6584,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u50 (R u49 Z2531 49) 50),(R (R Z7442 u77 77) u89 89),(R u50 (R u49 Z2531 49) 50),(R u50 (R u49 Z2531 49) 50)⟩,Z3670⟩,⟨⟨Z590,Z5652,Z590,Z590⟩,⟨(R (R Z1788 u33 33) u51 51),(R (R Z6808 u83 83) u98 98),(R (R Z1788 u33 33) u51 51),(R (R Z1788 u33 33) u51 51)⟩,⟨(R u113 Z2927 113),(R (R Z7553 u82 82) u116 116),(R u113 Z2927 113),(R u113 Z2927 113)⟩,Z4741⟩,⟨⟨(R u50 Z902 50),Z5862,(R u50 Z902 50),(R u50 Z902 50)⟩,⟨(R u48 Z2039 48),(R Z7135 u98 98),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R Z3153 u117 117),(R Z7745 u98 98),(R Z3153 u117 117),(R Z3153 u117 117)⟩,Z5052⟩⟩,⟨⟨⟨(R u1 Z100 1),Z5235,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R (R Z1358 u82 82) u89 89),(R (R Z6362 u82 82) u98 98),(R (R Z1358 u82 82) u89 89),(R (R Z1358 u82 82) u89 89)⟩,⟨Z2319,(R Z7324 u83 83),Z2319,Z2319⟩,Z3451⟩,⟨⟨Z379,Z5454,Z379,Z379⟩,⟨(R u32 Z1574 32),Z6648,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u50 Z2747 50),(R Z7487 u77 77),(R u50 Z2747 50),(R u50 Z2747 50)⟩,Z3733⟩,⟨⟨(R Z643 u9 9),Z5708,(R Z643 u9 9),(R Z643 u9 9)⟩,⟨Z1834,(R Z6906 u89 89),Z1834,Z1834⟩,⟨(R Z2993 u114 114),(R (R Z7590 u83 83) u98 98),(R Z2993 u114 114),(R Z2993 u114 114)⟩,Z4816⟩,⟨⟨(R (R Z1040 u83 83) u116 116),Z5996,(R (R Z1040 u83 83) u116 116),(R (R Z1040 u83 83) u116 116)⟩,⟨Z2110,(R Z7194 u77 77),Z2110,Z2110⟩,⟨(R Z3208 u110 110),(R Z7768 u98 98),(R Z3208 u110 110),(R Z3208 u110 110)⟩,Z5071⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z5265,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,⟨(R (R Z1412 u83 83) u89 89),(R Z6424 u83 83),(R (R Z1412 u83 83) u89 89),(R (R Z1412 u83 83) u89 89)⟩,⟨(R u48 Z2402 48),(R Z7360 u98 98),(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3524⟩,⟨⟨(R Z481 u9 9),Z5533,(R Z481 u9 9),(R Z481 u9 9)⟩,⟨(R u32 Z1628 32),Z6700,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨Z2795,(R (R Z7518 u82 82) u89 89),Z2795,Z2795⟩,Z3831⟩,⟨⟨Z735,Z5746,Z735,Z735⟩,⟨(R (R (R Z1923 u69 69) u97 97) u117 117),Z7037,(R (R (R Z1923 u69 69) u97 97) u117 117),(R (R (R Z1923 u69 69) u97 97) u117 117)⟩,⟨Z3032,(R (R Z7689 u89 89) u98 98),Z3032,Z3032⟩,Z4914⟩,⟨⟨(R Z1145 u85 85),Z6134,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R Z2185 u110 110),(R Z7220 u83 83),(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z7806 u116 116),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩,Z5116⟩⟩,⟨⟨⟨Z262,Z5309,Z262,Z262⟩,⟨(R u21 Z1474 21),(R Z6528 u89 89),(R u21 Z1474 21),(R u21 Z1474 21)⟩,⟨(R u112 Z2481 112),(R (R (R Z7400 u77 77) u82 82) u89 89),(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3616⟩,⟨⟨(R Z533 u9 9),Z5564,(R Z533 u9 9),(R Z533 u9 9)⟩,⟨(R u96 Z1652 96),(R Z6758 u116 116),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R Z2834 u117 117),(R Z7534 u82 82),(R Z2834 u117 117),(R Z2834 u117 117)⟩,Z3871⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5813,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1993,(R Z7086 u82 82),Z1993,Z1993⟩,⟨Z3075,(R Z7714 u89 89),Z3075,Z3075⟩,Z4992⟩,⟨⟨(R u32 Z1209 32),(R Z6244 u83 83),(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2230,(R Z7253 u98 98),Z2230,Z2230⟩,Z3327,Z5149⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z5192,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1313,(R Z6320 u77 77),Z1313,Z1313⟩,⟨(R u112 Z2286 112),(R (R Z7307 u82 82) u83 83),(R u112 Z2286 112),(R u112 Z2286 112)⟩,Z3424⟩,⟨⟨(R (R Z349 u67 67) u69 69),Z5380,(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,⟨(R u32 Z1533 32),Z6600,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u113 Z2615 113),(R (R (R Z7447 u77 77) u98 98) u116 116),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3701⟩,⟨⟨Z606,Z5659,Z606,Z606⟩,⟨Z1797,(R Z6836 u89 89),Z1797,Z1797⟩,⟨Z2946,(R Z7557 u82 82),Z2946,Z2946⟩,Z4751⟩,⟨⟨(R (R Z959 u17 17) u51 51),Z5867,(R (R Z959 u17 17) u51 51),(R (R Z959 u17 17) u51 51)⟩,⟨(R u48 Z2050 48),(R Z7152 u116 116),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R Z3157 u117 117),(R Z7751 u98 98),(R Z3157 u117 117),(R Z3157 u117 117)⟩,Z5058⟩⟩,⟨⟨⟨(R u1 Z104 1),Z5247,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1371,(R Z6376 u82 82),Z1371,Z1371⟩,⟨(R (R (R Z2344 u77 77) u110 110) u111 111),(R (R Z7343 u89 89) u98 98),(R (R (R Z2344 u77 77) u110 110) u111 111),(R (R (R Z2344 u77 77) u110 110) u111 111)⟩,Z3456⟩,⟨⟨Z405,Z5464,Z405,Z405⟩,⟨(R u32 Z1579 32),(R Z6664 u116 116),(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u50 Z2751 50),(R (R Z7493 u82 82) u83 83),(R u50 Z2751 50),(R u50 Z2751 50)⟩,Z3760⟩,⟨⟨Z677,Z5723,Z677,Z677⟩,⟨(R (R Z1865 u98 98) u116 116),(R Z6919 u83 83),(R (R Z1865 u98 98) u116 116),(R (R Z1865 u98 98) u116 116)⟩,⟨(R Z2997 u114 114),(R (R Z7595 u83 83) u98 98),(R Z2997 u114 114),(R Z2997 u114 114)⟩,Z4860⟩,⟨⟨(R u21 (R Z1063 u17 17) 21),(R Z6064 u98 98),(R u21 (R Z1063 u17 17) 21),(R u21 (R Z1063 u17 17) 21)⟩,⟨(R Z2130 u97 97),(R (R Z7205 u82 82) u98 98),(R Z2130 u97 97),(R Z2130 u97 97)⟩,⟨Z3233,(R Z7776 u116 116),Z3233,Z3233⟩,Z5081⟩⟩,⟨⟨⟨(R Z193 u66 66),Z5270,(R Z193 u66 66),(R Z193 u66 66)⟩,⟨(R u32 Z1426 32),(R Z6440 u83 83),(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u48 Z2406 48),Z7370,(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3555⟩,⟨⟨(R u73 Z489 73),Z5539,(R u73 Z489 73),(R u73 Z489 73)⟩,⟨(R u32 Z1638 32),(R Z6721 u98 98),(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R (R Z2810 u51 51) u53 53),(R (R Z7522 u82 82) u98 98),(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩,Z3856⟩,⟨⟨Z739,Z5751,Z739,Z739⟩,⟨Z1945,(R Z7047 u116 116),Z1945,Z1945⟩,⟨Z3037,(R (R Z7694 u89 89) u98 98),Z3037,Z3037⟩,Z4924⟩,⟨⟨(R u21 Z1159 21),Z6156,(R u21 Z1159 21),(R u21 Z1159 21)⟩,⟨Z2191,(R Z7239 u89 89),Z2191,Z2191⟩,⟨(R u112 (R u96 Z3306 96) 112),(R Z7819 u116 116),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩,Z5132⟩⟩,⟨⟨⟨Z289,Z5334,Z289,Z289⟩,⟨(R u21 Z1483 21),(R Z6544 u98 98),(R u21 Z1483 21),(R u21 Z1483 21)⟩,⟨(R u112 Z2485 112),(R (R Z7404 u77 77) u82 82),(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3620⟩,⟨⟨(R u73 Z541 73),Z5574,(R u73 Z541 73),(R u73 Z541 73)⟩,⟨(R u96 Z1656 96),(R (R Z6779 u77 77) u82 82),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨Z2840,(R Z7539 u82 82),Z2840,Z2840⟩,Z3875⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5833,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z2004,(R Z7091 u82 82),Z2004,Z2004⟩,⟨Z3101,(R (R Z7721 u89 89) u116 116),Z3101,Z3101⟩,Z5007⟩,⟨⟨(R u32 Z1221 32),(R Z6272 u116 116),(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R Z2240 u111 111),Z7258,(R Z2240 u111 111),(R Z2240 u111 111)⟩,Z3335,Z5153⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z5211,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1327,(R Z6330 u77 77),Z1327,Z1327⟩,⟨Z2305,(R Z7312 u82 82),Z2305,Z2305⟩,Z3433⟩,⟨⟨Z357,Z5395,Z357,Z357⟩,⟨(R u96 Z1547 96),Z6612,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u50 Z2642 50),(R (R Z7452 u77 77) u98 98),(R u50 Z2642 50),(R u50 Z2642 50)⟩,Z3707⟩,⟨⟨Z621,Z5681,Z621,Z621⟩,⟨(R (R Z1814 u67 67) u97 97),(R Z6847 u98 98),(R (R Z1814 u67 67) u97 97),(R (R Z1814 u67 67) u97 97)⟩,⟨Z2965,(R Z7563 u82 82),Z2965,Z2965⟩,Z4763⟩,⟨⟨Z992,Z5883,Z992,Z992⟩,⟨(R u112 Z2065 112),(R Z7174 u82 82),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z3167,(R (R Z7755 u98 98) u116 116),Z3167,Z3167⟩,Z5062⟩⟩,⟨⟨⟨Z158,Z5256,Z158,Z158⟩,⟨Z1376,(R Z6390 u82 82),Z1376,Z1376⟩,⟨(R u48 Z2350 48),(R Z7349 u89 89),(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3500⟩,⟨⟨(R (R (R u73 Z455 73) u77 77) u89 89),Z5502,(R (R (R u73 Z455 73) u77 77) u89 89),(R (R (R u73 Z455 73) u77 77) u89 89)⟩,⟨(R u96 Z1599 96),Z6676,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2775,(R (R Z7498 u82 82) u83 83),Z2775,Z2775⟩,Z3764⟩,⟨⟨Z681,Z5733,Z681,Z681⟩,⟨Z1873,(R Z6950 u82 82),Z1873,Z1873⟩,⟨Z3006,(R Z7608 u83 83),Z3006,Z3006⟩,Z4875⟩,⟨⟨Z1095,Z6098,Z1095,Z1095⟩,⟨Z2145,(R (R Z7209 u82 82) u116 116),Z2145,Z2145⟩,⟨Z3248,(R Z7784 u116 116),Z3248,Z3248⟩,Z5091⟩⟩,⟨⟨⟨(R u1 Z205 1),Z5292,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨(R u96 Z1440 96),(R (R Z6496 u89 89) u98 98),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u48 Z2410 48),Z7375,(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3561⟩,⟨⟨Z501,Z5544,Z501,Z501⟩,⟨(R u96 Z1644 96),Z6732,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2820,(R (R Z7526 u82 82) u98 98),Z2820,Z2820⟩,Z3861⟩,⟨⟨Z746,Z5767,Z746,Z746⟩,⟨Z1960,(R Z7058 u98 98),Z1960,Z1960⟩,⟨Z3045,(R Z7701 u89 89),Z3045,Z3045⟩,Z4930⟩,⟨⟨Z1167,(R Z6178 u82 82),Z1167,Z1167⟩,⟨Z2205,(R Z7243 u89 89),Z2205,Z2205⟩,⟨Z3319,Z7831,Z3319,Z3319⟩,Z5140⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z5352,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,⟨(R (R (R Z1513 u77 77) u85 85) u89 89),(R Z6556 u98 98),(R (R (R Z1513 u77 77) u85 85) u89 89),(R (R (R Z1513 u77 77) u85 85) u89 89)⟩,⟨(R u50 (R u49 Z2523 49) 50),(R (R Z7409 u77 77) u82 82),(R u50 (R u49 Z2523 49) 50),(R u50 (R u49 Z2523 49) 50)⟩,Z3645⟩,⟨⟨Z548,Z5581,Z548,Z548⟩,⟨(R u50 Z1726 50),(R Z6797 u82 82),(R u50 Z1726 50),(R u50 Z1726 50)⟩,⟨Z2866,(R Z7544 u82 82),Z2866,Z2866⟩,Z3879⟩,⟨⟨Z894,Z5842,Z894,Z894⟩,⟨Z2019,(R (R Z7097 u83 83) u98 98),Z2019,Z2019⟩,⟨Z3108,(R (R Z7735 u98 98) u116 116),Z3108,Z3108⟩,Z5017⟩,⟨⟨(R u96 Z1236 96),Z6280,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u48 Z2249 48),(R Z7266 u116 116),(R u48 Z2249 48),(R u48 Z2249 48)⟩,Z3372,Z5167⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),Z5225,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R (R Z1354 u82 82) u89 89),(R Z6344 u77 77),(R (R Z1354 u82 82) u89 89),(R (R Z1354 u82 82) u89 89)⟩,⟨Z2312,(R Z7317 u82 82),Z2312,Z2312⟩,Z3445⟩,⟨⟨Z374,Z5406,Z374,Z374⟩,⟨(R u96 Z1558 96),(R Z6632 u116 116),(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2647,(R Z7471 u77 77),Z2647,Z2647⟩,Z3715⟩,⟨⟨Z633,Z5702,Z633,Z633⟩,⟨Z1819,(R Z6872 u116 116),Z1819,Z1819⟩,⟨Z2984,(R (R Z7580 u83 83) u89 89),Z2984,Z2984⟩,Z4789⟩,⟨⟨Z1008,Z5951,Z1008,Z1008⟩,⟨Z2083,Z7180,Z2083,Z2083⟩,⟨Z3181,(R Z7761 u98 98),Z3181,Z3181⟩,Z5067⟩⟩,⟨⟨⟨Z184,Z5261,Z184,Z184⟩,⟨(R (R Z1407 u83 83) u89 89),(R (R Z6408 u83 83) u89 89),(R (R Z1407 u83 83) u89 89),(R (R Z1407 u83 83) u89 89)⟩,⟨(R u48 Z2360 48),(R Z7355 u98 98),(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3506⟩,⟨⟨Z475,Z5524,Z475,Z475⟩,⟨(R u96 Z1605 96),Z6688,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R (R Z2782 u114 114) u117 117),(R (R Z7513 u82 82) u89 89),(R (R Z2782 u114 114) u117 117),(R (R Z2782 u114 114) u117 117)⟩,Z3824⟩,⟨⟨(R (R Z719 u77 77) u110 110),Z5742,(R (R Z719 u77 77) u110 110),(R (R Z719 u77 77) u110 110)⟩,⟨(R (R Z1897 u33 33) u53 53),(R Z6958 u82 82),(R (R Z1897 u33 33) u53 53),(R (R Z1897 u33 33) u53 53)⟩,⟨(R (R Z3025 u51 51) u57 57),(R (R Z7619 u83 83) u116 116),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩,Z4903⟩,⟨⟨Z1137,(R Z6120 u83 83),Z1137,Z1137⟩,⟨Z2162,(R Z7213 u82 82),Z2162,Z2162⟩,⟨(R Z3261 u111 111),Z7800,(R Z3261 u111 111),(R Z3261 u111 111)⟩,Z5104⟩⟩,⟨⟨⟨(R u1 Z212 1),Z5303,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R u96 Z1452 96),(R (R Z6510 u89 89) u116 116),(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u48 Z2461 48),(R Z7386 u116 116),(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3579⟩,⟨⟨Z518,Z5550,Z518,Z518⟩,⟨(R u96 Z1648 96),(R Z6750 u82 82),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨Z2830,(R (R Z7530 u82 82) u98 98),Z2830,Z2830⟩,Z3866⟩,⟨⟨(R (R Z772 u77 77) u111 111),Z5775,(R (R Z772 u77 77) u111 111),(R (R Z772 u77 77) u111 111)⟩,⟨(R (R Z1976 u98 98) u110 110),(R Z7079 u77 77),(R (R Z1976 u98 98) u110 110),(R (R Z1976 u98 98) u110 110)⟩,⟨Z3050,(R (R Z7706 u89 89) u116 116),Z3050,Z3050⟩,Z4940⟩,⟨⟨(R Z1198 u85 85),Z6214,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨Z2218,(R Z7248 u98 98),Z2218,Z2218⟩,Z3323,Z5144⟩⟩,⟨⟨⟨Z309,Z5360,Z309,Z309⟩,⟨(R (R (R Z1517 u77 77) u85 85) u89 89),(R Z6566 u98 98),(R (R (R Z1517 u77 77) u85 85) u89 89),(R (R (R Z1517 u77 77) u85 85) u89 89)⟩,⟨(R u50 (R u49 Z2527 49) 50),(R (R Z7420 u77 77) u83 83),(R u50 (R u49 Z2527 49) 50),(R u50 (R u49 Z2527 49) 50)⟩,Z3663⟩,⟨⟨Z557,Z5586,Z557,Z557⟩,⟨(R u50 Z1732 50),(R Z6802 u82 82),(R u50 Z1732 50),(R u50 Z1732 50)⟩,⟨(R Z2891 u116 116),(R Z7549 u82 82),(R Z2891 u116 116),(R Z2891 u116 116)⟩,Z3883⟩,⟨⟨(R u50 Z898 50),Z5855,(R u50 Z898 50),(R u50 Z898 50)⟩,⟨(R Z2027 u111 111),(R Z7129 u98 98),(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨(R (R Z3130 u53 53) u57 57),(R Z7740 u98 98),(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩,Z5036⟩,⟨⟨(R u96 Z1244 96),Z6292,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u48 Z2261 48),(R Z7279 u116 116),(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3393,Z5179⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z36 1),Z5186,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R Z6311 u77 77) u98 98),(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨(R u112 Z2280 112),(R (R Z7297 u77 77) u98 98),(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3412⟩,⟨⟨Z326,Z5374,Z326,Z326⟩,⟨(R u32 Z1523 32),Z6588,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u50 (R u49 Z2532 49) 50),(R (R Z7444 u77 77) u98 98),(R u50 (R u49 Z2532 49) 50),(R u50 (R u49 Z2532 49) 50)⟩,Z3672⟩,⟨⟨Z591,Z5653,Z591,Z591⟩,⟨(R (R Z1789 u33 33) u51 51),(R (R Z6829 u89 89) u98 98),(R (R Z1789 u33 33) u51 51),(R (R Z1789 u33 33) u51 51)⟩,⟨(R u113 Z2930 113),(R (R Z7554 u82 82) u116 116),(R u113 Z2930 113),(R u113 Z2930 113)⟩,Z4743⟩,⟨⟨(R u50 Z903 50),Z5864,(R u50 Z903 50),(R u50 Z903 50)⟩,⟨(R u48 Z2045 48),Z7138,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z3154,(R Z7747 u98 98),Z3154,Z3154⟩,Z5053⟩⟩,⟨⟨⟨(R u1 Z101 1),Z5236,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z1359 u82 82),(R (R Z6364 u82 82) u98 98),(R Z1359 u82 82),(R Z1359 u82 82)⟩,⟨Z2338,(R Z7325 u83 83),Z2338,Z2338⟩,Z3452⟩,⟨⟨Z380,Z5455,Z380,Z380⟩,⟨(R u32 Z1575 32),Z6652,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2748,(R Z7488 u77 77),Z2748,Z2748⟩,Z3756⟩,⟨⟨(R Z644 u9 9),Z5712,(R Z644 u9 9),(R Z644 u9 9)⟩,⟨Z1843,(R Z6907 u98 98),Z1843,Z1843⟩,⟨(R Z2994 u114 114),(R (R (R Z7591 u83 83) u98 98) u116 116),(R Z2994 u114 114),(R Z2994 u114 114)⟩,Z4820⟩,⟨⟨(R (R Z1041 u82 82) u116 116),(R Z6008 u116 116),(R (R Z1041 u82 82) u116 116),(R (R Z1041 u82 82) u116 116)⟩,⟨(R u73 Z2116 73),(R Z7199 u77 77),(R u73 Z2116 73),(R u73 Z2116 73)⟩,⟨(R Z3210 u110 110),(R Z7770 u116 116),(R Z3210 u110 110),(R Z3210 u110 110)⟩,Z5072⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z5266,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,⟨(R u32 Z1419 32),(R (R Z6428 u83 83) u116 116),(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u48 Z2403 48),(R Z7361 u98 98),(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3525⟩,⟨⟨(R Z484 u9 9),Z5534,(R Z484 u9 9),(R Z484 u9 9)⟩,⟨(R u32 Z1629 32),Z6704,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨Z2796,(R (R Z7519 u82 82) u89 89),Z2796,Z2796⟩,Z3832⟩,⟨⟨Z736,Z5748,Z736,Z736⟩,⟨Z1924,(R Z7039 u82 82),Z1924,Z1924⟩,⟨Z3033,(R (R Z7690 u89 89) u98 98),Z3033,Z3033⟩,Z4915⟩,⟨⟨(R Z1147 u82 82),Z6136,(R Z1147 u82 82),(R Z1147 u82 82)⟩,⟨(R (R Z2187 u98 98) u110 110),(R (R Z7221 u83 83) u116 116),(R (R Z2187 u98 98) u110 110),(R (R Z2187 u98 98) u110 110)⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7814,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩,Z5122⟩⟩,⟨⟨⟨Z263,Z5312,Z263,Z263⟩,⟨Z1476,(R Z6532 u89 89),Z1476,Z1476⟩,⟨(R u112 Z2482 112),(R (R (R Z7401 u77 77) u82 82) u98 98),(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3617⟩,⟨⟨(R Z536 u9 9),Z5565,(R Z536 u9 9),(R Z536 u9 9)⟩,⟨(R u96 Z1653 96),Z6761,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R Z2835 u117 117),(R Z7535 u82 82),(R Z2835 u117 117),(R Z2835 u117 117)⟩,Z3872⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5815,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1995,(R Z7087 u82 82),Z1995,Z1995⟩,⟨Z3077,(R Z7716 u89 89),Z3077,Z3077⟩,Z4994⟩,⟨⟨(R u32 Z1215 32),(R Z6252 u89 89),(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2235,(R Z7254 u98 98),Z2235,Z2235⟩,Z3328,Z5150⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z5196,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1315,(R Z6324 u77 77),Z1315,Z1315⟩,⟨(R u112 Z2287 112),(R (R Z7309 u82 82) u89 89),(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3427⟩,⟨⟨(R Z351 u67 67),Z5381,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨(R u32 Z1534 32),Z6604,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R (R Z2626 u83 83) u116 116),(R (R Z7448 u77 77) u98 98),(R (R Z2626 u83 83) u116 116),(R (R Z2626 u83 83) u116 116)⟩,Z3703⟩,⟨⟨Z612,Z5660,Z612,Z612⟩,⟨Z1799,(R Z6839 u98 98),Z1799,Z1799⟩,⟨Z2958,(R Z7559 u82 82),Z2958,Z2958⟩,Z4752⟩,⟨⟨(R (R Z960 u17 17) u51 51),Z5870,(R (R Z960 u17 17) u51 51),(R (R Z960 u17 17) u51 51)⟩,⟨(R u112 Z2058 112),Z7155,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z3158,(R Z7752 u98 98),Z3158,Z3158⟩,Z5059⟩⟩,⟨⟨⟨Z141,Z5248,Z141,Z141⟩,⟨Z1372,(R (R Z6378 u82 82) u116 116),Z1372,Z1372⟩,⟨(R (R (R Z2345 u77 77) u110 110) u111 111),(R Z7345 u89 89),(R (R (R Z2345 u77 77) u110 110) u111 111),(R (R (R Z2345 u77 77) u110 110) u111 111)⟩,Z3460⟩,⟨⟨(R u73 (R u65 Z434 65) 73),Z5476,(R u73 (R u65 Z434 65) 73),(R u73 (R u65 Z434 65) 73)⟩,⟨(R u32 Z1580 32),(R Z6668 u116 116),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u50 Z2753 50),(R (R Z7494 u82 82) u83 83),(R u50 Z2753 50),(R u50 Z2753 50)⟩,Z3761⟩,⟨⟨Z678,Z5727,Z678,Z678⟩,⟨(R Z1869 u116 116),(R (R Z6936 u77 77) u98 98),(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨(R Z2998 u114 114),(R (R Z7596 u83 83) u98 98),(R Z2998 u114 114),(R Z2998 u114 114)⟩,Z4861⟩,⟨⟨(R (R u21 (R Z1065 u17 17) 21) u53 53),(R Z6080 u116 116),(R (R u21 (R Z1065 u17 17) 21) u53 53),(R (R u21 (R Z1065 u17 17) 21) u53 53)⟩,⟨Z2136,(R Z7206 u82 82),Z2136,Z2136⟩,⟨Z3234,Z7779,Z3234,Z3234⟩,Z5082⟩⟩,⟨⟨⟨(R u1 Z195 1),Z5273,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u32 Z1430 32),(R Z6444 u83 83),(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u48 Z2407 48),(R Z7371 u116 116),(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3557⟩,⟨⟨(R u73 Z491 73),Z5540,(R u73 Z491 73),(R u73 Z491 73)⟩,⟨(R u32 Z1640 32),(R Z6725 u116 116),(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R (R Z2813 u51 51) u53 53),(R (R Z7523 u82 82) u98 98),(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩,Z3858⟩,⟨⟨Z740,Z5760,Z740,Z740⟩,⟨Z1948,Z7050,Z1948,Z1948⟩,⟨Z3041,(R (R Z7695 u89 89) u98 98),Z3041,Z3041⟩,Z4926⟩,⟨⟨(R u21 Z1160 21),Z6162,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨Z2200,(R Z7240 u89 89),Z2200,Z2200⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z7820 u116 116),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩,Z5133⟩⟩,⟨⟨⟨Z293,Z5336,Z293,Z293⟩,⟨(R u21 Z1484 21),(R (R Z6546 u98 98) u116 116),(R u21 Z1484 21),(R u21 Z1484 21)⟩,⟨(R u112 (R (R Z2487 u110 110) u111 111) 112),(R (R (R Z7405 u77 77) u82 82) u116 116),(R u112 (R (R Z2487 u110 110) u111 111) 112),(R u112 (R (R Z2487 u110 110) u111 111) 112)⟩,Z3639⟩,⟨⟨(R u73 Z542 73),Z5576,(R u73 Z542 73),(R u73 Z542 73)⟩,⟨(R u96 Z1657 96),(R (R Z6787 u77 77) u116 116),(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨Z2841,(R (R Z7540 u82 82) u116 116),Z2841,Z2841⟩,Z3876⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5834,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z2007,(R Z7092 u82 82),Z2007,Z2007⟩,⟨(R Z3103 u116 116),(R Z7732 u89 89),(R Z3103 u116 116),(R Z3103 u116 116)⟩,Z5013⟩,⟨⟨(R u96 Z1229 96),Z6274,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2242,(R Z7259 u116 116),Z2242,Z2242⟩,Z3337,Z5155⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z5217,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1330,(R Z6332 u77 77),Z1330,Z1330⟩,⟨Z2308,(R Z7313 u82 82),Z2308,Z2308⟩,Z3434⟩,⟨⟨Z360,Z5397,Z360,Z360⟩,⟨(R u96 Z1549 96),Z6616,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u50 Z2644 50),(R (R Z7455 u77 77) u116 116),(R u50 Z2644 50),(R u50 Z2644 50)⟩,Z3708⟩,⟨⟨Z622,Z5684,Z622,Z622⟩,⟨(R (R Z1815 u67 67) u97 97),(R Z6857 u116 116),(R (R Z1815 u67 67) u97 97),(R (R Z1815 u67 67) u97 97)⟩,⟨(R u50 Z2966 50),(R Z7564 u82 82),(R u50 Z2966 50),(R u50 Z2966 50)⟩,Z4773⟩,⟨⟨Z993,Z5887,Z993,Z993⟩,⟨(R u112 Z2067 112),(R Z7175 u83 83),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z3175,(R (R Z7756 u98 98) u116 116),Z3175,Z3175⟩,Z5063⟩⟩,⟨⟨⟨Z159,Z5258,Z159,Z159⟩,⟨Z1380,(R Z6392 u82 82),Z1380,Z1380⟩,⟨(R u48 Z2351 48),(R Z7351 u89 89),(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3501⟩,⟨⟨Z459,Z5505,Z459,Z459⟩,⟨(R u96 Z1600 96),Z6680,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2776,(R (R Z7499 u82 82) u83 83),Z2776,Z2776⟩,Z3820⟩,⟨⟨Z694,Z5738,Z694,Z694⟩,⟨(R (R Z1892 u33 33) u53 53),(R (R Z6953 u82 82) u116 116),(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,⟨Z3009,(R Z7610 u83 83),Z3009,Z3009⟩,Z4885⟩,⟨⟨(R u21 Z1101 21),Z6108,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨Z2146,(R Z7210 u82 82),Z2146,Z2146⟩,⟨Z3250,(R Z7785 u116 116),Z3250,Z3250⟩,Z5097⟩⟩,⟨⟨⟨(R u21 (R u1 Z206 1) 21),Z5293,(R u21 (R u1 Z206 1) 21),(R u21 (R u1 Z206 1) 21)⟩,⟨(R u96 Z1444 96),(R Z6500 u89 89),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u48 Z2411 48),(R Z7377 u116 116),(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3564⟩,⟨⟨(R Z511 u66 66),Z5545,(R Z511 u66 66),(R Z511 u66 66)⟩,⟨(R u96 Z1645 96),(R Z6734 u82 82),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨Z2821,(R (R Z7527 u82 82) u98 98),Z2821,Z2821⟩,Z3862⟩,⟨⟨Z747,Z5768,Z747,Z747⟩,⟨Z1966,(R Z7062 u116 116),Z1966,Z1966⟩,⟨Z3046,(R Z7702 u89 89),Z3046,Z3046⟩,Z4932⟩,⟨⟨Z1173,(R Z6190 u89 89),Z1173,Z1173⟩,⟨Z2209,(R Z7244 u89 89),Z2209,Z2209⟩,⟨Z3320,(R Z7840 u116 116),Z3320,Z3320⟩,Z5141⟩⟩,⟨⟨⟨(R Z299 u66 66),Z5353,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨(R (R Z1514 u85 85) u89 89),(R Z6558 u98 98),(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨(R u50 (R u49 Z2524 49) 50),(R (R Z7410 u77 77) u82 82),(R u50 (R u49 Z2524 49) 50),(R u50 (R u49 Z2524 49) 50)⟩,Z3649⟩,⟨⟨(R u73 Z550 73),Z5582,(R u73 Z550 73),(R u73 Z550 73)⟩,⟨(R u50 Z1728 50),(R Z6798 u82 82),(R u50 Z1728 50),(R u50 Z1728 50)⟩,⟨Z2870,(R Z7545 u82 82),Z2870,Z2870⟩,Z3880⟩,⟨⟨Z895,Z5848,Z895,Z895⟩,⟨Z2022,(R Z7099 u83 83),Z2022,Z2022⟩,⟨Z3109,(R Z7736 u98 98),Z3109,Z3109⟩,Z5019⟩,⟨⟨(R u96 Z1238 96),Z6284,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u48 Z2253 48),Z7268,(R u48 Z2253 48),(R u48 Z2253 48)⟩,Z3385,Z5168⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z5229,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R Z1355 u82 82) u89 89),(R Z6348 u77 77),(R (R Z1355 u82 82) u89 89),(R (R Z1355 u82 82) u89 89)⟩,⟨Z2313,(R Z7318 u82 82),Z2313,Z2313⟩,Z3446⟩,⟨⟨Z375,Z5413,Z375,Z375⟩,⟨(R u96 Z1559 96),Z6636,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2648,(R (R Z7474 u77 77) u116 116),Z2648,Z2648⟩,Z3716⟩,⟨⟨Z634,Z5704,Z634,Z634⟩,⟨Z1821,(R Z6887 u82 82),Z1821,Z1821⟩,⟨Z2985,(R (R (R Z7582 u83 83) u89 89) u116 116),Z2985,Z2985⟩,Z4791⟩,⟨⟨(R (R (R Z1037 u82 82) u83 83) u116 116),Z5956,(R (R (R Z1037 u82 82) u83 83) u116 116),(R (R (R Z1037 u82 82) u83 83) u116 116)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R Z7182 u116 116),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨Z3182,(R Z7764 u98 98),Z3182,Z3182⟩,Z5068⟩⟩,⟨⟨⟨Z185,Z5262,Z185,Z185⟩,⟨(R (R Z1408 u83 83) u89 89),(R (R Z6412 u83 83) u98 98),(R (R Z1408 u83 83) u89 89),(R (R Z1408 u83 83) u89 89)⟩,⟨(R u48 Z2361 48),(R (R Z7356 u98 98) u116 116),(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3519⟩,⟨⟨Z477,Z5526,Z477,Z477⟩,⟨(R u96 Z1606 96),Z6692,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R (R Z2785 u114 114) u117 117),(R (R Z7514 u82 82) u89 89),(R (R Z2785 u114 114) u117 117),(R (R Z2785 u114 114) u117 117)⟩,Z3825⟩,⟨⟨(R (R Z720 u77 77) u110 110),Z5743,(R (R Z720 u77 77) u110 110),(R (R Z720 u77 77) u110 110)⟩,⟨Z1899,(R Z6989 u89 89),Z1899,Z1899⟩,⟨Z3028,(R (R Z7620 u83 83) u116 116),Z3028,Z3028⟩,Z4904⟩,⟨⟨Z1141,(R Z6128 u89 89),Z1141,Z1141⟩,⟨Z2165,(R Z7214 u82 82),Z2165,Z2165⟩,⟨(R Z3262 u111 111),Z7801,(R Z3262 u111 111),(R Z3262 u111 111)⟩,Z5110⟩⟩,⟨⟨⟨(R u21 (R u1 Z213 1) 21),Z5304,(R u21 (R u1 Z213 1) 21),(R u21 (R u1 Z213 1) 21)⟩,⟨(R u96 Z1457 96),(R (R Z6512 u89 89) u116 116),(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u48 Z2466 48),(R Z7387 u116 116),(R u48 Z2466 48),(R u48 Z2466 48)⟩,Z3613⟩,⟨⟨Z519,Z5560,Z519,Z519⟩,⟨(R u96 Z1649 96),(R Z6751 u83 83),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2831,(R Z7531 u82 82),Z2831,Z2831⟩,Z3868⟩,⟨⟨(R (R Z773 u77 77) u111 111),Z5784,(R (R Z773 u77 77) u111 111),(R (R Z773 u77 77) u111 111)⟩,⟨Z1977,(R (R Z7082 u82 82) u83 83),Z1977,Z1977⟩,⟨Z3051,(R Z7708 u89 89),Z3051,Z3051⟩,Z4946⟩,⟨⟨(R Z1199 u83 83),Z6224,(R Z1199 u83 83),(R Z1199 u83 83)⟩,⟨Z2223,(R Z7249 u98 98),Z2223,Z2223⟩,Z3324,Z5145⟩⟩,⟨⟨⟨Z310,Z5363,Z310,Z310⟩,⟨(R (R (R Z1518 u77 77) u85 85) u89 89),(R Z6568 u98 98),(R (R (R Z1518 u77 77) u85 85) u89 89),(R (R (R Z1518 u77 77) u85 85) u89 89)⟩,⟨(R u50 (R u49 Z2528 49) 50),(R (R (R Z7434 u77 77) u89 89) u98 98),(R u50 (R u49 Z2528 49) 50),(R u50 (R u49 Z2528 49) 50)⟩,Z3665⟩,⟨⟨(R Z563 u67 67),Z5592,(R Z563 u67 67),(R Z563 u67 67)⟩,⟨(R Z1734 u33 33),(R Z6803 u82 82),(R Z1734 u33 33),(R Z1734 u33 33)⟩,⟨(R Z2892 u116 116),(R Z7550 u82 82),(R Z2892 u116 116),(R Z2892 u116 116)⟩,Z3885⟩,⟨⟨(R u50 Z899 50),Z5856,(R u50 Z899 50),(R u50 Z899 50)⟩,⟨(R Z2028 u111 111),(R Z7130 u98 98),(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨(R (R Z3131 u53 53) u57 57),(R Z7741 u98 98),(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩,Z5038⟩,⟨⟨(R u96 Z1245 96),(R (R Z6296 u77 77) u82 82),(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u112 Z2269 112),(R Z7281 u116 116),(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3394,Z5181⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21095 ok21095)
