import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1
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
private def s32869 : Store4 := (node (node (node (node (node (node (lf 548875) (lf 1116982328389730334) (lf 548875) (lf 548875)) (node (lf 12819226767) (lf 7600869300864496861228) (lf 12819226767) (lf 12819226767)) (node (lf 1531287651155091524) (lf 9224470992137856385036) (lf 1531287651155091524) (lf 1531287651155091524)) (node (lf 3408145) (lf 9224416956638909235226) (lf 3408145) (lf 3408145))) (node (node (lf 96217938927759) (lf 981883685752750132) (lf 96217938927759) (lf 96217938927759)) (node (lf 3825655833) (lf 945838390623084566) (lf 3825655833) (lf 3825655833)) (node (lf 6376054815) (lf 9002893891570336563214) (lf 6376054815) (lf 6376054815)) (node (lf 3350935) (lf 1044926380263669798) (lf 3350935) (lf 3350935))) (node (node (lf 50029859659787) (lf 981902377450422358) (lf 50029859659787) (lf 50029859659787)) (node (lf 4228243487) (lf 8559982879317617229832) (lf 4228243487) (lf 4228243487)) (node (lf 16577896691) (lf 137450094542886) (lf 16577896691) (lf 16577896691)) (node (lf 3342697) (lf 9224471030620763357266) (lf 3342697) (lf 3342697))) (node (node (lf 100067236438178) (lf 6641602569237720039448) (lf 100067236438178) (lf 100067236438178)) (node (lf 12101532530700077023240) (lf 9395535884) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 13946297033705294348346) (lf 82470620250134) (lf 13946297033705294348346) (lf 13946297033705294348346)) (lf 963859940119330832))) (node (node (node (lf 84122371432581) (lf 1080956280485314600) (lf 84122371432581) (lf 84122371432581)) (node (lf 16174686383) (lf 8043708252224643252268) (lf 16174686383) (lf 16174686383)) (node (lf 16577650899) (lf 675618012786769934) (lf 16577650899) (lf 16577650899)) (node (lf 3277083) (lf 134148203626532) (lf 3277083) (lf 3277083))) (node (node (lf 79724190736521) (lf 1135007169977540662) (lf 79724190736521) (lf 79724190736521)) (node (lf 16711622825) (lf 1107993268392067105) (lf 16711622825) (lf 16711622825)) (node (lf 15638241477) (lf 9224416950041839468558) (lf 15638241477) (lf 15638241477)) (node (lf 3260743) (lf 1107994367903711282) (lf 3260743) (lf 3260743))) (node (node (lf 837756402579759250) (lf 6198790635077291409424) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 1056831) (lf 7231871349203642138632) (lf 1056831) (lf 1056831)) (node (lf 139104933028069) (lf 115462009143366) (lf 139104933028069) (lf 139104933028069)) (lf 3277175)) (node (node (lf 128104447402121) (lf 9371657643955939688476) (lf 128104447402121) (lf 128104447402121)) (node (lf 1687756) (lf 9076473701182937939980) (lf 1687756) (lf 1687756)) (node (lf 114852675792886373586534460) (lf 9076743922658138800150) (lf 114852675792886373586534460) (lf 114852675792886373586534460)) (lf 900809545872900120))) (node (node (node (lf 221195) (lf 927836092177694764) (lf 221195) (lf 221195)) (node (lf 64325524299813) (lf 9298077857433082495048) (lf 64325524299813) (lf 64325524299813)) (node (lf 2040009) (lf 9002704740385986658318) (lf 2040009) (lf 2040009)) (node (lf 3227941) (lf 1044950569250865188) (lf 3227941) (lf 3227941))) (node (node (lf 47832447049751) (lf 927851485340483656) (lf 47832447049751) (lf 47832447049751)) (node (lf 137451571470490) (lf 6124958618387998687240) (lf 137451571470490) (lf 137451571470490)) (node (lf 132506789159081) (lf 134150485868566) (lf 132506789159081) (lf 132506789159081)) (node (lf 3195219) (lf 891820485607211076) (lf 3195219) (lf 3195219))) (node (node (lf 1302559) (lf 6198817656675055681552) (lf 1302559) (lf 1302559)) (node (lf 680003) (lf 8560181037701221892104) (lf 680003) (lf 680003)) (node (lf 1684412239320891446) (lf 16778215532) (lf 1684412239320891446) (lf 1684412239320891446)) (lf 3391869)) (node (node (lf 7181131823) (lf 7379472335485979164702) (lf 7181131823) (lf 7181131823)) (node (lf 1504253957890424846) (lf 747674507313201164) (lf 1504253957890424846) (lf 1504253957890424846)) (node (lf 17114783935) (lf 1125984577425539098) (lf 17114783935) (lf 17114783935)) (lf 783715955829489692))) (node (node (node (lf 774704907479523460) (lf 900815593925050414) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 65424633159703) (lf 945833992576573454) (lf 65424633159703) (lf 65424633159703)) (node (lf 137453652033690) (lf 8560036925811680657422) (lf 137453652033690) (lf 137453652033690)) (node (lf 3244331) (lf 1098969576328544294) (lf 3244331) (lf 3244331))) (node (node (lf 963870386419859607) (lf 1144026466477916236) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 16980091067) (lf 115457848393736) (lf 16980091067) (lf 16980091067)) (node (lf 62129722466349) (lf 13153894436) (lf 62129722466349) (lf 62129722466349)) (node (lf 3318163) (lf 9002956972751445442630) (lf 3318163) (lf 3318163))) (node (node (lf 270353) (lf 7895981161854204739600) (lf 270353) (lf 270353)) (node (lf 12027664488512367419458) (lf 9224479997138087886856) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 13872528070710259417144) (lf 945838390623109142) (lf 13872528070710259417144) (lf 13872528070710259417144)) (lf 734173610343907344)) (node (node (lf 59926403915789) (lf 7896017198347805163550) (lf 59926403915789) (lf 59926403915789)) (node (lf 50033618231379) (lf 9076680866765797359628) (lf 50033618231379) (lf 50033618231379)) (node (lf 3326211) (lf 8560172040397571784730) (lf 3326211) (lf 3326211)) (lf 774708756708950046)))) (node (node (node (node (lf 1335443) (lf 774711499381112872) (lf 1335443) (lf 1335443)) (node (lf 3288719401) (lf 8855247897879028072492) (lf 3288719401) (lf 3288719401)) (node (lf 16443416773) (lf 91268994875406) (lf 16443416773) (lf 16443416773)) (node (lf 3522833) (lf 9224470999834437779482) (lf 3522833) (lf 3522833))) (node (node (lf 95668115996815) (lf 1144013272338382900) (lf 95668115996815) (lf 95668115996815)) (node (lf 8120639541) (lf 891797393312587802) (lf 8120639541) (lf 8120639541)) (node (lf 778333) (lf 8560181040999756775438) (lf 778333) (lf 778333)) (node (lf 3473729) (lf 9224471006431507546150) (lf 3473729) (lf 3473729))) (node (node (lf 10404369013426366930954) (lf 1144031964036055126) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 12819325103) (lf 9224065665972369047560) (lf 12819325103) (lf 12819325103)) (node (lf 16577880275) (lf 15570108466) (lf 16577880275) (lf 16577880275)) (node (lf 3285391) (lf 1108019656671527020) (lf 3285391) (lf 3285391))) (node (node (lf 22542605918217) (lf 9372062965723380514840) (lf 22542605918217) (lf 22542605918217)) (node (lf 110514274869385) (lf 108861046964236) (lf 110514274869385) (lf 110514274869385)) (node (lf 140204713140411) (lf 8560172038198548529174) (lf 140204713140411) (lf 140204713140411)) (lf 1134986279256612880))) (node (node (node (lf 92919001391241) (lf 1134999476013858856) (lf 92919001391241) (lf 92919001391241)) (node (lf 11879653521) (lf 8855419034664868462636) (lf 11879653521) (lf 11879653521)) (node (lf 16577650839) (lf 8559964868217642598414) (lf 16577650839) (lf 16577650839)) (node (lf 3440925) (lf 945863679390810148) (lf 3440925) (lf 3440925))) (node (node (lf 79724123619464) (lf 927843788759089210) (lf 79724123619464) (lf 79724123619464)) (node (lf 4228341811) (lf 5239505895649074839560) (lf 4228341811) (lf 4228341811)) (node (lf 66528037642313) (lf 9076897040647423164430) (lf 66528037642313) (lf 66528037642313)) (node (lf 3424585) (lf 1108000964973576242) (lf 3424585) (lf 3424585))) (node (node (lf 1286173) (lf 6862873421732043227152) (lf 1286173) (lf 1286173)) (node (lf 1056825) (lf 9224119709167897591816) (lf 1056825) (lf 1056825)) (node (lf 139104664330421) (lf 135253218738246) (lf 139104664330421) (lf 139104664330421)) (lf 3424633)) (node (node (lf 1044936280432255142) (lf 9298077833243826683932) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 44535388872717) (lf 7748326142271943819276) (lf 44535388872717) (lf 44535388872717)) (node (lf 139105000128700) (lf 1107967979624955926) (lf 139105000128700) (lf 139105000128700)) (lf 954852741401444376))) (node (node (node (lf 42333143965709) (lf 963864889196724268) (lf 42333143965709) (lf 42333143965709)) (node (lf 134153036562613) (lf 9127862280) (lf 134153036562613) (lf 134153036562613)) (node (lf 1794139) (lf 78068681310222) (lf 1794139) (lf 1794139)) (node (lf 3162407) (lf 127550597431332) (lf 3162407) (lf 3162407))) (node (node (lf 10256777044239291973655) (lf 963880277192015939) (lf 10256777044239291973655) (lf 10256777044239291973655)) (node (lf 4094124077) (lf 7748272096877392019464) (lf 4094124077) (lf 4094124077)) (node (lf 1080992018976014504) (lf 91269800181786) (lf 1080992018976014504) (lf 1080992018976014504)) (node (lf 3342675) (lf 8560235113882099269700) (lf 3342675) (lf 3342675))) (node (node (lf 86441664369572614550798350) (lf 6862900443329807499280) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 1459212463588810818) (lf 8560235080896750436360) (lf 1459212463588810818) (lf 1459212463588810818)) (node (lf 136905775308983) (lf 6125012669280108625942) (lf 136905775308983) (lf 136905775308983)) (lf 3359103)) (node (node (lf 1342130966965370924) (lf 7895981169550786134046) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 13893165199) (lf 9224119711366920847372) (lf 13893165199) (lf 13893165199)) (node (lf 1056889) (lf 747682207786909722) (lf 1056889) (lf 1056889)) (lf 900809546141335580))) (node (node (node (lf 918828892453707908) (lf 981880387217866798) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 135802505322663) (lf 10335821850) (lf 135802505322663) (lf 135802505322663)) (node (lf 6241820749) (lf 882783596854001678) (lf 6241820749) (lf 6241820749)) (node (lf 3522861) (lf 8560172046994641551398) (lf 3522861) (lf 3522861))) (node (node (lf 1261038684137005078) (lf 1080977171206242382) (lf 1261038684137005078) (lf 1261038684137005078)) (node (lf 12684992669) (lf 137448081276936) (lf 12684992669) (lf 12684992669)) (node (lf 17114734799) (lf 884772) (lf 17114734799) (lf 17114734799)) (node (lf 3473761) (lf 9003056051943247773766) (lf 3473761) (lf 3473761))) (node (node (lf 160531650773029) (lf 7822230214356251344912) (lf 160531650773029) (lf 160531650773029)) (node (lf 117661570236615) (lf 639588115316588556) (lf 117661570236615) (lf 117661570236615)) (node (lf 16712130793) (lf 1107967979624366102) (lf 16712130793) (lf 16712130793)) (lf 774698305241579536)) (node (node (lf 11812577420) (lf 7527109338470707314718) (lf 11812577420) (lf 11812577420)) (node (lf 120410819158163) (lf 891789699281633292) (lf 120410819158163) (lf 120410819158163)) (node (lf 3482023) (lf 9224254827052323602458) (lf 3482023) (lf 3482023)) (lf 819744752982736926)))) (node (node (node (node (lf 13221601413) (lf 837761900606865448) (lf 13221601413) (lf 13221601413)) (node (lf 3288702993) (lf 7379535393577343860780) (lf 3288702993) (lf 3288702993)) (node (lf 47834326425623) (lf 115458251046926) (lf 47834326425623) (lf 47834326425623)) (node (lf 3326231) (lf 1044926379994693668) (lf 3326231) (lf 3326231))) (node (node (lf 1187857) (lf 918834390481076278) (lf 1187857) (lf 1187857)) (node (lf 12416639157) (lf 7248052257) (lf 12416639157) (lf 12416639157)) (node (lf 12987084340327048937504) (lf 8560235084195285319694) (lf 12987084340327048937504) (lf 12987084340327048937504)) (node (lf 3178821) (lf 1044942872669356082) (lf 3178821) (lf 3178821))) (node (node (lf 120407194837147) (lf 1117024659922944112) (lf 120407194837147) (lf 120407194837147)) (node (lf 12819292319) (lf 891787497707962376) (lf 12819292319) (lf 12819292319)) (node (lf 68727597867061) (lf 16778215474) (lf 68727597867061) (lf 68727597867061)) (lf 3482023)) (node (node (lf 57727649128457) (lf 6862900449926877265948) (lf 57727649128457) (lf 57727649128457)) (node (lf 15638012101) (lf 134149814779916) (lf 15638012101) (lf 15638012101)) (node (lf 1144052860663513274) (lf 9224254824853300346902) (lf 1144052860663513274) (lf 1144052860663513274)) (lf 711652308504789016))) (node (node (node (lf 900803498022609028) (lf 810742495423397932) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 168228903354419) (lf 7822257255745224917044) (lf 168228903354419) (lf 168228903354419)) (node (lf 1108003719927611542) (lf 9224047654872394416142) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3359007) (lf 1107993268392067108) (lf 3359007) (lf 3359007))) (node (node (lf 10403111059) (lf 963872580610580538) (lf 10403111059) (lf 10403111059)) (node (lf 67623924949019) (lf 630578717978099720) (lf 67623924949019) (lf 67623924949019)) (node (lf 1621357445551554600) (lf 10066624534) (lf 1621357445551554600) (lf 1621357445551554600)) (node (lf 3391821) (lf 1126027458379579442) (lf 3391821) (lf 3391821))) (node (node (lf 85837127663781805736280076) (lf 6198808649475800924176) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1564857) (lf 1044909887320375304) (lf 1564857) (lf 1564857)) (node (lf 9150688575524852891828) (lf 134154512400466) (lf 9150688575524852891828) (lf 9150688575524852891828)) (lf 3539321)) (node (node (lf 1044936280432255112) (lf 6862945487022662680606) (lf 1044936280432255112) (lf 1044936280432255112)) (node (lf 13758922892) (lf 747674506507878412) (lf 13758922892) (lf 13758922892)) (node (lf 69827243728991) (lf 84665751076890) (lf 69827243728991) (lf 69827243728991)) (lf 1116982327987077144))) (node (node (node (lf 9887797121271134789642) (lf 1116987273641484332) (lf 9887797121271134789642) (lf 9887797121271134789642)) (node (lf 31339772796951) (lf 891789696731193356) (lf 31339772796951) (lf 31339772796951)) (node (lf 67626072694811) (lf 1044913185855143950) (lf 67626072694811) (lf 67626072694811)) (node (lf 3309863) (lf 137447141638180) (lf 3309863) (lf 3309863))) (node (node (lf 100615985504407) (lf 1117002666804314179) (lf 100615985504407) (lf 100615985504407)) (node (lf 4094074909) (lf 9224011622776840503304) (lf 4094074909) (lf 4094074909)) (node (lf 893035) (lf 115459056353306) (lf 893035) (lf 893035)) (node (lf 3359063) (lf 1044942872938086468) (lf 3359063) (lf 3359063))) (node (node (lf 105014032031887) (lf 7895918111459421437968) (lf 105014032031887) (lf 105014032031887)) (node (lf 117111747289221) (lf 9003056017858387312648) (lf 117111747289221) (lf 117111747289221)) (node (lf 1144050661371822294) (lf 693636813235109910) (lf 1144050661371822294) (lf 1144050661371822294)) (lf 3473791)) (node (node (lf 1417261) (lf 6862972508620426952734) (lf 1417261) (lf 1417261)) (node (lf 5436465169) (lf 1044912086343630860) (lf 5436465169) (lf 5436465169)) (node (lf 3195139) (lf 891797393312727066) (lf 3195139) (lf 3195139)) (lf 927827290380328988))) (node (node (node (lf 43433863553039) (lf 1144009973803499566) (lf 43433863553039) (lf 43433863553039)) (node (lf 1107989974287311014) (lf 14093918290) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 6241755165) (lf 78072573739022) (lf 6241755165) (lf 6241755165)) (node (lf 3195187) (lf 8560181054193896308774) (lf 3195187) (lf 3195187))) (node (node (lf 12416393367) (lf 1135020366734786638) (lf 12416393367) (lf 12416393367)) (node (lf 1564735) (lf 675614714251886600) (lf 1564735) (lf 1564735)) (node (lf 17047617742) (lf 11140481062) (lf 17047617742) (lf 17047617742)) (node (lf 3162467) (lf 9076897071433748742214) (lf 3162467) (lf 3162467))) (node (node (lf 30239724216359) (lf 6346391613663047041048) (lf 30239724216359) (lf 30239724216359)) (node (lf 1646665) (lf 7748272099076415275020) (lf 1646665) (lf 1646665)) (node (lf 16712016057) (lf 7748380190965030502422) (lf 16712016057) (lf 16712016057)) (lf 837759150552727568)) (node (node (lf 3288719375) (lf 6641602578033813061672) (lf 3288719375) (lf 3288719375)) (node (lf 981902380739747986) (lf 9002956940865608237068) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 3211529) (lf 9002902905366661087258) (lf 3211529) (lf 3211529)) (lf 900806791725080606)))) (node (node (node (node (lf 40134926016521) (lf 927833893154439208) (lf 40134926016521) (lf 40134926016521)) (node (lf 7583703057) (lf 7896107278036934131756) (lf 7583703057) (lf 7583703057)) (node (lf 12617996332616565440534) (lf 135249460641806) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 3473689) (lf 108856349179940) (lf 3473689) (lf 3473689))) (node (node (lf 44531361882121) (lf 981884785264377910) (lf 44531361882121) (lf 44531361882121)) (node (lf 12416622761) (lf 108856349179937) (lf 12416622761) (lf 12416622761)) (node (lf 1876131) (lf 9224317870850037137422) (lf 1876131) (lf 1876131)) (node (lf 3293509) (lf 945864778902454322) (lf 3293509) (lf 3293509))) (node (node (lf 102815008776339) (lf 1144050655733727352) (lf 102815008776339) (lf 102815008776339)) (node (lf 17114325151) (lf 1098953083654012936) (lf 17114325151) (lf 17114325151)) (node (lf 1675405039931916340) (lf 13154222148) (lf 1675405039931916340) (lf 1675405039931916340)) (lf 3309941)) (node (node (lf 97318121824393) (lf 7822131141761518780444) (lf 97318121824393) (lf 97318121824393)) (node (lf 1044945627757707400) (lf 6124994649384040972300) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 2072701) (lf 9076689879462610255894) (lf 2072701) (lf 2072701)) (lf 783715955561054232))) (node (node (node (lf 1812045835) (lf 900814494413422636) (lf 1812045835) (lf 1812045835)) (node (lf 31339638579237) (lf 9371900851529957670964) (lf 31339638579237) (lf 31339638579237)) (node (lf 1761433) (lf 7305604285601620901902) (lf 1761433) (lf 1761433)) (node (lf 3490079) (lf 108858899480612) (lf 3490079) (lf 3490079))) (node (node (lf 1237015) (lf 1116994970222878778) (lf 1237015) (lf 1237015)) (node (lf 138001528610971) (lf 78074452492296) (lf 138001528610971) (lf 138001528610971)) (node (lf 132506789388457) (lf 108861718052886) (lf 132506789388457) (lf 132506789388457)) (node (lf 3457359) (lf 1108019656671526962) (lf 3457359) (lf 3457359))) (node (node (lf 10537353356) (lf 7822122127965194256400) (lf 10537353356) (lf 10537353356)) (node (lf 1515697) (lf 7748515291257270468616) (lf 1515697) (lf 1515697)) (node (lf 69827109511255) (lf 135255500439656) (lf 69827109511255) (lf 69827109511255)) (lf 3277179)) (node (node (lf 3959791627) (lf 7895963155152276619294) (lf 3959791627) (lf 3959791627)) (node (lf 1504253957957607494) (lf 945832893064970252) (lf 1504253957957607494) (lf 1504253957957607494)) (node (lf 14093889002893308837950) (lf 1044919782924910618) (lf 14093889002893308837950) (lf 14093889002893308837950)) (lf 711654507528044572))) (node (node (node (lf 112711552868493) (lf 810743601377476654) (lf 112711552868493) (lf 112711552868493)) (node (lf 30239992635415) (lf 78068681285646) (lf 30239992635415) (lf 30239992635415)) (node (lf 16846119123) (lf 1125977980355772430) (lf 16846119123) (lf 16846119123)) (node (lf 3424553) (lf 891803990382493734) (lf 3424553) (lf 3424553))) (node (node (lf 118209782210711) (lf 963882481382768716) (lf 118209782210711) (lf 118209782210711)) (node (lf 8389107741) (lf 91268592222216) (lf 8389107741) (lf 8389107741)) (node (lf 68726792478797) (lf 135250265948186) (lf 68726792478797) (lf 68726792478797)) (node (lf 3359067) (lf 9224471022924181962820) (lf 3359067) (lf 3359067))) (node (node (lf 104464276177038) (lf 6641602564839673528336) (lf 104464276177038) (lf 104464276177038)) (node (lf 1026937276696404100) (lf 1107960283043561480) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 2039929) (lf 747680004066017302) (lf 2039929) (lf 2039929)) (lf 102265520676922)) (node (node (lf 7315234853) (lf 6862999530218191224862) (lf 7315234853) (lf 7315234853)) (node (lf 7583965257) (lf 7305793435686459179020) (lf 7583965257) (lf 7583965257)) (node (lf 3260675) (lf 1098962979258777626) (lf 3260675) (lf 3260675)) (lf 1116982328255512604))) (node (node (node (lf 9961448981879765196810) (lf 918833290969448500) (lf 9961448981879765196810) (lf 9961448981879765196810)) (node (lf 1107989974220062870) (lf 82465788272662) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 8523604059) (lf 7305793436785970806798) (lf 8523604059) (lf 8523604059)) (node (lf 3424565) (lf 9224263840848648126502) (lf 3424565) (lf 3424565))) (node (node (lf 32437673631771) (lf 1080980469741125716) (lf 32437673631771) (lf 32437673631771)) (node (lf 8523341883) (lf 9076473698983914684424) (lf 8523341883) (lf 8523341883)) (node (lf 1974385) (lf 127554489745446) (lf 1974385) (lf 1974385)) (node (lf 3309923) (lf 1098993765584830546) (lf 3309923) (lf 3309923))) (node (node (lf 100617059377319) (lf 7526983234382605828120) (lf 100617059377319) (lf 100617059377319)) (node (lf 57729259986953) (lf 9076437672385918910476) (lf 57729259986953) (lf 57729259986953)) (node (lf 69827377979451) (lf 882787994900512790) (lf 69827377979451) (lf 69827377979451)) (lf 927831143100301328)) (node (node (lf 11879702671) (lf 6715425585324827770924) (lf 11879702671) (lf 11879702671)) (node (lf 1744981) (lf 1098955282677858316) (lf 1744981) (lf 1744981)) (node (lf 3211535) (lf 9076743924857162055706) (lf 3211535) (lf 3211535)) (lf 954852741804097566))))) (node (node (node (node (node (lf 17314627594) (lf 1134996726899245086) (lf 17314627594) (lf 17314627594)) (node (lf 855780697969049742) (lf 7822230229749414133804) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 14295916741) (lf 82472901722126) (lf 14295916741) (lf 14295916741)) (node (lf 3440913) (lf 1098962979259252762) (lf 3440913) (lf 3440913))) (node (node (lf 113810124972175) (lf 1080962877555081268) (lf 113810124972175) (lf 113810124972175)) (node (lf 8120639543) (lf 84664811528218) (lf 8120639543) (lf 8120639543)) (node (lf 8523604047) (lf 9076680867865308987406) (lf 8523604047) (lf 8523604047)) (node (lf 3375425) (lf 9076843010646034153510) (lf 3375425) (lf 3375425))) (node (node (lf 50031738740763) (lf 1080981569252753494) (lf 50031738740763) (lf 50031738740763)) (node (lf 8523341871) (lf 693629116653715464) (lf 8523341871) (lf 8523341871)) (node (lf 16846332147) (lf 13153894450) (lf 16846332147) (lf 16846332147)) (node (lf 3178861) (lf 9224480037820018114642) (lf 3178861) (lf 3178861))) (node (node (lf 1384489) (lf 7822230218754297856024) (lf 1384489) (lf 1384489)) (node (lf 12101532530700077006856) (lf 91268860657676) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 13946306040904549089338) (lf 1098960780235522070) (lf 13946306040904549089338) (lf 13946306040904549089338)) (lf 963849490866397200))) (node (node (node (lf 92918464454789) (lf 1080956277062393896) (lf 92918464454789) (lf 92918464454789)) (node (lf 11879686313) (lf 8855392013067104190508) (lf 11879686313) (lf 11879686313)) (node (lf 14430134423) (lf 7231799294908138962958) (lf 14430134423) (lf 14430134423)) (node (lf 3293467) (lf 135247849472036) (lf 3293467) (lf 3293467))) (node (node (lf 97316511015053) (lf 1144014371850010678) (lf 97316511015053) (lf 97316511015053)) (node (lf 16711622809) (lf 108858899480609) (lf 16711622809) (lf 16711622809)) (node (lf 16443547845) (lf 1098956382189486094) (lf 16443547845) (lf 16443547845)) (node (lf 3293511) (lf 1126008766681628722) (lf 3293511) (lf 3293511))) (node (node (lf 981871590655615122) (lf 6346364587667236257808) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 499745) (lf 7305658325498614562824) (lf 499745) (lf 499745)) (node (lf 139104933028053) (lf 127556637229126) (lf 139104933028053) (lf 139104933028053)) (lf 3309943)) (node (node (lf 128104984289417) (lf 6641602571436743295004) (lf 128104984289417) (lf 128104984289417)) (node (lf 1786060) (lf 693631310845132812) (lf 1786060) (lf 1786060)) (node (lf 139105067245757) (lf 1044917584170647574) (lf 139105067245757) (lf 139105067245757)) (lf 918823944382414872))) (node (node (node (lf 1155085) (lf 927836086473351212) (lf 1155085) (lf 1155085)) (node (lf 11363716799950966136882) (lf 8855365006862502707272) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 1646745) (lf 9076491716680959082510) (lf 1646745) (lf 1646745)) (node (lf 3260709) (lf 115455969345572) (lf 3260709) (lf 3260709))) (node (node (lf 1252030385236410391) (lf 927851479636181059) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 137451705688218) (lf 639585917232857096) (lf 137451705688218) (lf 137451705688218)) (node (lf 136904835670185) (lf 135249997512726) (lf 136904835670185) (lf 136904835670185)) (node (lf 3227987) (lf 9002902928456405270596) (lf 3227987) (lf 3227987))) (node (node (lf 17044242358287) (lf 6346391609265000529936) (lf 17044242358287) (lf 17044242358287)) (node (lf 1613893) (lf 891787500258377736) (lf 1613893) (lf 1613893)) (node (lf 1684415537855774774) (lf 135256305746036) (lf 1684415537855774774) (lf 1684415537855774774)) (lf 3416479)) (node (node (lf 7181033483) (lf 7527046288075924013086) (lf 7181033483) (lf 7181033483)) (node (lf 1695943) (lf 7231871351402665394188) (lf 1695943) (lf 1695943)) (node (lf 140204511772862) (lf 747682203894595610) (lf 140204511772862) (lf 140204511772862)) (lf 810737553593761820))) (node (node (node (lf 918820095555379332) (lf 927837191689322542) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 93696104730989123407757334) (lf 1044913185855119374) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 6241869909) (lf 747675610717143054) (lf 6241869909) (lf 6241869909)) (node (lf 3260715) (lf 1107976775717503014) (lf 3260715) (lf 3260715))) (node (node (lf 963870386419851410) (lf 954876381639639118) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 12685058221) (lf 127552476479496) (lf 12685058221) (lf 12685058221)) (node (lf 68726792233005) (lf 13288128548) (lf 68726792233005) (lf 68726792233005)) (node (lf 3375457) (lf 9076743949046417866822) (lf 3375457) (lf 3375457))) (node (node (lf 1368227) (lf 8043555114444149587984) (lf 1368227) (lf 1368227)) (node (lf 1468216364308684866) (lf 78074720927756) (lf 1468216364308684866) (lf 1468216364308684866)) (node (lf 13872528070710125199416) (lf 1044917583901655062) (lf 13872528070710125199416) (lf 13872528070710125199416)) (lf 711647910458277904)) (node (node (lf 90673421238059478307602444) (lf 9297969747952281223198) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 1522263958689046594) (lf 9224254819355742208012) (lf 1522263958689046594) (lf 1522263958689046594)) (node (lf 3350935) (lf 882790196608270362) (lf 3350935) (lf 3350935)) (lf 783715955963707422)))) (node (node (node (node (lf 10872832132) (lf 783718705078321192) (lf 10872832132) (lf 10872832132)) (node (lf 3288719377) (lf 9150395803058917769260) (lf 3288719377) (lf 3288719377)) (node (lf 134154714497220) (lf 9529868302) (lf 134154714497220) (lf 134154714497220)) (node (lf 3211543) (lf 91262820859940) (lf 3211543) (lf 3211543))) (node (node (lf 113260302041231) (lf 837769597188259894) (lf 113260302041231) (lf 113260302041231)) (node (lf 3825541145) (lf 3355738145) (lf 3825541145) (lf 3825541145)) (node (lf 778273) (lf 891790798793261070) (lf 778273) (lf 778273)) (node (lf 3506497) (lf 9224480013630762303526) (lf 3506497) (lf 3506497))) (node (node (lf 10404369013426501148682) (lf 1117012565295038554) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 12819325087) (lf 747672307484622856) (lf 12819325087) (lf 12819325087)) (node (lf 16846315731) (lf 884786) (lf 16846315731) (lf 16846315731)) (node (lf 3375473) (lf 1126034055449444460) (lf 3375473) (lf 3375473))) (node (node (lf 57727112241189) (lf 6198817663272125448220) (lf 57727112241189) (lf 57727112241189)) (node (lf 15638012103) (lf 115458116829196) (lf 15638012103) (lf 15638012103)) (node (lf 139105067032763) (lf 882787997585014806) (lf 139105067032763) (lf 139105067032763)) (lf 1144003925214478352))) (node (node (node (lf 110511187435657) (lf 1144006675268616232) (lf 110511187435657) (lf 110511187435657)) (node (lf 16174686377) (lf 9150666019036560490540) (lf 16174686377) (lf 16174686377)) (node (lf 135804116164807) (lf 675618016679084046) (lf 135804116164807) (lf 135804116164807)) (node (lf 3473693) (lf 1044942872669356068) (lf 3473693) (lf 3473693))) (node (node (lf 96766755192972) (lf 927843783054745658) (lf 96766755192972) (lf 96766755192972)) (node (lf 4228341787) (lf 76974940848136) (lf 4228341787) (lf 4228341787)) (node (lf 66528037642281) (lf 9224470993237368012814) (lf 66528037642281) (lf 66528037642281)) (node (lf 3457353) (lf 1126015363751493682) (lf 3457353) (lf 3457353))) (node (node (lf 10478020867438799962124) (lf 8043465042451602014224) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 401441) (lf 882780298319118344) (lf 401441) (lf 401441)) (node (lf 9298276040563618513108) (lf 137452242026566) (lf 9298276040563618513108) (lf 9298276040563618513108)) (lf 3449251)) (node (node (lf 1044931881915957384) (lf 9298113862040845713436) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 59928551661581) (lf 693631315676971020) (lf 59928551661581) (lf 59928551661581)) (node (lf 16980590780) (lf 9076897045045469675542) (lf 16980590780) (lf 16980590780)) (lf 963859940656201752))) (node (node (node (lf 42334217707533) (lf 981879287706239020) (lf 42334217707533) (lf 42334217707533)) (node (lf 16376070325) (lf 639588115115261964) (lf 16376070325) (lf 16376070325)) (node (lf 51133398278171) (lf 882783596853886990) (lf 51133398278171) (lf 51133398278171)) (node (lf 3211559) (lf 1108013059601661988) (lf 3211559) (lf 3211559))) (node (node (lf 1252047979033116695) (lf 1080973872671359048) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 4094124061) (lf 8559928836122088685576) (lf 4094124061) (lf 4094124061)) (node (lf 1117020815994978472) (lf 10335174682) (lf 1117020815994978472) (lf 1117020815994978472)) (node (lf 3375445) (lf 945863681135755332) (lf 3375445) (lf 3375445))) (node (node (lf 86441664369572614550765582) (lf 7379409277394614468624) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 1459212463857246274) (lf 9002956938666584981512) (lf 1459212463857246274) (lf 1459212463857246274)) (node (lf 140204310421719) (lf 693636809342795798) (lf 140204310421719) (lf 140204310421719)) (lf 3383707)) (node (node (lf 1342130966160048138) (lf 8043555122140730982430) (lf 1342130966160048138) (lf 1342130966160048138)) (node (lf 5436465229) (lf 882782497342373900) (lf 5436465229) (lf 5436465229)) (node (lf 1056881) (lf 9076545766473557393434) (lf 1056881) (lf 1056881)) (lf 918823944650850332))) (node (node (node (lf 1171471) (lf 1080959579020197934) (lf 1171471) (lf 1171471)) (node (lf 135802505322647) (lf 294945) (lf 135802505322647) (lf 135802505322647)) (node (lf 8389369941) (lf 891790796242960398) (lf 8389369941) (lf 8389369941)) (node (lf 3359023) (lf 9076680881059448520742) (lf 3359023) (lf 3359023))) (node (node (lf 10330428900450345598984) (lf 1080977167783411779) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 16980091053) (lf 5682272789415183171592) (lf 16980091053) (lf 16980091053)) (node (lf 17114734767) (lf 16375513124) (lf 17114734767) (lf 17114734767)) (node (lf 3490145) (lf 1098987168515063878) (lf 3490145) (lf 3490145))) (node (node (lf 160532187643941) (lf 5829873772398985314328) (lf 160532187643941) (lf 160532187643941)) (node (lf 13826064583) (lf 639588116256112652) (lf 13826064583) (lf 13826064583)) (node (lf 16712130745) (lf 747680004871340054) (lf 16712130745) (lf 16712130745)) (lf 783715955024183312)) (node (node (lf 103365905588364) (lf 7822257243650597011486) (lf 103365905588364) (lf 103365905588364)) (node (lf 133605361377491) (lf 9002902897670079692812) (lf 133605361377491) (lf 133605361377491)) (node (lf 3514795) (lf 7748524308352129875994) (lf 3514795) (lf 3514795)) (lf 837759151492251678)))) (node (node (node (node (lf 1122313) (lf 900812295390167080) (lf 1122313) (lf 1122313)) (node (lf 7583703085) (lf 8043618180232095678508) (lf 7583703085) (lf 7583703085)) (node (lf 65426781003799) (lf 127552879132686) (lf 65426781003799) (lf 65426781003799)) (node (lf 3375385) (lf 91266713174052) (lf 3375385) (lf 3375385))) (node (node (lf 9346855575561) (lf 927841589735833654) (lf 9346855575561) (lf 9346855575561)) (node (lf 12416639145) (lf 135247849357345) (lf 12416639145) (lf 12416639145)) (node (lf 876611) (lf 945833994321805326) (lf 876611) (lf 876611)) (node (lf 3195205) (lf 107759387836466) (lf 3195205) (lf 3195205))) (node (node (lf 102814874558611) (lf 1117024657037197379) (lf 102814874558611) (lf 102814874558611)) (node (lf 17114325175) (lf 945830694041714696) (lf 17114325175) (lf 17114325175)) (node (lf 66528305913909) (lf 108864805060676) (lf 66528305913909) (lf 66528305913909)) (lf 3506545)) (node (node (lf 89462576903014139050622984) (lf 7379409283991684235292) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 13490495625) (lf 135249326424076) (lf 13490495625) (lf 13490495625)) (node (lf 1144052860663316666) (lf 8560181045397803286550) (lf 1144052860663316666) (lf 1144052860663316666)) (lf 756694357796782104))) (node (node (node (lf 900812294115631236) (lf 819749701120606252) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 168229171789875) (lf 9297996781644673400884) (lf 168229171789875) (lf 168229171789875)) (node (lf 1761493) (lf 693632410356760590) (lf 1761493) (lf 1761493)) (node (lf 3408159) (lf 1126007667169984548) (lf 3408159) (lf 3408159))) (node (node (lf 14161207443) (lf 981886984287633466) (lf 14161207443) (lf 14161207443)) (node (lf 8254873627) (lf 8559919828922833928200) (lf 8254873627) (lf 8254873627)) (node (lf 1621361843598065704) (lf 91269531746326) (lf 1621361843598065704) (lf 1621361843598065704)) (node (lf 3490125) (lf 134148204101682) (lf 3490125) (lf 3490125))) (node (node (lf 10478164998020239958028) (lf 6420169578360718196752) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 1564849) (lf 74774038855688) (lf 1564849) (lf 1564849)) (node (lf 9298262528114529304756) (lf 137453047332946) (lf 9298262528114529304756) (lf 9298262528114529304756)) (lf 3187075)) (node (node (lf 3959808045) (lf 7379454321087469649950) (lf 3959808045) (lf 3959808045)) (node (lf 1695823) (lf 76969169682444) (lf 1695823) (lf 1695823)) (node (lf 14093889002893577470014) (lf 882790193923653658) (lf 14093889002893577470014) (lf 14093889002893577470014)) (lf 1134996726496591896))) (node (node (node (lf 112709673787525) (lf 1135001675037114412) (lf 112709673787525) (lf 112709673787525)) (node (lf 31339772698647) (lf 76973061971980) (lf 31339772698647) (lf 31339772698647)) (node (lf 12765696389844770185298) (lf 78072573624334) (lf 12765696389844770185298) (lf 12765696389844770185298)) (node (lf 3326247) (lf 1108019656671526948) (lf 3326247) (lf 3326247))) (node (node (lf 118208171548823) (lf 1135017068199903304) (lf 118208171548823) (lf 118208171548823)) (node (lf 8389107765) (lf 82472499068936) (lf 8389107765) (lf 8389107765)) (node (lf 1007723) (lf 127553684439066) (lf 1007723) (lf 1007723)) (node (lf 3424599) (lf 9076843027138708570180) (lf 3424599) (lf 3424599))) (node (node (lf 87421510402190) (lf 8043492064049366286352) (lf 87421510402190) (lf 87421510402190)) (node (lf 1026937276964864197) (lf 9076842994153359736840) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 1144050661371822262) (lf 9002704744784033169430) (lf 1144050661371822262) (lf 1144050661371822262)) (lf 3506559)) (node (node (lf 3288703013) (lf 7379481342685233922078) (lf 3288703013) (lf 3288703013)) (node (lf 5436448841) (lf 76973062111244) (lf 5436448841) (lf 5436448841)) (node (lf 3219847) (lf 945840589646479386) (lf 3219847) (lf 3219847)) (lf 954852741669879836))) (node (node (node (lf 43432789794827) (lf 819754099167117364) (lf 43432789794827) (lf 43432789794827)) (node (lf 1107989974287310998) (lf 15570108449) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 8389369885) (lf 1098956382189010958) (lf 8389369885) (lf 8389369885)) (node (lf 3277107) (lf 891803992932794406) (lf 3277107) (lf 3277107))) (node (node (lf 12416393353) (lf 1144027565989544014) (lf 12416393353) (lf 12416393353)) (node (lf 4228341815) (lf 7305586267904576503816) (lf 4228341815) (lf 4228341815)) (node (lf 17047617710) (lf 107763280150566) (lf 17047617710) (lf 17047617710)) (node (lf 3195235) (lf 9224471024023693590598) (lf 3195235) (lf 3195235))) (node (node (lf 161631296618535) (lf 6420178589958019465240) (lf 161631296618535) (lf 161631296618535)) (node (lf 44535120453701) (lf 8559928838321111941132) (lf 44535120453701) (lf 44535120453701)) (node (lf 1121531563521933496) (lf 8560036930209727168534) (lf 1121531563521933496) (lf 1121531563521933496)) (lf 900809545336029200)) (node (node (lf 3154436111) (lf 9372062974519473537064) (lf 3154436111) (lf 3154436111)) (node (lf 1089988771796639890) (lf 9076743917160580661260) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 3178765) (lf 9076689881661633511450) (lf 3178765) (lf 3178765)) (lf 918823944785068062)))) (node (node (node (node (lf 40134926082057) (lf 954855490918711336) (lf 40134926082057) (lf 40134926082057)) (node (lf 11879702701) (lf 8043681230626878980140) (lf 11879702701) (lf 11879702701)) (node (lf 12618104422856248672278) (lf 137448483930126) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3490073) (lf 115454224252964) (lf 3490073) (lf 3490073))) (node (node (lf 82209907429036952849072140) (lf 1080963977066709046) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 12416622745) (lf 7248166945) (lf 12416622745) (lf 12416622745)) (node (lf 1990819) (lf 1044913186124136462) (lf 1990819) (lf 1990819)) (node (lf 3342661) (lf 1044943972181000242) (lf 3342661) (lf 3342661))) (node (node (lf 120407194820755) (lf 1144052854756982908) (lf 120407194820755) (lf 120407194820755)) (node (lf 9371806279240076607646) (lf 1107960283042971656) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 1675407238955171892) (lf 134153572876356) (lf 1675407238955171892) (lf 1675407238955171892)) (lf 3342709)) (node (node (lf 128104984289447) (lf 7895918118056491204636) (lf 128104984289447) (lf 128104984289447)) (node (lf 14698537165) (lf 675616913275142156) (lf 14698537165) (lf 14698537165)) (node (lf 68727732084845) (lf 9224263832052555104278) (lf 68727732084845) (lf 68727732084845)) (lf 810737553325326360))) (node (node (node (lf 106507) (lf 900814488306475052) (lf 106507) (lf 106507)) (node (lf 33538661834789) (lf 9298122882434240004148) (lf 33538661834789) (lf 33538661834789)) (node (lf 1745097) (lf 7748326143371455447054) (lf 1745097) (lf 1745097)) (node (lf 3522847) (lf 1098987168514752548) (lf 3522847) (lf 3522847))) (node (node (lf 30238650343447) (lf 1135009371618508858) (lf 30238650343447) (lf 30238650343447)) (node (lf 104466222637210) (lf 5534662808028219293704) (lf 104466222637210) (lf 104466222637210)) (node (lf 136904835899561) (lf 115458787917846) (lf 136904835899561) (lf 136904835899561)) (node (lf 3490127) (lf 1126035154961088562) (lf 3490127) (lf 3490127))) (node (node (lf 12617752730) (lf 7895909104260166680592) (lf 12617752730) (lf 12617752730)) (node (lf 104466222612656) (lf 8560172030501967134728) (lf 104466222612656) (lf 104466222612656)) (node (lf 69827109511223) (lf 137454523727976) (lf 69827109511223) (lf 69827109511223)) (lf 3309947)) (node (node (lf 7181131821) (lf 6420241643651337650206) (lf 7181131821) (lf 7181131821)) (node (lf 1504246261309030414) (lf 76973061996556) (lf 1504246261309030414) (lf 1504246261309030414)) (node (lf 17114816759) (lf 84669643391002) (lf 17114816759) (lf 17114816759)) (lf 756694358065217564))) (node (node (node (lf 112710479093893) (lf 819750800632234030) (lf 112710479093893) (lf 112710479093893)) (node (lf 65424633258023) (lf 78073983025166) (lf 65424633258023) (lf 65424633258023)) (node (lf 14698569883) (lf 747675606824828942) (lf 14698569883) (lf 14698569883)) (node (lf 3522857) (lf 945847186716246054) (lf 3522857) (lf 3522857))) (node (node (lf 819742003801809042) (lf 1080976071694614604) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 12685107381) (lf 9127215112) (lf 12685107381) (lf 12685107381)) (node (lf 59930564993069) (lf 137449289236506) (lf 59930564993069) (lf 59930564993069)) (node (lf 3391835) (lf 9224480030123436720196) (lf 3391835) (lf 3391835))) (node (node (lf 270367) (lf 6862963493724590800912) (lf 270367) (lf 270367)) (node (lf 1026937276964839556) (lf 1125974681821478920) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 66528440393833) (lf 82466727821334) (lf 66528440393833) (lf 66528440393833)) (lf 734170311808974864)) (node (node (lf 7315365933) (lf 7379508364282998194206) (lf 7315365933) (lf 7315365933)) (node (lf 5436416017) (lf 7748515293456293724172) (lf 5436416017) (lf 5436416017)) (node (lf 3285391) (lf 1107970178647736346) (lf 3285391) (lf 3285391)) (lf 1134996726765027356))) (node (node (node (lf 9961593097067841052682) (lf 927840490224205876) (lf 9961593097067841052682) (lf 9961593097067841052682)) (node (lf 1515577) (lf 882787994900373526) (lf 1515577) (lf 1515577)) (node (lf 6376087583) (lf 7748515294555805351950) (lf 6376087583) (lf 6376087583)) (node (lf 3359031) (lf 945847188461338662) (lf 3359031) (lf 3359031))) (node (node (lf 50029859676187) (lf 1117009266760155220) (lf 50029859676187) (lf 50029859676187)) (node (lf 4228309039) (lf 9224047651573859532808) (lf 4228309039) (lf 4228309039)) (node (lf 13577380161132188794928) (lf 11140956198) (lf 13577380161132188794928) (lf 13577380161132188794928)) (node (lf 3342691) (lf 1108000964973789266) (lf 3342691) (lf 3342691))) (node (node (lf 819750800968704162) (lf 8855148807692109463576) (lf 819750800968704162) (lf 819750800968704162)) (node (lf 57729259970569) (lf 9224011624975863758860) (lf 57729259970569) (lf 57729259970569)) (node (lf 68727731871803) (lf 891795194289471510) (lf 68727731871803) (lf 68727731871803)) (lf 927820693310562320)) (node (node (lf 105015105872015) (lf 6862999537914772619308) (lf 105015105872015) (lf 105015105872015)) (node (lf 51132995625029) (lf 1107962482066817036) (lf 51132995625029) (lf 51132995625029)) (node (lf 3244303) (lf 9224317877447106904090) (lf 3244303) (lf 3244303)) (lf 963859941058854942))))) (node (node (node (node (node (lf 1204357) (lf 1144003926154002462) (lf 1204357) (lf 1204357)) (node (lf 1450033) (lf 7896017206044386557996) (lf 1450033) (lf 1450033)) (node (lf 16443416787) (lf 84671925010446) (lf 16443416787) (lf 16443416787)) (node (lf 3457297) (lf 1107970178648211482) (lf 3457297) (lf 3457297))) (node (node (lf 113811198713999) (lf 1116991674574110772) (lf 113811198713999) (lf 113811198713999)) (node (lf 3825639465) (lf 84665751052314) (lf 3825639465) (lf 3825639465)) (node (lf 6375989279) (lf 9224254820455253835790) (lf 6375989279) (lf 6375989279)) (node (lf 3408193) (lf 1107976775717978150) (lf 3408193) (lf 3408193))) (node (node (lf 50031738707979) (lf 1117010366271782998) (lf 50031738707979) (lf 50031738707979)) (node (lf 8523341855) (lf 9002704737087451774984) (lf 8523341855) (lf 8523341855)) (node (lf 16443662547) (lf 13288128562) (lf 16443662547) (lf 16443662547)) (node (lf 3244397) (lf 1099005860212736104) (lf 3244397) (lf 3244397))) (node (node (lf 26940786663461) (lf 7896017195049270280216) (lf 26940786663461) (lf 26940786663461)) (node (lf 13490512069) (lf 9395650572) (lf 13490512069) (lf 13490512069)) (node (lf 140204713140467) (lf 1107967979624480790) (lf 140204713140467) (lf 140204713140467)) (lf 1116982327450206224))) (node (node (node (lf 92919001325701) (lf 1116985077504344104) (lf 92919001325701) (lf 92919001325701)) (node (lf 11879686289) (lf 9150539918246993887276) (lf 11879686289) (lf 11879686289)) (node (lf 16577650887) (lf 7305586271203111387150) (lf 16577650887) (lf 16577650887)) (node (lf 3375389) (lf 137447141163044) (lf 3375389) (lf 3375389))) (node (node (lf 97316511015049) (lf 900822190994817082) (lf 97316511015049) (lf 97316511015049)) (node (lf 9150418326558640242840) (lf 1126034055449444385) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 134155989721284) (lf 1107963581578444814) (lf 134155989721284) (lf 134155989721284)) (node (lf 3342663) (lf 1044950569250865202) (lf 3342663) (lf 3342663))) (node (node (lf 981886983818403986) (lf 6420151563962208682000) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 466993) (lf 8560036922513145774088) (lf 466993) (lf 466993)) (node (lf 139104933028021) (lf 13288439878) (lf 139104933028021) (lf 139104933028021)) (lf 3375481)) (node (node (lf 128105521160329) (lf 7822230220953321111580) (lf 128105521160329) (lf 128105521160329)) (node (lf 1786062) (lf 693631311784656908) (lf 1786062) (lf 1786062)) (node (lf 16980590836) (lf 9076843001849941131286) (lf 16980590836) (lf 16980590836)) (lf 927831143637172248))) (node (node (node (lf 42334217674763) (lf 954857689941966892) (lf 42334217674763) (lf 42334217674763)) (node (lf 11363716799950966136868) (lf 9298113888429124780108) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 2039961) (lf 9224065669270903930894) (lf 2039961) (lf 2039961)) (node (lf 3309861) (lf 1108000964973576228) (lf 3309861) (lf 3309861))) (node (node (lf 1252047977422454807) (lf 954873083104755784) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 1548349) (lf 7231763262812585050120) (lf 1548349) (lf 1548349)) (node (lf 1117024664621449416) (lf 137449020801046) (lf 1117024664621449416) (lf 1117024664621449416)) (node (lf 3277139) (lf 9076689904751377694788) (lf 3277139) (lf 3277139))) (node (node (lf 52228882915343) (lf 6420178585559972954128) (lf 52228882915343) (lf 52228882915343)) (node (lf 46734412161093) (lf 9002902895471056437256) (lf 46734412161093) (lf 46734412161093)) (node (lf 140204444672215) (lf 137455329034356) (lf 140204444672215) (lf 140204444672215)) (lf 3506557)) (node (node (lf 7181131787) (lf 7600833264370896437278) (lf 7181131787) (lf 7181131787)) (node (lf 13893165199) (lf 747674511205515276) (lf 13893165199) (lf 13893165199)) (node (lf 1056895) (lf 7305658335394219212826) (lf 1056895) (lf 1056895)) (lf 819744752848519196))) (node (node (node (lf 918828891648401540) (lf 954858789453594670) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 135802102669463) (lf 78072573599758) (lf 135802102669463) (lf 135802102669463)) (node (lf 8389369947) (lf 9002758783581515202574) (lf 8389369947) (lf 8389369947)) (node (lf 3309867) (lf 7305793449980110340134) (lf 3309867) (lf 3309867))) (node (node (lf 1253401) (lf 963883580894396494) (lf 1253401) (lf 1253401)) (node (lf 12685058205) (lf 9127690248) (lf 12685058205) (lf 12685058205)) (node (lf 13429734148749316948012) (lf 14093533220) (lf 13429734148749316948012) (lf 13429734148749316948012)) (node (lf 3408225) (lf 9224317901636362715206) (lf 3408225) (lf 3408225))) (node (node (lf 29140078370853) (lf 8855211853688846254096) (lf 29140078370853) (lf 29140078370853)) (node (lf 1468220762355195970) (lf 5534662810227242549260) (lf 1468220762355195970) (lf 1468220762355195970)) (node (lf 136905775554793) (lf 82470620135446) (lf 136905775554793) (lf 136905775554793)) (lf 756694357259911184)) (node (node (lf 103365905588364) (lf 7379517371482252951582) (lf 103365905588364) (lf 103365905588364)) (node (lf 1522266157712302146) (lf 7748524300655548481548) (lf 1522266157712302146) (lf 1522266157712302146)) (node (lf 3416479) (lf 9002893898167406329882) (lf 3416479) (lf 3416479)) (lf 783713201077731358)))) (node (node (node (node (lf 9463472261) (lf 810740302842593320) (lf 9463472261) (lf 9463472261)) (node (lf 7583703087) (lf 9297969755648862617644) (lf 7583703087) (lf 7583703087)) (node (lf 1761367) (lf 107761669537806) (lf 1761367) (lf 1761367)) (node (lf 3277079) (lf 882796790993436708) (lf 3277079) (lf 3277079))) (node (node (lf 113261375783055) (lf 837769590745808950) (lf 113261375783055) (lf 113261375783055)) (node (lf 8120639529) (lf 108856349065249) (lf 8120639529) (lf 8120639529)) (node (lf 761889) (lf 9002902898769591320590) (lf 761889) (lf 761889)) (node (lf 3522881) (lf 891820483057057842) (lf 3522881) (lf 3522881))) (node (node (lf 87421711769747) (lf 1135026963804553306) (lf 87421711769747) (lf 87421711769747)) (node (lf 17114325179) (lf 74770146426888) (lf 17114325179) (lf 17114325179)) (node (lf 2007157) (lf 16375513138) (lf 2007157) (lf 2007157)) (node (lf 3441009) (lf 1126035154961088620) (lf 3441009) (lf 3441009))) (node (node (lf 57727112241161) (lf 6346391615862070296604) (lf 57727112241161) (lf 57727112241161)) (node (lf 13490512009) (lf 127552744914956) (lf 13490512009) (lf 13490512009)) (node (lf 140204578660539) (lf 9002893895968383074326) (lf 140204578660539) (lf 140204578660539)) (lf 734172511369134104))) (node (node (node (lf 110512261177481) (lf 783720904101576748) (lf 110512261177481) (lf 110512261177481)) (node (lf 16174686353) (lf 9298276000423524368428) (lf 16174686353) (lf 16174686353)) (node (lf 135804116164759) (lf 9002686725987477143566) (lf 135804116164759) (lf 135804116164759)) (node (lf 3490077) (lf 107759387836452) (lf 3490077) (lf 3490077))) (node (node (lf 96766755192968) (lf 954865386523361338) (lf 96766755192968) (lf 96766755192968)) (node (lf 3959840795) (lf 630578717038575624) (lf 3959840795) (lf 3959840795)) (node (lf 62129453998121) (lf 9224480000436622770190) (lf 62129453998121) (lf 62129453998121)) (node (lf 3490121) (lf 127550597431346) (lf 3490121) (lf 3490121))) (node (node (lf 10478164982626875817996) (lf 9297843639466133225488) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 96718788214909369626001440) (lf 891787497708077064) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 9298276040563618513076) (lf 127557442535506) (lf 9298276040563618513076) (lf 9298276040563618513076)) (lf 3473785)) (node (node (lf 1044936279962468488) (lf 6346436652957855711262) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 12249124504285802504204) (lf 9002704739286475030540) (lf 12249124504285802504204) (lf 12249124504285802504204)) (node (lf 16980541628) (lf 9224470997635414523926) (lf 16980541628) (lf 16980541628)) (lf 981874339165716504))) (node (node (node (lf 42334217805837) (lf 1080958479508570156) (lf 42334217805837) (lf 42334217805837)) (node (lf 16376103093) (lf 675616918576742412) (lf 16376103093) (lf 16376103093)) (node (lf 67626341195859) (lf 891790796242845710) (lf 67626341195859) (lf 67626341195859)) (node (lf 3227943) (lf 134148204101668) (lf 3227943) (lf 3227943))) (node (node (lf 87421443301523) (lf 1080973869248479299) (lf 87421443301523) (lf 87421443301523)) (node (lf 8389107771) (lf 639585921125171208) (lf 8389107771) (lf 8389107771)) (node (lf 1117024664621220008) (lf 107762474844186) (lf 1117024664621220008) (lf 1117024664621220008)) (node (lf 3391829) (lf 9002956971651933814852) (lf 3391829) (lf 3391829))) (node (node (lf 87421577519247) (lf 7526983229984559317008) (lf 87421577519247) (lf 87421577519247)) (node (lf 117111747322053) (lf 9076743914961557405704) (lf 117111747322053) (lf 117111747322053)) (node (lf 135805995245751) (lf 7231817313704694988822) (lf 135805995245751) (lf 135805995245751)) (lf 3408255)) (node (node (lf 1342130966965354506) (lf 9150359766565317345310) (lf 1342130966965354506) (lf 1342130966965354506)) (node (lf 5436465225) (lf 891789696731332620) (lf 5436465225) (lf 5436465225)) (node (lf 3162371) (lf 9224119719063502241818) (lf 3162371) (lf 3162371)) (lf 918820090991370268))) (node (node (node (lf 25840603766799) (lf 1116988376039227438) (lf 25840603766799) (lf 25840603766799)) (node (lf 135801968320663) (lf 13153894433) (lf 135801968320663) (lf 135801968320663)) (node (lf 6241820701) (lf 945833992576712718) (lf 6241820701) (lf 6241820701)) (node (lf 3457327) (lf 9224254833649393369126) (lf 3457327) (lf 3457327))) (node (node (lf 1261038684137005064) (lf 1117005968225271886) (lf 1261038684137005064) (lf 1261038684137005064)) (node (lf 16980091037) (lf 675614713312362504) (lf 16980091037) (lf 16980091037)) (node (lf 16174932143) (lf 16509747236) (lf 16174932143) (lf 16174932143)) (node (lf 3514795) (lf 1107994367904022598) (lf 3514795) (lf 3514795))) (node (node (lf 160532187676709) (lf 6346382606463792283672) (lf 160532187676709) (lf 160532187676709)) (node (lf 14362935495) (lf 7231763265011608305676) (lf 14362935495) (lf 14362935495)) (node (lf 16712114409) (lf 7231871356900223533078) (lf 16712114409) (lf 16712114409)) (lf 810737552788455440)) (node (node (lf 12617883788) (lf 7896107270340352737310) (lf 12617883788) (lf 12617883788)) (node (lf 133605361344659) (lf 8560235083095773691916) (lf 133605361344659) (lf 133605361344659)) (node (lf 3547567) (lf 8560181047596826542106) (lf 3547567) (lf 3547567)) (lf 837756396606275614)))) (node (node (node (node (lf 22541666230281) (lf 900812289283219496) (lf 22541666230281) (lf 22541666230281)) (node (lf 3288670225) (lf 8855274919476792344620) (lf 3288670225) (lf 3288670225)) (node (lf 65427317907527) (lf 9530343438) (lf 65427317907527) (lf 65427317907527)) (node (lf 3408153) (lf 1107976775717404708) (lf 3408153) (lf 3408153))) (node (node (lf 44531361898505) (lf 954863187500105782) (lf 44531361898505) (lf 44531361898505)) (node (lf 12416639129) (lf 882796790993436705) (lf 12416639129) (lf 12416639129)) (node (lf 23757406274) (lf 9002956941965119864846) (lf 23757406274) (lf 23757406274)) (node (lf 3227973) (lf 1107993268392067122) (lf 3227973) (lf 3227973))) (node (node (lf 120407060603027) (lf 1135039058432458864) (lf 120407060603027) (lf 120407060603027)) (node (lf 12819226783) (lf 1044909887320260616) (lf 12819226783) (lf 12819226783)) (node (lf 68727329169461) (lf 115461874925636) (lf 68727329169461) (lf 68727329169461)) (lf 3539313)) (node (node (lf 89464347826477860678582280) (lf 7526983236581629083676) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 128106595131529) (lf 5682272791614206427148) (lf 128106595131529) (lf 128106595131529)) (node (lf 1135045111048782010) (lf 891795196839772182) (lf 1135045111048782010) (lf 1135045111048782010)) (lf 774708756306296856))) (node (node (node (lf 900812294652502148) (lf 837764099630121004) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 168229171806259) (lf 7822320306140008218676) (lf 168229171806259) (lf 168229171806259)) (node (lf 1761481) (lf 693632411296284686) (lf 1761481) (lf 1761481)) (node (lf 3440927) (lf 945864778902454308) (lf 3440927) (lf 3440927))) (node (node (lf 14161240211) (lf 1080966176089964602) (lf 14161240211) (lf 14161240211)) (node (lf 94905178124558541550665754) (lf 630578721870413832) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 136905372803301) (lf 10066739222) (lf 136905372803301) (lf 136905372803301)) (node (lf 3359055) (lf 135247849947186) (lf 3359055) (lf 3359055))) (node (node (lf 103914386186381) (lf 6862891436130552741904) (lf 103914386186381) (lf 103914386186381)) (node (lf 1548473) (lf 1107960283043086344) (lf 1548473) (lf 1548473)) (node (lf 9298276040562678857908) (lf 15570141288) (lf 9298276040562678857908) (lf 9298276040562678857908)) (lf 3219847)) (node (node (lf 3154485259) (lf 7600815249972386922526) (lf 3154485259) (lf 3154485259)) (node (lf 44535523106831) (lf 882782497342259212) (lf 44535523106831) (lf 44535523106831)) (node (lf 115457138711704186634616894) (lf 891797393312612378) (lf 115457138711704186634616894) (lf 115457138711704186634616894)) (lf 1144003925751349272))) (node (node (node (lf 95118293082253) (lf 1135001672419401772) (lf 95118293082253) (lf 95118293082253)) (node (lf 65424767508519) (lf 675618011645919246) (lf 65424767508519) (lf 65424767508519)) (node (lf 104576584825608357357961242) (lf 1098956382188896270) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3375401) (lf 1126034055449444388) (lf 3375401) (lf 3375401))) (node (node (lf 118209782161559) (lf 1144024267454660680) (lf 118209782161559) (lf 118209782161559)) (node (lf 4094009373) (lf 84671522357256) (lf 4094009373) (lf 4094009373)) (node (lf 62129722712141) (lf 10335649818) (lf 62129722712141) (lf 62129722712141)) (node (lf 3473751) (lf 1098986069003436100) (lf 3473751) (lf 3473751))) (node (node (lf 104464276209814) (lf 9297870661063897497616) (lf 104464276209814) (lf 104464276209814)) (node (lf 954875284611965060) (lf 9224416946743304585224) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 1117028513516011702) (lf 9076491721079005593622) (lf 1117028513516011702) (lf 1117028513516011702)) (lf 3539327)) (node (node (lf 7315267629) (lf 7527055295275178770462) (lf 7315267629) (lf 7315267629)) (node (lf 7583965261) (lf 1107962482066341900) (lf 7583965261) (lf 7583965261)) (node (lf 3227907) (lf 1044919782925025306) (lf 3227907) (lf 3227907)) (lf 963859940924637212))) (node (node (node (lf 43433863536651) (lf 837768497676632116) (lf 43433863536651) (lf 43433863536651)) (node (lf 1107986675685179542) (lf 16375513121) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 6376087639) (lf 1107963581577969678) (lf 6376087639) (lf 6376087639)) (node (lf 3309875) (lf 9002902911963730853926) (lf 3309875) (lf 3309875))) (node (node (lf 101165338640520) (lf 963886879429279828) (lf 101165338640520) (lf 101165338640520)) (node (lf 4228341807) (lf 8559964864919107715080) (lf 4228341807) (lf 4228341807)) (node (lf 16107815086) (lf 108862791794726) (lf 16107815086) (lf 16107815086)) (node (lf 3228003) (lf 9224480031222948347974) (lf 3228003) (lf 3228003))) (node (node (lf 161631833489447) (lf 6641539518842936737816) (lf 161631833489447) (lf 161631833489447)) (node (lf 57729259987013) (lf 639588120148426764) (lf 57729259987013) (lf 57729259987013)) (node (lf 2056315) (lf 9076545764274534137878) (lf 2056315) (lf 2056315)) (lf 900799095143686160)) (node (node (lf 11142112670088899641358) (lf 6641611587432091074604) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 1089990970819895442) (lf 9003056020057410568204) (lf 1089990970819895442) (lf 1089990970819895442)) (node (lf 3244301) (lf 945840591391571994) (lf 3244301) (lf 3244301)) (lf 927831144039825438)))) (node (node (node (node (lf 1188989886728896521) (lf 963862690173468712) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 11879702697) (lf 8855337969871575646252) (lf 11879702697) (lf 11879702697)) (node (lf 12618104422856248573974) (lf 5682272792713718054926) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 3522841) (lf 127550328553508) (lf 3522841) (lf 3522841))) (node (node (lf 82209907429036952849072136) (lf 1116992774085738550) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 16711622837) (lf 891820483057057825) (lf 16711622837) (lf 16711622837)) (node (lf 16242213026) (lf 9003056021156922195982) (lf 16242213026) (lf 16242213026)) (node (lf 3162439) (lf 108858899480626) (lf 3162439) (lf 3162439))) (node (node (lf 120409073901723) (lf 5756068777307456864272) (lf 120409073901723) (lf 120409073901723)) (node (lf 516145) (lf 1125974681820889096) (lf 516145) (lf 516145)) (node (lf 139104933028083) (lf 135253084520516) (lf 139104933028083) (lf 139104933028083)) (lf 3211639)) (node (node (lf 101716168335497) (lf 8855148809891132719132) (lf 101716168335497) (lf 101716168335497)) (node (lf 14631420108) (lf 7748308127873434304524) (lf 14631420108) (lf 14631420108)) (node (lf 114852675792889672658288700) (lf 945838392368316438) (lf 114852675792889672658288700) (lf 114852675792889672658288700)) (lf 819744752580083736))) (node (node (node (lf 1812062219) (lf 918828892922937388) (lf 1812062219) (lf 1812062219)) (node (lf 64325524299827) (lf 7896107283534492270646) (lf 64325524299827) (lf 64325524299827)) (node (lf 2040021) (lf 8559982882616152113166) (lf 2040021) (lf 2040021)) (node (lf 3178789) (lf 1107994367903711268) (lf 3178789) (lf 3178789))) (node (node (lf 47830836387863) (lf 1144016570873266234) (lf 47830836387863) (lf 47830836387863)) (node (lf 137451705696443) (lf 5682236760618164142088) (lf 137451705696443) (lf 137451705696443)) (node (lf 128108474212521) (lf 127553416003606) (lf 128108474212521) (lf 128108474212521)) (node (lf 3539279) (lf 7748524331441874059332) (lf 3539279) (lf 3539279))) (node (node (lf 103364630364300) (lf 8043483056850111528976) (lf 103364630364300) (lf 103364630364300)) (node (lf 565315) (lf 882780301003620360) (lf 565315) (lf 565315)) (node (lf 66528440148023) (lf 16375513196) (lf 66528440148023) (lf 66528440148023)) (lf 3342715)) (node (node (lf 7181017099) (lf 6641602572536254922782) (lf 7181017099) (lf 7181017099)) (node (lf 1504253957957607438) (lf 1107962482066227212) (lf 1504253957957607438) (lf 1504253957957607438)) (node (lf 140204578889919) (lf 1098962979258662938) (lf 140204578889919) (lf 140204578889919)) (lf 774708756574732316))) (node (node (node (lf 112711552835717) (lf 837765199141748782) (lf 112711552835717) (lf 112711552835717)) (node (lf 65424633258007) (lf 882783596853862414) (lf 65424633258007) (lf 65424633258007)) (node (lf 138003407855771) (lf 7305658328797149446158) (lf 138003407855771) (lf 138003407855771)) (node (lf 3162411) (lf 1044926379994791974) (lf 3162411) (lf 3162411))) (node (node (lf 963857191877664914) (lf 1117004868713644108) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 12685107373) (lf 107761266884616) (lf 12685107373) (lf 12685107373)) (node (lf 68727060930637) (lf 11140382756) (lf 68727060930637) (lf 68727060930637)) (node (lf 3490139) (lf 8560235114981610897478) (lf 3490139) (lf 3490139))) (node (node (lf 270365) (lf 7379472327789397770256) (lf 270365) (lf 270365)) (node (lf 1630279) (lf 9076897037348888281096) (lf 1630279) (lf 1630279)) (node (lf 13872528070710259515496) (lf 882787994900398102) (lf 13872528070710259515496) (lf 13872528070710259515496)) (lf 734172510832263184)) (node (node (lf 7315234829) (lf 7600869293167915466782) (lf 7315234829) (lf 7315234829)) (node (lf 7583965201) (lf 8560172032700990390284) (lf 7583965201) (lf 7583965201)) (node (lf 3293443) (lf 7305793443383040573466) (lf 3293443) (lf 3293443)) (lf 1144003926019784732))) (node (node (node (lf 9961593105863934074890) (lf 954862087988478004) (lf 9961593105863934074890) (lf 9961593105863934074890)) (node (lf 3825655861) (lf 882787998994300950) (lf 3825655861) (lf 3825655861)) (node (lf 6376054863) (lf 8560172033800502018062) (lf 6376054863) (lf 6376054863)) (node (lf 3522871) (lf 9002956955159259398182) (lf 3522871) (lf 3522871))) (node (node (lf 50031738724379) (lf 1135023665269669972) (lf 50031738724379) (lf 50031738724379)) (node (lf 4228309023) (lf 693629112761401352) (lf 4228309023) (lf 4228309023)) (node (lf 13577380161131920359472) (lf 134151559610406) (lf 13577380161131920359472) (lf 13577380161131920359472)) (node (lf 3211625) (lf 1126015363751706706) (lf 3211625) (lf 3211625))) (node (node (lf 95668787273890) (lf 9297870665461944008728) (lf 95668787273890) (lf 95668787273890)) (node (lf 12101532530700077023300) (lf 82472767504396) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 69827243499579) (lf 945838390623223830) (lf 69827243499579) (lf 69827243499579)) (lf 954852740864573456)) (node (node (lf 12819226791) (lf 7379508371979579588652) (lf 12819226791) (lf 12819226791)) (node (lf 64327135158341) (lf 1125976880844734476) (lf 64327135158341) (lf 64327135158341)) (node (lf 3260687) (lf 1044919783193903130) (lf 3260687) (lf 3260687)) (lf 963857187447791646))))) (node (node (node (node (node (lf 1335429) (lf 774711505823563816) (lf 1335429) (lf 1335429)) (node (lf 3288719405) (lf 8043591158634331406380) (lf 3288719405) (lf 3288719405)) (node (lf 134704470319301) (lf 9529753614) (lf 134704470319301) (lf 134704470319301)) (node (lf 3490065) (lf 1125984577426128922) (lf 3490065) (lf 3490065))) (node (node (lf 113811198828687) (lf 1135006073083625524) (lf 113811198828687) (lf 113811198828687)) (node (lf 3825639449) (lf 84671052791834) (lf 3825639449) (lf 3825639449)) (node (lf 8523603999) (lf 7748524301755060109326) (lf 8523603999) (lf 8523603999)) (node (lf 3440961) (lf 9076897053841562697766) (lf 3440961) (lf 3440961))) (node (node (lf 10404224882845128286218) (lf 1135024764781297750) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 12819325111) (lf 9076491713382424199176) (lf 12819325111) (lf 12819325111)) (node (lf 16846348531) (lf 14093533234) (lf 16846348531) (lf 16846348531)) (node (lf 3342701) (lf 1126027458379612264) (lf 3342701) (lf 3342701))) (node (node (lf 31338833174565) (lf 9297969744653746339864) (lf 31338833174565) (lf 31338833174565)) (node (lf 128106595147973) (lf 107761535320076) (lf 128106595147973) (lf 128106595147973)) (node (lf 140204713140443) (lf 7305793441184017317910) (lf 140204713140443) (lf 140204713140443)) (lf 1116971880478695440))) (node (node (node (lf 110511187370117) (lf 1116985074618228776) (lf 110511187370117) (lf 110511187370117)) (node (lf 16174686381) (lf 9298113870836938735660) (lf 16174686381) (lf 16174686381)) (node (lf 14430036119) (lf 7748308128972945932302) (lf 14430036119) (lf 14430036119)) (node (lf 3391773) (lf 891820483057057828) (lf 3391773) (lf 3391773))) (node (node (lf 97316510998665) (lf 918836589504331834) (lf 97316510998665) (lf 97316510998665)) (node (lf 1531963) (lf 1126034055919255668) (lf 1531963) (lf 1531963)) (node (lf 1908841) (lf 1125977980356362254) (lf 1908841) (lf 1908841)) (node (lf 3375433) (lf 115455969345586) (lf 3375433) (lf 3375433))) (node (node (lf 981886983952621714) (lf 6641512492847125954576) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 466977) (lf 9076545756577952743432) (lf 466977) (lf 466977)) (node (lf 139104664461525) (lf 134153707094086) (lf 139104664461525) (lf 139104664461525)) (lf 3408249)) (node (node (lf 828759099802173576) (lf 7822338307344378200092) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 1679437) (lf 7305604284502109274124) (lf 1679437) (lf 1679437)) (node (lf 139105000128700) (lf 1098960780235997206) (lf 139105000128700) (lf 139105000128700)) (lf 927825091357073432))) (node (node (node (lf 24740957921293) (lf 954857684640227372) (lf 24740957921293) (lf 24740957921293)) (node (lf 12617973941) (lf 630578723279699976) (lf 12617973941) (lf 12617973941)) (node (lf 1117010369560772760) (lf 747675606019506190) (lf 1117010369560772760) (lf 1117010369560772760)) (node (lf 3326245) (lf 1126015363751493668) (lf 3326245) (lf 3326245))) (node (node (lf 1252047979033067543) (lf 963880282359513160) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 4094124085) (lf 7305550239107557474312) (lf 4094124085) (lf 4094124085)) (node (lf 1117024664621449384) (lf 10335059994) (lf 1117024664621449384) (lf 1117024664621449384)) (node (lf 3293523) (lf 9224263857341322543172) (lf 3293523) (lf 3293523))) (node (node (lf 86441664369572614550798358) (lf 6641539514444890226704) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 1459208065542299714) (lf 9224263824355973709832) (lf 1459208065542299714) (lf 1459208065542299714)) (node (lf 140204444672183) (lf 137455463252086) (lf 140204444672183) (lf 140204444672183)) (lf 3539325)) (node (node (lf 1342104577880981514) (lf 7822194193255813709854) (lf 1342104577880981514) (lf 1342104577880981514)) (node (lf 1695887) (lf 9076545758776975998988) (lf 1695887) (lf 1695887)) (node (lf 1056893) (lf 7748380193164053757978) (lf 1056893) (lf 1056893)) (lf 837759151358033948))) (node (node (node (lf 918828892453732493) (lf 963865988708352046) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 105015642742935) (lf 78073983500302) (lf 105015642742935) (lf 105015642742935)) (node (lf 6241869853) (lf 9224119712466432475150) (lf 6241869853) (lf 6241869853)) (node (lf 3326251) (lf 7748515307749944885286) (lf 3326251) (lf 3326251))) (node (node (lf 1261025489527685128) (lf 963883575726948419) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 16980091061) (lf 134149546344456) (lf 16980091061) (lf 16980091061)) (node (lf 13429788191944845393964) (lf 15570108452) (lf 13429788191944845393964) (lf 13429788191944845393964)) (node (lf 3440993) (lf 1044943972449714246) (lf 3440993) (lf 3440993))) (node (node (lf 1315079681447624741) (lf 9150359758868735950864) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 1468220762757849154) (lf 5682236762817187397644) (lf 1468220762757849154) (lf 1468220762757849154)) (node (lf 16712130805) (lf 1098960780235407382) (lf 16712130805) (lf 16712130805)) (lf 774708755769425936)) (node (node (lf 12617908397) (lf 7379535385880762466334) (lf 12617908397) (lf 12617908397)) (node (lf 1522266157846519874) (lf 8560181039900245147660) (lf 1522266157846519874) (lf 1522266157846519874)) (node (lf 3449251) (lf 9076680874462378754074) (lf 3449251) (lf 3449251)) (lf 810737553727979550)))) (node (node (node (node (lf 13221568645) (lf 819747502097350696) (lf 13221568645) (lf 13221568645)) (node (lf 3288703017) (lf 9371756731943835041836) (lf 3288703017) (lf 3288703017)) (node (lf 65426781003847) (lf 108861181181966) (lf 65426781003847) (lf 65426781003847)) (node (lf 3293463) (lf 891803990382395428) (lf 3293463) (lf 3293463))) (node (node (lf 113261375897743) (lf 900819991971561526) (lf 113261375897743) (lf 113261375897743)) (node (lf 8120639513) (lf 115454224138273) (lf 8120639513) (lf 8120639513)) (node (lf 663585) (lf 9224263827654508593166) (lf 663585) (lf 663585)) (node (lf 3547567) (lf 945863679390810162) (lf 3547567) (lf 3547567))) (node (node (lf 102815008792731) (lf 1144034163059310682) (lf 102815008792731) (lf 102815008792731)) (node (lf 12819292335) (lf 882780298319003656) (lf 12819292335) (lf 12819292335)) (node (lf 68727597867093) (lf 16509747250) (lf 68727597867093) (lf 68727597867093)) (node (lf 3457393) (lf 9224480056511715786868) (lf 3457393) (lf 3457393))) (node (node (lf 57727112224777) (lf 6420178592157042720796) (lf 57727112224777) (lf 57727112224777)) (node (lf 128106595147913) (lf 9396125708) (lf 128106595147913) (lf 128106595147913)) (node (lf 1144052860663513306) (lf 9076680872263355498518) (lf 1144052860663513306) (lf 1144052860663513306)) (lf 734173610880778264))) (node (node (node (lf 756688309946753156) (lf 810742501865848876) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 32439284441139) (lf 7822239241346715402292) (lf 32439284441139) (lf 32439284441139)) (node (lf 135804116066455) (lf 9076473702282449567758) (lf 135804116066455) (lf 135804116066455)) (node (lf 3522845) (lf 1098986069003108388) (lf 3522845) (lf 3522845))) (node (node (lf 96766755176584) (lf 963872585778118714) (lf 96766755176584) (lf 96766755176584)) (node (lf 8254873651) (lf 6124949611188743929864) (lf 8254873651) (lf 8254873651)) (node (lf 66527500509225) (lf 84672461881366) (lf 66527500509225) (lf 66527500509225)) (node (lf 3539273) (lf 1108013059601662002) (lf 3539273) (lf 3539273))) (node (node (lf 10478164998020239958042) (lf 5829873768000938803216) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 1564861) (lf 945830694041829384) (lf 1564861) (lf 1564861)) (node (lf 9298276040563618382004) (lf 14093746258) (lf 9298276040563618382004) (lf 9298276040563618382004)) (lf 3506553)) (node (node (lf 8560118009301034123400) (lf 6420223629252828135454) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 13758931085) (lf 9224065668171392303116) (lf 13758931085) (lf 13758931085)) (node (lf 2089087) (lf 9224480004834669281302) (lf 2089087) (lf 2089087)) (lf 1080953530968047640))) (node (node (node (lf 9887797121270329483274) (lf 1116987276527599660) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 1499191) (lf 76968230133772) (lf 1499191) (lf 1499191)) (node (lf 52232909905947) (lf 945833992576598030) (lf 52232909905947) (lf 52232909905947)) (node (lf 3260711) (lf 135247849947172) (lf 3260711) (lf 3260711))) (node (node (lf 100615582834835) (lf 1117002669690388552) (lf 100615582834835) (lf 100615582834835)) (node (lf 4094074925) (lf 9002650693891923230728) (lf 4094074925) (lf 4094074925)) (node (lf 8255283307) (lf 108861986488346) (lf 8255283307) (lf 8255283307)) (node (lf 3424597) (lf 9076743947946906239044) (lf 3424597) (lf 3424597))) (node (node (lf 105014032031895) (lf 7822131135164449013776) (lf 105014032031895) (lf 105014032031895)) (node (lf 125908377215173) (lf 1044909887589253128) (lf 125908377215173) (lf 125908377215173)) (node (lf 140204310192311) (lf 7305604289999667413014) (lf 140204310192311) (lf 140204310192311)) (lf 3441023)) (node (node (lf 1342130966965370890) (lf 6641611579735509680158) (lf 1342130966965370890) (lf 1342130966965370890)) (node (lf 7583965263) (lf 945832893065084940) (lf 7583965263) (lf 7583965263)) (node (lf 3187075) (lf 882790193923768346) (lf 3187075) (lf 3187075)) (lf 927831143905607708))) (node (node (node (lf 43432789811215) (lf 1135002774548742190) (lf 43432789811215) (lf 43432789811215)) (node (lf 855785096552431766) (lf 14093533217) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 8389369933) (lf 1044913185855258638) (lf 8389369933) (lf 8389369933)) (node (lf 3162419) (lf 7748524314949199642662) (lf 3162419) (lf 3162419))) (node (node (lf 10268893321) (lf 1117005965339246659) (lf 10268893321) (lf 10268893321)) (node (lf 9298010295745849426076) (lf 6124994647185017716744) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 17114456239) (lf 16778215460) (lf 17114456239) (lf 17114456239)) (node (lf 3539297) (lf 1126008766681940038) (lf 3539297) (lf 3539297))) (node (node (lf 1368103) (lf 6198817661073102192664) (lf 1368103) (lf 1368103)) (node (lf 14362984647) (lf 7305550241306580729868) (lf 14362984647) (lf 14362984647)) (node (lf 16712114361) (lf 7305658333195195957270) (lf 16712114361) (lf 16712114361)) (lf 819744752043212816)) (node (node (lf 1433647) (lf 7896161313535881281566) (lf 1433647) (lf 1433647)) (node (lf 1089990970954121427) (lf 945832894810177548) (lf 1089990970954121427) (lf 1089990970954121427)) (node (lf 3178761) (lf 891797395863027738) (lf 3178761) (lf 3178761)) (lf 900809546275553310)))) (node (node (node (node (lf 40133852274697) (lf 918826693899681832) (lf 40133852274697) (lf 40133852274697)) (node (lf 7583703081) (lf 7527172396562072010796) (lf 7583703081) (lf 7583703081)) (node (lf 65426780905495) (lf 134149948997646) (lf 65426780905495) (lf 65426780905495)) (node (lf 3424537) (lf 107756703334436) (lf 3424537) (lf 3424537))) (node (node (lf 26939175837705) (lf 963870386754863158) (lf 26939175837705) (lf 26939175837705)) (node (lf 16711622839) (lf 891803990382395425) (lf 16711622839) (lf 16711622839)) (node (lf 1990885) (lf 9076743918260092289038) (lf 1990885) (lf 1990885)) (node (lf 3260741) (lf 1126007667169984562) (lf 3260741) (lf 3260741))) (node (node (lf 120409073885339) (lf 1135043456478969976) (lf 120409073885339) (lf 120409073885339)) (node (lf 17114325167) (lf 74774038741000) (lf 17114325167) (lf 17114325167)) (node (lf 1675407239156768852) (lf 127556503011396) (lf 1675407239156768852) (lf 1675407239156768852)) (lf 3277173)) (node (node (lf 89464347826477860678565896) (lf 7600770212876601507868) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 15638012041) (lf 675616912335618060) (lf 15638012041) (lf 15638012041)) (node (lf 1144052310303523002) (lf 9002902903167637831702) (lf 1144052310303523002) (lf 1144052310303523002)) (lf 774702703288090648))) (node (node (node (lf 1006739467) (lf 837764093187670060) (lf 1006739467) (lf 1006739467)) (node (lf 1482805) (lf 9298113875234985246772) (lf 1482805) (lf 1482805)) (node (lf 2040023) (lf 7231817309306648477710) (lf 2040023) (lf 2040023)) (node (lf 3473695) (lf 1044943972181000228) (lf 3473695) (lf 3473695))) (node (node (lf 115459056910483) (lf 1116994973108994106) (lf 115459056910483) (lf 115459056910483)) (node (lf 138001394393243) (lf 9076428662987640897544) (lf 138001394393243) (lf 138001394393243)) (node (lf 132506789388489) (lf 107762206408726) (lf 132506789388489) (lf 132506789388489)) (node (lf 3440975) (lf 137447141638194) (lf 3440975) (lf 3440975))) (node (node (lf 103364630364300) (lf 7379400270195359711248) (lf 103364630364300) (lf 103364630364300)) (node (lf 1548465) (lf 7305793433487435923464) (lf 1548465) (lf 1548465)) (node (lf 2023543) (lf 134155988795496) (lf 2023543) (lf 2023543)) (lf 3244411)) (node (node (lf 7181033517) (lf 7822176178857304195102) (lf 7181033517) (lf 7181033517)) (node (lf 52232104501263) (lf 891789696731217932) (lf 52232104501263) (lf 52232104501263)) (node (lf 14093889002893577273406) (lf 945840589646364698) (lf 14093889002893577273406) (lf 14093889002893577273406)) (lf 734173611149213724))) (node (node (node (lf 112710479126669) (lf 1144008874291871788) (lf 112710479126669) (lf 112710479126669)) (node (lf 34638307680295) (lf 693632410155433998) (lf 34638307680295) (lf 34638307680295)) (node (lf 12765696389844770185242) (lf 1107963581577854990) (lf 12765696389844770185242) (lf 12765696389844770185242)) (node (lf 3408169) (lf 882796790993535014) (lf 3408169) (lf 3408169))) (node (node (lf 100615985488019) (lf 954875282128011340) (lf 100615985488019) (lf 100615985488019)) (node (lf 8389107757) (lf 9127100424) (lf 8389107757) (lf 8389107757)) (node (lf 62129722712109) (lf 134150754304026) (lf 62129722712109) (lf 62129722712109)) (node (lf 3539287) (lf 1126007667170312260) (lf 3539287) (lf 3539287))) (node (node (lf 104464276209806) (lf 6346436645261274316816) (lf 104464276209806) (lf 104464276209806)) (node (lf 1026932878649892996) (lf 1098953083654602760) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 1144050111280234678) (lf 9224065673668950442006) (lf 1144050111280234678) (lf 1144050111280234678)) (lf 100066497421366)) (node (node (lf 3020201997) (lf 7822203200455068467230) (lf 3020201997) (lf 3020201997)) (node (lf 5436448785) (lf 1125976880844259340) (lf 5436448785) (lf 5436448785)) (node (lf 3252619) (lf 84669643505690) (lf 3252619) (lf 3252619)) (lf 1080953531236483100))) (node (node (node (lf 43433863667727) (lf 900818892459933748) (lf 43433863667727) (lf 43433863667727)) (node (lf 9076653869361651826838) (lf 16509747233) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6376087631) (lf 1125977980355887118) (lf 6376087631) (lf 6376087631)) (node (lf 3326259) (lf 9076689888258703278118) (lf 3326259) (lf 3326259))) (node (node (lf 1269787) (lf 981901277938794580) (lf 1269787) (lf 1269787)) (node (lf 4228341791) (lf 9002686722688942260232) (lf 4228341791) (lf 4228341791)) (node (lf 17047339182) (lf 115459861659686) (lf 17047339182) (lf 17047339182)) (node (lf 3260771) (lf 1044950569519480914) (lf 3260771) (lf 3260771))) (node (node (lf 161631833538599) (lf 6862900447727854010392) (lf 161631833538599) (lf 161631833538599)) (node (lf 40136939708425) (lf 9002650696090946486284) (lf 40136939708425) (lf 40136939708425)) (node (lf 69827377979483) (lf 9224119716864478986262) (lf 69827377979483) (lf 69827377979483)) (lf 918823943845543952)) (node (node (lf 11879702695) (lf 7600842279266732589100) (lf 11879702695) (lf 11879702695)) (node (lf 1089990970954113170) (lf 9076842996352382992396) (lf 1089990970954113170) (lf 1089990970954113170)) (node (lf 3293453) (lf 9002956948562189631514) (lf 3293453) (lf 3293453)) (lf 927828389891956766)))) (node (node (node (node (lf 1188989886728962057) (lf 981877088682983464) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 11879702673) (lf 9150485875051465343020) (lf 11879702673) (lf 11879702673)) (node (lf 14430134471) (lf 675618011847245838) (lf 14430134471) (lf 14430134471)) (node (lf 3244315) (lf 7248166948) (lf 3244315) (lf 3244315))) (node (node (lf 82209907429036952849055752) (lf 1135007172595253302) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 12416524441) (lf 945863679390810145) (lf 12416524441) (lf 12416524441)) (node (lf 16443580645) (lf 9076842997451894620174) (lf 16443580645) (lf 16443580645)) (node (lf 3211591) (lf 1098987168514752562) (lf 3211591) (lf 3211591))) (node (node (lf 120409073868947) (lf 5829855753602429288464) (lf 120409073868947) (lf 120409073868947)) (node (lf 516129) (lf 747672308289945608) (lf 516129) (lf 516129)) (node (lf 139104664576213) (lf 137452107808836) (lf 139104664576213) (lf 139104664576213)) (lf 3252619)) (node (node (lf 128105521160359) (lf 9150296715071022415900) (lf 128105521160359) (lf 128105521160359)) (node (lf 14631420108) (lf 9002686724887965515788) (lf 14631420108) (lf 14631420108)) (node (lf 114852675792889672121417788) (lf 9002956946363166375958) (lf 114852675792889672121417788) (lf 114852675792889672121417788)) (lf 837759151089598488))) (node (node (node (lf 122891) (lf 918828887084392492) (lf 122891) (lf 122891)) (node (lf 64324987412517) (lf 8855355999663247949896) (lf 64324987412517) (lf 64324987412517)) (node (lf 1745049) (lf 693632415188598798) (lf 1745049) (lf 1745049)) (node (lf 3195173) (lf 1126008766681628708) (lf 3195173) (lf 3195173))) (node (node (lf 47832447000599) (lf 1144016568389754938) (lf 47832447000599) (lf 47832447000599)) (node (lf 1126004373065261210) (lf 639585916293333000) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 136905372803241) (lf 10067214358) (lf 136905372803241) (lf 136905372803241)) (node (lf 3162451) (lf 8560181070686570725444) (lf 3162451) (lf 3162451))) (node (node (lf 12617752716) (lf 9150287701274697891856) (lf 12617752716) (lf 12617752716)) (node (lf 581699) (lf 7748524298456525225992) (lf 581699) (lf 581699)) (node (lf 69826975031351) (lf 16509747308) (lf 69826975031351) (lf 69826975031351)) (lf 3375485)) (node (node (lf 3959808011) (lf 6862963501421172195358) (lf 3959808011) (lf 3959808011)) (node (lf 12322848423588720590862) (lf 1125976880844144652) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 17114816703) (lf 1107970178647621658) (lf 17114816703) (lf 17114816703)) (lf 774704902311346204))) (node (node (node (lf 112711552966797) (lf 837765192699297838) (lf 112711552966797) (lf 112711552966797)) (node (lf 65425170161703) (lf 891790796242821134) (lf 65425170161703) (lf 65425170161703)) (node (lf 16846119067) (lf 7748380186566983991310) (lf 16846119067) (lf 16846119067)) (node (lf 3195179) (lf 91266713272358) (lf 3195179) (lf 3195179))) (node (node (lf 963870386017198226) (lf 1135019267223158860) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 12685107357) (lf 108860778528776) (lf 12685107357) (lf 12685107357)) (node (lf 68727060930605) (lf 409636) (lf 68727060930605) (lf 68727060930605)) (node (lf 3539291) (lf 945864780647383110) (lf 3539291) (lf 3539291))) (node (node (lf 270361) (lf 7822194185559232315408) (lf 270361) (lf 270361)) (node (lf 47834058006599) (lf 9224470989938833129480) (lf 47834058006599) (lf 47834058006599)) (node (lf 13872528070710259515448) (lf 891795194289356822) (lf 13872528070710259515448) (lf 13872528070710259515448)) (lf 702640711203520528)) (node (node (lf 33538124849165) (lf 7822230222052832739358) (lf 33538124849165) (lf 33538124849165)) (node (lf 1728595) (lf 9002893890470824935436) (lf 1728595) (lf 1728595)) (node (lf 3318163) (lf 7748515301152875118618) (lf 3318163) (lf 3318163)) (lf 756694358199435294))) (node (node (node (lf 9961593105864873598986) (lf 963869287243235380) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 3825655849) (lf 891795194289332246) (lf 3825655849) (lf 3825655849)) (node (lf 8523604055) (lf 882783599538503694) (lf 8523604055) (lf 8523604055)) (node (lf 3391803) (lf 9076743931454231822374) (lf 3391803) (lf 3391803))) (node (node (lf 32437673615371) (lf 1144030864524427348) (lf 32437673615371) (lf 32437673615371)) (node (lf 8523341879) (lf 7305604282303086018568) (lf 8523341879) (lf 8523341879)) (node (lf 16175136944) (lf 135251071254566) (lf 16175136944) (lf 16175136944)) (node (lf 3309929) (lf 9076897078030818508882) (lf 3309929) (lf 3309929))) (node (node (lf 100066833784994) (lf 9371657641756916432920) (lf 100066833784994) (lf 100066833784994)) (node (lf 12101424440460528091144) (lf 84671790792716) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 13946306041455445884986) (lf 1044917583901769750) (lf 13946306041455445884986) (lf 13946306041455445884986)) (lf 954842291477438480)) (node (node (lf 11745419407) (lf 7527082324569524437036) (lf 11745419407) (lf 11745419407)) (node (lf 1531287651155091538) (lf 9076897039547911536652) (lf 1531287651155091538) (lf 1531287651155091538)) (node (lf 3293455) (lf 9076843004048964386842) (lf 3293455) (lf 3293455)) (lf 981874339568369694))))))
set_option maxRecDepth 524288 in
private def p32869 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3ef434646838d060cb2794c32d0d1e1a32339c235039e198e33186728e6f053404546f581420192363c4951e961be437a86e10e3e1b1c39b8f2907cd194e19f86528cd71d2c33550619e4e18fa82fc0b304e5417600686b086c73cbc1b145ff8dc217fa82dc55b0a81416620c90578d721c4436a505586c6133c7fa505388b60e92390c7090e411ce62c087090e713c7678e8f94a0a33c9c32f4fe3867e0d8a31ec16d092a3f8c31e504f88a616d436e86ed0ea53e3619f8f8c9f330cfc7cc81768e671ccc31e81689e433c8439b504788a2411a37bc4cf0ded41362088f30a09702c40a680e2a093105c798469f867e1a7a39ec24f1e95199e33385830d021cf2798c33f1e61411e37b83e68c97192c0ba5045829a023a7c6cf8d02ed1bee37d84949e5314fc2c14f1b85663e5a520c1f31e3528fe24a8f2906c5285e5208a1709be28fa814c15d051603b230ec0ed070240a430e4527802e084402390068a3f147c293849ca0870b9409f5041844a02aa81fc22d015940f617685aaa077003409c44fd8b9613f281cc20d09f540de29485a8a06b18c43094ffb801e12847fd503382ba0b2c07e812ea06302f4074502f847e34122eac0030baa041a302c28f0922181407446538ca605d2816c28d032d40ae1d78062a0531a3c357502788da3ffa303c7130dda181a812c21907ba026a811c5012043127c24e501f82be0a3c07490010ac540763a2862d8dda18b280dc33d1fc94066280849ca02f0e2401a501589461272809c3c5074918ee1a683b08bdb17b431d501185660732806c15d2019403e0ae828f201b03b4313812e9fdb0b64239859d1fda157a805c28902ba03a27ffc15f1ffd1a1e19680eb0d0e185e3958616a0131a1c1964fd59faa0cb2803c15f01da027c802c6170e56180a33ec73104c617b433e467b8e9619ea375c6eb0261400e147855f01da4006397861b8dda186a302c6170e561b9a2f4c5e90c0918c63a586309fff03b431381329ffb150c338871d8e6a1c727fdc39506ad3fe61a58ff79fd205aa304c5ed0c113fd67948494848b05741224ff38d220d2a378c6f10929189e31387430c291c3e2f4870e8d571cb429ac7110d5514be29a84970a5d3fc6006800a8cb717b432d46b18162002a2f2c5e50d620eb27f7cf410d39168616c84730ac616847f6c7270e831d0c3a04feb8d36191c0b64fe98c8a1a6637086989fcf17b430e4fe5868e1a4624a86911fc71ccc3784fe1855e3d9a362c3e70bb3000c36287090bb13f7e0a681228b9b000c00f85cd0bdf1ccc2f7469f8c9605da329c6530d3e0d927eec2591eb93f6e05a800a9fb3119c23a8fd29f8b3f0c7e242fb8b920a0c17d853d1faf0cb42b08fd58bce1a1a7e9c6eb0265044e089800a8d9b0b9409d440189221b342004fcf8b8a118c2be84911f9e16d27e8c4911f4a3f3e7da86e28e931d243a5873e9f9b0b7c7e5c30706753c5619c83311e293f26281849c9f8f0e6c21d835a8d0b1a141964f1b892a3c6c0e54fc58302069a7dbcfb706593f0e0b181a69f83096467f4fbf8a0e15424c4c5c50b9226227dec5ed0ddd27ce0bc826e8e5317142e489f28bcf179c39446eb8922189c3a186e48d9b1b943a186cc8bd717ac37584909f7738f42088e448d671bb43594fb984fa14fc1968fa51f6f1a0c7dac74b0e91182e39a860a8d87042c361861f8e3e187a7d9c4a106b13ec61ef80b69f5f088c17181e4848b04cc12286290cf31cac33c4fad8a0e12727d5c3070575198e38486628c9b19342fdc71f0bf516e62e2847f0b713ea62dd85569f4f171424185b89f4b17142dc4fa38e86189a7d0c5cb09fa0cb438787110d113e7e3618f9d8e3e1cda368c74b0da11ad63a586b48e071ccc3814f9b8c9605ca379c6f309291836384860c9f333e241b146a38dc21a8a7cbc0411f223cca7cac03f03e6073a7c9cf550c9117562ea861e8bc7178c3334f918bba19927c7c5e30ca53e3632983670d3f178c35245d38ba60cfc34f83669f030d047c045f98e6a17e27aecf5d02ed3e2e19f8f2e9f131a8c37086508bb719cc2ed8f878bb2000a7c2c00f00153e0e1a0840f1f030d9c1f38f7f8d3e1cd43604f7d8696173e34885cf0cc3173400145d78cc205a42eb86409ef70d041fe8f6a8c8f178c3234f7980220ebc1ad43e586820f927bbc16d1eeb3d5432e4f739e821afa79ac0031e6a05b27b8c25b081e3d9a7b7c6e10d8d1bde37b84949edb0d0428a8f6b892a0f9437bc6f71ed31c24362464b892a192c39a86f29ecf0d041f382351ecb1b1c37086749ec7062c0ba4f6184b63d2e24a8f4b04693d7e008800a9ebb192c2e9867104693d6e78b86709eb3096c11a4f578dee1252337c66f1eab1ccc31e4f539e9e3d2c24a4f51848e14b27a7c23f046517ce39985f29e9b12541198f4b8dee3d2638486728bab1c7c2ea4f479e3a07327a2c65f0ba6192c0b94f438baa000a7a0c7330d213cfe15682349e7b02840464f3b82ee3cb6796864a8bbf125437c85dd8bbe17740014f3982d63cde0018f358c7a1ccc2e64f338082073a798c3671e5f1a7c796c5d30ba317440014f2b892a0d9c794c6f31e4f1cd434f4f25892a3c6c0e74f238e3e1982790c5d71e3f1bd424a4f1d892a3c6e330871f0de93c6632f8f178e6a192a78ac16304053c4e1ec8217095a13f2788c1790351) (ReplayFast.packedGroup 6 0x8b4057519b886a110c06f5199801a04fa217c42f06dd465e1c884caa32b1264263519388b20e8a8c8c06900c6089405642c39afa0ff46bc42c1855e0acc665424d85820cbc161424b849a0cd4125518f801a03bc8bb518d881e0d828c5c3a723130ecc1d05187806e177238cc51b07ca3dbc38c506782da419c1f24ff79fee0d228c2c3b31fc5460e1d78ffaa3030cf42ef517f9052208426f8806a2fb0c142db517b87fa1d0a4dfc98d139603f44df51798936163c08e8590a2ef02840185175851e15848b9c4fd0e1e1cb28b8c18d02e545be7ce8f23039a138c2c0516d8566073a8b5c20d07ba13f4303809ca2d307640b4516784b208c28b2c3711fc5458e2f181cca2c33cdc85c506383b2418a37ac00d0de9457e2f386e2a2bb0ff41a4515b9eae45667a48230a2af12b40b45155807e01f2896d12d0a85454e19f85dea2a33d540b6514f89a219ca8a6c45b074517fe2ff807ea2970ebc1d05007802e401a8a4c02f097a00c28a3c2af1e95150612e8540a28b1c947da85b48dd7057416a804d0dd5450e0068fdaa283096c7c6513f831605ca89ecf91224944ae8958232a277062c0b48f939f2605ca89cd08b06cd28fe1ba8a3ea26f0dd42698a3e8ccf199c0e75135874e0d1a899c64502d144c601e85dca25f035c0aa45d78bae0732896c7211ead41ee01b907aa07300dc81c512b9eca0f92894c03b0bb91d463878750a24f1ae43a851258076072a891c375223d44867f78fe2a23f3f8c863869c9fcb0dd47f2511d862a055a88dc50b08ba02d41fa5119861e445e14a8270a22b087c05751139ede0f9a39ec1ef03661cf2888c40f06cd443e127817ea21b01c404e510b86160aea39ec73d030144261308174a20f0fe41f9510588ba02d4864510384c23082880c3b306cd43fe12e8234a1fb055404750fb87fa146a87cc25b046143de1fe8cfc8c9f1c8432750f5986e0ddc55e50f398d20ddc56150f186ee2c02877c40f06c93ede7db85b6a1db13d4116808ca1d711241f250e987c60dc4206836ca1cf10341b350b7872a42da872c6990695438e79b8168a1c3165c2c782e10b59437e0068034a1bb05f427684cca0eb435c0314fe9868e3fa40b4427987ea0fbc002840d20e909d613c833104e9436e1568f58a1b30dd41a350d785d2079a86ac1ef02ed434e12e8f4aa1a3096c57850cf83162aca051c0a3011943367aa90b8a197101c1f9800506b5432628583f6a18f3d041a345cf8b9e0d1a862c6a306cd430e3518364833707dc0cd817ca043140c81045ff8bfe1992860c25d214142fe1ca8fb2a17b003c1c483588d1b0a3c34650bb870e0daa85cc18902d142de0078fb2a16b09840bb50b38c16032a858c639065942be1d98141011d42b62f3874ea15707cc0bb425f84be095434650a99fea0d92853c44907cd429611f816ca147128424e50a1847e08c284fc271213b0a5406e509b866a079a84cc37107f20d6284bc1f3039542560ec816c9f733ee42db5093814200ca848c37906c93ef61538fbca11f0dec57f508d8ab614624f9c9f30929422e7bf83e2a11318347c350878bba421633a8230a1070a4c13942b9856e0ae2840c5030b2e16542df85a3067541fe372853507010ae615c833aa0fb1c9c3a0859ca0f7024c027507983b241a283bc237046541d61ac907386e20d92838c37706c941be20784131abd41b61fe8ce0a0d708ac27f5069831e05a2833cf6f0c8941960ff817ca0c706040bf81ef0306175c0e5503981263d0c2fa804ea063177480fc6450cca3fb280bc23f202b08c4807c66f02d9400e15690629fdb05a40e58fd9830607bc0be4fd38a0640522a0c6f30e3a15027e7c3fd07c53ee62f587528cdb07d433685e093e73dbc1f1474b8ba23c9c1b2474387c63dcc1a547358682177a395c2ff1f711c7e0ae8fd28e2f05747ec471185f23f3a293c3db0a4d1c262e38fec8c0b057c302424585a209122d0c5c70b411c162e490028dfb11b480746f98b9640e2376c5c9203d1b8600790168dbb057c818468f852627ca1a5c33d0695158e2e485628ac317242b0455d8b921572098c15d026104be0ae812e82570574095412d82ba04b2099c15d026516d62e285b48b6f17142db45b38b8a16ca1a4c33d06910d1e19e83468abf17242af4361867e0d821b2c33f06c9027e0b0809e8137058404d40ed82be03b2073c15f01cd03a60af80e881d7057c075459d8b8e16722cfc5c70b3d13ee2e584fa8cd31a3c334462f8d1e18ba35dc6ed0db91ab637686ba8d031bb435646398dda18e2001c681000519de34086768c231a0430846238dc2188a307c6e10c1d17de37085f68d731c4435c466d8e2219b2369c72b0da51b3e39586ce8d531cac35446db8e861b6a33fc7430cfd1b663a586d88ddf1c2438b46218e121882374c71f0e0917d638f85f48dcf1cd437e45f18e6a17c224ac6f90929124637784908dcb1ba424846e38dce1242345c6e509211a263718490865b1a2c19645e18d120cb2001c5e10005413e2e384790aee119482743e386820f8a1f3c34107cd051e0ad81468293056c0a4409d82c202721b3c33f06cd052e0ad814aa0570044815502582c24092819c46720653c4e2e58f1282f7058c0bd417d82c605f20bfc16302fd06060b181808cb31cac32c5063846a198c0e64fbd8b321652346c32d0922)) (q (ReplayFast.packedGroup 6 0x322c957c2af24594ab6646842b19293196636842b18d5317e62e842b18bd1336337833d092e319426685bb252e4aa464a8c4f18da117c61d92ab80820ab4946c5db1e9d133619e84cd18e6315465584d30df6191c2f1928d03b2328a946c4d3055e0cf40b481c9251705c48a344cd980e0d0c19e8497094a4a4437d8647181608fc0b684cd07f24a7c21083f3016a306c1608f52899b0cf494d84cd0741319619e8497188e319462d8c5f252e319c833c2af09a63d4a631cc99099e324a33dc5690aa113361d984971eae1bec24a86ef0c8e1a8c28c816b06ce3f8c2ac8183081a0dc42a884e9099919be33d866f0b764aa4224845f18c64a3483383fd18e6323462083c3085e010415684f7185a328c0f78259229d419e83383e50d7e1b247a0867706960e9c1d083c3191a30e41568f4e8cdf19ec1a1929125564a3494483fd18e6323465583c3085e0abc61684a5194609641c781d9046a2b3c33790b8a0cf31cc9458c6a8cf70cf495685bb18c64aa4224845f0cf60ff46398c4100820ab42ee86c50cea103411a824f1f5119ee2dd92a908924a2494283e5081a1b043648fa91e2e49fc127867a98c7311c6328c5b07fa08fc63192a903b2112483352ada50e4a4494452ab988e319462d8c6707fa08fc1578233225649de33a84490d3249da954c49721c14a9e63b84cf18e14a961d981ef09ed4a8e15884511ecd4a862089284a53f0764649529d989a10ac627529b874e4a447f95299808230ea33dc1c302ed019e24c867b00cd4a5e2dd929588b24382949c4d119254a4626984d1194d4a3e11082029ee70e841d283a708923dca946cc4d18aa4a2e1e191dd874247741d2442b878610aa944cf6b1fe649562249254a373104491591b8a50f0ff460b528587c61b0435f8f271e824a0e1a5918b06cd477622483a723b91a360af868ca163057c858512d867a44b24f9c34113e545be268916e8b9f0cf42e7472b8b8a1caa92ec15f24b93f5e0af8fd6a417058490545ff807e17fa375c4710dd5199e26986668c3b057c30e471188f21c422f0c2f30bc149160af9244a46b0f3491a4685858e1a12940c33d1e8518162e486049ff30cf47fc470582be1c1227dc21909f549fe19f8002a40f0a1c07451a785ae469a8cbc4a1232d45de0069176a197128c86541ad88e6481a0d5c1ad067206aa8d0c1dd23413ea62838fa8a367141c8d9468f861e1a3a91bc311246d48ce1749232a4fb0c642e1527b863205628edc30d23b549e61d383a0a1170ff4877840f211549de92a834aa4eb058c24e527382d608fc60b502b875e40ac08a83a28c0f0ccc19c826e89f70f7404d860709f549c60fb8180a4df105c1b2526d84da0602935c4a90ac149a610d8202a4cf083427e45e1858e09f42f05265843a0c3c0bc8202a4c70ce419b82468cf702b47f880aa84c703ac131867b0c2549861478560a4bf0d2c915869aa4bb0a3c34345e58bca1a2a2c9c4ef0b25496e78f8f23212d49661e383a489f7086427d52578db2189292ac3a70745284600b8a10a4a711942bd8456a4a3127c2b284c4a49f0a1c813524d881e45027ebc28f1fad492e3a0859ea4933cbc1b0517d890e45f283ed07d0ac5482e1458015042a482c07652478dc61b4c20d52458b920a3c8af8560a48717a42f050b181760a04858814aa4830ebc008914b074648fe7e38356a47b11241d241ed83da32c2836d06d19d548ee0eb8168a12f00fc84b499382ba05840ad892f0056264a91cc15f02b6104406250a9867e0dd4854523781b2055291ac47d0921437e05590df015948ce02f813ea4630894057522f807a000a916c1d9242148ae0208002a45310e421f83eea44f0b8c12345ff8bfe073a8fdd1fb08a21b0a912c00f06a9488e0f4883c9fbf00147ef52218a16432490fc43307e910ae215836ea43b108c1f84f9f87ca3e7c2c04ff3867a3fca7b5c3411ed5174e2e986c0a43716ec278521988263d9a90bc40d06dd485620882591ecd484e7c48fe2a423403c119520f8a12155a906c0e92417185c8045209890e0c140a4520785b21672902c3c70115480e17a832ca403176c11a51ff852a05fa59ccb3916920dd459f51fd85320a440bf51fb88a20f9a1c7c38f06d507b66038143198d07a60f4833703d947e621a8034a3ef08641ee84fca00b0a3c0759005013947d60368301029547ce149821d02f206ba8f8c28f0abd47be22883e4a3db10ec219836ca06f0b9c81b51eb878a0e828f4c7410cad479e1e383a0a3cb10441f151e38632055a88fc377223d47862888d82a3bf087c04280aaa3bb0ff47b951db8b1a170a8ecc3130b85475e27891d589ee474e11084fea3a335ac0588dc2a39f0dac21a836ea39b0dec1a351cb83fe06028e4ce9b06ee3a428e3c553086e155a8e2c377068d470e22c90c8a3830b7c08b813aa37f0c4406c8158a37b024404651bb84460b7419d4f739ee60d2a8dcc6c907c546de01f80029ee73dcc1f251b588223e02866c18902e6433432446ff86ea12c47f186a30dfd184606583670c221a928a3c4d3228d46ce2dd8550a0d713cc835817ca3630c2c08e81548deb028400686f5235f018c8d6c2e9027546ae278808509e546a626f91a48d0b0bcc13e8684a34f11cc02684e3026240742cf51a5842613ea8d1c3130a9e170a8d0c4d12249467e17585aaa33b) (ReplayFast.packedGroup 6 0x4bbc25280b7229248a4266c39b218d0d3e97992f9253a4bfc1d792f718da02dc1a783f925e90d3e64a8005094232441d783a325ea0d3c21e846101de10cc8d98035192e060c84684cd24e54bfe021806718194bf6021806718f54bee15884cf1ea54be60218c4f00ce312c97bc3af07460fa497ac39324494bce021800507be02dc9778067181a452c1d783b3074611241c98355087a118421991b31f063062978c041186d4bbe05086f5094a03bc8a4c00522914bb60ec8ec0a5d7063c79c44d7a0d2135c2584fef86ee0ff47f752e986ee3f8a973cff525b54b9602089849e6f3cdc83c52e3843e0cea970d2951a494b7e26885dea2af455c27252dd893e47562dd91d524354b6e2088366a5b3134469a44a5875e129296bc3fd1a4d4ace20892b28ba710442e991e4a5ab01042e752d388924962863cf3d0142022c4c1c31502a91a7620883752536260c34e83a7218d4b461e3914aa59f10448a583af07664acc1d145d98bb247927f7c3491fde4a6e2088364a52b1344941d22b0df548b6020927ea1cb076460a50dd867e0d046435095844a079a842c4d1193503d607a84430065420e09d806089f7007427d84b0a0c311841d24ff9815a0182171c2e303cd3fde0ec80411e693fae26786909ecb0b6c12445818b361602647c16d09ce28e63748640946b062c6094a318de23d5484a4a2fa0c23f8a4f1c497258926967b283e280cf092c033442b86ee3fda0cdcfeb0695019e215819b00cd261e02082ad1e8d26161bb85ce93070e8c1d0844907660f9c7bf836092d30ab491644bb85c20aea0cdc51b180e42d41a184a507f20cf424c8497253a302c0cd83f307ea103422c8c8f2522125435190711fe22ae20cdcc0b253a42d41fc833d092e02d405984bb1832066c9488459252a0e942df84ef0cdf0604841817c83373d5c8ad8f4904ba066c11944bb867a125c21083ef08b24a448ad824f0975136616f813a80cf146c26c8067085517960fe8181062613da15fc5bb0b1d099e18a84f6833f0d7c612419b98420ab460e4067868612940338c07092e066c05983f307ee10fc06f80dd04ce116c0ab419ba53a125c4b4824f03360fcc1fb843f07be470c22d85a502a6067c15f8c2d0bca30ac267866e857f030405f8974833f27844c282bf1475066e002819b02fe06040c181a1033e07f47fc80ad06760e9c03182e900c925a624b898307e610fc24b83f7253a0cf48e1845b130e16940a9896893074a744c183e9087610f41d283a3074e3fe40c190dc93074a7419e849707de11642d28987130628da4b4c9691349261e638929122b525a694e833d12d2260c8ad89e3130e133c05e8c30934b4a7451d8983191631c4941908493074a74872896998e64a9c3374067886610e42118c07253a260c21a8343094a125c0338a2f12d20fd41ef845908b616940a98a3713be0afe05d8c2d1856166c2f24067886610e42108423180e4a7421a8343094a25a424b83f5253a46fc4ef845908b6468c2d28a39146e019c1398335057e04ec51889a50af203e46224067865e0ccc0f3813b2536019a4b4c983146a001495f819b015a25a400b8ab8a59b0c540ac44bb892e05fc0c184bb02d6154c7aa85bb25221bc2965d0ad1f494b2610f80aca53b4a7460b515987160db2872c231202a19d427190e48c8705ac8ac864289b3146c26c52c78c8e19dc8874721847e443a26ccc1109b21c8494444d986861294607842b180e4a74605928909b205fc12782310cea1a647b79255869649541f244d9830606847fc8ff709b20ddc56652c58b76154a961c6450cea443e887816aa2a345441a592c18d36191c84a5151874e0e8c22483e50e321afc2719150a21f060c8878230a57f068401a52bd84da10a47d452bb8b764aa295cc37706914ade1c5905b884e0db2327c18b04c205d4327905a885710ac28d8c0ea16b42d49438c94a16b0ff46084a658a36321a350c4490745146e1e191ce8857301c215851b0d423022390c4d119451a869438c1907f21a842068417092e4ae2350c3f9250e306485a849718224aec350872114ca4ada95dc36707660e9422c9290a16b125c85a840d082e4ae660883f30166300a00fc0e5003d42d624b90b518224ade60180b3256b108c1f952b388923e02958cf57092a3da435192ad86ce4a161d990a70749459e89083488a370cf428d8ca91946459c64a9285254b134424a52858d324a0c1a4841706ee30b456780b314cd146e60492851832146c2688c93254a103420b8c2b0166470c94852a5a5061c8c5328c2b0166299c566837706923fbc1b24a6789323fc2532c49704c2150c2d792952521179661384591861146e19e8f57092a3fcc377869925060d2420a8373253a19bc28d8a6714ca11bc2f2529d847e302a942d167183144b622c9220a16b098419e84950df644b43518f8f0b5e0d9c95290b4a5071a8c34c9282a2cf103c94250fb836e05a2632c18b067a192463281b70386438a632c6fb0bbe191c0da81688c93062c89f8f9b0ca219242ee8f55037a05a262fc23f22cd19be19e8f570df63fcc37786470a36138c0b644dba4fe1bea26cc4db09b205b487d84cd8dde190a217c40d1f5110ae24b866f099a4a7462f8c65255a10ac94b8c87078610bc613929f04b2405a215d29d255a08fc647842b19324abc6494c8f991e))) (q (q (ReplayFast.packedGroup 6 0x4c3c05a80b326224c2470b8db31c5a357401e82ad09a23d2c37d82590bc64c34706530986ea4c22986c1cf0e7a0732984c33f26124c346dd5311a61a3922987c33f261a390a6efcecb130e377a7d8c4fb067e4c3c98b9311260a373c7d88e92a63334644c38ccca62f127c19f9317007a177c98a84d11d594c5624f9314a62f4c346fe531599a6261c69a501f83b2407a987c49f067e02d498793111a294c4e01f81d91e694c4619f91b722614c3e77b930d89a24c2e01f85dea61300f482a93078b9e1a948c4c3a723123f8a939c40d07dd44c61ba86a50d36318e7f1918b21b101fe2fd807e98b30cfc8984a3189a228c227dd27301620f7c1ae84fb0942452c1d783b307463fa4631844900d63e04846840d081e029c27f8c591a7e4c1c2304c5998b213ea983d2bd0b763ea4279826b040513ee27d927319c2340c0589305999a0cfc68c898789a207644c353039daa127c76852f99bd20ab474b4c59875e0e8c224914b0766134462c52cf867e4a92939d27322960ebc96783b30746112462c8f6b89a232fa62cc33f000a1bcc7b58f2707f2316297ac18b25f14bbe20892b18d463dbc94292daa16742cc338527389f632dc68c841109a20cfc9585165893e128c68b5055867e48ba51cc3b325b51bde1fe8d3689f71bdc27d927314720e8c22491651ed513ee37b83a107660d7427d833f07461124939905525ea00f42e88f271fc60dd400186c91e8617ec7c18c63012201f41d1844900d60f941fe81f3211a33046a18cfd260634da96ec5bb09e549ce82a849f0dee0e841d9835d09f60cfc939803d0ba23c9c7f1837525b94ace65a80b1199549ce1ae84fb0dee0e8419f83b3093e4154373837524e63f8a8c2c2ad0399415637b83a107664acc1d146f786ba13ec37b84a5230a4bbc51c833f074e4154980530383424212980ccb125ff02c466352ef882202e41ae84fb0dee12948c283df19d60ff44f985d307664bbc1d252f984b205d2977c0b719d2117c2678ceea30b4bbc1d3833f25ea00f4001869b06960ff419f803d00061b2435285df255a10342078d3d1a86133c6a291850b760e6c95452f5a5e64bd40588ccb22a2335297accbf22a232d2979ccc10162335a977c411007e32f619f91ae8def32f41ba849f06ba13ec37b92dd867e1b9c69a8fb1807a4b7a37bc375067e10447d88d3524e64b6c1d983a50892117c1f386f71a7549ce8db86a49f6302e47d85229818a032c14080eca35f000c86ec6a50d924ab282ac03d1ef940ae86e8db09fd710a48d94cbd86ba13ec1d3833f068e173c3498699007a3c9c24a929b06ca3f8c20783b3197a133c79eccd5016232fa65ec3a5197a32bc22f8cc4997b02c466d92dd19b1135620884d525351b9e65e80b119a513ee7f484b11fd613ec82a40cd86e20ddc1ba8b3101423cf48bb808b20560c54066815489f70f7c02184cd235e0e9c1a386930dce17c47a0833f0de248a4268926f031e13ea937c49f1a6948a62688ae4a437134459951af86ee0dd424f8ae2a0ab3fa4258816720aa12928a8c3fd047e454282ac3a7067e0f1c8ee905506ee0d1c34986991e4e0d94206840f092a34f426791859a86351490d84b5236541561e391dd15cd3fae7f483a709623fac82a9184a31b44848e25185893e452419f83470d3212548b2c4d119d135962688d64a2930ddc872c375162943760588d5aa0ab0f7c266c0a1093e00141e383a51e7a40ac8e981ff03f2133423084f1231e03bc2c3843b088200bc297829903513fae25883c714723dca705ce1d031a382a7f4d1e7096131668b2835494730d0c83644b18962303a31fc37b031e3fa2272c4951e3e1bc434c86e91eaa455c1a344d79472139207fc6c11ece182c07f80ca896343742518c0d21ba12c484683a71fd6316424f863f20aa0cfc1ba90d90d261a6c34c86e70c8e125460a8ab9031e135a82acc91159611641bb9055238931662518c5918953ff612e8ffca1bb010c0338167211a0ebc606508d800a0e8c63180ad23220cdc08a813aa10b09b40bf50558d260e9479391848963059c2518c0d02ce12c47f583a70c7e41546088459074a0ecc8915055867e127c002849919223f6c64d9295187918fe1d3863e98b30cfc24f8c4f18a631440598375183e0d1c34986991e4e12549378fe3099e315c1d992dd18b13fae1d38feb074a0ecc2518c0d067e127c82a8699092a448c24f9084a0ab43646094feb874e0e6c22484a31fd6303424f8c1321b21a5c7b483e7081e4b7460c4feb8946303431fc33f093e304c60a8c1b1fd64362258c167094630342588167093e0e841d9833f1822464c6098c1518360dd482a44b18746059c251849f07be301c31f84b1181918fe00280ef087e03cc22280b708be04540349227233e14ba258c3a107460ecc8728c0b067e00142588183006a47e41b884411826062c604863f02fe117c1279147183518fe1ef844908c246cc60c840f231a13567bf83e689630cfc0b4863f0c8a3d5437386990de2304c60a837521b213542584c63800a318c1a7d1af00c9059e1a781670142318c92c902b8736046c0454c63800a0e8c08a806282cf0d3c05a8c07253a437400292ff20560ebc05383a30892117c08a8069072607441aa83f9087e437c0c181670c8a3dbc1f28c630c790d3e846834f181d423624b80a10dea) (ReplayFast.packedGroup 6 0x4c169309283a00203aa939ccb101663392937cd2f016632fa59ccb39016a02cc6a84fe58bce4982657cfe5263602cc6574fe581ee02d498d46cf8d9e0ffa797d26f1a793b2e19f8f2f253528c619f8fe489f700ec0208ba4819b3b2c27d80b51462033401d80411745439e2518db2a11b0cfc96f8e1e9d974c1c0668a3109f602d419f85dd1702199466382ad1d9633a227dca3109f60334846803b1771423627d8a31067e4b7c7214ecb83ba4592728c33f000644c26fbcd9f016237da59ccd9d016237d2518c0cd067e28c459c8b850076439c2ee86450cca48ec0c1818b19e205f49418d0a967328c40668b850076342c19f85dd0c8a4c42518c0cd067e2ce411f8dfd1ca202d419f823f1bfa4aac5188baa9ca308fc27d80cd067e28c45f74dfd8076075c79a4b39819a0cfc59c80b51bfa394401d85dd0c8a125484684a3260939465c884a3170d37f619f8e510076000c8988e51067e00ec2ee92cf03ae000c34d86a50cca2ce405a8dfd055a07342699273262a3512728cb39016a033476583751ca22dfa765cb8d093e2e4259cc4fb019a0cfc59c93090076177424a84d11d96128c77c4b3989f60cfc98f803b0bba000c322932122622ce2990c49f1a614c7e27d80cd17154c766be80b11ba54c6e65d80b119a14c665c580b316f9439e68184a11a112fd61d990e697bb4c645ee84a317e94c6624f84a117bd4c5e5f684a117b54c265f884a317b537f66fe849f1c052ce619f86611e823d0c2fa834306ba001477b83ab03c2173c8e2804f02d20dc49848b38a4e7125c8c98459074e0e941a583b307f249cc1b35311867e19847a08f430bea00141d581e10b9e4714027816906e24c2456d530f974a02d45e7530d874e464a27dc4fb260f03345c2803b067e342c26884daa5ef16ec2cb52c1831648ea94bc03718654a0e0f791a0a45b00e400145d9867e17627bfc03b22a5192694d8f7f23c913ee9168649067e00ec27d803b19624bfc1568ce909a207747a3522d8c9203345c04f21807e3d6a2c0c2290155133e2678f210b0144a6055802e8e8b0ff469e46bb8d761d12875c22709fd3d6e7be8003074e1b2487583a28c930cfc32491291eb543ee86c83c724f142960588cc89eb73d6c85250a980821772852c64925de033419f86fb245a2df40588b7e8c93033419f8645092a192424f908d89a2332c0eb816d1fd308fc69e4ccb89a22e3a324c33f092a134433a8645199619247f4923b211a060c1568235049e05fc67d4649867e19240c590faa11b0cfc24a84d1007613ec79e4fe9867e12547adc4d1019a2e3a665c33f25b2125265ec1e1214913ee2088cbc894b00e42ee40cd819a128c25083af094a01ac27d92f7211901ee03d85fb1e3d2b8662f8f5b25e913ee06684a30942129427d803f15c117e60ec8eca819b033419f85f9199601042ef84d11a31332e05a8ccc8bf3033427d8d14894b0d742528fe882cf19d411940cda50642a405a85f9019a0d740b38fe9074e332c9728adaa50717e419f803f0bba19943228cdf1a160764268909702d2072c7ec8cf0a15313ec2fc8d069f63116492c4e5180820cfc915930698c70cfc24a83750d461a646314ae1867e4b7c6974691807e13448a945f9819a0d742fc8fe902ce0e9c34880b515c2394466392e515ad394611f833f25562b5466a92c123892b8666b92e515cd1a46066835d0bf23fa41d3816709f60cfc6988ae11c8613443488e5095c308fc19f8ae10d36191c33b816d1e9e399e0dc80028bf342a473380b50166486c19f803f0bba19d42fc8cc7055a08d466e8259196117e619f803f1e86187c2ee86750cca17442fc806b000a331c1568235049e06040f681ef020e071c7d88078a4370cfc11f803f0bba3cd433a8f4f03761252733d0a9016602d4066833f092e00fc8db85dd0cea335c66082ad0df643fc2698e669fbb07cc7ee516589a20732854c4fb019a34c419f90a8a2930cfc01f85dca153339411f803f1e6a07646974fb1812204a40e880609ccf350c94b8d449ca313ec1ae8fe902ce0e9c8e28b1295c3471457045838ad23faa266c45f0749047e1488246819b127c27d835d1f6212c47f483c7074e0e940668583023e133422c873b067e377c86c92831b65377e19f86908e7713442698e50899b13ec24f83c7074e160c6db8e2900820dd42e7411f89f6127c1ae8fb109620f1c7f483a7074a03342c1833f016a02c422f811b023e38a470d8e43099a3584723837509a20e641579147215203044f345839c8238ac05a80b31b72431c02091490b9d0336066835d1f6212c41e38fe9074e160c6ef873b0166431c681833f06ea436434d86990c8e125490d9069037a173a39dcddf06ba3ec42588fe9019a160c1d384fb0e763a3a6efc35d1f6212c47f480cd0b060f1c1d283a71bbe116419f9319067e436434d8699092a134c268922b1c0d377e2c183a709f60cfc6ef873b867e436434d8699092a13449158df48b070f1c1d284fb067e02d408d808f03de07fc2c191310c92399a2c1cf8f227e33da066c35d1f6212c41e383a51fd2127c27d8583074e3a9474880b5019a4b546ea4583893e0f1c8eb85af074e13ec24f83a522ca4c342248d2d016611648638d3b09a6334c15885830e761a641a3837715c54c3605a8d2ca613060c04880329f633ec424f84fb067e)) (q (ReplayFast.packedGroup 6 0x139411c84b100123f2411c84b126be146c69490c11a4d3e7e19e8f9ea167183408180ca889b0cf422684111f3f01048d74f67882209749b480ff020a040485990fe81ff104407f83e68e3b01049b445419cee0ab4209825d24324d54224925918b9113628d833d25c108e69bc844d26a61134688844d19de11349bc8f9f0962002419e910107fa351480c869d1a8e09742088239235e071401f8f6725a6306a11cc25d08221bcc2ef915b0a823c9c305871d0472158c96d80cb0a861c940398631241146261ba818b0ca544069508f9f8a36113469549a5881e26947ac4f9d9b6a02c46af4269886615520fdc26903f606023a1c15b02be030a363c4d313e51136269833d26f211347cf84950d464acc1578f9d22024d2c20787430d8d4406269833d092a1a8c00490230dce0dd48c48a309f3f113420884d3067a4ac424a4f9da6f24a249794743889244041d2457f86e24a6a226c51b26f2134c68282af265e12c4004833d1a4a12742808d2707fa166c7cf8449089a0e941d183c7074e1d0c1a586950d361ba47ce8677236e139c2bf8233046a297c16781d50e554cbe9c18d05265e34a29c1cccf016232e29bcd3791a224e0c9bc8ceea70f103c1f1538589a235029c1d379067a261c6a0536387fa4d8c9c0c69b0d924952916c33d24594dfe28085650a5539d66cb8c5f1ce94df60c1817aa433097490c5011808240429bdc33d208f134c823537980824dde2699180a6eb08a40565373838a070c7ae53718cee436a9b7c33d18bd4db61498270a183104c1fe89a521814dae01a8031045206a29b4c41304ba3e1c362860d1e92032c08190fea6cf00247e45353a6a633129b2c2ad04b61cf2997c33d21a54c4e1fe9312a5030ac42288041067a4a047c386c50c3e3d249975363847e4b1a9b0c6d10839399e323867702da399c1194f1d89a60abc78e535f80123eb29aec677055e08ca26bc4d702d14d6e7ea855ea2db01048b6535984da02da87cc67721f14d5e12e9306a5130ff494451138892444a9aac03d02864d247c3500389a207640209002a6a702c466d5351847e4aba996c451056200f40a1932d1f0d4d3e29582e7048d4d362e28fb8a69733640588cc2a693183406553478a024cea99ec14b0eab17b43aa533b8aca14c2989d22b21d142a611a90a90ce937361578dcc84a31bec2f18250a60f355412c8dcaa26b0dc489a52fd8a16127279dc2591e7512c6066851b1a4a0334258851b19c634140588ccf067a261a258c0cd0962146c65c52f5997202cc6904f5b867a3d6a94fc18b22d14a5619e9294a40309846874c5f80820ab4602c2592401290663680b5186912c628d84b1019a338a355c5610d560e022f2c1d9039512c628d93330962179432ec33d255512c62f2865d148214342588343067a4a7c62f86750bba00fc60292f4a53f179432e8a41253e00fc97e8c05816a301297ec5e509621974520929f007e14341a192f4a53f179411f84b1067a1774961930694830cf495580cd148202d46f74a418962033476f465d8bca4a7c05a86630cba3014520529f8962179432e8a410686143494f92f5a39e00ec97a529f8bca1974520823f09620cf48e7929f1e694bd697e8b709483198c25880cd2676333a32ec23f067a4c4a2f2c0cd0cba29042f28e9d239e31c22f2c51b1482197499e833d0172033497a8c6b008207648718e5901ee1792520c51b0cba033474e84d114814bd674f849f1d35197699e865d00820cf42ee865125ea4d24797465d8a361972381c37b2269197699e80b92696197406680f71ce61794645465da6960cf49a380f7019a010415681d909a23cdc0e6865d181e2b7c38183a707561bd45c445e583fe0f1c2f290fca6970334692803d26930cf42ee8665263f134498f5347819a4caa9a2cee7093e3baa9a1c51b1ba14d0628d8ccea67b4cf428d9340980b473c6025341819a333a99fc3a7266d4cf6258851b267702d40668d20a6730ccc0f3533788be0e8a790c3fd1e4112c628d84b0a063117c2cb44b1896203346924a4183b20cf40669031007e290472c5335878e47728abc33d236d1c0e7a083470e063d548ab44b18a3612c4999c0cd1a093df619e8f7ca6630abc11a532f8216030411a532d8c42042a995cd27093e348a994c38d06d94c9e18782028d87156c20985408bab1b0c1f244b18baa12c2874c6c90d3643a41a44f21867a3c822ead15122dd09160a182ad008213442ee8f430baa199433a861f230a08d4119810b03ba091239ec1f31eb9094615691850e7a3cca122c25108960912992ce37093e38ea98fc1d9230940c60ec9030896312c498f5031867a00fc81844b1896245be06684e58a36338a258c3df017202dc28d833d019a4c94224845f1a5613941d383ab07422e248b783c7096145be01f82af22de3d0a992c3a3074e139619e84d103b2139298fd31f093e033428d8d26a64710941b6532183c240e298fc0cd0a36348a98ec33d2615473e1e291cea63735e40598e8ea1c7062c87153159af202c46e75311a63a02d40598d4aa2f710448bd43bd8d6a0ef2852ccb3016633da331c4d10cc537de8528cb29aa737dc0598d52a60734642508d349e0b4c0c25184a11e093d3615784d31e994c268598234a60f33dc05a8cc88cc7076415691850cc63d3a6dccdb9093e36f28c2c0412309) (ReplayFast.packedGroup 6 0xb94055897112ee25f44ba8057036625e44b984e324ca19a6844896e83c7123c195832302be056c932830f040613b44b7833b23fa25ec4ba84e1234a059438a866903c5424e0509092a1630c44088815520761d0a359c02f05261aca849c31102ad42260b28a90a10305f41375077868a0f8454f4a75819e002a537c0cf01e929b65378a6d07fa29d2823c0cd09622a727d5c2e5048d1d0e06b800a8d670ba419d82230d651bfe08786f985be3eaa359c225005d0f568448742875b057c0ae816102b625ac010892e808b062c1ba91230dfe411c7f191670d4a11a47c7817309aa01141ea83ad0d661c4c37c5047a246138437f5011860205227e5c2911f953f261a085dc9f2706247c9816a9ecf33cc87b8cf69eb710c421a836a8b4314442d04ef38a7a35a2777c33702753bb611680aa9d1314141fa4221861e088419d436386f20d8a46fc43506b1236e46f922309be236a742c4cb1ceb13141158fc29cab15bc22280df01ba393618882709bef14b42aa811f85ca047a6a3c24d057a0c2c0914c6785b6091a62fc24b10e5315e24c8299053a132a435c87710f60d7c43f472b88660d6238ec3af06ad1c66435882d09be21ba362c1d922751a8660780371711197619e810184b204049b990c08ca70ddc0c486528bb30bf485845d588fe1caa2e7c33f0bb915361a086c489ab0cfc1b144b782c63eb21f3c16320310f8e26990108717058c8a1436189a645b2122c505219507ee006909283830a9c09341a183e600fc79d41018bbe30140e08f3a80cf040434e833d2456019c96c86fa820304040fd833d048a48bc87483fd03420cf4122803d26d24402122d1cf067a0914020936918ad091619e91cf048a0ab490c90ff089219d434c83c306d644d41ce4245930e32920fdc101067a07ec1568e3d21a6134471c41fb867a261c020810126d23bb2080c51b020106861228ce8820b093c79f410180820f9c080833d1eb60ff462682451a49040608081fb01ee02e40ff83c721f9040628d810126de383a080c51b26de0cf44c38e7281ff0f0c1b74067820a019c08080ff0a820684020833d1ece104436284510a962d820d0c10101fe1504082833d00ce3d9c20884bd049e4a8c6a340ff820a019c07f8041067a3d9c20880030bb21b1435283fd08922d741bb83610b9d0416033833d020a127c0d083e3067a15341c58b1886c30e9c1b083fb87660e721c5c98716ad068624f80ff8202019c0d0817d097a07bc127838b07fa45ec2ec83a70d4203fa1c5c38b1c9a01041fd438b867a46e44c38744820b04040b180671f5a04148118411067a0e2c1f190471ca90e2e25b841107160ddc19e84d5130e3c2a26ac45109a90e2e9bd8b5e820b04040b18fad00ce104419e81a1097a093c9aa92a3096e408c8328caa820304140338101067a3d9c02092df1d09040619e8100820b019c19e838b093e140402091b9055a17741fc867520ee4cea080c41104b2175407f810502024c222eac25908223e1c36290b318091536020854b86ee3b2a1c5c067071612de19e83e387fa46e21c5c33d18be33f2033c067067a1c72033c54b00ce0f8c25b833d0a820e2c2a692811959152e25b8067067a152c03384b7067a0e2c9898ca887170f141c5836a8a9b4cb46a3454ba45e43a41fe8d428a83058c81044b7867a1c7425b44bd834205fa25bc0671a510f8e28d8067067a317c2a0406780ce0f8a1fdc2ad229d019e28d850701ee02e403385652042058c2dd91b30aa6181c21985070aca16ec2a9824f2366103424f933b26fe08dc173829104623eac84091130ce9019e2dd83fb097a0ff432e8e3900820ab425b83a707562edc95483a108920f1c2ea814300cd12f61fd84a7067a4d144c3932487f716ec28380b91f5a058c25e83fd017212f41fd8e0f04b20ab411a86751ede0f9422490e087f708fc1fd82a70b2e164422485990e3112f619e8e74896f0cf492f43fb847e44ac93b8f4e87c74a041fd849f0a9a0f0c1f1836f06d612f425b817f0a9e13c21fdd28101ee0f7c1fd902302c6152c1e190608a970cf462f8e7887f715341e1854b07c70f8c1fe8df687c70f7c07b83fb07c61b241568c6687c70f0c90b83e298cf0cf433b823504b248bc6334df7867a317c744454d9c7e3bcc3318eee8a9749d41b5836f0a9a152c0bf84c109e10fee1e290608643058c005423984720fec19092b298cb096c855423987f60c84980823907f60c84258800918ca37dc9b1849d0a064bca632c3fb064208e4258800918ca1b9c7d6934b1f924084979522986ea3aba8d7c397231d0fee94a83fb1a15176e02085db21b53e7e1d9913887f70fec7cf8239235e12c40048fad19d946be1fd8f9f047212c4004833d1f5a44064c38d3ea1f33d54127937d02d13e7e2078f9e9f930ff411f90f9270105ee127817a87f7146c1fd8ce2889b1b2434d83fd24a90fee28d83e7867a261c692432186423f2411c800925421a741fe8d0920423432190c3e706423f242088239067a4a8434e91af25de0ff433a83fb038a43fa1fdc0091a7240846a143e7801212c47d6823886433f24208844d047215d419e89f31eae12542ef83fb0c1a3da4351923907ce4b6c94d8477079a0ddc22b86df0db23f9c2f6868924520c840398148a183096437985df1e963c5c0df81769f933f2428d8d049f93)))) (q (q (q (ReplayFast.packedGroup 6 0x47e0f781f302fa2a5a08ac10d02270c440688158821b035c0af815d02b625ac188810d02b2035c0ae815f02b625ac089878d0e85044e0ae815f001a07a435d896c821b05740af80d702c22474086896d01421aea086c15d02be035c0b0891d014207a206bc1130622035c08f810d022a044c246832b064e0c8c0af816100260e7c09b816f02c6251416f82ed0dfe250449389231252248449683ed02ca42c40c9892b0cae15ec92549418dfe25044a282df066a044c1888081210205344a646ff928a0b7c09b839f021a057c0b081790dfd25064a282ed05be0cdc1cf813702c605bc086815f02c2250493286ff8dfe008c49249418226043408a848d06560c9c191815f02c2004c85880ab124e248c494892b124224b41f681650af6250209bc11502260c444a38949129604dc0a6826e929725244a3839f021a0454089831105be09bc0a6894b129b0e7c086811302be020481d892492930e7c086811502be05844a2833705be4c9c05586fe928b044c4a3839f021a0454188815f128a0cec8cc89489297057c0b086bb124525260dc81e3043e08740174947822a0cd409f4945821e04da492c1b903c7078c00546ff924a248c0d98928873f04540f4410d82260c4414a80d104de0434174833b0332086c840410d82260c4414a80d1021a0454821826f02de0e7c195832702c2004c37f895906420094013844512ae257421f8967095e257c28985631287065448fc65b0e611bfe08a86bb87da2a440eb8a528d670204840439f8052034414a8311073e1be4840439f81a20a54188833721020204055411582260c4408a829501a20e7c334c16304dd0e7e08981151fe2043606883110219045600681130622057c0b0811501421d6c00580d781ae04360868154822b044c1888115014e0e7c19d813502ad0e7e08981150dfe0154006815f212604340dc800b1e2a078e3ca81b30f3106e63cf800a822b0034089831102be0584359802f1246499449281b30dfe24a2089c15f0d76056c0b0891f0cd2015c02a8971014206e4006878f022a044c4bb81e3073d19a60ad815f0d761e3c0dc8943128e25c41f6894512920b7c172897712ea06cc4b986690d621a3a4a4c1b90d76056c0af8943128e25c44a2878f02261aec0ad815f1286251c4b883ed02c2247c4bb81b312e61be414882930cd225d24a3c2e903c925160ad815f02c2247c011896f23320b944ba816514d5250e0b0815b02be1aec48f8337044a087c4b88973036625dc8cc81b902b6057c35d878f02251be618792e28d7710fc4a186bb005600a401086f90372056c4a29225217e48cc4d689c1088a29cc25789cc928b10e414a815b027e0cbc17487e1022a25f41d8815b139227044e189cb20ee271a4a1c2951f561aec01580290df210e40ad894705be25144ed89e113b206cc4e791df13ba0da44a149478df204fa4a2c2df07da056c4a29089136125161f681b32112056c4d989af1372477c1b489b512870d7c52881d715191aee37c8439037205840ad8951027e0ba416f82ed05ca250c4a4843f0d7525060c991e90b3d1aee0ad8161128e25543b080f7091a0c8c4a78515128204544a9857b128a1aec2ce4115822a002a4a0c15b02c2251c01283ed211225024a2c48d091615ec3f2c3e108a91be60dc82950872252c4a6800d02c2056c37c87610d62044c07a89490d1e06cc4a246f983720a5421c894b129a04d405080290056029c02b8fcd06760c3c0ad897b0df20034127897f087e1f924bfc15b07f20d141aa8a5d136e1f8c3588fdb12fd26de0f9817d152925fe53d8a9f14ba0d0401f83d4929b00340b0815b12861f844e4802b00ae3f6c00589c11386045421f89cb138e0d5483b494b8372003421c816102b6017c02a894d0ec2254482e8443087e252c1aa8fdb129e0d1453d8a9f08220db454e41b98372057c0b0815b02720034050891f011225fc14a80cf0d1e03d24bfc16102b61d84005497b93ce06cc4e947e593d606cc4eb46f993aa06cc4f443ed83b2077452741b98df225ec0148021235a04e405381b907da0cbc09d452f8fd6002a1f6c1ef052a3f340ad824f06760b941f681b503661fac3f689b1136e27621f6c29502b61f8400580cf210106e64bd813900ae029c37c8439005600848d6815b02760cbc17682e5037226ec101836d087e271c1aa852f07da29b20dcc97b02721be401080a702760bb419782951f9a015c015802902b61f944bf81b913a11f9637c897b0052008409c8057014e00ac0ad824f065e0bb44bf89af0fc61f944e789b78016059406783d514f125fe101843f08720db40ad83550a5e0fb453689ef136e0c84067935912fe05944ef497f951e41bc54943ed82c610e414a897d06420fb4823849c8a5f1114297497d87e20fbc284905e92f704e40b0815b001a46b44a186f9052a420c26c832f066e25240d9894524ca080c53783208df3057c0b0815b123e25e40b0815b02be247c247832b064e0c7c245801312e21be44bb81b312e64994187821f040625bc0b78a8b06760bb4172897d12ea05940c9865915061d3c38682b30b6e46a44bf84eb12f52a2e0ad815f12e20a444ba816515060ab4545497980aa41020f1c15f02b6078c0d9897283c742cc0b0815b02be247c10f91df0086015c0f18978a16705840ad815f123e0cdc17482df05da) (ReplayFast.packedGroup 6 0x25b641088250952204a4b5c2231f85259e476835f119d035e06b815692cb0b8415e442da4fa0c642168154926b24d45d1496199d207745c04107820e25824b1d06d19c9258671282ad1b81257e80e812e92bb1994311810892b7088c4abc2dd03c9255614f800700d2018c11180291f85254e00981aa92a334dc11f8d08929f0bac4a6c22703cd1d1668c87451a5d252e7f48d0a9293344411f8d44928f001c16e81e9212a018a4a2c0091a8d250e15682af19b5250624d849902c614cc67e493f83e61c6249ac04303ba24d249ed01d035924ee00482db1a8d24e649c8bd7055a2eba49cc2b3055e2e9249bc32d0c5a04ba49ac92d1b7524ce45d88b70a1e22b2498c1d91c0524be3e983450f9524b60eb81d9175524ae023804910791b3e36786e29253089c0f2492782c6330467e82591a19248e5928b5304b62cc2490c28d0956158248ec0ad123a020c04289ba923b271404089f68e2f08349014415882a247400987171452248c2e580ad015e010c38f848108fa272c0418a208e2f004c0af847512421c5c24880430c5e02bc8198a1112b524862e58a15145603f421e8a2314d20f8453880b5024924760af891d08ea248424885cb0652285407e900c924318bc7f3903301da0a1c4fd491d82be284c5038a1b14520a1c2e5900d01da03dc07c86191fce26fc2f4923502ae2884035808312c6027610c809c882b057c2e4828f123a03b430d86170e5e1b8c23a8a1b145212a493584150c3924762e48559081a004c48e80430e3e1c5c240847d1396248c5108083015924760af8013015e2474490892308ce11d449385c90d163e8c30280b9017a04bc07b8155137d249e50f801712cd248e50d801712c524864908a1d07ba2572490c01707b2259248eca19002e25823dcc14d01b91ede00480cd09391d7e09182df0579199e15986668ea33de48a583f91f3d1d2e0cc819d06751d26176813a8e872b5c38acadb047e2b9a385cb51162a08fc59846ff8a0e4bda35dc24f26611ace6fd82af1ba5078e0f181b90dda22da0f1c68703c606cc376884e8d0f1e64376886c86cf3e241b3468188660da233ec43f257d196e02c923087cf128c1f346598af21c2232bc4590749195628583ee8c9b003c1904351800a0d42324c3f90c91190e0f98f45212d18861bb84d48c1b10442a6454f847e190a26dc18902d5123e0bb8f8906c9123619f848b9e5a05ca215cf911f290c8e1918f9487db075c7a343d5867e1d2a1a8c35107e90efe03e864d02e50eb60c48f38873f0ff4215438389561bb2195c32b147a02f44f2432b817e02ec4f64327a12e0c8e78c90aa863f07cc89d405d80ba002a15fc22f02ed09de28382be832f07cc0b9419589a2072a0c9c67d0ac104de21b811f887a0fca08cc439087e0fca08ac229015d04360ad80bb05021a1a083c2b3055e36c207ac331065e091a06bc31101be054a067c2e70b51030e06f815480f715542e140798b12170a013c58924f9009623f85790b6a1d242ce40218db6115a006c10d052a01e418880d104de043403c80d10622003414a802100521aca010c10d00f2034414a816102ba0c9c19580d702de0c441398537004203d406b810d00f2034414a816102ba0c9c195816f062209cc29b80210cd2002c21f89390ebe093c0bc893302aa3f6c08c811b087224d449e893b037e0f841ea8a808043004c0128027004211144988937127e12bc4a1856080f3003408680d702ba05840ad892f075a1edc01480790016419403d40a586be0e0203dc0cf061e0a54137407982ba035c0ad810d02c224bc014898b001a02943db8993075a004c03c899d018601ec29b90650016033c13a40c986be0efa03dc15b02ba035c009810d001a264c0b0892f0142123c193843f133201ec1c18343068a0ec44ca407b8d021cbc03d40c3894e13fa03dc561088a267a03cc15d02b6263c3db848f06560c9c18f848b095a030c0ca84fd0e161c4c3868fb50d02179c1c0800b02de1ee414a80cf00f226842db8fa509a614dc13b84db060e06fc4c84079862609dc29b854724d6267a006c10d01ae05740b0815b0026003408a892f132600a4776898b133a12b403c89970156477c112898f131a01ec061c6590e1a3c4a03dc32b064e06540cb81f303ae292a03cc4ad02b60574247832b064e01e44d08f1306260a5438987150d02196c1c0819506be05bc4cd80d50a9e09da03cc4ad02b605743dc848f06560c9c0af824f00f213f426987130e2a1a0432d8381032a0d7c7ab86fb133618347c780d5019242ac52a4079891e0cac18f848b09fa1d442db400d821a044c08680d702ba05840ad892f132600a4053898b001a129c25684ff133900360ae80d702b604340b0892f0052029c015899300f20034009807b02de4c9c4c781f314c6030c52e84a10e39030e0ae815b0f6e030c020800b14ae08e47ed8a60818705740ad87b70f72093c00580cf07aa295203dc15d02b6262c1958327032a195432c8fb50cd61c340ae815b13161ee41d9832b063e122c0b08f13133a13b4274898f134207d42db803f09a601ea03cc07902ba056c06b810d022610e44cd4079881a0dbc08680d702ba056c08a8993132e0d7c52f810d02c2035c0ad815d125e00a408f803f0f6e093c03c85fd0c1a1884061905d15122a6415681068187057c0ad80c314fd)) (q (ReplayFast.packedGroup 6 0xb9c4178585141e12fc4f885b7012e27f417582e105ce27ec17c82ed134605741628437088a281421e898108fe280c00d828b2416409c07689590086185c8ce8a630dc5161619b81f5065e16122dbc2e705d620bc19b832f0b9617142e48a09141e282c0fa84b50b0b15a42e18585093912d619b84fe83eb12d427f41af8ea616da04bc2e705d61b944ac82ed13460b844fd82c5066e0cbc22084350886282c5028981051e06bc03580971ffe03b402180490c3227fc2f4809d141213fc1c883b0835f026409786290c2e03a436e80b902b226f204cc0f714d1025e17382eb088626042208a0b051e172421a8a0505da268c0ae82e113f60cd41628337065e01ac0d78049012e02644ff81f5025e40cc07b80f9140e26f40aa80b90c0a11f41cd8a0083eb18a43168fa30c2e0cb434586dd05ea11f44de89f5010e28020d7c443130200544f880130882282c1478435140a04cc31286290c5619ac30b85e901d2409405f8a0913f213048f981af13ea05bc17a820b03e91b9617682eb05ce268c0ae82e113f60b1419b832f088626042208435141628142e4828f0dca004c05780ad008604cc314862d0c2e1b744de808113ea0bd438b832d141208244f884c109fd1b9614785c9201a3ffc07b80f9008629a44de80af0102055401689f5017227c417a820924b9115636c845487030bdc0a4402b80560bac17382e113f60bb44d180f9058a0e04319402b85d60b9c0158a0105da268c238846713fe18ee1cd8a06879727ec07c85c902ba0b1434583819f4604ba015c2eb05c20b9c4fd82f705da268c07c85c902ba0b1419b8381140a18ec1e586251f4618c40a4806b00de256405680130866280c37e868b13020f3401589fc8c770b9c1758381140a0bb44d1846d0866280a1e5c2e705d60b844fd82ed134603e4162812e87030bac17082e713f60bdc17689a301f217240ae82c5066e0e0431986310bda3e8c3728131246a1a2402189fd07a20f3c1e58959141227fc057863b12691b9619b82e705d60bb44d182e113f603e417b83810c6a1b4c197846d08ce280c503843f087626044fe80bd06be107429b8539141e161c2e143818b9205740a4814700d601bc05e8959130202b40148013005627c44fe84af079a0d7c1c085350dca11b421f8a0294d714e42da4a6981f2055c4de4a6385d60b9c19b83d307b227fc504893589fe42dc1d8492d925a24d2530c3e108ea491a52fc30b02b10346068815494bb3f7c35840c988fa032203cc30d00f102761ee809c94af295471c81dd176d29560ec81d717d1294e14380ec949f03340054a1f817a03aa4f6c3db050e401a4edcfc7074515be19f8ff521dd15ae01c929685473ff487f42a185420a5c151856b0f3a11044e6829d052e15ac43982a30ade001c1508a1e938f05c442c457193b627b43ad456b938e0024003816305420a5c151856b086e11042b880df006a27dc52789ef14a309747e04a4f82c628544e94a4b867213fa51ec74310e528a651490d115f128ae10b820f109924960048007124928a60b18a1504c22cd24ddc9bb0f39271600d89c494470b1c16988ba94431e9400d88c0943f00d43a149c7938e0a74150880d0ade001c14b82a3086e110401a87930012037c4e58aed15e208fc57b4a1d9af6103c6be49c780260a8415187930012001c24c8297086e110421e857101be272c409836d06b2271c1bb83791b11286e6c28d69047e36aa50cc0171025285612e8259164d284e0b18a1315e927de0b189f71246284e576818b15dd27de0b189ef13ee3564508c18f1ae527de0c4818d04b6392a4f7ce0b0312063c72e49ed80321e824f5ccdd031a339a4f4c899110208bc45949e793ce2b8c0c58ad693cf058c56c492382c6248a4f2c18b16420dd459149e183162b624efcb1121ca2c3a4e9c9d31619277640c881306be20724edc01500361dca4eac9d513ae274a095c2d1025527660b182af1651274e0b189d293af47241bc837b1d1927565868e1906f238724e9cb1f03162cc24e8c0f91a95273e12c825b19852736407801b111d271e4e389cb00362b7a4e5c80f017e20724e2c163111e204c46380bf137e27144b9432b886227244e3832a9393272444b80bb0ff5272605e80bf0fd1271e6c38d9306f62bca195c43102c60cac40988c7137e357c0c48af2938b062456949c3845e32d23e7c7c90faa0d7c3e749c1810a3c524dfcd6f1aea103c6b849bb8f2605c43cc49b9906601543e249b781b610c24d9c2a9090e26ca4cdc1630526266a4dac16326d926ce15682af0eab051c3aa85b4936312042438908935f144c144855e935b0c1c88b475f80120934184875e93434a3c278499f855a37e24cec49b0012264a4cdc31304e126662198423223605524cbc89706be223a4cac21d0405264e21d8991886a0fca4c7c00902c6037488c80e2891b0624246498d83ae44f24c5c1630026005c00a8877101a130c0d5474182c613040d5459f87ae11bc04d859f0e8218024bfc91711fa144c443497d89361264125829b269d25ee0048007116603ec297497782c6337c66e8ce10cba32c24bac16303561264221829f1ce925ce0b18cdd19c22b5c673837b031a204a4b8c00901be23ec47a87a9112a02fc7794399873225b44b88b0f16220dd44b7497182c625b40c68e0d06f625be46784ab1195) (ReplayFast.packedGroup 6 0xd441ac49358166108c07780de923f1264527491da3360db204bc4af012e247c81641fd83fa41ac18981808fcb41145fa904a8d0b0b1c11786850cfe0ad2393cf670312258a38fc20f059e0cb238bc2db1f9519f616892070c4e04ba134c43d04d10e561ca800f0cfa42da389c32f066e080a387c50908420fca386c03d028610448fd46e5824e048c16f813e8dc70214964468d847e075c80a468b86f228bc834466b8da61d3a31dc63b06ea43c231dd08f1bd918be0918a5f024918b621393288c571a8c34c8fe30c0b462c1a345eb9c6a08fc77045b788be16ec8704585892e116c1fb849708b6487a28fc45907e9140618c815489fb11fc53544b58dba0bdc24080bd0c2618c40a3449184560a4c19d40c9879a0322244c513012d120e041927a88ef11e417f853b0b6a42b42b0447588e60b64098445585fa12140a54415843e02aa200c9cf14a232ca1e5c3170b850a2619f924882bb0d541a98005092e0fd2073c345080102661c88fb2812f0a242b1402b85ce0bac17689a3005611b45018097087a282a04bc2eb05c20b9c4fd8099141e0be417689a3005611b45018433140a122441783370a7210ec21f898101ce282427f8097094e15d48a2926081cf0a3c4fe8a050a7227ec17c92cb24d5026601582eb05ce0bb44d18467140e161c2368a03105e025e28f85a480570bac1738099141e025c4fe802b14120f6417689a305c20b1419b832f01ce10dc2228a05130210542c385c30ace1692073c2eb05ce039c5018099141e0f2c04b89fd005628241ec85b705da268c0ae832f141612a422a85eb09221a2439787130c5e1b6423a8a0508ee170c29b84fd064a158223bc2ed05d60b9c4d182e113f615d42c38a0701fa1f9223ac2ed05d60b9c4d182e113f60b141978439130240cc23a8587140d115617582e7012e27f40158a09141612a40738099141e0f2c2db82ed13460b844fd82c5066e0cbc22a8a050872260423a8587140e11dc30244758b8634ec29b92610e4e34247d182b1025d115617582e713fa282c25483d908ea11f42408a07140226f42c3927d0a6e13bc4fa92670e1a179c25a855c81cf0bac1738099141e025c4fe802b14120f641978433087a161421f8a051416161c4c084a90b8614dc8ba9245041a11f44fa84ef1401026617582e7012e27f40158a0907b216dc17689a305c227ec1628337065e039c50584a90131039e0ae8437088a28144c0847f0dc6124438f86170c5e010c09780f701f226f40aa80b901ce004c00b80af12b1026617582e708aa280c17089fb05f2025c4fe802b14120f642db82ed134605741628337065e18ac5028439130218b42418487140226f428089f90a763f5c9308219041a1c9c4ac89f51f46021404c812e8c5b0a3c0ae86e30d1a1c7c30b8219008603b44ac8013015d18ae23f85390bd61d4c39785b50aba15d425ac50d0b49115617582e7012e27f40158a0907b210cc502843f08fe14e492289808797129c17582e7012e27f40158a0907b216dc19784550c56260425a83cb141e280c219843d140a282c23f853924890f2e17382eb012e16dc01584550c5626041e589fd14120f6417689a302ba0b844fd82c5066e0cbc25a8a0f05f218b42b684370b4a28142ba847f1f7118b650782f9094e27f450483d902ba282c1478fa109e608644ac8085015a026400986fc8c570bac17389fd14120f6417689a302ba0b844fd832f088a10e45058a05096a283c17c847f0a723f4222ac2eb05c20b9c4fd82ed1346281c07e83cb0766129c04b89fd005628241ec85b702ba0b1419b832f0b0a280c302844508721314502849f07c211d42d286890aea1152302ca0313f6268c50380fd13fa28241ec815d130210548198a050c563e8c21b870f0d16282c8fb926708f61bf44ac80131239161617582e7012e27f40158a0907b20bb44d182e1058a0cdc197860487970bac173809713fa00ac50485b705da268c17089fb065e28042c283cb140d18162198a05087e10544c0458589e212d62c385c324a216921e5c3d902ba12d2015c5b705d60b9c04b89fd05da268c0ae882f05c227ec19b832f0056283c2748a01079a13fc1e58a07096b11dc248862f20650f2e2c385c320461692015c2eb05ce161450582e113f60cdc17c84ff094e00ac219843f140a260423f85391f4a42b4930402b866e0bac17383cb13fe13fc25384b505c227ec17c809713fa161450585b705da268c0ae882f066a0cbc0158a05088e11fc29c8fd11f4a0f6c3a789590bce1584141828d13f227c4014811504e6014c53a402b85d60b9c50182e113f60be417689a3066a0b1419784391302181429d89f90c5a26f407c848700561bf40a48013002e01ac81f89588c5b0364139460585f2498439287271f6a3e8c7d390330c7628021e5c4b505d60b9c2c28a0b012e27f417689a3058a0cdc1d383cb090e120c23f89bd140228142198439140626041a2850113f214ec68e8353094213fa280d1bf246e020c07b8959002e1bf21e5c2eb05ce025c4fe83d305c227ec17c8585141616dc17689a302ba0b1424886890c5e3ed47d285390a7628144fc83cb137a04bc07b9236896b16bc2c282e7096a181424f93470a0210cc2a84605894e14dc17582e105ce27ec17c85af141616942ba8fbf0b6610e43a78fe51301161619b84ff05d6))) (q (q (ReplayFast.packedGroup 6 0x244d683f30aca117c4d98341133e1d624d9c49b0b2e117c27e856502c615d44d98dcb151a06840f984e31aaa263c4384a8d8936165c22f8565001226b41f98df902c6372c22484fd136215d462191cf1be62a341c086390ea616d44518275131e2a3e1e3808e951b22f490a84e293670ab485449ad89fa26b45478a931146225c4458a8d13652a4e2b2800902c609d421f80dc95230ab42d9c8bd10ba07cc2d94a8f8aca00245478a0f941e038a547c9ad09fa15940b1857504ea225c3f08a8d887e29ba3f0c9b102c609d445185b50ea618e41828d7509c6052c07b806b03e61f8442d49ad8aca002412780e31003058c20047e182c60c2438982ba89fb159440284fd0ff21f84400816304ea10043f448018ff6058c13a87e90a7e36144e4843f0f1d1f862b2849b0012001c4c780e301ba1f8c14a89150b2214bc0d987e10fff253c27944fd900a1fec2b2849b0012058c1fc83f3100213f42cb87ff07c226b413a8a0fa13a24524d6c7fb0012058c07187e90a7e3aa4401ce7f04b23682400c8050ff6159424d80090b22200c40082a1122a038c3f4853f135a143428a8f650fcd26b61fc849b09322a346338532922b058c507480190060fe43fd849b001212640b1852b1002143c29c8915151a26b40714a8d9d72058c74382751b5609643f449158012058c06e878f04ea27246d544fd80121fec4028565000e058c2ba858b0a5e0be448a88010a7213f43a785e70c2e26bc3f38a8d01ba1e3c13a89c9051e03a2546c3f912f924564028009000e162c29787fb0aca058c1508a8d0a7e24543f44a8d84861f9c00480070b1614bc2b28a8d01c61fa41178d85139211143c74a8d8012001c2c5852f054215940b1891584ea09c44c7832f06661f8c0f381b30fc115967df82a10936155c0048565061e24522b2cfbf0542126c2ab80090aca0cbc48a4a7f88da11a43e545659f7e29fc14ed2dd053a15942d64a8b8e921f72544c857150706cc4384a7f9f7e0a8424d85570012164418389158cd2111406e4755822e29fa344c35f079a4d8434444e393620c143aa44e189c2138c48a4a81929633a237bc1631042232c42686f7110529fe16f82ba92f725ec07e80f90ffd29ee2e585c9122129e64be853094ef058c4ff8a77031e06247344a7782c629cc59d4a75862e0c242c84a7393ca277a521c3db07ba0f445214a71861604740ab4a0f860e09c24f5c571142527864f08a0f13d529be0a0840d139203043ce45b3890e4cf42d940e7890e039a535c41304c2225a2d3c53f0b4e16e2534c9f91676062c5904a63a4c2294e80080e894a3077483d4a4fa01e3d3a522d0c313010e7622c839c946f2da40ee8c5294672e9c5f58bcd17d2198c5db4a2f972208fc5c049598a8e47622f2c03f0bc90d8e19f8362870f0e1c4ac49838116260c0464a0f8312063c67c49a79972269c6614a09998227ec65d4a07831e25424fdc3fd196d16e629f85b893e3020c0ac49e793ce28341648a3293cf0b5c16982cd13f526ae4d58a27059e28da4d5c2d705a6280a4d4c35f079a0ee24d3c40f197519e623f867888df11bc4d3846b08da26a24d3c46f134e11cc522446f88d211bc23889aa938b020488e49c38e4e1d0a33cc5c51fa10a7603c824385ce0a720fac15b01cd01e60fa8163054214844a780070932090c03c8437087a1114220879b0f2a1e4c1b683590f4200d437b407982c60a84290894f001210dc21e8441138a203433c85671caa01e413a88111396270c40749c581ca001c2208035093210f41ac843706da058c19688c5108a21f437bc16513fd0cb60728007088200d424c843d06b210dc1b6800909360fcc1508163065a15cc72a8275138a279a196c0e5000e110401a8499087a0d64004849b086e0fcc0b185470ace037c4f88a071ece284c439825913a5090e0fa81630542148424d8009000e1264121832d01ca10dc21e84410ace0fcc1b68359006a19e4503874310fa21dc4b189e516761bdc5a44a07800e12641ac816300361c9c4624679800e12641ac800909360fcc4a788071036258c0ec8744865b11140fa816305421484003879b0f2613fc116802f065a1d0c22085708a4308ac0d4432d8ace090e4a782a1093600240b18445086e15cc22081371caa143413a91d709da090c3d5879b0f3a1ed43ca87990a7e0b3c1038a770ba9090e0af816304ea0db44a7832d1212212444b887f10ce0b3c14082070a42100433c8242865b057c0b18275129e281c05f883310b621cc45182cf040e0c0c14385c5065a186c52984ff04562732503c15f02c609d44df8a051066216c43988a3059e081c18182870b8a4832502c9cf196928060b1827511aa223c3d088c7017e14fc66149ff93f2277c1bd83771c6d27f61048015221927e65878e2b031a38324f0cae313c22b5a292caad1566062c93a8aae81cf0f4c23480e68a43171418190088a3b17147db41f583ea0cdc29085ac83eb149428e81f51f5927d66838d0d07fa340a4f8c96312a2062c0bf8f66927b0f84335cce51a6208fc68345b985fe16e22d3c66b0835149629084ff066e169a290c51d0a42406228ec525149615cc28e849c8a4b14840fa83390ae50a7614e8525049116d618285b488eb24f423a49bd86ea204a4d1c34125cd260619f849492b30db4250872a86a3128c203850506a6) (ReplayFast.packedGroup 6 0x9d444b80bb0f561564457849b0012126421f8fab11ea14ac09087d50a1e03e49ab8dd8853709f407d88af0ff606bc00484530b0e13f414d8fab024227443ea429b920e156424d8499053621fa27ec16304ea225c45787fb001208bc43f8fab02421f5407c82d288a7058c13a8897115e1fec0048901024e083c08182d39a92096c6aa427d8ff603ec45782f702b606bc24d800709320ce419a827b0542241413e87ab05a621fc1488299112e27242aa881d09fa114c16582c9059a1f54424890703ca01544a7802f098e27da27ec209042e219c275890288a71724794925d0e62004c4fb84a7049614342b142d3835e058c271823704fa1eac150890501f622bc0d7849b0932225c4e48555045e083c2c38907053714b48f0427d8542241407d88af035e126c24c8163052a0a6c44b855510fe08bc1078587120e14b42888d8304a739841308eb8841f22bc3fd800902c6240409381031bb6352c1308dc281f706bc2c4890708a603ec29189c90f56083c150829b0a39083e22981af0b12241c07d852313921eac2868f6510fe14540f8c43f11e903ee3fd81af061a163448080fb08f6162448384650aea083c48282a10cd2225c17e8c6710fe0b4c13e81f0841f114c3fd81af061a163448080fb08f6162448384650aea13f444b89c905fa0a0c3d5820f03e20b14169824710fd07c62e3815b02c6167439f87470c623ca40a4820500d607c4129420f8b8e056c0b1829b053e21fc40e82d30b3a1cfc3a386311e520524104820f00d6219c93488488acb272422287aa8a47058c13a86070a8e1c5c28ec9050a2221fa229c7fb035e0c342c6890101f6162448384fd08a6225a07dc0f701f60aec16f87d488a70bf423d84650aea114a27ec16309c716ec13a4453828e0086010863284a70cec3898866835f15942718253035e058c13a8401112d06be27e825312120c1427189b10aca00242ba80b901c6037414a8915035e22ba1ffc8710a7221b2178c8bd0a7222da129c4e304a613f44d8856502c60bc413a873d0db624644cf853f0a3a14344d6858b0a46226444a83e108c6114c36583fe88a715d436c8452935b058c13a873d0db6267c29f89ad046e147424d8499087a14ca4d6c53f0e7a1b6c1508c6710e5267e0b182751002228a48cc2530aca058c17882750e7a1b6c271849b0b22090c48c88a3117a08bc444491984a615940b182f104ea1cf436d849b0b66164427e80090a7e147429183f3088a1f060b1827514de269a28ec16304ea126c0048007093211142208a6f087a0d641f98a0911290bc6271825309fa26c42b2849b0012058c2ba80b9131e038c06e8295122a09c42c882f1065e0ccc0f387c10fc2147412181af10e914763f0815b035e217441a8207059e45f428e8753050a18e440891f51f8600a43b841af855a051c31c81ae8fc32a2445e47c18f821f8429c8a8311791f8645b81b310d919fe671823f1a4d16d644485391109138e2b2825309c616d433f800901ba038c14a816304e20cbc1998445081e079c3e0800901ba126c3f081191d4d1f8600480dd0936076408c8e1a8f83215c29c884e8cff103c20b8009238635f22dac4e304a613f42b281630cfe09d42da836d0e7a110436d473d8a7214f445146db923214fc44e45b582c609d46bd85b514de228c29c8445113919fe2b2800902c6263c07180dd052a09c419783331366386433f8e9d03ce0764416467f82c639640f9874d18d5138e129856509360024271867f131e038c06e8867052a24542c888af03661ffc424467f9212058c13a88970a7616d42d989048b6b058c6bd82611cb116ce220836c89c713f448482530aca00248e180070932058c2718275112e14ec482843d088a110447a87ab118e0d6405d8d7905860dd46c1856d1afd138e24d8009000e12640b180dd087e110c077844512fa23d41ac897510fe14c44e1881c88af058c8818c5a856b0a647b2425389fa26c42b2800902c615d422b8e63056a038c6c289c909c6030412987ab121216d43a785e7000e126421f8443088a0db41ac88c7120a3a8474a83750ac1138e2b284fd08ae0ad400480e31b0a225c537849b13663a8420881191d510ad62b2845702c6398c27e849b001215d413a80b9131e037414a891504e2164417882b501ee16cc07c898f0172058c73189b1151616d43a98639029607cc3a487c0856b058c004827501ba0a54138832f05e2245405c89b109c6051c45e8633048e19fc44482c70569115e27e8565001226b44cf8457141e0a9c004849b07e626c40b1857504ea1f84451889714de16d43a986390db64824546841113661cf473b4a8d82c61cf473f46db8aea058c3f082a70012126c1f981430db639fc64b8f5d100707bc3a6c3c709ed1b6e02082a7046a3f2433a44578012126c4d683f309fa1594003849902c6093c0718803151a02ec06082590f56115c0338e6b08860d6222bc4fd136215d42b289ad0012093c0718a8d018224242da874d0db6058c47a93070aea117c480846308ad2a360b1800909360fcc4018575151a4c1c271845f121223fc1f0890e951b2a5439ac0410e69267e004849b135a0fcc27e856502c615d44cf824f05fa038c4018a8d06824c1c5498d7515220ab402081ef1e4a2a562688da89527030415688ae951b126c81849b388860db24cfc49b0b2e)) (q (ReplayFast.packedGroup 6 0x246625584af119523968ca849b0aa220ac4128765103a1e4c4b688130a72005c5a94871851e298a3efc4ab22e9078e004800703c51f2e00485870b1204923e0c01520091cfe270873f0f791d760ec8bb889c31d7402384e08ebb1d7402587ca8eef25840eb81d9171d1d863b7822f0ee11a1624d81110d09138639f87768033060c00380330932132424d874709ba285c00c877689bb138426e474782c62f145dd818915691cfe495804d0ecd167e3dd8829100e24ac16c821109c2167a398c1b30db31d9c00b87948d97058c1148029034d18ce00381630c651a1608785948c670a7c01881aa89bb213426e88528c2745cc2b145b38012037c3c0876f0eca1d6c05f8254804f00240138587024916764438879105e469c3e1458b85e61a122b2c2572485158612c8e2303163aba2adcea108223aa20d6c1ad08e6257a291c85b01821f8a038c5230fc601c43b0452380ee01bc3b5451d82c635bc6af818b1b2512fe1508163097e148227ecc9f03e6216a22ace15031e3a0a229c1631aea07cc6174019803214920fac5c7110a21f43f388770a1e07d2129c0092385061e0f4883281f7087c10140e981f6126c004816304a6038c074818706da111408c855505860cac0d78757082629ac20b81011d31104e24d80090232269a195c49b088a15540b1800902320db416189a7000e126421f835906563b1432e8ea08657126c0048119067e10440808ea8858726fc1618e77082239fa161c413082e39ba0d7c25b04c228720c3c44301d303a48ac8187035e094c0748137094e03ec17b800901c6126416184cb0656114c1958187093203a416184c5035e094c09b80fb05ee002407181630a3a13f422a451d81d2094c09b80fb05ee00240718d852386287227ec25b1b3213a44b344538306058c29e82831b0a35d46cc856104ae1c943188a630f1e1e84240835f0296114c1dfc03f03e60efa195c2530f3a061c44e80fb0586223c0748499099613140c181af094e0bdc00480e3065613a4449432b86be35ec6af854f0dd90b0e0c381af04a603a409b84a701f60bdc00480e3000e15d44ce832b0b0e163421d8099072e0b0c3ce889d112a227c445828f059a11ac271c50f20f90b0e24d84990a56058c4df829b1452138c16188fb12e223f429e81890a2236641cf8d8e85870a6c16183fd04b6363a271cd8304b636aa195c0fb04a60bdc0b180e9026e0024071899d137e061c253843b06560a6c27e83e10f5a138c48544fd91f61ea4271c53d0506298a195c7c10fd10a6e6d0825b1af9061e12980e9026e03ec17b800901c6126c0048441087a0db41f989a6826f126c2b4855481d303ec12982f70012038c24d80070932058c07482a1026e159c134844107e60d640cf8a090356095440d413785420bdc00480e30936001c24c8163088204dc1b6843d137e0d640cf81ab04aa061c40989d715e1067e003816326d5061e0b181ab04aa203c3c988131452096c19583771b1d03a607d825305ee0024071849b02c615540c3819f0356203c3ef88250f260bf429e828315f235d46b4829b0c2603a214dc4810c621b440a5841d007e07cc246419f8936094c2aa80fb05ee00240718163033e0a6c1b68455a38626fa0cfc49b04a6155407d82f70012038c0cf8cc288a7052c8fa806f0f3213bc3d2419f8026061c12980fb05ee002407181af033e26741c68a1d04b61fa43ce889d101e12041478a1f005a40d4229419f84a6061c22a80fb05ee002407181af000e058c1b68035006208a40d48299196a096c3f4879d113a223c439823f0dda12a444d84eb09d2216c047889300ee067a22ac0130936155407d82f70012038c0d7849902c635a46ad8d6304b61fa43ce889d101e12041478a1f0ab6184c6b3863108a608a401681a906da0a64837852d1ac2161c86444538fd2058c3b791f510b60c5c277821d0116080a0c3c49b04a6155407d82f70012038c0d780070306095401a829b030e35a46ad8d6304b62274255889b09d213ac42d808f03e6307a0c3c00901c60bdc12a8013093615540c581871b4a35fc12d87e90f3a227450f861b0e5e158c286823f18bd0a6e004825301c603ec0b1838d133a26fa12ac16314260a6c12a42f794de27243c74253835e00240b18253052a0374271429b8312284213ec7e3017a1e6212ac163142635640c68d6284a706bc189849b0012001c24c816304de09c406e85470886046421f80ef12fa0d644ba85310996083c412880d1036204c3a189630a2625441bd8d1a841f058c4f040fb835e002407d80e302c60c4c06e82950b7609c20e9c16303a606340c78c4683a7058c628818918c103ee0d785bb04fa03ec457800902c609d444b8253120a0a6c0e9822f10fe0ab41698fab0241074e07d8253120a06bc1078587053622bc48382cd0b8e16cc0b18275112e1fec17b815b1b0a356c6b58d7b04aa114c07c87d509fa11543188683040a074c86b884889fb058c03581f310ce0c5c2778203043e2394037878088ab01040b18275112e1fec22a8f3088a7117c6a5429b82c609d42b2420f82c609d444b88af0ff600244808127041e13f4229425382c609d444b827d01f622bc3fd81af00120a6c12985871202049c10784fd82064d5a129c55902c609d444b88af0936126448384fd10fe14b4117851104a513f648387fb02c6) (q (ReplayFast.packedGroup 6 0x37c1388537236609dc14e8441087a15a42b3824300f2499437c803106b21bdc4f385cb08da21fc43b887d11021db41ed890288db058c3a189e10e5a1eec236852488cf283c37f910501ee006424d849902c60db48f692b7070a0e3422184410356281c29884670df9281e24d8499140d283e37f89f6940f092c12385a30a5527de052895f8012117c31745bd8f1a1e54023875a88270e4400c849b02c63efc2de826f0aa90e4621f8499093611144be8531003203a40b188cb07220b0c195895f08250e4624c849b0a620e4237fc01901d2126c24c868513ca1bfc222843f048e27c629885ac92bf269c535866a8dff03a44af810f0222029437f49c393860b0a4f3c16102be1d6a37fc01901d2002493d86ff1196037a4f2c2ed0d09274624d894f044e0ae42c849c3835e25de5d0825917a925be12c855a92cf21b445b81b3109d25860fc90ec9207118c53048f7901a45fc54048e98a620e62472c36f09360024003849901be466c222843f01de0d644ba897d099614c4107881d101a204c40c881b06be19fc4fa48cb82c63932079c537088a1cf436d40198032110c00c88cb01e60a8424c829f0996083a465c019053e207414a880f0542209429e80f10655220e3eb88418ae21d9450c87928fb7058c00d89ff140e1e6a3ebc49909961d0c442880d10ee21d44e984af055a2c023d7c16313ae27bc409477d90ea20bc0d988588e93058c7b388ad108a06cc432472d8f52206c00a877c88cf441421d866b01ee117c233881d10360f8440f446788761cb43d488450fa623dc0b2846712ee02e433e46fd82c622143cd880d105e21f43e1872705aa1bf2396c1631ece258c393818b0e860e5c4a8470b83e642d463e4613a32a058c2ce881b11f6219447c84ab12a238440f98c508b3b058c4b18f6712a24a740c5856383e6202a292c793101a19f43dd44e38932132c00380350f262034409896d0eca005c38543998012037c24d85550732138c3d8879b0f520e0c3ce44e389c6227443988950a26350a271c163017e28146ba43998012037c1c8c905112e23d443f83838a26249a052c3c70999009e6cc8a1b10d5006600c80270149084e1b78163058602fc50240a581d21d244b04027804e006427484cd066a04ea013c019066a03a401385ad0d0a04ea013c019066203a40048027052602944af80c2814b126424d82a1053214c4004829301be0cd4074816324f610ec09f84c522ee06aa013c019066a03a400480270522037c09d895f0222496493d4097920a12ac48140278542465428683350672079c24d8007093214c4013843b006a084c48c8a2b054209ec1c180970ac6240c46588e90f5e1cb400d83cd0a6a02921c1c36f120a233c3d8896700362d0204bc383118221ec4208a2102ca025a1c1c27b079e184a109c2a104f620644038825104225b41e782130c25009e24c849b054214c41fc919500320cd419c81e701d2001c20491ed087604fc01a88290086019437b83a7004e1e4c403880d10261d9410989ec804f001c01a91950ae2009c59d8b4f09a23fca013d19502c60e644f2896e80330cd419c81e7054203a424d80070932167400c82910722009c4b085ad0a62102421d8035099620a427f806111ca15c41d884e10a49009e1c88019052216740748575138613a4013843b066a16b419c81e7054209ec1c1882f110a1f0c406888710fa220c16a84ab09c50e0e1509195066a16b419c81e704f6001c0b18a8122fe2784009802f0106120c05591e30172010c07b85a101d618547d1812b0fb21f5c3ed8511070516863d7879509be1eca013c3350b5a001c19c81e70542126401a84cb09fe168441480270ae21d0a414c08321bd1686150827b104a20343dd882912da45fc2d049c381d20e4400c829105420cc424d84990a5a1f2c2cfc3c702ad0e4600c82910b3a0a8424d8499072214b4298843b0b3e26ce2c383a48b3f0a8424c84cb23ad0e460748335099a442c00c82910b3a0ce40f382a104f612642ba85ad12c2478c2cf84ff094e132c1cb8391133a10ec4d989bf910a1f0c44389e710fa138e23684e293670cd42d6833903ce058c5408a230e861d1c393896303b2201a3a3c2a104f61f4c47e88fb08e6144483e459f800e058c27a9195010200bc0138a8113c245fa013c00700c220bc3e1880d1106221c3b6804709be1d1a00cc33101d2002406184cd0b3a001c00480df066203a40ac8083005e0cd419c81e700c201ac15082a5093612642ba824b004e2584295843b081213a426583b10b66138400c859f102d009e2ce82a1000e002406f833101d2056404183350672079c03080870186126c2aa80270db626cc1d884e1172526ce19c82a1232e26b627f84f28b3b0cc407480090526037c2ce89f101d200241498331099a030a4d3c16310fe21cc0d782c28b3b001c00482990526037c24d82a10aaa0cd419c81e7066203a403089a702b226b4270859d0db62e4a4d6c39b24b1269e19880e9099a05522cec49b093215d428080f7004e1674296899f945e2e124b8caaf219e2ab24b0c3350662126c2c8858f023a0aea3a4c95f0e9120f624d91bb04461644175833a8e7f0cbc99c44e189c21cfc41e495f8936044408785968e7b058c18891168db71cf436d89048e7b1cf4484853b112d24ae18889b49233246448884ad119d) (ReplayFast.packedGroup 6 0x10dc133427f85ca04ec12585290d09099e003849904ce0d640b18031044e0bac0d58841046e126c13f852b0b320b445998b2b13a62c340ec8813103611d62688345191d0bae24c8c571d090b4604d822705ca099c12182d1048d0b8e2688a3085a3058c003803103560ce413d84ff041e1e4c407882512da15cc592427f8496089e04d80190936126411382ed05a210dc4f84257938e21ca113c09b04ce00643428433000e00c400c849b0932058c299813b09b20cdc19a81a7086e220a04dc267000e00c412180190936126404d806104ae09fc168853303d6089c0f384ff066a10dc4b584ca85a310cc00c427f800e026c030804304ce090c4a782eb03ce081411184990992001c018816313c21e4c407882110261d9414083d9200d095e003809b00c2498c171425389361264295824a83d7001c018849902c610dc262818703560a9204dc7770135061e00380310932058c19684cb13c2138a04dc1e90136061c13380070062090c41988390ece1b640f5823715aa2b6c56b896915c907ae3de8163105e2b9456a8aab15b22b6c56b8a4905a2134401c8257045e482c2eb409b830e099c121879d04a61e843ad83db0f1a001c01889e7008e026c23a87930ae209fc0f5447582c60a6493181a681371d6c3c68047042207443d083db000e00c44f3879b155615c43c984751f860cc419a82a102ae442c3d8806b0f3e172404d85e90bc111d619b821d22162492129c1e90f29061e129818685ab001c0188839105e1b643a14253886e00620f5ca4705a9061e13380070062090c0b184bb030e11d419681ab04560cd414c84a703d6159412988cf0f42223c3e48773008e16cc2cf8b8284a7090c13384bb030e11d40038031065a0a640b181ab094e08ac19a81eb0aca094c3d887850aba221410889ec84a7090c1338007006215d407b84bb030e11d4196827b0532058c0d584a704560cd40f585650a4e279c2e485cb0eb616f43cd82110b161e7c08e87ad08ee1ed43e582530a221eca2e5c1630b66167c5c181d719b916ce5c281d719bd167e12c825b10e1149e3ce876f0a4e1f122cec1631616075c557457384b2096c9824565800e00c40b18833109e20e441787950db22b5c56c8adb047e09643764475800e00c44f38825101e204c3c987650f761724147801707b60b540f4880685ab058c16a8211008e027c55785651561061e1338007006212640c18571099611d40c3855d095e1f243b9804703d220e22aec7850fb2011c0f4884e8a4b2274257888e830f099c00380310932060c265857108ea090c58a81d7030e099c00380310932060c26585710486126c96289228977099c1218163000e00c424c84c5035607a425d88130f26201c3b2896d0f76005c0238ab2897707a424c84c5000e00c40b185711456274c23a85bd12322c945a781dd109e20e4426883307b2096c8ba447582c625c21c8c13913ca04fa133c4350031094e3d984750f19090e00c8435003203640b18275062209bc14a800705220a4c8fc854901d31264265849b0866109421080c38a6201e61078137101900660b180e90032094c0618445088210f403c836d062209c42b48567048501e603c80e90012035c06f8266818703a400c91b3119601e400480c30722110c8cd80d704cf0f1c13340c381d200648d988cb04a601e424d8009093212ec06185a3048e14c421f83c701ad030e24d8009093214ac296843f048e0cbc061439181d200648d988cb04a601e41c884bb91ca099e280826702a90e4603c80e909360e4425d8591078e478a25dc0e900f20c2c2cf439180f203a41c8830b09750e46125836d01d200648d988cb04a601e400384990a4a111c1ac839101de25d426587d7041e1ebc4078811045e2032292c25300f203a424d8009000e126421f840b01be0d5c280839b0b2d11b633f8e9f205e3862233c24b0f561ec43cd87a10f661e94288835f0cfe3a7a209c28f14a647c2196c49902c63f0c0d5822b09890ade2ae828f25050a7618c84450a8e030a121c19f049606ac09b89e1101904de0b181ab0496001c24c83590e861ebc33f8137118a1f6c40d413782c6258c393895106f2204a03cc079026e48cc99b413780f20064074849b001212641218137088210ec9138531053a46cc46580df073249ec36d429d81d205344fb4137848604dc21e89f7003203a40048163029e037c8d98270826f090c00c80e9093600240b18447026e053c06f827108be16ec2b390e0826f006403c80070486489c22384cd01ee03a424d816312be0544041826f006225ac14e8557026e159c15b879b10fa0cb440642b782c611b44f089cb0f250a7603c80190486001c26680e912be020c018896b088e126414e8573099213a44e8429d80f200641218007099a03a44af8083006225ac0b1815104de01ac913844701ee126c24c856d0a6616cc0f487cb05d6010c500833b07b6081404d86010c063e8c30b829d13c204ac3dd429d8f361f0c406898b2051090e03c8019244e110c1b6844500f244140748413087e126424d84450a62001c221835902c6053c0a680ef24d225d4265820f103616744064079a20a126c24c8a0f08be01e42228443087e03bc4ba897d099614c4107881b103a203449e881e80f31bfc00480e9141e0534233845f024a0adc0a780b901ee0064003849902c6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1cac026830901f6021424d8009225a0282030c4f7078e0182099cfeb0cd1018627b801900f201c407481eb056a089c21a800709321cac0268437030e126c055806902660cbc2d680608267001c03880e9003201e40f58435044e10dc0c382b509321cac02680ab00d213cc81f84f709360a9419d82e100c30e6c2c7404d886a10dc219849b0012001c030803105aa0cb414980db0aa60ec4026813311ad0e0e0b18309132907ae00c81eb086a10e421b849b0b2e1644004807901d201c42198187077e149c06d838300f2006424d8009225a0e6c0504527936a0cbc2d643bf803210d421c843701d201c40038feb07021a3c14984f7078e0e6c7e1806904ce00c21c1c16304ea092c003806902660efc4564133800e01a40b18275049604cc0268833109e0e0c417404d82c609d412585b3080221cc3e2804d145d0efe422887d112a08bc2d941eb801201e4074818300e2006420680070932058c2df85bb136a10cc21b8439086a0d6406d824b0a5213140f580910a4e0ecc27783c709c644b41df87488a4f03a400c80790b7e16ec21c8009136a036c2934529803201e407485bf0b7600244da843901b613a4293d12d1eb5138e6098c191812305c601864f180d061e1258339045208ac0c340e9849603a226cc5c70b92245a074c019086a03a2244c51512fd0e0624d92c481d30e0400c807901d10c2e176830a870300642198007003210e401a8381093210dc265824f081a058c1ac820f101a209440d87430a2625cc67e8d270ca6346a1c0c163084a109c13a4319890e052a167c84510ca1fe444a87a911f623fc167820705fa14ec2e48fd68437002406d87e710e621f43cd81f581762822099c24b10f222441c188dc81d3002421c80db0872001c1258437081a12640b191f9099603a44f0880f0266249a050c4370872154c06d8f5a80e3006421a8071044a086c05082272136067a099c4011a1e342466f8cb50c9e33c2050c4990032028421b84c4814307a4038821b01420c6424c8019129e10dc26581a5087201542198253093614c402c846f094e004c02180790e7e25344a3883d058a13a4099887b0fce21e4443848503e904ce003849906ae0e040998ce11a0608fc68d43818f421f2492788c4826724bc09986250c5218c42f384890ff2219447188ad00ee121407c838089130d14244431989da136210dc4e312d60c6410d44e38032126427184370995138e0f48071000e016424c83570032083c409881709c610cc21b881b03a20d1468b44e380e2089427f44898912237210dc49902c606ac4b582a1098901c603c807103de022400c8435000e10e40188499086e0e442658841043611dc87581d088ef07cc565421b803210e421a800700620e444208499086e132c0b18b2503a2006421a8499086e001c21c80310722132c87541d1923225b2038c019086a001c21c8031086e01e41c8807103a211dc25d891909da022c26c41d1803210e421a800700620e444208499086e132c39581e90086074403c8b3b067a138c902821b02c61c4c0f344e38932132c420800700622c54044876b10c21e644058acb042a00fc4f68f3480e3006421a8499086e001c21c80310722132c03c83b3011613644058071097604b226cc49b02c649a453a85bf129e13c225dc86110da12bc40544779032202c276896c872310d421b849902c606ac4b584c506330cd44a6430b8936163c3aa859080db01c43fa877900da218a121c7eb0ee201b442e412d83a62b2a053c079001216242c381268137185430d8fa30e5e04b43e187d909121f4a03cc243014e01e404d89c505a3478c27b40a780f2029c538809b0032126c0038267048627140ab91e3065e164409d839b0ffe01a2121c45f014f01e404d8019093600240038499048603dc21a872b086610dc21c83f504ce0b4431780a7084e02b481f91910cb608a493184c50a6204dc37e42d1800e006404d807904ce015c1d140a7800e006404d807904ce029c168843923f210dc21982430936002424c812505c20ae414c89f085a3001c00c809b00f20e9413384330486002424d83f5086e10d424c872b02c615d48bc85950d0a14ac27782b904a613a41d1805905a23d9c3a2871903e630449438c0c85a3231447c89ab10fa23ec254874684cf10e413342a5834a13fa133c0ab015208a48fc40fb82c603ea121c0790936055c8f1830b0b2d01e604d808305a226cc03c413d84b2282443e822f115901e600c8433093610dc24c852b087210d409e917705a20c644cc809b01060dac1258243065a132c03c4243803210cc24d8437093214ac1258267087210d409e917705a20c644cc80070e56026c040824302c615d419a827b054a06ac25383910172053409d82bb137e288c3a3896313ea08fc0f143918032026c16883191332020c2dd8f5a84cf006421c813d0136020c21a91770cb60e8209ec1e9003210cc24d8437093211dc29582d10136020c09e824b07220bbc2c683a4827b0064219849b086e126423b852b05a20c644cc8435000e1cac21c824302c615d409e825304ce1ddc3ca883310a6211442787bd105e0a042888f6704b61c2209ec6850279099e24d84990a56099a23bc2d10136020c4d942d18136020c04084f684ff096c8c442678b6627d4422409b8136089e21c80188137006404d822704fe) (ReplayFast.packedGroup 6 0x1bde1578fdc8ddb00fc97846d9807e4a62361c18913f11b0663481f31cad1afe56181f3163d1a160ee81d917691a060eb803b0c8e178c7f64667851e03aa32dc485077118a610e8f108323179c30b9261032203b2097c12f201a18a40c88fe48ca74a6c84c91e48c9f49641e3904508c118c6066849713251896268861b83b2175a30ad2791fe5180624c80cd00150116022868a8bcb2f4463291490ca1178605a912c8bb3103c86e45cb8286171e20880ca8b7f0cf4733451980323eb2179c37722b9064e28c82f30506064a28bc5c70b92145a2dec1d722c100a601180290f36002a02cc059208116de1578c708b670e4c0078359019a0c82245c03f03e6122a2d6c03b0bbd169e10383af13b6452a2d1d241019b03348b7459f8a3638e2066c51b019a4cca2cbc04100762e9a2cac34121c5164e2c98595144a145451645958a2614445134593941a282c2878a028b230e14991458f853e47fa2c6cd53016202d46cf458984b6400a258c0010df607160e281bd2421033625884a30942033428d867f1a46349c692866309a24e0c66780b51a4211d469492af091234aa2c3c51b19e9161628d8ebc8acb146c63c45618a36389a2aec51b1d1914a628d8ddc896312c406685278a36344a015c02b0b2505ae11f816a8a3f0c4489744e396e2075c627448f86be0dfa0b5c18f02d5122628385b6859b00ec4c642638502098a012c2cd004911d61a086c2863309842b042d386320b4a22ec47f0b4d0f26142871e877f01043334381878a1a0218cc0b926ad04ce1fc8132835b0b640d6430b88fa26a216ac4d10bc90b161e889fc85770c1418c42b58a16147a068c31101a1089e05887b8840f004438e41eb893e4d1a07ac0b50b090316268901e80f302c406e407583d2088c83a402d805a4dd2039c0750d82182c208807302820314364834100063c9c35f8f552536006c01d8b810eee05a203ac2390d82104430580730282032c07a807900ea33ca07ac6c10c16104403981410196093c3648341000608e407a803f2396303207ac6c100f310447938365019a00141b8871c80e710443608f2720e601cc07a86c90682000c03c81eb00e501e60098079011e44540454079819a001403c41eb819a001438e40f58d823c9c51c4079807e00ec03c40738d823c9c51c80730d920d040018239007e30340ff808e80e701cc3608f27082208e46798365040e01d612c8d0280e71b0479392db07661b241a0800308221b0479381eb06ca03d478b860b00e601d4062801b02e503d636084111e4e0d94103825906e2004c06680f4840f3c5c30580c7003605d20f5c3b30d920d04001914b00762e0a07ac0051816023c045821f0e3a02ba03cc71d16c501c60f090b8809b0c5418780da8033058c24c800709360064206804d086610dc21c84350a6201c41d9807903de498c07a8a0709de13b410182991382315c148855303a20f248fc884116a62c9459891411681076e24c819f03ab13b426241d38026005c00d86e3065a1d9203cc04d0936006421b8499086614ac2d1853100f20a6412340e781421e3c3d087a913121ed407387a2825b015c1d840a785020a3c44e40798a36006421b8499086a132c21c80790012029c27f912d025a0e044db412d86720ccc00c843702c6181c7f58270814f006421b84990936013421985310a5610e403c800902c613cc96e85bf0b0e3a2421880db052209c2038c04d0936006421b8499086614ac2d1853100e2001c21c8079025a029c03581d303aa47e481f84f483ab074c00c807900e2013421b8499093610cc298852b0b4604b414c8229067616fc27b41d38032013421b8499093610cc298852b0b46029c035810c814f006403c8071009a10dc24c849b086614c429585990b4604b421a8439014e315c123418780820ab44ae8f32814f08dc00384990e56103405391f90532067a053c36b02c606ac053808f03de474c53d81d1030e2d3c7408f931c91061e0b181ab06d6061c4038839108a29dc23a89fe830f0dac0b181d91c6e2c547088e2b03b607541bb87ef11821e8424784850bb1029e0b181ab207e029c0e88c9b03b23142096c43506d6001c24c872b087210dc0b1808b00620bac0d58841021a01b40538acd03b22afa086cf15048d03a651b81d703b22dd2053c163100e20e409681d314e502860ad815f0f1d013602680a1014e0cbc18540a78b5a0284026849b0b1e47042c840a1809a03a403880790032103400480070932058c2dd899b086e02840868335053e0a6406d843508661cac09d80a72236086c7ad843109d213bc1e484c50e92138c49f8a80821b00642dd8437014203a44cd85bf009a01c403c849b001212642198439086a036c196824b030e004c0cf833b098a0b1417684e909d6165426c8f5b08ba04340998d0d19d6335c69e8927200504ce244897f0a1e2212086c8450ff222543d4886505fa081c08640a18b7e013416f82bb01d21d542dd899b003201e424d800901420a7c06d843307ea146c21840a1803203a400382b9045210d419684390061013607480790032126c004849902c607ac113804d0b7e16ec2c6899b024610cc21b843501b60aec1fa8187066a3d6c030c1a909d21312026c1eb01d2006421b806106120134149813313690136030801900f201c407481eb056a089c21a80070932)) (q (ReplayFast.packedGroup 6 0x1404126870910be22fc45588b1060611f41e086ad0ea63e942dc85370a72223445c8311052e09ca000c115008e107c32b905303c20cf419f807d0a363774763806f0002445404080531d1a0ac404a809d11621d643f680c1001602cc6c3400180de078408a841f0cae0cf419f851b1d8e414c6ee81ef00023a34158808b02820d843328623247a042a04ac65720a60932037c1e1022a011c20f833d067e146c8298ddd00fa31e4964806f0886447404a87630286361c05980dc812b011c08a807d2592078419e851b067e31e420f905300de44741f58ddd0cae3b1c74682b10886051404e833d067e093c05f80e11b0d01be04a8115083e414c88e807d2592078419e851b067e31e459b844501f2051400b88c300de1fc20a2c79100de1e9a04ac07d2592011c08a841f03c20cf428d833f18f2414c88e807d166e195c7638ddd07d603e404a81451d1a0ac40bc4145867a0d0419f814500de050c20c88c311de1b5429a837d094e12a48e988ea81f3146c19e81e1067e04540238c7907d6107c8298ddd06821dd43bd876308fa050c20c86d50d720c2a03ec51b00fa045420f865720a6078419e833f1bba3b1c07c8443133a3a34158809d08ca093c63c911d126a361c0a180bf0f2103e619e833f03c20454023841f0cae3b1c8298ddd1d1a0ac412688b080fb004c0238115083e414c19e833f00fa239c46483cd06fe1a9c35a83bb0cb601ac88e87fc80fb011c08a841f06d20cf419f81e10cae3b1c8298ddd00fa13ac74682b1013a093c49a8d8704ba483c762409d83de0004249867280fb011c08a8369067a0cfc0f0841f0cae3b1c8298ddd00fa07bc92c8449077e16bc278407d808e045420f90530026078419e833f06d2377404e89c50122195c76381ef0002124c63c841500b2015c76083a508920ee447587f700fa210c3e885fd09be03e439c43b9867a123c23e8341067e23343f883cf0cb6050c82c409d867a0cfc30d8a430a2a11f41dc86b70d7a1aa430484d7119a0274035911d0b09186e19e87750ef6123e1e6848f0615161619e833f1486145423e806f07721fc4247c6b70d52123a28ac33d06820cfc47388c311d61dec1bf86a70d5e1b44304809d00d644743fb81450286106226bc3cd091d11961d88ff10166431a20fc58503c3146c0f043eb8f06239c03787fc85b3145469341e1822a1d9c32b9053075e0784126833f03d220dc151c2c11a5507861d7833f14ad05760008341067e124c8b29185055e37ac22f8ee48273101c28283ee822b146c19f8115067a344a098c08300610456023839b0a360ebc3b3811508060e4c220865507de14142d283c701520cfc5c48d2715be303c049877e822b100c3aa83f0808f011c3a240fd85b2119407e925324ae04c2065c3af016a1b92023c435086604e408a843708720ebc0ae841f008e032c19f8a57067e210c404883b10a21e5c1e6828d095e006c30e4139822a0d0419f81392176348209cc3af074e011c1a0833f086e146c76f81e11c6904561a0833f022a04e428d8e34827310dc09c83af074e011c0ae851b03c30d0419f849317ca3b740f0878909f243ac26b883b095e21420aec437008e465a09cc341067e146c76f4115883e10e421b8755008e0cfc1d7839b06a20fd48cb84970e56003c12580cb14ae202441d87971062006c3a140cb867e43ac3c48d22808f1de406582a3083e0fac2198047075e0e6c21a8351086e10e43aa85a507ea125c395800f0496045419f81e914ae164c41d87690f2e005c5a24047886610d406582a3083e1de419f835502ba0d4c912801108b6128c08a8437027216940f48a5710aa211c3b488510a1e011c5f543eb8ef2032c15183eb0942108437f43eb8546032c21983a507d6237c003849c8a9f153c5f781d71c85153e0ee875c8547146c19f83411c6a146c19f83411dbe1de4772818306820cfc15182af1d3112e62d18f5e8197146c06542a38002124c30d40cb867a0cfc1a08ebd0196108c6c34179849a1fb2065c51b067e0cf4065834108423af2065c33d067e032c28d8ec481971de419e833f0196146c76340cb8172032c28d843104561de419e833f086a10dc27f84b902f2058c24e85051d863a3412e854e82f302e419e833f1cca09840bc849d04ea1d5a0bcc33f067a3b0428285a51d8609d42cd88a081970cf419f840d0a36032c2d78e8d055e0a8a065c33f067a146c76080b90862060c3bc840d09e20f1c63c80cb1cca13cc0bc878f1c4d032e28d910904c2194430780cb0282050c6ee914d016a116c0918127076213cc09a830905791dfe3c3877e8f2b058c0d5478f8002124c831464383b2190a362c1f30d891e263c4891311a212b441347898f12205425488228f1312bc25588cc8f0f1e1c28787888ef3146c3a38767867e0d046904755800a03341ac4747803244b406692fc8b0b0cf41a0833f0b091d1619e833f0a4d0d4621a835087f7260c0579115066643f2024c44907f5011e3a28047009220fa3a2c7cd00961efa399d1a324fa036a2a7c33d067e132c0c1854f1c4d15be4f990990add1cbe93d91c6878729a44fc86c3031e39a21c2c3c3070a0daa396c4d31f351c9e7cd86f1036a1cca38fc3b107411c7673d8ea71bea176c77d471989a2134c77e46ff8dfe475a384d2f905660abc6e746ff8796170c27a833309fd) (ReplayFast.packedGroup 6 0xa6c12d84511b5d01664e482f70f550136079800901c203e40a280f30012016406d815706660cc421a804d067e20a421b81a109e503e6079800900b2036c0ab833306620cbc21a804d067e02e40578019049a126c003849902c63f140d48031094e02ac123813b008603e421984370a62118426285a913d225343f081e308f225fc099893301fa1f4a02cc435009a03cc19f8019049a126c003849901f2109c2148433086e13cc02c833905220a4c29890df005e220a02cc145003211841d184370866126421a80070e56093c20680f30766093424d816304e20cbc19981a100b2437c0c182470a62050c3a482c186ce05d20d0c0f3000e12640b18031034e132c27f404d81e600240b18f15009a055c06e80db085209c205ec8af017a14ba0a3c1b9114a005c3b8410786fa0d6a079c10723c6126c0a980d30226155c004891d067a001c24c83bb007e0d341d1843f088603cc07783a706b237cc6f38985160d041e083833d028a02bc24d849902c613bc2768439088611142628551131e0b64169889d0db6226c44784a91bfd041e19e80af00320eec1dc835b06fa1f8c00080af05520064083835b069a0b04434882d08f6467c43792530dbe17b40d0814687730064126816310ba07cc1a682731166371c21c843f07710eee19e80af0032093462282af069a09cc4598439087e30ec1dcc8af07c222b21bfd0c513010df615781f318890d6e057801902c6373219ec49b0012046400080af055a0064126849b0932058c23088b3087210fc22288af115a22dc1f0833d12f61f1c366835b0a62144c64a8f011e3a39f219ec0af055a006412691e302a6044c45e80b906790d6e43a87e702062202086c1630e2604321a9c2ad0d6505161d28145069b002400c849b023211821a0c00902c601344d0433f803200248f180dd2346036a19ec45d11150b660b182d8861702bc15680af00320abc6ab427d84fa219a16cc607264d051600c83a5028a1182168c16313c22b8c56f89bd15b905764208aba828b006424d80090932051420283f3086e14c429582e70b5505164ce836b003203e40a282a3015e126c004800702c6092c0ae83f310d610f411781ed04ea181c2a8831304de0a4c01a90df10821d0a0f6c9971125057607c8153084200040b182750496006405784010fd221cc0f69147129105164ce836b015e00641268163114a22a40ae814306be22bc210814482bb02bc00c824d0012058c202870f028b09d4200888a815f0b441e380af0012126c0a2801908c20fcc8e7824d02ba10ec45288a9115e0d7c2028142815f02bc0f781450032118416c839b05a2023c21684f685a30b4405742d9815e479c168c16319e207cc6054297893213140038163006206ac0e88841166102be14b843702ba006412688b70002051414b801908c209340ae885d015e058c2108423079609d445e888b0a76376c2698f96856307640eb8bd2852f051414b80190936002408f8460852f0064126815d115e21740a2849b0012126445b829709de13ac230836f115222d41f9843b114a13141af84a91d350a5e00c824d02ba22bc42e8145015e126c004855105e2376c1b0865f0cca3c5c34c829708c20fcc201899d23da3a5445281d524523a8214bc1631cc6388c45783a106de22a41d38ea106be05cc89f88a5068e06247578e95166a0d3485b41d5893207520a2c0af0032093414b88b3056600641268297116605141d280af02c6370c160884b233e24342bc890f09de21a41e381f318690a5e00c824d015e0e94168829703de13bc45e85771176467c41a82b11b6207646eb42b18002134c78d429785a209cc1d280af003209340b1885d052e114472d81f3078e31b214bc2d10032093442e82b1115e09cc07f829702c6374c6e1841103e6352c3278c3485a30e94057801902c605142be857b0566370c16082d109de0f1c61a81f310de467c41642d18032246c8cf8856858300640ec809285630ac428d8296856300041d2840d076602bc2698f2a852f09cc0578019049a37441518e9908a222ca139c49b0012091690f83f683c322a4479857911e105e6003849911bd057616080ae828b006408341438496006412682a3022b11b443a410b800e12642d340f98936002408c842301c3035c06e40af8032344204ec379242645c2049c093055e0ab470340939d6e0acc6eb407d8002177a037c019097100063a280010a36027403784a306a61d9c21a824480df146c037809d01260004057801100fa0cfc2d28a5703d2211c42a82d9049620c2057c35506b6125c06689908127027419f83411dbe000471a81d9167e479c1d180931ef2128476e90690c823c8c0ae8e9881270cfc1a08edf1c6a076459f8c8717ca07a405480930ed102761a0833f013a101c690409d80020d0419f809d266e01f46f58edf1dc23a641a0833f0cc638d204ec341067e02742018ee0813b100c1a0833f1dbe3a6477293511c69025600280cd06ad01f6000919280df0e4c00780010c020d5a023c01925f9008e1148053004602ba000c001022a107c32b905303c20cf4023806f0e12093419e833f0fda217c45580770ac901be0238001022a107c82982d0808f000408a808f00d6000408a8047083e195c82981e100de02e4126833d06820cfc38488ab116211f420c86d50d720f02037c33d067e))) (q (q (ReplayFast.packedGroup 6 0x35406840d782c628a450a8aee81ab273c9008a0481a3034400c8163055e3402068c16319e1032605083070cd102be0b18795043a075415081a68143006419883350579022600c8d7b055e366a00ac015015e00644a1404d85ce094a00ac04d0032093424d8009002a022405085c10192034445a84e9011e1404214829d00f5034602680c909f20f1c27a40c9802a02842e080190112126c00480d100f60a7400c824d014213bc45480d1115e11f400a849b0112170403d888b009a01ac00480070a5e0bf4060814b0c6e1ae406484411149034600c824d014213bc45484eb116a0f3c00a8089111614dc026806b0012001c2a288b7050603442978485086a229493583bd0e49034600c80a109de10b483040a18112126c8e380148113005429b804d00d600641268009000e058c044831d064a035445b80d1234648dc45e852f0142121c42e8fa504021d3c3a98639057602e4137868f052a20440c881b881a3022400a8019049a126c2ac855101a213bc274885d041a22d2068c015093615642a885c10112013400c824d02c6034406b826f011e0a4c2758811042e22d2068c019049a22a400a849b0ab2154445780890a6e01340358009017209940a188a5020e034422180dc820f08140b1885d09ea082440884c1035103460268019049a13ac04088b504321dc2044c0150a6e00641268009000e041c45e91a30a8e22bc45b808901a214040dc8265021213bc27588a9116a0f3c8ba84a7095618a440841098a0202e400a8537009a01ac00c824d021222a40a188a5133a193a0a1c47d06be032482b841c82130f1c02640898032093400a8107117a151c45b91a3009a170400481090cd203740a1808f011213a436580ef102246541074143802a14dc0268019049a13bc27588a9011622d436583cf1022248425591728213002400c824d000e14bc00a8107117a151c45b91a3115e14dc026806b04f60a5414981b9017a2044084830110ba13bc27588a9116a0f3c3ef41098902052c31a86170db9041e00a8537009a01ac0578019049a126c004800702c616bc2e280a110ba080406a88b70aa248dc297815b090e0c147d2874f0ea63ed42f38639057602e4137827b052a0a4434181b910ea08f48f840d5802a152424d8009023e013400c80d388c24962050c5af1006013200ac04d0032005493e874d002a0c5405080b902a9028600c824d002a013404388a901021dc41e8806b0012001c050873d119624ac0dc82a1102222dc10a87c0814300641268015009a021c454808124fa22f403580091116260c8cd88a5014222bc2dc91270191028600c824d002a49f445e82ff0012001c06980a10371005600c824d002a22f41e58a8f009900560268a8f0012006412680070a5e01340358163020e0424445827501720aec31a86170c720c142e2815b061e263c0fc8271136a035419a82a1052220440dc88b710ea199c1e4900b002a20d43e3877100aa0792084c019049a14fc29d88af086e22da083c00900320934003852f060a121c026806b015e058c7d287530c720aec0a480b904ea222c05d8a9308721e7a081c43f12f903ce2e4823f04764d6a070c00902c6427c13a40d782c609d424d850106221544150826e814302e40578019049a058c2138429084610cc21b843508c205e445b88a5116614ec05080e101ae379c76d84511d9d03866f98ef508a23b8a06bc28106ee0dd42b940a184c639ac1bb8e76809b03cc00c824d000e002406b81b9009a02840a9852f01c2222c05d8145086a229424d8163086e040c42e8f1509de076c0e9855314522bba081c019049a035c0508145086622b421b8499086a001c395851b01e600240dc804d02a614bc070888b017622940578163020610c4229827304b60e6c6b68345114d040e45b849b0a6e154c27488b5041a050a070c0f300320934003800901ae06e4050804d02a614bc0b191a305b209d42a488bd10ba14dc45b8303090e0a3c7d2874f0866179c456855f135e143449980cf10e9035e050840d009a05141d980af00320c2c156810306b609647c6851b0545028602680f3028a02bc00c824d09360024003849902c6035c05080ff01c20f7c13983f308920e6c21d8357020e22bc29788a7017a229424083d3021236446a68d6d184629f426981f3030e4d940ab4109800203cc00c824d000e00240dc804d015e058c0848c1d1aae352401f84d308550426000801902c604246128d9b1e3a35ba084c00100820f4c00c816306ee17747a186750c3e042423881a11eb212542698d768343120420d92470dae0ca47f38a1e82af11c49234107801203cc06b804d0616016416c827d020702bc00c82ad020d038607f800901e6035c02680af0032093423080e101fa0b640ab827d017a0a8c0d0841112021fec0818106834302bc00c8352817b002400380bd0371055e0b1804d028a03cc00480d701fe038407e860705b2006423083a3049a0c2c42e8157075e02ac0f4824301d220d20abc007001206e429b849b0932058c09d8551116e13a42e088b504de08341488143114a10ec45685311411050e1ec84a922e904ee21e8567141222b207ec49b000e12641348555054211042b4856706b2067c12580f9826e086a070c01908c203fc00480f301ae0134057824d02c609d402c830b1166222c45782d30586) (ReplayFast.packedGroup 6 0x231c1ed88d90932001c1ab8469068a03f403a884881fb17140b0801902c6012c10882c917c22f0c5f185b104bd039e00b80610052126c0b180dd84ea11142a840bb80c200a400b8085893612640b184450996154413a86db0656207448288c7095e34e2030c01700520184042832f06620ccc189830d048e11140038499087e0d6400c80090936046427784e90a620f1c2d481e70932126c298861311ee095c3a440858032126c222807b052a19a2030c0170052006424d8163053e1114030826f00f5018624c81630666018200bc02902c6037400b80bb045206a404280e7061a0512073c0850192126c0148557054e058c00b80dd017608a40d481230306039c52f8059024e1b6c6d48d69185e00fc31240e780020214064849b0052155c1538163002e037405d82290352069c0918019000e45dc0988059024e1b6c6d78d69174200ec26983ec810b058c00b80dd017608a40d4802901fa042c13a8085078e039a093c163021609d402c8007093210f42b683590496049a073c22902c605642c0820301cd042e24d867a810b0cbc07e80bb02c6005c06e82290352069c0918029002a006424d849904ea02140ed84c5088e0c6c0a88eed021616ac7a8840a810b058c13a832f01fa02ec00b80dd045206a40918029000e126425f843d0ada0d6412484f3010a4b3402c81278436282450d88f5112a14fc47f40fd8176058c00b80dd045206a4091802906da00540048007093213bc241812702420e6c1ab8145065e0c4c07e805909d213141e3843d0ada25e41248a090e92086c47a8895035e286a0a2c0190936058c137807b0ad2170a05dc01701ba001c0188795065a15a400b80dd000e00c47e1833300320cdc15e81630c0e08ac1028795094e25ac05780290b8602ec931814a8177001c01880090176035c0aa8147000e00c406b89e7058e1cc446a85d5118d02ee4f3885b111e1e74445876f11360f6c14382f5058e3e8200bc0dd0052006424d800706620a8414980a1053215542e186db017613b40a280310c66129c0a5801701ae2cd45b082af1115005e0aa8153111e1e7400b876e82a7279c0a987ab0eb61ec43cf820b02ad054e24d855502a6005c10588c7119e22940abc2c705f5054e3c08761017e36120a5c007006221cc43b879b0eda005c06b414581ba00a4150829300320cc424d85550b861b6c19c8145034a02b404180591985051652580bb80520a8406e8293066212642628633138202ea091c0090052126c1fb845b002903761e380dc823f20743d5801b118d03b624d8009023d037600380350052126c24c8123108203b427782d909da155c26480d7028a0372076c001000e00d409188410052006424c816301da052c265815300b22bc457d8aef1e3a2aea0a9c49b24f6155c2b680d7049628f20a5c0ed000e00d4091884100520db424c816301ba054c0a580d7101e1494447843d06b229ca0a9c841000e00d40b189eb15de158c55d40ed81da001c01a81231082058c014849b04ea13a42a885690ace092c3a1820f1019052e24d855724f60162076c007006a048c420849909920374076802906da006424d8009087a13cc1f9927b12b203f406b8144824700a41b68015003200240b186e3015a40fc19983370c0e0af40ac84f3024e170c22d80fc8177006424d807b09e500a600c849b000e12640b183c7005210dc21c8433099600d409186e3015a40fc1998337044a181c93181d102b20af4492853101ba16a408480bb11ed048e1e38029000e10e401a8499086e132c395884101da13b406e84bb02c600640918ac116522c8401f9376824700040b186bf03e6040455d40dd8032058c5658b2501ba2cc2076c841000e00d424c84cb0032058c14b81d115962c9406ecb550dee2bd2014c4390051026e26e88da8053052c219843700520f1c24c80070e5600540048153065a004c0cf803103b6129c26282670136297c0ac832f048e0374317839b129a01a206ec499093614c400a8009022225e402b83f508621d241ae80d5124a223c44880a707a6187204dc0010032126421b8153065a067c26284e9000e0f1c01882670086068c25381db002610cc014872b093600240b180e7054e055c19782470a6216a404d91c112f20fd410d82cf1412258c7b3929d007e30144fa409b886610dc00a80f70012048c1cd846f01ba026c05380ec82af00540048007067646ec16f8123073601a2073c0150012048418d80e682a7052c1e38007002a0064004833106720cd405081590b86049c090813f02a602b41c8839b00c905564308799002e1daa0a9cf15067206944d6414b886610dc0148183078e1264003872b081a0ecc00a8019093600240b18421084a154c39784ef09d213140d5819f00620cd4050829904ce0484298805500ae16a43a4821b08da2a0416084dd0b421fcc0fa88d68053060c1e38499000e1cac20683b3002a006424d800902c6093c16c91bf04ea181c2a480c90526049c0908537034e06a400984a7084a10cc21c8421073600c44bc903d0a563eac3a482c108da21dc014888510f20f4c14786aa829324943828966828b223c40784ad1135050e00089d30032058c592928b16a902ee00d825501761fba084c9cd0f39035e0b18a2901ae2c7a083c04d048d039e09a833a81bb1ea409980e681a3058c4f08811101e)) (q (ReplayFast.packedGroup 6 0x25c3ec8faf0cfa2212030c015002e10d42218227004a02e421d80790012466c149802d029e26d429b849b0aa213a401480070932058c05e8061073604740318087072e06a41119263012e1384298899f10f9021e21d84430f2a25ac04384a710e21ea205eca7b0876110c00a8163021e04441d19233012e23e445688650f52211410682f505923f5c92e84a712a5025e21d84430032126c24c8163010e004c1cb81a9066e498c29885a902660522043c43b0886006424d84990f2a3f0c253833724c614c42d4813303c501d653d890511f62444485878507ba240a012c0170012466c21d802500d70a44083404b80320b6c15e4025886a002400b919b002a110c1138079029e00a44ce843b01ee006424d849902c614c401280a1021e0af448a82dd05c2154427484c711ee27841c986130df900a624d816309de3c542a88270804b126421d849b0a62005c00a8435088601e4004919b044e006401484e90aa2232c19a85a9004a012c032c13312fe144447d404b8936154424c853100ca00bc02583ff10cd019624d8551093214c445782f11a85012e0b1804b1cc207cc639404b80320abc6a2402f80323ae41578f0e804b21fc43a887d10b216d4444888702660bd423580248053126421d849b0a62110c00a8017086a089c4ce80b914f6131c014802f0c26216443e816312c63d9c0c5870a805f058c1c989e080532044410879310162034106815f050e0bd4163920c802f126c0b18017086a00a413a80c90a6e11042a88443087613bc18984e90cd229ec13d8293052200bc4088825103620843c9880b101a08340af82f5058e3f544d7402f809600a40b182750936005c21a80c9088215441898669066a006424c843b052214c42d48009000e110c2748293098e13bc29b801513c2004c0178483024209f405e813f036601542c98148809700a40b182750936005c21a80c9088215441898669066a006424c843b052214c42d48007088613a414984c704f6267400a80f7009609541c9802f1412120c45687f90f5212d447a404b8932126c298881b02663302014c017086a126c01484410aa900a60148017086a005400c8009000e12640b1804b03060194221899d08821b6c2e184e924fa0ccc18684c700b2048412a812901fe0f1c01782c30a3a44a40d7840f137235840ec8d9c80cb005c220804b0052005c21a816300ca267403580bb22b20e3418c845501ad01ae0b18d751ad201ac0c583971b490196032804b030600a400b83710766001c0b18443133a0e5c1c6802f0586021c03a8f991b31021e01481630586012c00b843505ee3eec041818b259a13f2032c04b113a0a342e48029002e10d400a80f7003201943ce815f0876267444a806b05ee49f4451808711160be404b88990736044453f87c5059604bc49b40978afa0f847814087802a006424d8499023a043c49d88e880d7058c6ba8d6903122be2032c443002d012e00b843500ca203c22080970db6039c4518029113a058c221899d00961e7417b815f014e05640358083010e1dbc42d820b060603f40098397071a0b0c7dd855b01e621cc11882990ce2148478b889b1ec645aa07ec20b0f2a1d04253889b07ba45d204bc0190096170a032c029002e10d400c809724fa019407e80e780ea039a07ec99d0886058c05f8793017645641c681aa8177058c4b782c2812f00a400b8435012e02ec277806501ce110c02c40e78032058c6ba8daf09a603060008f9a8177000400c81630a461104436853d1aea1cb46d740978052005c21a80190882110c17b80750db614f42e1804b104901d61e384528097058c1988333009500a600b84350032126c0b1889700522424277844110ce110c2aa807b0f5613a493e83310666272403a804b103901d624c8163030605c404b84c71ae5019622086da80c3005400c800902c604944a280a1066e012e0d38397035100a624d8017086a16bc2ab889702c6110436d8d0f139e33fa00bc01501ee00a400b806101760a7c36580e700ca03f44ad810b00961e0448488d910920f5c2e283a3023a045c3fd87d513621baa025c95b0936155c14f86cb06da00240b180751146238446a878b10ae0f4c02580c107ee270a060c01501ee047408b88050fba12040608a4d0dd501d64ad849b0aae0a7c365801502c601d429f83a3022e13844bb8bc680eb11fc2e2801501ee223c448883307a61bac03a87c481fb03f4085c0e7002e02ec14f86cb00c200a4222843f0db60e6c4be832b118e1e04484890511ea21fc48083db02c217144d7846308f2457a07ec065002e02ec00a895500eb045c1d14065802e02ec14f86cb000e042c07e807500c9042e073801701760a7c36580610052126c00480070932111408c843f0db60e6c1ac897d0656240429888c70f02242445788f514da0f6c38840fd80c2126c01480e70aae005c05d829f0d960db4004800709320d5c07e812307f20fcc0858469028a04c43b9876f07a60d1429f82ff154219e20a2c1630586228c46a81af068a3a5412c8d8e8263051444582ff0261051617c813187ae058423484450db619e2085c0610052039c00b889102162382091c01700c2048c21f88fe8247039c00b8123087e2252091c0fd0052039c00b810b8a7e0caa07ec061093600a40738557002e02ec14f86cb112e242445781f10f02) (ReplayFast.packedGroup 6 0x1e424d800902c60114035c0c904ea04842a8813f06260cd41374045802a01e400c849b00b21554034813f022e0cbc174804480d3126c2aa824b002a0024090839923b61b6a022c0450b861b6a030c01902c62aa45618abf15a22b0456581d70076062c26982af0bad013600b80a9222a023a022c0191b5e36146b48ba1055e075c41a403395662c5459d81d7033500960128061008a00642e1806b002a126c24c816300660cd4173804d029a09bc13485310b49013601982e7066e006400b919f00c2011401285c300d614dc034849b0932058c0ac8203085213d42aa81130b4a13fc28685310876132c03a8013029101160128017002a025c022804d087202f40a680cf868213da05ec0170936154c00a90531eb5013602280250db602f424d849901a2033c2988019009a16aa067c019019e0e62068c01900aa169205ec045001210cc05e843f01bd02f6022802508661b6c00b836f003240dc24d855302c602f421d8063015e21ac06a8e631c2a08fc74340c3802e0dbc00c81630586398c74582af115d02f600b836f07f20064004843b080a10fc06f8063100236147548ebb0ab61b1a057c1631b3239dc12c8ea080c7005c1b781ed1a51011604b806100d2009400b80150032126c0038163017a0cd41498295052202bc2d483f90866154413a80b9029a0d04204843b080a00d40318841008902f624d816304e219a406c8550815f006424d8499066a0a4429885a880d70064004806b0029025e00c8009002a0184035c069207a0482034c01912c9018600c832f0b55015624d8499087e29e2019c0190b55009600c80250b5500b600b836b01ae07b45794025804a0a8400a800902c60bb41708121088210dc22285670ada3954465819f0f2a0342012c0190b49005e00c802d0b4a009400b800902c610dc2b38e54805b00cc01680250542005c00a800902c61cfc21b822700f2037c93488cb0a8e15a487584f280670154019802d004a0a8400b801501ee002421b843d06da01e406f80ed119615a42b3819f0f2a04dc12588770f3620bc44387c310fa2034145801b05ae11ac806405580aa10dc0124055806600b401282a1002e005400c849b0012001c24c836d00f2037c08781111196151c1fb85370ad210f42b3835900aa067c09b82490b521e5443f887710ea221c440887d101a22244ea82a907c2413a02ac0070066009400a8017005a01e4088843d0542002406f88cb0ace15a424d83f7021e089c1b68163066e04d417482e50e2602ac01881370ef900ce2208024805b1114012c025005a10e41b68032805b00b4030822d004a001c0348035054a005c0348007004a00d40168061045a02e400a80190936002424c81630352076c2538055029e0534274833b00d6037c219804d0a62169404180878266019443e408382c61a1c60b81f319f901ae24d91bf0aa224aa02ac061002e001c0128069006a076c0c1862d0766005424d8009093201e406d840d0e5610cc2148423049e26d448a832f0242091c298813f00aa1d243be82c108d901a6030802d004a005c00a8009207e020c82d822701b610cc211807500d601a203ac2930659018601280170172006424d80070932058c0308439086600c403a81ab015e0cb42538c57066a028429885a907221df403281e280eb000400b806108520064211802d09d2009400384390062109c21984990e56103405c83b302c6132c42084ed00d2013403a83c3012e021c58891371639025e0b18b251682248c0a18f8c810f00040b189d3003229cc0c588cf11aa2ca4593853b228d01d642084990996001c0188813104a1e4c3b2880b10561ca44ef866707b6082c181861924ba17a404f804303be24a440340698932132c24d80c280c300b40128017002a126c004849906da00cc03c80df09d2154449588cb0996292a022c4990996126c2a8836d0032058c0228b2516aa2cc45a08b5316920abc4d2404582c612ec35f8045157e07cc58540458932132c1b6801902c60114539818b13b22292022c81d104a1e4c406882b047e14e42094033804a005c1d9849b0012001c24c816301de046421f810312ea0d6429884cb041e209440d880d12c63d9c23685130e8625440228d1a805b009424d8009000e1264262806103a201a4019802d023210fc08183590a62083c40d880d12a2258a016c07500d2009400b83b3002a089c03c8141005901d60008025000e0184034803303a212642628017003210e4214829710822d54491914680d3005c00c800900ea01a421c84290e6501a603a80170032002403491d924fa038a034c025003201d42778061002e005424d8009000e155413583c7010e00d486f807901520cdc11282bd00d20e6c02b812480d3005400383a3022201a2043c499098a126c004800701de046421f810306b214c41078613101901d68d58017010e03bc03a4087802e00940308063093213140cf80758dc613ca031c33901e2437a030c499004a131400b80190012001c0b181ab01de00c40cf89c10526036c06f842924fa13ca016c499098a0064003816300620a5c3ca81d110822c945aa8acb08ee134c15785fe80530ccc19b82bc804b10d400b80b9002a03dc24d8009000e110c21d919b044e01e40a78029004a0a4c4da802d0a6e15444f384e900c21ec447d807507360474088806314fe)))) (q (q (q (ReplayFast.packedGroup 6 0x5c00a800702c600341508033008a00b425f8029034e06a4261838f009645dc4ab8437087a15b404c8569044e004c7b283b1122a026c54089a71e11012e022800d005a12fc1c1804a80b304741d2404b802e13d2014c019005100b60228033001a0a840128017002a001c24c806106d600d421b843d00260d6402c804b00f2023c064802d0ace15a47b280f88097001c01a83090096017a02cc007006a005400c810f023a24ec02f402d8012003421b80450542245406f843d0026001c0308035002e0dac0b18a5f00b200b4420811f021202b4161821f042626ea030c44100190116019800d0542009400b8437008a110421e801300c2239446585670ad2092c0cf879500bd0186022800d086e00cc012806080bf126c24c81630a66017c0348cfd031233aa030c0070882005c1b7801900c213dc27a927d097e159c2b4803500cb083c0344061800e10f4220849906b20a8400b8163259a02044b08031034e210402f824b0ada0b4202fc49b093214cc5734045801a10dc00a80790542011433480590066005c00c8441087a004c02f85c309ee13c409391d2808b00540048121008a005c045800d000e1264220843d06b204b41d0404586660054006843700f2005c003804506260c5c02c844109ea12fc86f803500da057202fc0070882126421e83590032159c09d8dad055e360a022c333002a003421b8079002e011418784f1001a12fc24d80070aae016422090df006a21040164045802e13da019c00d087a143400680250032004c1258033110e0114699859b1a5d0116286824b004a221c43e83fd008a166c685850d049621f41fe805f008b00640038499008a347a02fc00120ce000400c8cef1e9a337a019c00d0026001c01284990066017c0228ce080bf001c24c823f1a06011622083588067143400c866b002e0ff447e80331292134c30a4033803233bc269806508923db2009c49b001210dc1f9400d804a126c003849902c6011402f8311001a032413a826f05260a442968013010e10cc21d80888027126424d852d0a6e00640b18d0d19fa351467582af116e1e7c40881890e09003602f8045004a005424d8499029a01ec132800d0a56041c043801902c6343467e80011a8a3c7460b400d808a017c00a80d900f6099429b8017029a02e401284d907f210ec041824b24c604347d592270a1a102427a83a1074e00cc009800d033e129c03a82b70f561e943d087b300c21e3203ac4d9002e23b43ec8905119e245c030c47d08e61a22019c717046e0064003816300ea0bac81f8ff91082018401984bb0d7e07cc2ce89d91069020e02f807b04ca14dc00a8045002e03641b7814d0622009424d80070932058c2968467012e1c4c07d822124ca00c442081d10e86020a04bc01700be011406c836f004a126424d852d08ce00540a680b9000e13d404b803500d240fc145857101d61d0c30c887b10b21db42f482c4812f005c02f804501b20dbc0128499093614b4233807b04ca14dc00a814d01720c4407b800702c601d4248822b0a42004c01884a70156010c09a808308da0a1c3e780eb0c4e04aa041c01710d621ec4428877051e0f34355407b802a01140a68017003249f4067405f808a009400b80150032002402f80b9029a037c20684330852109c0bc927d0682126424d852b0496021c4a08d2719d6343468d8d4304fe020a02fc0250032126c24c8065089201ec296805f0aaa09a4210840d010e35144938d0d1fc234c202fc07b008a01948d88025003249f404b843300bd025e24c849b0a5a005c1b786db073210ec233802700c602fc4578905120e21fc288802e80f701140328015022246c401280170032126c12582530a1a102420283f9086647b4134927d0db6030c03d809705363dcc6c740978186006405d8259115e241c48485791d7501ee3ce889d113e228c44587c5014e1962032c0170749011600b83a5004a126c00384990892011421988df086a14ac125808700ca093c00b836b081a006424c81631a4e33f46a28ceb1a1a346c8c484d3055e3f8469b83231a62132c60b84230d1e023a032c001008a10cc0128499093614ac12580870012058c06d8cfd19820404686405f8936154c24c852b0496006402f80d5113a227c44588a310e614442bc8d4480bf126424d852b0032058c67e8cf11a020abc4994045802a126c03c804500be01642aa80650936155400a80190012476c090807b00d70cbc09f405f802a126c004816300d501160128045002a01e424d8009000e12640b1805f019209d430381210aa237dc09a831308760cec1498089899600d44f080698496005c1b7880d13ba11b202fc01500f2126c00480590aaa017c09091db00cb1b6c661405f8936155402c8025008a005403c801706de006424c8117026a017c21d807b0662091c296806501120452032c01702c607b42008cb4804f005c1b7802680bf126c2aa8059002a01e400b836f004a006436d8d991b5e361421d82af03c222941af88ae808b005403c80170936002424c852b07e6092c022805f00b2155403480650db6368450d8dab229627ec43e40658496005c00c83cb0742452c0478057043601b494e8cb080bf126424d852b0496002400b801502c6032413a86070242154409a831306760e8402f805701163c54036877d00ca4a7462a4045802a) (ReplayFast.packedGroup 6 0x1047e486450cca19d40e981d503e2062c0d941f198de2dcc156923b03ae079611a8171038d078e6378109193d0756036804124fe1b247e486650ca20754855824f1f5210347e781e183a214620eac1d300823f243328651032e07cc0c582d503aa4d9475641d59d5e2fdc15681d7038d074e0e98041019e46042688c7101c6328a0e9c06d008249fc06781d324fe1b247e4866503e60b540ea80e307fa4e1c75a41d59d664d9478441d38a3201047e486650ca211340e8c1f305aa44fc797406d8a3601b20d9c0411f9219140748168833f07cc16a406f98f23afc3628ec080db074c0cf81b303aa010403680cd003207440978fc903b21944773913f036e01f2036c04100f6146428181f100da074400c823900de078a036d2d100d907560e9819f14ae07820dcc46d046506ce0e981b3037206ac07d8ee683a70754067819f03a6141c06c8519019a00640f281d1008201b60368003047e113474641d183a22cb20f6ceeb03b2080a0e9c1d5019e067c0f88041041607b410681d3047e460c03681d0841b4b44746420b808207b40fa81d3040b00441d7914b0746128491f41f59d3a07640f341ed800611320f2ceeb168a0764020812e83ab033c253819f03ea141c06c851903aa07b40f1c1d31d1907560ea8a57025e03dc10181e503c628ca101cc8d03423baa0fac0cf14ae07c4682901704b634a20f8cef11d3e162477541eda66a4caa0f3ce9d034231aa0f2cc7903423b020f1c3fd245a1b2434d871b07ca0d2c8ae8517089e112c1d483ab154641fa043c23f010d07860ea85951a45077e268807c83b7075c07641d581ee165a09ac4d10269074e07d8ec083a303ec5a141b981f6322a0d9ce9b035631aa0d8c239003106be7528bcf001231b20d5c18b024d06a601e8f7c82730d4409c41a7808201f20d2cea7165e062432141a389a2076407e41a189a203f20cfc51b0e8e34820cdc1d90c7d06460868664830f103c1bf417980d219920b3c58f036103860708dec82c719fc075416184ba020a016c23f0059057e11f815d80d24b0a0adc23f01d5055e057864701523d243904155845e2a1c542858a822b097408a415383b203aa0a8c4a30201053e78b8f270b7605d40b9824f03de3ea45fa84f6829705ac0a4c647015d051e0ec8145815e050e2f19164827f01a40b3413d8bc602ba09dcf41014d04de001869a826b029c7aa9168800300043934133800228fa003c007097104c600085ac825f00048b0412d80021732095c0010e39049e000848a824700049754121800216f208fc00125f5047600084ce823300041664117800e297208ac001210d0176003805c82270004792411180024a32087c0071f09043600084a4821700048c341098002176a083c0011e75040e0008c048203001c80c40ff8002094207ec00124b503ee000898681f3000478e40f380024c82077c0011fed03b600090e281d7000479a40e7800237f2071c001255503860008f3681bb000491540db800248ba06cc0072145035e003905c81a300048db40cf800e4082064c0070d61030e00085d0817f000433040bd80023d0a05dc0011f0d02be00086fa815300047ab40a780021bc2050c0011e3d026e0008494812f000437940038002000a045c001207102260038fd2810f000431e4085800e3d7a005c0070015020e0008f4a810300047b0407b800e127203cc1d903e60b547ba90b880eb103c2a6406d80020eb2034c0010bb9018e003806280cb00047a9406395fe3fc45d34061847e335a02fc1890065016688e80da803f037c0c1801e80af0004157803f25190156207856e809b0004985404b881e41c2022c001020100ce000864a80630ddc845402f800e408a016c00122b500a60009146804f0004873851b1b6a14346dc83751b7618ac9524025880a1c3a00cc0071fe1005e21e91b2802b10fc21d80308027100c1d8400d97022e345c28b8315c22e42004c1d7063d001e006802d01de00bc00b802906de004c00680150032126c0048007093211142aa8033004e49ec2e18119087e110c02a8025065e0c344be8359134e04841d0846d027e48cc02b81ed0e9201b412d8456804f00a4017800d088a1b6c012c029093600bc00684450aaa00940b1843f088601544be8087004e018c74382591d7100ce014849b005e003422285550026009400c8009000e1264086843f023214b42218087079602141ac86db0706030c031813d1d7100be014800d0936058c01780dd005a03bc006402f801a0a540168163062603bc137402d801a10fc00684430052126c0068025093211144ba84cb0a560192014c4390019004e0068439001a110c00684450026003400b8015093600240b180290aaa154414a831304de0534822873702421be409a80ef009900a600b8015005a00a40a8808e805300b41878317005100b6006802d00520a5446580e080531b6c014402d8032170a014c025002a412c0148013001a126c24c802d115e241421f852b11ea143c017402d802a412c195800c8053005c1b788f1120e234c44f891706be14f40574013802e005402c80170936004c01480c90aaa00b4050800d01161b2c042402d802e006493e91db0ebe023a014c0130052028400b800d004a005424d849920960534822898f0e6e1c5c2a886cb0a5a13ac26480ef00c9004e222800d804a)) (q (ReplayFast.packedGroup 6 0xe40388e17003a2c34007891f24b2146422480751c45007600680711c2e00e40b785cf24fe02fc32885d90bde388c28380d91c3a27bc1bc836322e200741d981ef237901c601c80711ca238720f2c981033f3dbc351840f2559013e00684e4802f0034624819f009e003470d81e51c2e00441d7914b07460ecc2248f831f02388c2068017236611041aa41e5801a00f411c81b100322c320f0c51b1899067e00681198a363862027c00d009e00346248bb303e600f40068fc90231053e03e84d118a503f626881dd01f901c691685d91c4600bc0388e20809f313c5dc81f3021a003402741198cca468470f4071a45a1132036cc4f177207cc085804f8cca4684721400d80e23ec408c800d00e2013c036819f000e07840f281ab0082053a0f2c0f700321bd405b83a7231e0dc496a419f833e001c07181091d9a00bc767419f81ee078c0d580e30212067a0f1c019235e02da0f0cec90082062c03486450bf205a20d8c377130a462c26a41ab83560ecc1d083a725c906ae1bb804109a9067e5a5802f169901c608c804f001a01c4036412b87660d8a038c12b033e464c1d78071041e3032038d12d019a00f40ea8519021201c20cfc12b033e30440348665024e4c7c0c58ef682571d1c0cf8069025606ac0f885188357038c08480cf1dfd04ae095802f0405067e07b86d8829f39445a4409f813e106c36986028233013c0368d0701ab142c3db912c815b30b40178c2e809f01b4006804f015a001c06a811900820374061814f036244c40f2414f842e347208cd3710bb102b600680f7023200441d7834f015a02561c98207012a299a056d1911dde02b208cc04f001a01b406a8119008201b40b780dd0212030c4f081e5024e44c4606411981aa0ab402080dd02123f2486e8675081a08d412781b11f5201c206ac4a701c6042439a84d11e5e14640f040918122082c6c540919b16067c611404f801a001c048804f00da03742ec82171a1d0246681806d01ba17642268d0f005e3432038ced30356320a027c07100da013c687804101863c5c0a78a3503e644fc6844071801a01b4253804f01ba343c28c80cd00e23034981803d14ce07640978adc80e300bc2268d0c809f03742ec400d809e024403681e302de01c45c58459225a04e4006931880e30104250851900d201c433a8bcf21b62fca048c04f01aa01b4048806d01aa078c02784a10a322e145c99259055a11247b84091808203747e485d90c8a085c5fb929f17f5013e0f1806d00720244027820d00e344b40668118809f01b40f180910072128428c811903ae00e403480bd0c8a19942fa804f00e2042498f8efa82333e2c08c421389a234ba048c1e300da024401c8fc90c8a4b0493f85d901860794007891f0a3234e2048c0391f92199493f85d9094214641098d0e809f003c7fd90b7074e013c048801483cb05bc4f0814f1a71078e06a81e303ca086c7d88bda843703540f181e500da010406e81d50d362f3c071810921f62fc45f9802f17d907960f18ccb0e69078e06a806d03c6079210cc377217218ac32241e5807201a432286650cea08640eb821b03ca48ea10dcfb11d1d086601c80690cea199432281d503ae48ec68381e5855a07920f1c1e300d9085e1e391d483c700e493f85d91f92199432282170432078c9608e9101c64c7c7828518843300e493f85d91f921994681821381c6084a10bc03924fe17647e486650c8a113410b92c11a124c7c69a421780723f243328213894e033c6868d43263e3cbc28c420d807201a432292c11a59078e9608ed283c3033c6a141db8d463dbc10640719d4e01c4597411988b2142c8c9801304f1035606a81e10232076c5b1804100d219149608c6f03c6038c0a88c9c83b7010463e81db16d904660f0804101aa01b408c81ab04262f4428c8b8f0cc62f7208cc1f30012075c08581190cca13440e382ad1d59084e2f28bf6841b4e1c84c90ee83c303540f0820d094214641098b6b16f2096c8018b74842703540f0820d0942146402081d7042604ac22c8139253a03aa109c06d01aa078410684a10a3201047e480dd0c8a033c3648213042a04240718ca8842b2b0c0388c70842742dc1fc938718310836634810901c6320c0178c8083c30104036820d03c2084c250851903e6123410b82151ff6004c85b421797e64d945e742138082075c0f9810b0232199426881c7055a342a0f0c20d0942146402081e1042508565589365156d084e109936503462fea109c1df17a5078603681f3008208340eb810b0232199426881c7055a128428c81e11d69083602080d5041a2f2c9b28be1005e2f7c3318b8e841b07cc0eb810b0232199426881c7055a3a4a105c4d10279078693f85d88367138c0978ac881ab01b402081b3041603540f082110351078602081af01c601a432286510cca07841064211819a1462107c50b00821edc0d4420d99224b045b8420b8366010403680d50a0e00bc28c87b70352080c03481f0840731b40718c9483e3199432881f303a20b540718ea681ab06cc020806d01aa04ac0eac1a903a7033402341a9a3860ad420683f903a504ae6368109192d0356020806d025601a40d4865101660354855412b836607cc020816f01ee01a433282d50255074e79881d31ef906a68e182b5081a0fe479881a903a70ecc1d3839c8367) (ReplayFast.packedGroup 6 0x128428c81d71d4e3aa426881a5064e079c130829a804300340048021012200240068021024a0422010c03708b2142c0108a4104890086076930f2259005e0048021002e133499b845f07660e9c037809d015a448c05c8b71184e324412c80cf0d1a325205cc45f00de07cc01f810702162e72056c009002e027422f806f14ca117c037810b0a362f9204ec45f1a0e01be05a9220802f00840068009002e01bc048c12516cd01be0f9803f020e042c5ca4017802e00dc0378a4116ce00ec0d4406f807e03b498781a8806f2ea40768c3a802f1d1c00b402180420d0c0d54021801a002401b8021016644b2010c021187500de05c800d00124c44496912d187606846fa402182162ea200bc51b1bd5002601b80a50042005c0048037266e0ebc26683b300de312c70b81f3249a05547188d5d01ae2c3c04e85831c5501be00b806f0122197460f8d650099024600b803700de008426683b31892356c01f904c80df002401b8021002e4cdc1d384cd0766035c03784d1223e02bc0688abe80df314c58b803f0c41008600b8009006e4cdc1d7845f099a00841e280791c4e386432e8d5e8043005c0048037266e0ebc2b08017004201bc32e80d880df005c08c402182de002401b8017266e0ebc06b80211c4e312c7168b0f256e07cc26886c30181008600b8009006e035c99b83a70b3e134404d80af0d3203441a38c4d157e0dec95b8c50802f002401b801700de029499b83af074e13341d9857502de045c05681290122104412c91b50ba60554308847b08c607cc0109010825331a46bc86c11d264b6c82882d4815b448c094865d029e30ac61484d122a2026c0cf80ac829f00fc06881df089a368c0678da6825304a46108c7109a2268a094c03f209a068c6c04117a66e0ebc06b8117025206240938c7f09a200040ef4129958a068c59e4117a66e0e9c26683b3223e448c08b8129159a2b2c8a880cf159d04a60f9803f01a249340ef844d1e5e14645ac4117a23e2b0c0d18b3280df00dc052806e80f3032402d811680df002401b9337075e01bc293851b03ea197461281a31b2901be0048037266e0ebc03c81290a3601ba094c07901ae4cdc1d3851b025206240938c8b0336322203cc0d7266e0ebc95b814f18f22cdc03c8ec0829f4adc0678129031207d409381ed22a2322a094cac71686018e01f81de806f005c6638009000e005c0048037199a08e400c8ad5031208640d881bd000100de00b8529001200dc02180170472473c03183c71bde47740ec8df103e2033c0e04037802e00dc3768c3700d207cc33282d51bc500de00b8009006e08e4094801921ea2af43158189043206c432881b502e504a611c803f01a206c4898844d00322c040678b04806f4d0c2948037007e07cc06880c300d2113478b866518ca0b540e885191c0900de28d8c38801300dc052800881fb13440984009802e00245d1803b00fa02562688dba806f02540048017006e03f45b48ba303e613341d98bb3249a04a45de40fd801200ec0a78151099a0ecc04a800903e600ec07e924d1e62173c20686510cca42ac8d0824f1f52393a07ec0fd1c3d054600b8009186607cc01d8150806f06ac00480171866002400b81f3174600dc0a8c0950b9e19948d08dba812b02540528150812b025400481e1070a38e452b81a082a3002400b851b1b69002600480a502a1082e26880ae82a305441058017041a2dfc01d80bf1eaa4b04669420d96fe128428c803b24fe077c86e840f1c09082e00480a5002e2dfc00b81510076333493f9131089a335c0678cd28407191c89841518012005c0a841f1a3ce473c1d3863f1bb907068e78dec82a3473c667412982a21222004c009025200fc5b1415584b210447c6412983be2e3a084c03f03e601a433282d5175500260048109025200ec26683b300d23cc4322840f02164b040ef8c9b194a033c24441298212005c092c1d70076042c0348645258230f4067815b188104260048109099a117c1d98125007601a47988645081e104496081291b0a35fc0a2c4a10a3104a60eb80b103ce051410a41258212002426683b308be075c01d8f31082204946108d7904720512092c1d700764cdc1d380bd0bea014409480690cca117c0588125054e45946854109802e30d4076c03b00d2199432881d70aea07cc09390ab038e06140aa80e68013005c04a8109001203b428d8be914ae06845b740ed8a36295c0e081e70076042c612825901da405c64480cf1919079e058810e838300ec085812f158d042e01d81d7021607cc328866502ee071c11780ea8213146c52b81e6812b06ac00b85290212025400b865d0a36353a084c10903570ec499b41458076042c0f9807f0cca05040e081c68213005c9a14095802e0424294845f099a0ecc28d80b118f201fc0a086e48013002428d8ba68013146c61c8095001208fc6f680cf1be1042608484cd08be0ecc11c86e5028201fc0a2851b16dd051628d814480ff00fc03f41458076303c03fc1f300fe02f2084c017268102560738ba6809f07740a24017809e0f7c00b800d00820ab408480dd00d219d411a824f03be025206cc51b1abd025686e842f1c9d01c628c8fa9086e278a01cc3af0129007601c803d16d1005e006804f1c36005c00e80071c2d00760068239003206ac5864017801a386c02780171766))) (q (q (ReplayFast.packedGroup 6 0x336a0aec0f300c200fc0ae40f383023164079809b09a6022469940f38946316401e81f5055a03cc1f38d3f081e1d445c7418198b219d401e81f5055a252c11941159e5e44c408a4059805e016208aced106c62cf2006c1150a3638640068e3f015a313208ac51b022a003475184d3009a31aa08ac51b022a303a0bdc13303ae3dda08ac00d0a3604520b3c50503463a220b1c4a3080e3de20a9c4d30335045669584d3022a3492040c1670101051e1d7914c822b00fc076c2af028d03860768b6a815b134c01f80690301003628d800d1a09022e11f8152801b146c0068c0e809f16fc226400d8a36038405681d31c6a08e471385a3001a022471d400d976e033425b8e3d0116003471b8e391c6a13440278475055a3e72056c115015a038208ac0e10a36058c2d18167007e04520b3c2391a25045606684b7008e17ac771811525e9058e28d8a55007e058a070c51b01c2338a045cbb7072a2c440b3808b1b69059e5db82ad033e38e2045d33702ce022a070c51b01c244b4690412f88060ad2070c51b0aea0384286812f0032022409481ab1bde13446ee8ba700a237ba097c5410a06143401f808900f604a456f806901a2191434d812f1bde3cbc7608703266d04be83c8d22825303ec69240e181c2146c094817b047e0064963812f089a2f62097c12f02f706cc76141298c9a0382091c1d702b503ce0eb86450cca19d491d81c7046a060c0bd40e18a3600fc07080f301a2048c11f844d25da03aa091c1231d85022e1d3808a81e700fc1028a550252056c6f8933f01e504a6156820f002e3baa070c03f01c201a40688645041a048e96b938081c300fc091820f02520ebc99b80e115fd04a60ec803f02b604a2107c03f03e9048e1078b4302460ebc99b8dee824700fc094823f0246039c5f3420f807e0ab40888eea825300fc7748b4502522faa079cbeb168a03cc775420d966e3afc0b58ec284074c7c65f41ff93ae3f8a0fac2ad028507ce28281f1893e01ea0f6c949046504ee09d91cc83c7076427341e1a4da36020e8c20320d106ce23692d70365020e1578082839f00ec075414383b2050c10541cd8082077a0e1c1471d25020e0ec820b0bc607240f7808283830abc26981b68047008c0ff91cb24b20f1c047811b0a3d010e020804282670abc0994083814e43e404141b7807606da092c417209242bc09241bd881e012c8488ed0826700ec09941b783ae04820dac0a11e46076409a818302fa07bc89289390391008e011832083674b1c9c04023878e07fc01191e6835f00a469941ad80761832011c08d004605f20d4cb7f234233520c2c63b068d059e99b83af14ad02ae05580cd021d02ae1c48381217900560078389000e002c3aa8015015608a421f86e0829b0614822401d803a15ac5d1405984da49b4842927102ce016203cc0790299069620292b482f30ddc0bc41a388660fda0a6c45b029a1b9203cc45b00f245320bdc1ef02f5007e06182890be21034136801f21090686157819f89a2013a0c0c665055e073c05d81ef1e921aec0c0404f8076013a0cdd35d015d065e1038f7906e219220c8c10d03ba19941f1418d81363dbc20892851345061688a873682f318ac04d41738e2a08ca0aac1d7011501460eb803b0d0203141d587070bee139c0d6805082a30134634414f80d20312099c1d7039904be11f80e68253075c093c0690c8a41a2092d3490175041e08380ae8243458c05740c1831a030208cc2af055a355a08bc2af09a60192085c4d300f904267a480a8820f178c1f140ed89a6027a067ccdd047e33f2065c34313e902e622d80ca815b03349b340a5847e4b0a04fc681015d02765e58019165502460c58001037a070c89d40818a36348201bc071006d01fe01d812080e3062400081c3037a4332037c1df1d2501b62df84b0806f00dc03e404382f2461201bc12f036e123200bc23f149d004e1bb800307aa1a6c20691072571002600481d3225a0022006c50b08b2001406691930026237c1f74009801a0024021806f001a00240218017055a00dc10b8e431c8a13440404037806e010c0068009040a38a40378009001a00dc02180f703c62c4c02091cf036238d2021c037001a00240218e4100da36dc266933707660ebc7218e2909a2146c0998e34808700340048c4f007e07cc00b8037040a38a428d8e3500da36dc266933707660e9c88f8b1301ae010a036c00d0012313c00b81f3055a3d749b2824f00e2391201bc03700120034036806f814a36da036c009001a005c5dc803b055a390c2a7819122c9010e0838d60806f0034004806c802f00340048e1a801b005c05280171f620032010c03b17290036006800919a1005e3a38017001a002401b80211876133499b83b3074e0ebc63d851b190e447c56480d701590086004800d002e008499b83af1a2a00240068017004213341d980370086146c048806f007e07cc083812700fe01a405e84d51e62061432885fb06e61204632809f22a902460d18ede80df0ddc0c4862b0ca2065a01bcc6d03463a9a010c03f03e602f479182d51be9005e00480170042117c0378037012231ec04e81e7015b0114613409d96e200ec0d940918012005c010803708be01bc0f9809117de0b5432f8f17227e319498b851917e5024600480170042042c01bc45f00de3a3c0d78c6d179e) (ReplayFast.packedGroup 6 0x17640858f0c803f004c0068057003e178404580a5047e016405f804f0b7e1a6a052c5e1159e32ac640804f09a6377a045c03f011600fc05285e101a202f434d804e814b178476c80931da9022e2e780a4809f0ddc1a383a7229900c61d983a72319007e02b8013001a007c027816f01de01640188117193100c601880be80b332149a88c7e809f4cdc1d38059047e022c0278ac906ee16fc34d8346809f08fc027408b88be31ec63f808b09a207946414059a66e0e9c22f8acf192a32041bb83470d263c9c877808b1951007e006921b003d00c611f839f05e60ff47f78031031e1a6c34b86770dde3d3c0c990a0803f00fc02c800d00ae03442e786a50cea032c071801f1e020abc3358232803f26141d383770472012c1d0854b0766330400f8d4281c700fc2e7867516be0abc0b940cb82163b6202cc00d24360162045d2bb096d01660099337074e015c006803f00b23b544c28b5680b31a440064057802601642f0814700ae4a4494e80cb0116329c0bd8b7481174d445bd803b0115032e65192af1955015e00980590bc2032c01f808b00ae3502065c5e101c50166065800d00260164076929101de08fc0a580e701e64abc5ba8205193503ce650820516f503be6518cab253a4aba076d337075e03a407680eb847e03ac0b681c5029103b665180fd16ed032e006801300b200fc06580ed0e3203bc11f814b01163bf477b817b040a2fba077c00d0026016406580e301db00fc99b83a7075e153c0ad8ef917e2134452885f3014d032e01f800d0026016403486450196038c11f805702d6039c0b681d91e0e08145fe40e39a7a00fc26881d9024203ac1578948819700fc034864501a24cdc2ec83a7075e0554065823f02da07642448bfa81974cdc1d7848917fd016602c80bd159e02fe566935115a102f601f85cf0c8a19d405e823f1e9e05b415781d916b502f65af8b570127134c0764059a66e0ebc02c8acf01d22aa411f81ce80b34cdc1d7803f00b22d2c2a7815a80b300fc99b83af0006176402c823f01ce03ac0ec8ab480b312245ae40138026016461a803f010f000c1058dd680b3004c0438059001a024c5618041017e02f40348f551e46032c6348985074e464c0798c768197058c63880e920f20f8c637854118ed024e561804118da3f2400186450d4a1a6c04990f318d243bc1a48c7507f231c40779079046e07ac6374093808231b400186c90946032c0448c77056647bc0db83f91ef22daa043c087012502ee28284a300f5024e02c8013001a316432286650176038c088812b02663adc0498ea706c21c340f781e08267076483c83e3005e3ac2097c4d309a23ada095c00d20aa1a94020810b1d2e3aac0258eba82230034009805901c602ec02090550d4a01f42a0835d09a207fc1d991d51d6a06f475340e3834e032e26984d101123ada02cc01302de01646398a5914b6010405f80bd1eaa3c8c065405980b2021e009800d010e3164062c74701e63ada043c00d03b23164322866501c501660208013001a031402c8c7318da43cc0438c6880b3004c062800d02223a3c02c8b2e8223415434d80bb02223a4c1798eb2824f0ddc043411180823f24332864503b2038e16a8fd902d10316020801302de031452d8a5918e631b47e486450cca032e638804103b203bc8b2819502d20a1412082ab041219b2062c013018a003482a820b1d4d031600680bb039a01047e4866520aa176475a80c5056208148a5812b1d590316020812707c63ab40a28eb68177073459940ad86ee1a9434d860525d1021e09b915c80b3016482a869a80b3032c95c40498e2a05b2009c01300922af402c8c41010e311461f84d30105021e2a08c3d031e04d461f4059847e03140e2808703b230fa024c013001a012402c80ad08b204e46068041017a3c8c98f8acd261a261202cc0490026003402c80ad808202f40348f23263e068c65340598a8202b41a1804101ba02f43528f23263e2b3464981bd00ce08e46528059185502b602080bd1e464c7c0448c7e8093004c02080e3017a3c8c98f8ca2802700340248013015a00fc1ae80d1017e1a6c7aa80bb02224ddc58481f31c0e41e470041118a824c340c240bb807e060422c8139199902b60098049001a02b401f80bb00d23d24088823f1e9e03ac0dd9180822300fc5828985074e464c70480f389a62602056c03f015a03cc6f2823f01d607646f140f3807e02fc7aa806101e608fc02b811102d6039c7008205127103ce70484d3055e24c409040c5847e044407581bb00f902b6582823f01d6076458140138092003401e815d015a03142828012818b00f44c283a723260f7c01e898501b61a6c95c846901c6316435281a325d22a9c55283b7076a1b3a056cc590cca4c7c056850500f6128c68c40ad98b2199498f82ad01c619d40d18ed503da018628587b7025d004e3db80128093066c024803f029e37d2024c00d01e6066c56a803f017e3d5405d8f4901a21a9403480ad06ee08e44c2804b074e031488780610092354402c8cd8825b134c0994049882218340248288815b00fc06887010d4a057c6f280ad1bc20de40c790ef025902b605685411bd1066e00680f3033600f40fa81b11a31068e269809a833700340aecc590cca4c7c572412d86f212cc0968ecb082503ce00680f302ba00fc04481818216)) (q (ReplayFast.packedGroup 6 0x1340068c6b18e2007409a8f7f006e062c5b58ac3230631ba006c01300b2003403f80491d1a018c020931500762f2c01b801f1655018e00480630e12070a031c0f725a601e2024cd050012018c07b8041016e4b4432782b103de0122031c07500c602c427d80911baa00dc8c18afc80c74b440314075810e01a433292d124b20f1c158811b00ea072a03fc00d001201640098e8f1d563a9c0ec81071d4e077c01d92d1261d01e6306931480eb07bc047400d80b2004c70d8e171c32002496892591c4a2ecc2248e1f00760774306800d2055016602c80751d1a00dc098809c80eb01d40878b2d00fe4b445e64075821e021409880371561018e0c68131173501660098e1b1c2e3864004810f25a249640288bb3089206b46ad4049827a072a00fc001012e060c793857f03f5004e1ef8013009202d402c8e951d1a4c6c6e78041003d0166066800500c602cc05a9259078e0fa402c404980260124004806f8a0a0f1c0f886fe80d714140d2401f84c2173c00f81248093340c087806b009200441d78063080618c41aa406b8012389496892591766116c70f81911b610126057864700d6075c85c804880d72ac44cf84da8027340c02780cd0025019e204809880b301641fd406388063de2028c05101a50186269938480b30e4c1ac40579982032466b4051878e0532027c50900f5012e22d9258807b00fc01d8b648073025c0548f691e4e194a00ac0ab002900c605880788057008c001401f8ca2435200ecc07003a000c66e401d80120072009c4030e1d00361598120800700340098003189200fc84640038026301c009801d001a007c01f81d5003e004c2f080031b6603fc2688e2c803f00340098003003e00ac6728541006212240318f211ca500c60188095263900c62a0803d00ce316406d8675009600c408284bc806300c401c404ba57a35948c040399636049c72940318d921a94025840f1f9e2c62015c5411c5200ac6d984cd07661224718840f12c644e2015cc59259e38b200fc04d001a004c001803f09a238b47288e48803b1cec0264003800e000c00f80b3003a116c201921c803f000c00e80b508b6453405c862f00d6056200ec01f001a004c00e85cf0e76260200fc00300c20032001c007000600fc009873b00f9000e01f801319ca0034009800301122e0400f8cc70bb21224676401f855a067c6744013803e00c401c8013005631dc0278c3507160382027c0410566050c63840318072007c015800d2522013c05a87b70a0a00c2027c0130072007c00c9291015e1a045b1403980560354006402b803e302c015801f002600e460882390032013a01cc013003e00ac01c8c110aea03dc11c936300322d8c60a84d100a1013e60d81c116c500e6015801f007230d4020918109a231c201cc013003e00ac01c8c3b252603fa01cc2390032013c01c809f16cd013e01c84d1187d00e607d8c14805700ac606801f8072007c0068691007e173c0624039807e0034009802b003e00e40ef85cf0006191433a869b0e4234f40f98d3521b2068c1d391931a8100e601f804f0b9e191433a87211daa14140458038809f013c1c58038809f03f45c3401f803e00ac009800d009e0164026404f807e01bc11c80190b9e000c06186450cca1c8c352860b029e2a6c5e982b1026248ec09784d3030605f40bf81ef049e071c0d58dd70b960aac6c090851d6a103c03a91110a86113c22583b52699007e00f803f042601f200fc013001a007c01f85cf000601f433285d921ba10447b580d7009e060c0be908503de0b5469f401f801a004c015803f0b9e19d433280390472006400f804e8073333407d8d188057015c0158c710026082c09a85e3030605f40f791a100722daa02cc4d11d4d00c60ab80ff188100ae02c805700260e54007800d03ce00e448f80e9006207f40c1819d03321d2c0b4864700564a44057402b8112117c266851905724a74015866e80b3004c01c805700b22d9c61f84d1007606d409180891881016607482ad01f603fc00b92910112328a02bc013007200340098031030600fc027c5cf0eee44ca018c00f02fa07dc894843f0b65007e0c1817d02fe07bc1278f3f0351004e006801f00ae2b0c009803120a60ecc02c90f3009e31a202cc0b508b6059c63985e100b100c600f805700260034561808321e631a401880bd18ed00c60188c688107007c02b8c6d00260034041800d254e02940c68c20814b02c4042813116d5020e04484cd091231c41d98c7509a2061a018c4cd00624cda027d121009d018e06885d880b3051c12581e9056202d422d840307e2169421b859280af007c0318d0a803f007c0528057003e004c00680ad00b22b2463d8083193202f62698178810715046498c9103b2074202cc05915724a440bc8c7f0106321202cc54108be133499b83b3074e02f405f84d103b207943458c7d193e471413b86950b321ba402c40bf9936448c63f40bd958a2b2c1718acc815b015c608801f00ae0034044929107ce079465680831949015e00f8057014b004c282808b81ea01ea02bc00d003e004c02b808b007e03440ef80af09a62d6c0568ed6811700fc06885030e0e14342a0845f099a4cdc1d983a700f6045426881d900b23ef4090405989a2078a02bc00d003e015c04480d10e3202ba02bc03f01a2077c04484a30202) (q (ReplayFast.packedGroup 6 0x6840394021810201cc04f400780322b640108007019233ca010c51b01c601d2006c01b00420034023803d013a032455d403d808e01a402380bb000e00f402682af01a604fc00e81d7047e2e7a026c047013a01ba023c021001a01047d883c720a6011c08c804d1b1a01946ae404d878e414c00692d107f5011e06480a301ba2baa020cfb100090086006851b15e600846cb80bb0a0a361c0f88d93008230948f383a701ad010628d80211b2e02ec0708d868047062400080748043146c010804d0046027461240218a36002406c8d9b26a23652006c51b001a008428281f11b26365403d80f501b200ac6a781d9009a0ab4020818b01790086006851b1b2e365401080f501b2198c6a740218a3600340238d9b26a20362006c049005632cc010800900d636440068c228043028c00c925908b601f406e802080e73ec4019406f8e8e30c2035c091007e300a034c09d1845019e1578bfc80c3007c72b405f80322f1a009ccfd19f63324678811f19b90016002801280bb00140354055800a0172024c005021d011600280de806b018467e80d51cc600bc0218e5c806700cc0428bc8806700cc28d8e78806700cc736801901922ca2019d2d1013d00b601d80d28033001400c401b808a007a00ac0091835003607c801e8017002c002c51b000a005402a800d005639c2006c01500aa012406680330056003473c82af00be39dc00d810119f9006e02493510035003602a8015005a08e40158e65009200340668519011200d202fc0490186003201accfd015a39da019c01500aa01ba00dc01500aa00ac7074015802a012400682590065005600d816f00aa00144f0803503160054691403580aa1392002c06700d200ac01a802d00be033400280ec80cf08440334069806a00ac002805f070e33d2033c00500be0e1c01a802b00ee383c015803500ce33f4034807700be0124016800d082201cc85b8e13019e092c2d284330b3628ea039c03500562b6403b800500be0e1c01a802b005a003470780730105019e002806700bd020e006802d00be00148f283f9013101de002805f070e00d40158cf500d200d401580770092020615780cb170501de02f802d01d20032034c0350056340202fc02d047200ac679803580be006e00d802d07be146c040401b8092003412c806902ee05d403f818303de003401684110092096411c80050d46183c1b292db0b8e031c1b883b3028201dc072801b011e00d456240699e2e021a02fc069000a0e1c041805f19c5020e016800d0822026a02fc08307f242dc0068005070e012412c805f15bd020e0028387014a003404a8083009209649984069801a00141c3804904b20dc43aa83f9012a01a4118840908d901a601683710eaa0fe404a8005070e033410386751ede01a41f2844924b21a82055d2590039025600680ab0059020e0048d2a809300b411c80490aba015600680950059012600f802b0b4602145e0402d805a007c0168045001900b6015802d016a3324020803780fa161a016c02d003e00b40068259001206ba016c02b19ed003601b802d016202cc6688049006e146c939800d24dd012601590a5006f146c02a802b005a02c401b8083017247440248dc88173020c02a8037005633ec015803701f633c2041c055006e015e0158cdc806f01e402b801f005a02c497f800919b6016415786e701962dfc8c1803715a9015e11c802d016201e46664055a70600ac06d812919c5013e0f780b8805b32fc015802d0a36013c07780cd000a015c6c28d7b1b0602ec02a8d7c80af00b407785a300ae33f45cc8d59014602242f1812d1aed015e0278cc301de015c05d851b197201fc07780cd000a076c65d405781de00b42d18d6701fa03ca016c50d017e00ac02b80831eaa03bc2d180f704b600b465840f7973232f46ac4057809e35d40048d6901fa015a05fc51b1af602fc07785a31736146c6bd804f1b0a033400281db021a4c42027c0ef009e00742c892d11abe02de0628b9680af02dc07b80a30cee331400282af1e9e015a07ec0ef00120f7c05d80b50146178c101858d16724d446ab404f81de0334080804f0b4632d4079c0a30c8e02dc07b8f3d25e632f45be40ef996e01e411c8cae81db015467f40e9819a065a071c041007e37140258c5c81c3455c05140ab882202aa06dc01f1cb10186030928881af018409d40c180c2030206ac06103c9034e0308120819701840db40c980c205e2062c0611efd030e030816080bf018402f400180c2000202ac06100a902fe0308980817b01842eb40b980c2044a057c0611ef502b6030847480cb018403240ab80c227ca054c0610151028603080a0814f01840e4403980c200e2016c06100590296030810881470184057409f9812027601f807481370184522403380c200ca04bc0610d3d0256030818c812301848c0408b80c2406a043c061012d021601d807481070184053407f80c2026a001c0031811010e0308c62803f018400f400d80c20764021800c80fb01848a94079808201d6030807c80df00ac739406180de0024030406f8056134467d406380a61cda02cc0910215013628d8d6e809303ec664402583f2028a00fc51b001b34140068cdf003e0134605401fa30200040c1801f013600940fd83710c55009601b8ada803f04c45c24013804a01ba006c00d02a2) (ReplayFast.packedGroup 5 0x75000e0014001800d000a000c00480010032002a004c005000600240388ae88017001c0028003010a028c2f1867700ea003c01e806d001608d2007c049170d003615780a30002054c01485e30017059400640098012000a003c01f000700ac0018005800a001c00e80570016004400780090a360054028801b016d001e02b8005000e38a4002851b002a004c00c80c91625004e002801f0012391c157801d177200ec0818d61009e193a003c01f000e002471982af1c5a004c5878019176a1a140164013800a001c716801f001238cc157801d0a3600540558449242a3dc408e8d5d1c6238bc327802f03de03047154007803e007400980090cba005c010800700290086002801d078e479c010800b00c60142010c0c915d9005e00e8019078e1c7a009c51b002a01e400f80090156370422482af015e3dc46de8dbf004e0402003c0a91ed2001c1b8808b074e47aa003c3c506d2103485390128007146c00a8017000e008467980a30b7e08fc67e80030066010c06480d519f2004c24f85188007008400a8017000e33cc05185bf047e33f411b8079013a000c03f8f6f0d4619dc0508f23055e00a41278cc9004632cc3f281ef014e076467d4023802a1a7494d91e521fe33e41bb83f903d6004a010c00700c2005401a8016800f008472f820b01a2000c04280068043005400b8021170600ec01b402180f20ebc0088cc9266e33ec01981d904160abc0499351005201fc2f180a7007e33f412786a303de000c25187e5007232ca00bc00519ed00560158cf5002a338c0118009168e005c5a14015803202145c44013805602140234007a5a22f02002c0130042001c0028017013a0052010c00500260024003809d18e2329c2db806500b2305c0f98c9a802700ac002809e800f0074002c013003e001c02e8004802f076400f82af012600a410580010bc600360b880a6800b021400b802103b2004c004801f000e0014012935101f60032012c0eb1801008601280210026007c0038005014600c406e8ba2804b004c002808500122efa010c013003e0abc0cf8017800a146c00b8bbb018a38e200bc013000a007c01281d70082008411f8016804b001403c804b1755008600f800917f207047854017803e002400b80e700cd001692c83c708b6479c00580531306108c046820103de016c01280550e8e00142d2824d04960bbc19d80f1008a093c009801f012e0082009d25908b61d1c002802b002601ca023c05f164d00f605180911f1e16fc0df82be8043146c15180a30cee06e2006c0311759001e015800d000e008400e8bb11c26)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32869 : (runProg 6 (evenMask 217) (s32869,get4 s32869 0) p32869).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1.H3 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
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
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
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
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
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
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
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
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1637 := (m.upC 31 0 [27, 15] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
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
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2464 := (m.upC 47 0 [45, 15] (by decide))
  have Z2469 := (m.upC 47 0 [39, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2482 := (m.upC 47 1 [43, 63] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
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
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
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
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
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
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3927 := (m.poolC true [26] [16, 32] 1 0 (by decide))
  have Z3931 := (m.poolC true [28] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4255 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 28] [32] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 44] [16] 1 0 (by decide))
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
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 28] [32] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [28, 38] [32] 0 0 (by decide))
  have Z4526 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [28, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [28, 59] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [28, 62] [32] 0 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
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
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [63] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 9] [63] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 6] [15] 0 0 (by decide))
  have Z6039 := (m.poolC false [5, 10] [63] 0 0 (by decide))
  have Z6045 := (m.poolC false [5, 17] [15] 0 0 (by decide))
  have Z6065 := (m.poolC false [5, 34] [15] 0 0 (by decide))
  have Z6081 := (m.poolC false [5, 53] [15] 0 0 (by decide))
  have Z6105 := (m.poolC false [6, 10] [15] 0 0 (by decide))
  have Z6109 := (m.poolC false [6, 12] [15] 0 0 (by decide))
  have Z6125 := (m.poolC false [6, 24] [15] 0 0 (by decide))
  have Z6127 := (m.poolC false [6, 24] [63] 0 0 (by decide))
  have Z6129 := (m.poolC false [6, 33] [15] 0 0 (by decide))
  have Z6133 := (m.poolC false [6, 34] [15] 0 0 (by decide))
  have Z6141 := (m.poolC false [6, 40] [15] 0 0 (by decide))
  have Z6145 := (m.poolC false [6, 51] [15] 0 0 (by decide))
  have Z6149 := (m.poolC false [6, 53] [15] 0 0 (by decide))
  have Z6151 := (m.poolC false [6, 53] [63] 0 0 (by decide))
  have Z6175 := (m.poolC false [9, 12] [63] 0 0 (by decide))
  have Z6177 := (m.poolC false [9, 17] [15] 0 0 (by decide))
  have Z6193 := (m.poolC false [9, 33] [15] 0 0 (by decide))
  have Z6205 := (m.poolC false [9, 40] [15] 0 0 (by decide))
  have Z6207 := (m.poolC false [9, 40] [63] 0 0 (by decide))
  have Z6209 := (m.poolC false [9, 51] [15] 0 0 (by decide))
  have Z6221 := (m.poolC false [9, 57] [15] 0 0 (by decide))
  have Z6225 := (m.poolC false [9, 58] [15] 0 0 (by decide))
  have Z6237 := (m.poolC false [10, 17] [15] 0 0 (by decide))
  have Z6253 := (m.poolC false [10, 33] [15] 0 0 (by decide))
  have Z6255 := (m.poolC false [10, 33] [63] 0 0 (by decide))
  have Z6257 := (m.poolC false [10, 34] [15] 0 0 (by decide))
  have Z6265 := (m.poolC false [10, 40] [15] 0 0 (by decide))
  have Z6293 := (m.poolC false [12, 17] [15] 0 0 (by decide))
  have Z6305 := (m.poolC false [12, 24] [15] 0 0 (by decide))
  have Z6307 := (m.poolC false [12, 24] [63] 0 0 (by decide))
  have Z6313 := (m.poolC false [12, 34] [15] 0 0 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6381 := (m.poolC false [17, 53] [15] 0 0 (by decide))
  have Z6393 := (m.poolC false [17, 58] [15] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 33] [15] 0 0 (by decide))
  have Z6413 := (m.poolC false [18, 34] [15] 0 0 (by decide))
  have Z6497 := (m.poolC false [24, 34] [15] 0 0 (by decide))
  have Z6513 := (m.poolC false [24, 53] [15] 0 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6561 := (m.poolC false [33, 58] [15] 0 0 (by decide))
  have Z6581 := (m.poolC false [34, 53] [15] 0 0 (by decide))
  have Z6705 := (m.poolC false [57, 60] [15] 0 0 (by decide))
  have Z6707 := (m.poolC false [57, 60] [63] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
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
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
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
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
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
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 60] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h2 h3 h9 h10 h21 h50 h51 h57 h67 h69 h74 h82 h85 h89 h101 h108 h115 h118 h119
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u101 := posOk (f:=f) (i:=101) ((cell (p:=z) (x:=36) (s:=1) (by decide) (by decide)).mpr h101)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u1 := Z1
  have u65 := Z2
  have u32 := Z1625
  have u96 := Z1626
  have u37 := (R u101 Z1871 101)
  have u44 := (R u108 Z2242 108)
  have u48 := Z2454
  have u112 := Z2455
  have u111 := (R u112 (R u108 Z2473 108) 112)
  have u110 := (R u112 (R u108 Z2477 108) 112)
  have u104 := (R u112 (R u108 Z2481 108) 112)
  have u128 := (R u112 (R u108 Z2482 108) 112)
  have u80 := (R u112 (R u108 Z2483 108) 112)
  have u49 := Z2488
  have u113 := Z2489
  have u117 := (R u119 (R u113 (R u101 Z2719 101) 113) 119)
  have u55 := (R u119 Z2787 119)
  have u17 := (R u49 (R u21 (R u1 Z849 1) 21) 49)
  have u97 := (R u113 (R u101 (R u65 Z1704 65) 101) 113)
  have good : Claims4 f s32869 := ⟨⟨⟨⟨⟨⟨(R u1 Z14 1),Z4242,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u119 Z1194 119),Z5435,(R u119 Z1194 119),(R u119 Z1194 119)⟩,⟨(R (R Z2162 u10 10) u44 44),Z7035,(R (R Z2162 u10 10) u44 44),(R (R Z2162 u10 10) u44 44)⟩,⟨Z3393,Z7478,Z3393,Z3393⟩⟩,⟨⟨Z334,Z4450,Z334,Z334⟩,⟨(R u32 Z1419 32),Z6265,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u48 Z2408 48),Z7134,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3613,(R Z7618 u118 118),Z3613,Z3613⟩⟩,⟨⟨Z633,Z4674,Z633,Z633⟩,⟨(R u32 Z1580 32),Z6787,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u113 Z2921 113),(R (R Z7226 u10 10) u74 74),(R u113 Z2921 113),(R u113 Z2921 113)⟩,⟨Z3800,Z7831,Z3800,Z3800⟩⟩,⟨⟨(R (R Z988 u67 67) u115 115),Z4953,(R (R Z988 u67 67) u115 115),(R (R Z988 u67 67) u115 115)⟩,⟨(R Z1843 u44 44),(R (R (R Z6903 u10 10) u74 74) u82 82),(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨(R Z3130 u57 57),(R (R Z7348 u89 89) u118 118),(R Z3130 u57 57),(R Z3130 u57 57)⟩,Z4026⟩⟩,⟨⟨⟨Z178,Z4298,Z178,Z178⟩,⟨(R u96 Z1236 96),Z5483,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u108 Z2218 108),(R Z7057 u89 89),(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨Z3446,(R (R Z7519 u82 82) u89 89),Z3446,Z3446⟩⟩,⟨⟨Z380,Z4507,Z380,Z380⟩,⟨(R u96 Z1457 96),Z6561,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u113 Z2551 113),Z7162,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3647,(R Z7703 u89 89),Z3647,Z3647⟩⟩,⟨⟨(R Z665 u69 69),Z4735,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u32 Z1631 32),Z6808,(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨Z2983,(R (R Z7258 u10 10) u74 74),Z2983,Z2983⟩,Z3855⟩,⟨⟨Z1025,Z5072,Z1025,Z1025⟩,⟨(R (R u101 (R (R Z1920 u69 69) u97 97) 101) u117 117),Z6930,(R (R u101 (R (R Z1920 u69 69) u97 97) 101) u117 117),(R (R u101 (R (R Z1920 u69 69) u97 97) 101) u117 117)⟩,⟨Z3184,Z7381,Z3184,Z3184⟩,Z4082⟩⟩,⟨⟨⟨(R u21 (R u1 Z211 1) 21),Z4338,(R u21 (R u1 Z211 1) 21),(R u21 (R u1 Z211 1) 21)⟩,⟨Z1325,Z5759,Z1325,Z1325⟩,⟨(R u112 (R u108 Z2285 108) 112),Z7079,(R u112 (R u108 Z2285 108) 112),(R u112 (R u108 Z2285 108) 112)⟩,⟨Z3491,(R Z7546 u82 82),Z3491,Z3491⟩⟩,⟨⟨Z531,Z4558,Z531,Z531⟩,⟨(R (R Z1517 u85 85) u89 89),Z6735,(R (R Z1517 u85 85) u89 89),(R (R Z1517 u85 85) u89 89)⟩,⟨Z2673,(R (R Z7185 u10 10) u74 74),Z2673,Z2673⟩,⟨Z3699,(R Z7736 u118 118),Z3699,Z3699⟩⟩,⟨⟨Z724,Z4768,Z724,Z724⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6850,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R (R Z3023 u51 51) u57 57),(R (R (R Z7286 u10 10) u74 74) u118 118),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩,Z3874⟩,⟨⟨(R u21 Z1057 21),Z5212,(R u21 Z1057 21),(R u21 Z1057 21)⟩,⟨(R (R Z2003 u37 37) u55 55),(R Z6960 u89 89),(R (R Z2003 u37 37) u55 55),(R (R Z2003 u37 37) u55 55)⟩,⟨(R u119 Z3255 119),(R Z7410 u82 82),(R u119 Z3255 119),(R u119 Z3255 119)⟩,Z4134⟩⟩,⟨⟨⟨(R Z294 u69 69),Z4382,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z1380,Z6141,Z1380,Z1380⟩,⟨(R (R Z2344 u110 110) u111 111),Z7101,(R (R Z2344 u110 110) u111 111),(R (R Z2344 u110 110) u111 111)⟩,⟨Z3521,(R Z7585 u89 89),Z3521,Z3521⟩⟩,⟨⟨(R Z563 u67 67),Z4618,(R Z563 u67 67),(R Z563 u67 67)⟩,⟨(R u96 Z1549 96),(R (R Z6757 u10 10) u74 74),(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2750,(R (R (R Z7205 u10 10) u74 74) u82 82),Z2750,Z2750⟩,⟨Z3756,Z7779,Z3756,Z3756⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4807,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R Z1787 u3 3),Z6883,(R Z1787 u3 3),(R Z1787 u3 3)⟩,⟨(R Z3077 u44 44),(R Z7313 u82 82),(R Z3077 u44 44),(R Z3077 u44 44)⟩,Z3982⟩,⟨⟨Z1114,Z5241,Z1114,Z1114⟩,⟨Z2084,Z6999,Z2084,Z2084⟩,⟨Z3327,Z7447,Z3327,Z3327⟩,Z4194⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4255,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u32 Z1206 32),Z5439,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u108 Z2176 108),(R (R Z7040 u10 10) u74 74),(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨Z3399,Z7487,Z3399,Z3399⟩⟩,⟨⟨(R (R Z347 u67 67) u69 69),Z4466,(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,⟨(R u32 Z1426 32),Z6313,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u48 Z2456 48),Z7139,(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3617,Z7631,Z3617,Z3617⟩⟩,⟨⟨(R Z643 u9 9),Z4690,(R Z643 u9 9),(R Z643 u9 9)⟩,⟨(R u96 Z1600 96),Z6792,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u113 Z2933 113),(R (R (R Z7242 u10 10) u74 74) u89 89),(R u113 Z2933 113),(R u113 Z2933 113)⟩,⟨Z3823,(R Z7846 u118 118),Z3823,Z3823⟩⟩,⟨⟨Z992,Z5055,Z992,Z992⟩,⟨Z1848,(R (R Z6908 u10 10) u74 74),Z1848,Z1848⟩,⟨Z3135,Z7356,Z3135,Z3135⟩,Z4043⟩⟩,⟨⟨⟨Z184,Z4306,Z184,Z184⟩,⟨(R u96 Z1244 96),Z5499,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u108 Z2225 108),Z7062,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨Z3454,(R Z7524 u82 82),Z3454,Z3454⟩⟩,⟨⟨(R (R Z401 u80 80) u104 104),Z4522,(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨(R u21 Z1477 21),Z6713,(R u21 Z1477 21),(R u21 Z1477 21)⟩,⟨Z2645,Z7170,Z2645,Z2645⟩,⟨Z3654,(R Z7716 u89 89),Z3654,Z3654⟩⟩,⟨⟨Z671,Z4740,Z671,Z671⟩,⟨(R u32 Z1638 32),Z6817,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨Z2991,(R (R Z7263 u10 10) u74 74),Z2991,Z2991⟩,Z3860⟩,⟨⟨(R Z1037 u82 82),Z5163,(R Z1037 u82 82),(R Z1037 u82 82)⟩,⟨Z1937,Z6939,Z1937,Z1937⟩,⟨(R (R Z3207 u110 110) u128 128),(R Z7390 u118 118),(R (R Z3207 u110 110) u128 128),(R (R Z3207 u110 110) u128 128)⟩,Z4094⟩⟩,⟨⟨⟨Z262,Z4346,Z262,Z262⟩,⟨(R (R Z1355 u82 82) u89 89),(R (R Z5963 u10 10) u74 74),(R (R Z1355 u82 82) u89 89),(R (R Z1355 u82 82) u89 89)⟩,⟨Z2295,(R (R Z7084 u82 82) u89 89),Z2295,Z2295⟩,⟨Z3498,(R (R Z7552 u82 82) u118 118),Z3498,Z3498⟩⟩,⟨⟨(R Z537 u3 3),Z4567,(R Z537 u3 3),(R Z537 u3 3)⟩,⟨(R u32 Z1521 32),Z6741,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R Z2677 u115 115),(R (R Z7189 u10 10) u74 74),(R Z2677 u115 115),(R Z2677 u115 115)⟩,⟨Z3706,Z7748,Z3706,Z3706⟩⟩,⟨⟨Z748,Z4773,Z748,Z748⟩,⟨(R (R Z1736 u2 2) u50 50),Z6863,(R (R Z1736 u2 2) u50 50),(R (R Z1736 u2 2) u50 50)⟩,⟨Z3035,Z7294,Z3035,Z3035⟩,Z3880⟩,⟨⟨(R u21 (R Z1064 u17 17) 21),Z5216,(R u21 (R Z1064 u17 17) 21),(R u21 (R Z1064 u17 17) 21)⟩,⟨(R u119 Z2022 119),Z6970,(R u119 Z2022 119),(R u119 Z2022 119)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z7418 u118 118),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩,Z4150⟩⟩,⟨⟨⟨(R Z298 u69 69),Z4402,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1404,(R (R Z6175 u10 10) u74 74),Z1404,Z1404⟩,⟨(R u48 Z2359 48),(R Z7118 u89 89),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3534,Z7591,Z3534,Z3534⟩⟩,⟨⟨(R (R Z588 u10 10) u44 44),Z4634,(R (R Z588 u10 10) u44 44),(R (R Z588 u10 10) u44 44)⟩,⟨(R u96 Z1559 96),(R (R Z6763 u10 10) u74 74),(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u119 Z2821 119),(R (R (R (R Z7210 u10 10) u74 74) u82 82) u118 118),(R u119 Z2821 119),(R u119 Z2821 119)⟩,⟨Z3761,Z7784,Z3761,Z3761⟩⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z4831,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R (R Z1813 u67 67) u97 97),(R Z6887 u82 82),(R (R Z1813 u67 67) u97 97),(R (R Z1813 u67 67) u97 97)⟩,⟨(R u108 Z3086 108),(R Z7318 u82 82),(R u108 Z3086 108),(R u108 Z3086 108)⟩,Z3991⟩,⟨⟨(R (R (R Z1144 u82 82) u85 85) u118 118),Z5259,(R (R (R Z1144 u82 82) u85 85) u118 118),(R (R (R Z1144 u82 82) u85 85) u118 118)⟩,⟨Z2116,(R Z7004 u118 118),Z2116,Z2116⟩,⟨Z3335,Z7452,Z3335,Z3335⟩,Z4206⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z4270,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u32 Z1215 32),Z5454,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2204,(R (R Z7046 u10 10) u74 74),Z2204,Z2204⟩,⟨Z3430,(R Z7495 u82 82),Z3430,Z3430⟩⟩,⟨⟨Z353,Z4478,Z353,Z353⟩,⟨(R u96 Z1440 96),(R (R Z6381 u82 82) u118 118),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u48 (R Z2471 u44 44) 48),Z7152,(R u48 (R Z2471 u44 44) 48),(R u48 (R Z2471 u44 44) 48)⟩,⟨Z3632,(R Z7691 u89 89),Z3632,Z3632⟩⟩,⟨⟨Z648,Z4710,Z648,Z648⟩,⟨(R u96 Z1604 96),(R Z6797 u82 82),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z2959,(R (R (R Z7247 u10 10) u74 74) u89 89),Z2959,Z2959⟩,Z3830⟩,⟨⟨Z1008,Z5062,Z1008,Z1008⟩,⟨(R u108 Z1858 108),(R (R Z6914 u10 10) u74 74),(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨(R Z3153 u117 117),Z7361,(R Z3153 u117 117),(R Z3153 u117 117)⟩,Z4055⟩⟩,⟨⟨⟨(R Z189 u67 67),Z4319,(R Z189 u67 67),(R Z189 u67 67)⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z5601,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨(R Z2241 u111 111),Z7067,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3460,(R Z7529 u82 82),Z3460,Z3460⟩⟩,⟨⟨(R u65 Z443 65),Z4531,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1485,(R Z6720 u89 89),Z1485,Z1485⟩,⟨(R (R Z2651 u50 50) u51 51),(R (R (R Z7174 u10 10) u74 74) u82 82),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,⟨Z3672,(R Z7722 u89 89),Z3672,Z3672⟩⟩,⟨⟨Z695,Z4752,Z695,Z695⟩,⟨(R u96 Z1644 96),(R Z6833 u89 89),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2996,(R (R Z7275 u10 10) u74 74),Z2996,Z2996⟩,Z3864⟩,⟨⟨(R Z1041 u82 82),Z5197,(R Z1041 u82 82),(R Z1041 u82 82)⟩,⟨(R (R (R Z1976 u104 104) u110 110) u118 118),(R Z6946 u82 82),(R (R (R Z1976 u104 104) u110 110) u118 118),(R (R (R Z1976 u104 104) u110 110) u118 118)⟩,⟨Z3223,(R (R Z7400 u82 82) u89 89),Z3223,Z3223⟩,Z4110⟩⟩,⟨⟨⟨(R Z272 u2 2),Z4359,(R Z272 u2 2),(R Z272 u2 2)⟩,⟨Z1363,Z6065,Z1363,Z1363⟩,⟨Z2314,(R Z7089 u82 82),Z2314,Z2314⟩,⟨Z3505,(R (R Z7560 u82 82) u118 118),Z3505,Z3505⟩⟩,⟨⟨Z544,Z4579,Z544,Z544⟩,⟨(R u32 Z1531 32),Z6747,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u49 (R u21 Z2688 21) 49),(R (R Z7195 u10 10) u74 74),(R u49 (R u21 Z2688 21) 49),(R u49 (R u21 Z2688 21) 49)⟩,⟨Z3716,(R Z7754 u118 118),Z3716,Z3716⟩⟩,⟨⟨Z764,Z4778,Z764,Z764⟩,⟨Z1756,Z6871,Z1756,Z1756⟩,⟨(R Z3046 u115 115),(R Z7302 u118 118),(R Z3046 u115 115),(R Z3046 u115 115)⟩,Z3884⟩,⟨⟨Z1095,Z5224,Z1095,Z1095⟩,⟨(R u48 Z2039 48),(R Z6986 u89 89),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z3319,(R Z7435 u89 89),Z3319,Z3319⟩,Z4159⟩⟩,⟨⟨⟨Z310,Z4418,Z310,Z310⟩,⟨(R Z1408 u89 89),(R (R Z6207 u10 10) u74 74),(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨(R u48 Z2363 48),(R (R Z7123 u89 89) u118 118),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3555,Z7599,Z3555,Z3555⟩⟩,⟨⟨(R u108 Z601 108),Z4642,(R u108 Z601 108),(R u108 Z601 108)⟩,⟨Z1572,(R Z6768 u89 89),Z1572,Z1572⟩,⟨(R u119 (R (R Z2834 u115 115) u117 117) 119),(R (R (R Z7216 u10 10) u74 74) u89 89),(R u119 (R (R Z2834 u115 115) u117 117) 119),(R u119 (R (R Z2834 u115 115) u117 117) 119)⟩,⟨Z3765,Z7794,Z3765,Z3765⟩⟩,⟨⟨Z941,Z4922,Z941,Z941⟩,⟨Z1818,Z6894,Z1818,Z1818⟩,⟨(R u108 Z3098 108),Z7325,(R u108 Z3098 108),(R u108 Z3098 108)⟩,Z4006⟩,⟨⟨(R u21 Z1151 21),Z5314,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R Z2131 u97 97),Z7019,(R Z2131 u97 97),(R Z2131 u97 97)⟩,⟨Z3352,Z7458,Z3352,Z3352⟩,Z4215⟩⟩⟩,⟨⟨⟨⟨Z160,Z4282,Z160,Z160⟩,⟨(R u32 Z1221 32),Z5467,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R Z2211 u44 44),(R (R Z7051 u10 10) u74 74),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨Z3436,(R (R Z7513 u82 82) u89 89),Z3436,Z3436⟩⟩,⟨⟨Z366,Z4494,Z366,Z366⟩,⟨(R u96 Z1450 96),(R Z6497 u89 89),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u113 Z2510 113),Z7157,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3639,(R Z7698 u89 89),Z3639,Z3639⟩⟩,⟨⟨Z656,Z4726,Z656,Z656⟩,⟨(R u96 Z1608 96),(R Z6803 u82 82),(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R (R Z2970 u50 50) u57 57),(R (R (R Z7252 u10 10) u74 74) u118 118),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩,Z3848⟩,⟨⟨Z1021,Z5066,Z1021,Z1021⟩,⟨(R Z1867 u104 104),Z6919,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨Z3158,Z7368,Z3158,Z3158⟩,Z4066⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4330,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1309,Z5637,Z1309,Z1309⟩,⟨(R u112 (R u108 Z2275 108) 112),Z7073,(R u112 (R u108 Z2275 108) 112),(R u112 (R u108 Z2275 108) 112)⟩,⟨Z3465,(R (R Z7534 u82 82) u118 118),Z3465,Z3465⟩⟩,⟨⟨Z512,Z4543,Z512,Z512⟩,⟨Z1508,(R (R Z6731 u10 10) u74 74),Z1508,Z1508⟩,⟨Z2667,(R (R Z7179 u10 10) u74 74),Z2667,Z2667⟩,⟨Z3684,(R Z7730 u89 89),Z3684,Z3684⟩⟩,⟨⟨(R (R (R Z719 u74 74) u80 80) u110 110),Z4761,(R (R (R Z719 u74 74) u80 80) u110 110),(R (R (R Z719 u74 74) u80 80) u110 110)⟩,⟨(R u96 Z1652 96),Z6841,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨Z3005,(R (R Z7281 u10 10) u74 74),Z3005,Z3005⟩,Z3870⟩,⟨⟨(R u21 Z1050 21),Z5202,(R u21 Z1050 21),(R u21 Z1050 21)⟩,⟨(R (R Z1998 u37 37) u55 55),(R Z6952 u82 82),(R (R Z1998 u37 37) u55 55),(R (R Z1998 u37 37) u55 55)⟩,⟨(R Z3236 u55 55),(R Z7405 u82 82),(R Z3236 u55 55),(R Z3236 u55 55)⟩,Z4123⟩⟩,⟨⟨⟨Z289,Z4370,Z289,Z289⟩,⟨Z1374,(R Z6125 u89 89),Z1374,Z1374⟩,⟨(R u101 Z2338 101),(R Z7094 u82 82),(R u101 Z2338 101),(R u101 Z2338 101)⟩,⟨Z3510,(R Z7579 u89 89),Z3510,Z3510⟩⟩,⟨⟨Z557,Z4598,Z557,Z557⟩,⟨(R u32 Z1535 32),(R (R Z6751 u10 10) u74 74),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2742,(R (R Z7200 u10 10) u74 74),Z2742,Z2742⟩,⟨Z3733,Z7767,Z3733,Z3733⟩⟩,⟨⟨(R (R Z775 u80 80) u111 111),Z4800,(R (R Z775 u80 80) u111 111),(R (R Z775 u80 80) u111 111)⟩,⟨(R Z1762 u97 97),(R Z6876 u118 118),(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨Z3052,(R Z7307 u82 82),Z3052,Z3052⟩,Z3931⟩,⟨⟨(R u21 Z1102 21),Z5236,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨(R u48 Z2047 48),Z6992,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z3323,(R Z7441 u89 89),Z3323,Z3323⟩,Z4178⟩⟩,⟨⟨⟨(R Z321 u3 3),Z4434,(R Z321 u3 3),(R Z321 u3 3)⟩,⟨(R Z1412 u89 89),(R Z6237 u82 82),(R Z1412 u89 89),(R Z1412 u89 89)⟩,⟨(R u48 Z2404 48),Z7128,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3566,Z7604,Z3566,Z3566⟩⟩,⟨⟨Z621,Z4658,Z621,Z621⟩,⟨(R u32 Z1576 32),Z6777,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2840,(R (R Z7221 u10 10) u74 74),Z2840,Z2840⟩,⟨Z3773,(R Z7824 u118 118),Z3773,Z3773⟩⟩,⟨⟨Z967,Z4928,Z967,Z967⟩,⟨Z1828,Z6899,Z1828,Z1828⟩,⟨Z3109,(R Z7343 u89 89),Z3109,Z3109⟩,Z4018⟩,⟨⟨(R u119 Z1184 119),Z5431,(R u119 Z1184 119),(R u119 Z1184 119)⟩,⟨Z2136,(R Z7028 u118 118),Z2136,Z2136⟩,⟨Z3384,Z7472,Z3384,Z3384⟩,Z4226⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17),Z4246,(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17),(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17)⟩,⟨(R Z1195 u85 85),Z5436,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u108 Z2164 108),(R (R Z7037 u10 10) u74 74),(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z3394,(R Z7480 u118 118),Z3394,Z3394⟩⟩,⟨⟨Z335,Z4454,Z335,Z335⟩,⟨(R u32 Z1420 32),(R Z6293 u82 82),(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u48 Z2409 48),Z7135,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3614,Z7621,Z3614,Z3614⟩⟩,⟨⟨Z634,Z4678,Z634,Z634⟩,⟨(R u32 Z1581 32),(R Z6788 u118 118),(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u113 Z2924 113),(R (R (R Z7238 u10 10) u74 74) u89 89),(R u113 Z2924 113),(R u113 Z2924 113)⟩,⟨Z3810,Z7832,Z3810,Z3810⟩⟩,⟨⟨Z989,Z4984,Z989,Z989⟩,⟨(R Z1844 u44 44),(R (R Z6904 u10 10) u74 74),(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨(R Z3131 u57 57),(R Z7350 u89 89),(R Z3131 u57 57),(R Z3131 u57 57)⟩,Z4027⟩⟩,⟨⟨⟨Z179,Z4299,Z179,Z179⟩,⟨(R u96 Z1238 96),Z5490,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u108 Z2219 108),Z7058,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3447,(R (R Z7520 u82 82) u89 89),Z3447,Z3447⟩⟩,⟨⟨Z382,Z4510,Z382,Z382⟩,⟨(R u96 Z1458 96),(R Z6581 u118 118),(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u113 Z2556 113),(R Z7164 u118 118),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3649,(R Z7704 u89 89),Z3649,Z3649⟩⟩,⟨⟨(R Z666 u69 69),Z4736,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u32 Z1634 32),Z6809,(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨Z2984,(R (R Z7259 u10 10) u74 74),Z2984,Z2984⟩,Z3856⟩,⟨⟨Z1034,Z5089,Z1034,Z1034⟩,⟨(R (R u101 (R (R Z1922 u69 69) u97 97) 101) u117 117),(R Z6932 u82 82),(R (R u101 (R (R Z1922 u69 69) u97 97) 101) u117 117),(R (R u101 (R (R Z1922 u69 69) u97 97) 101) u117 117)⟩,⟨Z3191,(R Z7383 u118 118),Z3191,Z3191⟩,Z4086⟩⟩,⟨⟨⟨Z247,Z4339,Z247,Z247⟩,⟨(R Z1330 u10 10),Z5764,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R u112 (R u108 Z2286 108) 112),Z7080,(R u112 (R u108 Z2286 108) 112),(R u112 (R u108 Z2286 108) 112)⟩,⟨Z3493,(R (R Z7547 u82 82) u118 118),Z3493,Z3493⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z4559,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨(R (R Z1518 u85 85) u89 89),(R Z6737 u89 89),(R (R Z1518 u85 85) u89 89),(R (R Z1518 u85 85) u89 89)⟩,⟨Z2674,(R (R Z7186 u10 10) u74 74),Z2674,Z2674⟩,⟨Z3701,Z7738,Z3701,Z3701⟩⟩,⟨⟨Z735,Z4769,Z735,Z735⟩,⟨Z1712,(R Z6851 u118 118),Z1712,Z1712⟩,⟨(R (R Z3025 u51 51) u57 57),(R (R Z7290 u10 10) u74 74),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩,Z3875⟩,⟨⟨(R u21 Z1058 21),Z5213,(R u21 Z1058 21),(R u21 Z1058 21)⟩,⟨(R u119 (R u101 Z2015 101) 119),Z6961,(R u119 (R u101 Z2015 101) 119),(R u119 (R u101 Z2015 101) 119)⟩,⟨(R (R Z3260 u111 111) u128 128),(R Z7412 u89 89),(R (R Z3260 u111 111) u128 128),(R (R Z3260 u111 111) u128 128)⟩,Z4138⟩⟩,⟨⟨⟨(R Z295 u69 69),Z4390,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z1385,Z6145,Z1385,Z1385⟩,⟨(R u48 Z2349 48),(R Z7102 u118 118),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3522,(R Z7586 u89 89),Z3522,Z3522⟩⟩,⟨⟨(R Z564 u67 67),Z4622,(R Z564 u67 67),(R Z564 u67 67)⟩,⟨(R u96 Z1556 96),(R (R Z6758 u10 10) u74 74),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2754,(R (R (R Z7206 u10 10) u74 74) u82 82),Z2754,Z2754⟩,⟨Z3758,Z7780,Z3758,Z3758⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4808,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R Z1788 u3 3) u51 51),(R (R Z6884 u10 10) u74 74),(R (R Z1788 u3 3) u51 51),(R (R Z1788 u3 3) u51 51)⟩,⟨(R Z3078 u44 44),(R Z7314 u82 82),(R Z3078 u44 44),(R Z3078 u44 44)⟩,Z3983⟩,⟨⟨Z1121,Z5245,Z1121,Z1121⟩,⟨(R (R Z2107 u9 9) u57 57),Z7000,(R (R Z2107 u9 9) u57 57),(R (R Z2107 u9 9) u57 57)⟩,⟨Z3328,(R Z7448 u118 118),Z3328,Z3328⟩,Z4198⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z4258,(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,⟨(R u32 Z1209 32),Z5440,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R (R Z2187 u74 74) u110 110),(R (R (R Z7042 u10 10) u74 74) u89 89),(R (R Z2187 u74 74) u110 110),(R (R Z2187 u74 74) u110 110)⟩,⟨Z3424,(R (R Z7490 u82 82) u89 89),Z3424,Z3424⟩⟩,⟨⟨(R (R Z348 u67 67) u69 69),Z4470,(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,⟨(R u32 Z1430 32),(R (R Z6357 u82 82) u89 89),(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u48 Z2460 48),(R Z7140 u118 118),(R u48 Z2460 48),(R u48 Z2460 48)⟩,⟨Z3618,Z7632,Z3618,Z3618⟩⟩,⟨⟨(R Z644 u9 9),Z4698,(R Z644 u9 9),(R Z644 u9 9)⟩,⟨(R u96 Z1601 96),(R Z6793 u82 82),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u113 Z2936 113),(R (R (R (R Z7243 u10 10) u74 74) u89 89) u118 118),(R u113 Z2936 113),(R u113 Z2936 113)⟩,⟨Z3826,(R Z7847 u118 118),Z3826,Z3826⟩⟩,⟨⟨Z993,Z5057,Z993,Z993⟩,⟨(R u108 Z1852 108),(R (R Z6910 u10 10) u74 74),(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨Z3141,(R Z7357 u118 118),Z3141,Z3141⟩,Z4046⟩⟩,⟨⟨⟨Z185,Z4310,Z185,Z185⟩,⟨(R u96 Z1245 96),Z5503,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2229,(R Z7063 u118 118),Z2229,Z2229⟩,⟨Z3455,(R Z7525 u82 82),Z3455,Z3455⟩⟩,⟨⟨(R (R Z403 u80 80) u104 104),Z4523,(R (R Z403 u80 80) u104 104),(R (R Z403 u80 80) u104 104)⟩,⟨(R u21 Z1480 21),(R (R Z6714 u10 10) u74 74),(R u21 Z1480 21),(R u21 Z1480 21)⟩,⟨Z2646,Z7171,Z2646,Z2646⟩,⟨Z3656,(R Z7717 u89 89),Z3656,Z3656⟩⟩,⟨⟨(R Z692 u10 10),Z4746,(R Z692 u10 10),(R Z692 u10 10)⟩,⟨(R u32 Z1639 32),(R Z6829 u89 89),(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨Z2993,(R (R Z7264 u10 10) u74 74),Z2993,Z2993⟩,Z3861⟩,⟨⟨(R Z1038 u82 82),Z5176,(R Z1038 u82 82),(R Z1038 u82 82)⟩,⟨Z1943,(R Z6941 u118 118),Z1943,Z1943⟩,⟨(R (R (R Z3208 u110 110) u118 118) u128 128),Z7395,(R (R (R Z3208 u110 110) u118 118) u128 128),(R (R (R Z3208 u110 110) u118 118) u128 128)⟩,Z4098⟩⟩,⟨⟨⟨Z263,Z4350,Z263,Z263⟩,⟨(R (R (R Z1357 u74 74) u82 82) u89 89),Z6029,(R (R (R Z1357 u74 74) u82 82) u89 89),(R (R (R Z1357 u74 74) u82 82) u89 89)⟩,⟨Z2302,(R Z7085 u82 82),Z2302,Z2302⟩,⟨Z3500,(R Z7555 u82 82),Z3500,Z3500⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z4574,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u32 Z1522 32),Z6742,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R Z2678 u115 115),(R (R (R Z7191 u10 10) u74 74) u89 89),(R Z2678 u115 115),(R Z2678 u115 115)⟩,⟨Z3707,(R Z7749 u118 118),Z3707,Z3707⟩⟩,⟨⟨Z749,Z4774,Z749,Z749⟩,⟨(R (R Z1737 u2 2) u50 50),Z6866,(R (R Z1737 u2 2) u50 50),(R (R Z1737 u2 2) u50 50)⟩,⟨Z3037,(R Z7296 u89 89),Z3037,Z3037⟩,Z3881⟩,⟨⟨(R u21 (R Z1065 u17 17) 21),Z5217,(R u21 (R Z1065 u17 17) 21),(R u21 (R Z1065 u17 17) 21)⟩,⟨(R u48 Z2032 48),(R Z6982 u89 89),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7421,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩,Z4154⟩⟩,⟨⟨⟨Z300,Z4406,Z300,Z300⟩,⟨Z1405,(R (R (R Z6177 u10 10) u74 74) u82 82),Z1405,Z1405⟩,⟨(R u48 Z2360 48),(R Z7119 u89 89),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3536,Z7595,Z3536,Z3536⟩⟩,⟨⟨(R Z590 u44 44),Z4635,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u96 Z1560 96),Z6764,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u119 Z2822 119),(R (R (R Z7212 u10 10) u74 74) u82 82),(R u119 Z2822 119),(R u119 Z2822 119)⟩,⟨Z3762,(R Z7788 u118 118),Z3762,Z3762⟩⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z4904,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨(R (R (R Z1814 u67 67) u97 97) u115 115),(R Z6890 u89 89),(R (R (R Z1814 u67 67) u97 97) u115 115),(R (R (R Z1814 u67 67) u97 97) u115 115)⟩,⟨(R u108 Z3088 108),(R Z7321 u89 89),(R u108 Z3088 108),(R u108 Z3088 108)⟩,Z3994⟩,⟨⟨(R (R Z1145 u85 85) u118 118),Z5261,(R (R Z1145 u85 85) u118 118),(R (R Z1145 u85 85) u118 118)⟩,⟨Z2121,Z7006,Z2121,Z2121⟩,⟨Z3337,Z7454,Z3337,Z3337⟩,Z4210⟩⟩⟩,⟨⟨⟨⟨Z141,Z4274,Z141,Z141⟩,⟨(R u32 Z1216 32),Z5459,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2205,(R (R Z7047 u10 10) u74 74),Z2205,Z2205⟩,⟨Z3432,(R (R Z7496 u82 82) u118 118),Z3432,Z3432⟩⟩,⟨⟨Z354,Z4482,Z354,Z354⟩,⟨(R u96 Z1444 96),(R Z6393 u82 82),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u49 Z2500 49),(R Z7153 u118 118),(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨Z3633,(R (R Z7692 u89 89) u118 118),Z3633,Z3633⟩⟩,⟨⟨Z650,Z4711,Z650,Z650⟩,⟨(R u96 Z1605 96),(R Z6799 u82 82),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨Z2962,(R (R Z7248 u10 10) u74 74),Z2962,Z2962⟩,Z3831⟩,⟨⟨Z1010,Z5063,Z1010,Z1010⟩,⟨(R u108 Z1859 108),(R (R Z6915 u10 10) u74 74),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R Z3155 u117 117),Z7364,(R Z3155 u117 117),(R Z3155 u117 117)⟩,Z4058⟩⟩,⟨⟨⟨(R Z190 u67 67),Z4322,(R Z190 u67 67),(R Z190 u67 67)⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z5606,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨(R u112 (R u108 Z2269 108) 112),(R Z7068 u82 82),(R u112 (R u108 Z2269 108) 112),(R u112 (R u108 Z2269 108) 112)⟩,⟨Z3462,(R Z7530 u82 82),Z3462,Z3462⟩⟩,⟨⟨(R u65 Z447 65),Z4534,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u21 Z1486 21),Z6725,(R u21 Z1486 21),(R u21 Z1486 21)⟩,⟨(R (R Z2652 u50 50) u51 51),(R (R Z7175 u10 10) u74 74),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,⟨Z3677,(R (R Z7724 u89 89) u118 118),Z3677,Z3677⟩⟩,⟨⟨(R Z697 u10 10),Z4754,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨(R u96 Z1645 96),(R (R Z6834 u89 89) u118 118),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨Z2997,(R (R Z7277 u10 10) u74 74),Z2997,Z2997⟩,Z3866⟩,⟨⟨(R u21 Z1044 21),Z5198,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨Z1977,(R (R Z6948 u82 82) u89 89),Z1977,Z1977⟩,⟨(R Z3233 u55 55),(R Z7401 u82 82),(R Z3233 u55 55),(R Z3233 u55 55)⟩,Z4114⟩⟩,⟨⟨⟨Z286,Z4362,Z286,Z286⟩,⟨Z1368,(R Z6081 u118 118),Z1368,Z1368⟩,⟨(R Z2316 u37 37),(R (R Z7090 u82 82) u118 118),(R Z2316 u37 37),(R Z2316 u37 37)⟩,⟨Z3506,(R Z7564 u82 82),Z3506,Z3506⟩⟩,⟨⟨Z545,Z4582,Z545,Z545⟩,⟨(R u32 Z1532 32),(R (R Z6748 u10 10) u74 74),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u49 (R u21 Z2699 21) 49),(R (R Z7196 u10 10) u74 74),(R u49 (R u21 Z2699 21) 49),(R u49 (R u21 Z2699 21) 49)⟩,⟨Z3719,Z7757,Z3719,Z3719⟩⟩,⟨⟨(R (R Z772 u80 80) u111 111),Z4779,(R (R Z772 u80 80) u111 111),(R (R Z772 u80 80) u111 111)⟩,⟨(R Z1759 u97 97),Z6872,(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨(R Z3047 u115 115),Z7304,(R Z3047 u115 115),(R Z3047 u115 115)⟩,Z3885⟩,⟨⟨(R u21 Z1096 21),Z5225,(R u21 Z1096 21),(R u21 Z1096 21)⟩,⟨(R u48 Z2041 48),(R (R Z6987 u89 89) u118 118),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z3320,(R Z7437 u89 89),Z3320,Z3320⟩,Z4162⟩⟩,⟨⟨⟨Z315,Z4422,Z315,Z315⟩,⟨(R Z1409 u89 89),(R (R Z6209 u10 10) u74 74),(R Z1409 u89 89),(R Z1409 u89 89)⟩,⟨(R u48 Z2364 48),(R Z7125 u89 89),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3559,(R Z7600 u118 118),Z3559,Z3559⟩⟩,⟨⟨(R u108 Z611 108),Z4646,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u32 Z1573 32),Z6770,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u119 (R (R Z2835 u115 115) u117 117) 119),(R (R Z7217 u10 10) u74 74),(R u119 (R (R Z2835 u115 115) u117 117) 119),(R u119 (R (R Z2835 u115 115) u117 117) 119)⟩,⟨Z3767,Z7795,Z3767,Z3767⟩⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z4923,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z1819,Z6895,Z1819,Z1819⟩,⟨(R Z3100 u128 128),Z7326,(R Z3100 u128 128),(R Z3100 u128 128)⟩,Z4010⟩,⟨⟨(R u21 Z1160 21),Z5416,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R Z2133 u97 97),Z7020,(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨Z3372,Z7459,Z3372,Z3372⟩,Z4218⟩⟩⟩,⟨⟨⟨⟨Z161,Z4286,Z161,Z161⟩,⟨(R u96 Z1229 96),Z5468,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R Z2212 u44 44),(R (R Z7052 u10 10) u74 74),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3437,(R (R Z7515 u82 82) u89 89),Z3437,Z3437⟩⟩,⟨⟨Z377,Z4498,Z377,Z377⟩,⟨(R u96 Z1451 96),(R (R Z6513 u89 89) u118 118),(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u113 Z2519 113),(R Z7158 u118 118),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3641,(R Z7699 u89 89),Z3641,Z3641⟩⟩,⟨⟨Z657,Z4730,Z657,Z657⟩,⟨Z1624,(R Z6804 u82 82),Z1624,Z1624⟩,⟨(R (R Z2971 u50 50) u57 57),(R (R Z7254 u10 10) u74 74),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩,Z3849⟩,⟨⟨Z1022,Z5067,Z1022,Z1022⟩,⟨(R u101 Z1899 101),(R Z6921 u89 89),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z3163,Z7369,Z3163,Z3163⟩,Z4070⟩⟩,⟨⟨⟨(R u21 (R u1 Z200 1) 21),Z4331,(R u21 (R u1 Z200 1) 21),(R u21 (R u1 Z200 1) 21)⟩,⟨Z1312,Z5641,Z1312,Z1312⟩,⟨(R u112 (R u108 Z2279 108) 112),Z7075,(R u112 (R u108 Z2279 108) 112),(R u112 (R u108 Z2279 108) 112)⟩,⟨Z3467,(R Z7536 u82 82),Z3467,Z3467⟩⟩,⟨⟨Z518,Z4546,Z518,Z518⟩,⟨(R (R Z1513 u85 85) u89 89),Z6732,(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨Z2669,(R (R Z7181 u10 10) u74 74),Z2669,Z2669⟩,⟨Z3686,(R Z7732 u89 89),Z3686,Z3686⟩⟩,⟨⟨(R (R (R Z720 u74 74) u80 80) u110 110),Z4762,(R (R (R Z720 u74 74) u80 80) u110 110),(R (R (R Z720 u74 74) u80 80) u110 110)⟩,⟨(R (R u96 (R Z1658 u80 80) 96) u128 128),Z6842,(R (R u96 (R Z1658 u80 80) 96) u128 128),(R (R u96 (R Z1658 u80 80) 96) u128 128)⟩,⟨Z3006,(R (R Z7282 u10 10) u74 74),Z3006,Z3006⟩,Z3871⟩,⟨⟨(R u21 Z1051 21),Z5208,(R u21 Z1051 21),(R u21 Z1051 21)⟩,⟨(R (R Z2000 u37 37) u55 55),(R (R Z6954 u82 82) u118 118),(R (R Z2000 u37 37) u55 55),(R (R Z2000 u37 37) u55 55)⟩,⟨(R u119 Z3248 119),(R (R Z7406 u82 82) u118 118),(R u119 Z3248 119),(R u119 Z3248 119)⟩,Z4126⟩⟩,⟨⟨⟨Z291,Z4374,Z291,Z291⟩,⟨Z1375,(R Z6127 u89 89),Z1375,Z1375⟩,⟨(R u101 Z2339 101),(R Z7096 u89 89),(R u101 Z2339 101),(R u101 Z2339 101)⟩,⟨Z3515,(R Z7581 u89 89),Z3515,Z3515⟩⟩,⟨⟨(R Z559 u67 67),Z4606,(R Z559 u67 67),(R Z559 u67 67)⟩,⟨(R u96 Z1546 96),(R (R (R Z6753 u10 10) u74 74) u89 89),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2744,(R (R Z7201 u10 10) u74 74),Z2744,Z2744⟩,⟨Z3735,Z7768,Z3735,Z3735⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4802,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R Z1763 u97 97),(R Z6877 u118 118),(R Z1763 u97 97),(R Z1763 u97 97)⟩,⟨Z3054,(R (R Z7309 u82 82) u89 89),Z3054,Z3054⟩,Z3974⟩,⟨⟨(R u21 Z1104 21),Z5237,(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨(R u48 Z2048 48),Z6994,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z3324,(R Z7442 u89 89),Z3324,Z3324⟩,Z4182⟩⟩,⟨⟨⟨(R Z322 u3 3),Z4438,(R Z322 u3 3),(R Z322 u3 3)⟩,⟨Z1413,Z6253,Z1413,Z1413⟩,⟨(R u48 Z2405 48),Z7130,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3572,(R Z7613 u118 118),Z3572,Z3572⟩⟩,⟨⟨Z622,Z4662,Z622,Z622⟩,⟨(R u32 Z1577 32),Z6778,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R Z2864 u55 55),(R (R (R Z7222 u10 10) u74 74) u118 118),(R Z2864 u55 55),(R Z2864 u55 55)⟩,⟨Z3774,(R Z7825 u118 118),Z3774,Z3774⟩⟩,⟨⟨(R Z983 u67 67),Z4933,(R Z983 u67 67),(R Z983 u67 67)⟩,⟨Z1834,Z6900,Z1834,Z1834⟩,⟨Z3115,(R Z7344 u89 89),Z3115,Z3115⟩,Z4019⟩,⟨⟨Z1191,Z5432,Z1191,Z1191⟩,⟨Z2141,(R Z7029 u118 118),Z2141,Z2141⟩,⟨Z3385,Z7473,Z3385,Z3385⟩,Z4230⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4250,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1201,Z5437,Z1201,Z1201⟩,⟨(R u108 Z2165 108),(R (R Z7038 u10 10) u74 74),(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨Z3395,(R Z7481 u118 118),Z3395,Z3395⟩⟩,⟨⟨Z336,Z4458,Z336,Z336⟩,⟨(R u32 Z1424 32),(R Z6305 u89 89),(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u48 Z2410 48),Z7136,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3615,(R Z7625 u118 118),Z3615,Z3615⟩⟩,⟨⟨Z638,Z4682,Z638,Z638⟩,⟨(R u32 Z1582 32),Z6790,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u113 Z2927 113),(R (R (R Z7239 u10 10) u74 74) u89 89),(R u113 Z2927 113),(R u113 Z2927 113)⟩,⟨Z3813,(R Z7834 u118 118),Z3813,Z3813⟩⟩,⟨⟨Z990,Z4985,Z990,Z990⟩,⟨(R u108 Z1846 108),(R (R (R Z6906 u10 10) u74 74) u89 89),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z3132,(R Z7351 u89 89),Z3132,Z3132⟩,Z4038⟩⟩,⟨⟨⟨Z181,Z4302,Z181,Z181⟩,⟨(R u96 Z1241 96),Z5491,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u108 Z2223 108),Z7059,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z3451,(R (R Z7521 u82 82) u89 89),Z3451,Z3451⟩⟩,⟨⟨Z385,Z4514,Z385,Z385⟩,⟨Z1463,Z6705,Z1463,Z1463⟩,⟨(R (R Z2574 u82 82) u118 118),(R Z7165 u118 118),(R (R Z2574 u82 82) u118 118),(R (R Z2574 u82 82) u118 118)⟩,⟨Z3651,(R Z7712 u89 89),Z3651,Z3651⟩⟩,⟨⟨(R Z669 u69 69),Z4737,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u32 Z1636 32),Z6812,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨Z2985,(R (R (R Z7260 u10 10) u74 74) u118 118),Z2985,Z2985⟩,Z3858⟩,⟨⟨Z1035,Z5120,Z1035,Z1035⟩,⟨(R (R u101 (R (R Z1923 u69 69) u97 97) 101) u117 117),(R Z6935 u89 89),(R (R u101 (R (R Z1923 u69 69) u97 97) 101) u117 117),(R (R u101 (R (R Z1923 u69 69) u97 97) 101) u117 117)⟩,⟨(R (R (R Z3205 u110 110) u118 118) u128 128),Z7386,(R (R (R Z3205 u110 110) u118 118) u128 128),(R (R (R Z3205 u110 110) u118 118) u128 128)⟩,Z4090⟩⟩,⟨⟨⟨Z257,Z4342,Z257,Z257⟩,⟨(R Z1333 u10 10),Z5800,(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨(R u112 (R u108 Z2287 108) 112),Z7081,(R u112 (R u108 Z2287 108) 112),(R u112 (R u108 Z2287 108) 112)⟩,⟨Z3495,(R Z7550 u82 82),Z3495,Z3495⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z4562,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨Z1519,Z6738,Z1519,Z1519⟩,⟨(R Z2675 u115 115),(R (R Z7187 u10 10) u74 74),(R Z2675 u115 115),(R Z2675 u115 115)⟩,⟨Z3703,Z7739,Z3703,Z3703⟩⟩,⟨⟨Z739,Z4770,Z739,Z739⟩,⟨Z1723,Z6853,Z1723,Z1723⟩,⟨Z3031,(R (R Z7291 u10 10) u74 74),Z3031,Z3031⟩,Z3878⟩,⟨⟨(R u21 Z1062 21),Z5214,(R u21 Z1062 21),(R u21 Z1062 21)⟩,⟨(R u101 Z2016 101),(R Z6966 u118 118),(R u101 Z2016 101),(R u101 Z2016 101)⟩,⟨(R u48 (R u32 Z3274 32) 48),Z7414,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩,Z4142⟩⟩,⟨⟨⟨(R Z296 u69 69),Z4394,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z1396,(R Z6149 u118 118),Z1396,Z1396⟩,⟨(R u48 Z2351 48),Z7104,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3524,Z7588,Z3524,Z3524⟩⟩,⟨⟨Z565,Z4626,Z565,Z565⟩,⟨(R u96 Z1557 96),(R (R (R Z6759 u10 10) u74 74) u118 118),(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R Z2757 u50 50),(R (R (R Z7208 u10 10) u74 74) u82 82),(R Z2757 u50 50),(R Z2757 u50 50)⟩,⟨Z3759,Z7781,Z3759,Z3759⟩⟩,⟨⟨Z894,Z4809,Z894,Z894⟩,⟨(R (R Z1789 u3 3) u51 51),Z6885,(R (R Z1789 u3 3) u51 51),(R (R Z1789 u3 3) u51 51)⟩,⟨Z3080,(R (R Z7315 u82 82) u118 118),Z3080,Z3080⟩,Z3986⟩,⟨⟨(R (R Z1142 u82 82) u85 85),Z5248,(R (R Z1142 u82 82) u85 85),(R (R Z1142 u82 82) u85 85)⟩,⟨(R (R Z2108 u9 9) u57 57),Z7002,(R (R Z2108 u9 9) u57 57),(R (R Z2108 u9 9) u57 57)⟩,⟨Z3331,Z7450,Z3331,Z3331⟩,Z4199⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z4262,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u32 Z1210 32),Z5441,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2189,(R (R Z7043 u10 10) u74 74),Z2189,Z2189⟩,⟨Z3427,(R Z7491 u82 82),Z3427,Z3427⟩⟩,⟨⟨(R (R Z349 u67 67) u69 69),Z4471,(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,⟨(R u32 Z1431 32),(R Z6365 u82 82),(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u48 Z2464 48),Z7142,(R u48 Z2464 48),(R u48 Z2464 48)⟩,⟨Z3619,(R Z7688 u89 89),Z3619,Z3619⟩⟩,⟨⟨Z645,Z4702,Z645,Z645⟩,⟨(R u96 Z1602 96),(R (R Z6795 u82 82) u89 89),(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨Z2946,(R (R (R Z7245 u10 10) u74 74) u89 89),Z2946,Z2946⟩,⟨Z3828,(R Z7848 u118 118),Z3828,Z3828⟩⟩,⟨⟨Z999,Z5058,Z999,Z999⟩,⟨(R u108 Z1853 108),(R (R Z6911 u10 10) u74 74),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨Z3147,Z7359,Z3147,Z3147⟩,Z4050⟩⟩,⟨⟨⟨Z186,Z4314,Z186,Z186⟩,⟨(R u96 Z1247 96),Z5506,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2231,Z7065,Z2231,Z2231⟩,⟨Z3456,(R (R Z7526 u82 82) u118 118),Z3456,Z3456⟩⟩,⟨⟨(R (R Z404 u80 80) u104 104),Z4526,(R (R Z404 u80 80) u104 104),(R (R Z404 u80 80) u104 104)⟩,⟨(R u21 Z1483 21),(R Z6717 u82 82),(R u21 Z1483 21),(R u21 Z1483 21)⟩,⟨Z2647,Z7172,Z2647,Z2647⟩,⟨Z3658,(R (R Z7718 u89 89) u118 118),Z3658,Z3658⟩⟩,⟨⟨(R Z693 u10 10),Z4749,(R Z693 u10 10),(R Z693 u10 10)⟩,⟨(R u32 Z1642 32),(R Z6830 u89 89),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨Z2994,(R (R Z7272 u10 10) u74 74),Z2994,Z2994⟩,Z3862⟩,⟨⟨(R Z1039 u82 82),Z5193,(R Z1039 u82 82),(R Z1039 u82 82)⟩,⟨(R Z1948 u37 37),Z6943,(R Z1948 u37 37),(R Z1948 u37 37)⟩,⟨(R (R (R Z3210 u110 110) u118 118) u128 128),Z7396,(R (R (R Z3210 u110 110) u118 118) u128 128),(R (R (R Z3210 u110 110) u118 118) u128 128)⟩,Z4102⟩⟩,⟨⟨⟨Z267,Z4354,Z267,Z267⟩,⟨(R (R (R Z1358 u74 74) u82 82) u89 89),Z6039,(R (R (R Z1358 u74 74) u82 82) u89 89),(R (R (R Z1358 u74 74) u82 82) u89 89)⟩,⟨Z2307,(R Z7086 u82 82),Z2307,Z2307⟩,⟨Z3501,(R (R Z7558 u82 82) u118 118),Z3501,Z3501⟩⟩,⟨⟨Z539,Z4575,Z539,Z539⟩,⟨(R u32 Z1523 32),(R Z6743 u118 118),(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R Z2679 u115 115),(R (R Z7192 u10 10) u74 74),(R Z2679 u115 115),(R Z2679 u115 115)⟩,⟨Z3708,Z7751,Z3708,Z3708⟩⟩,⟨⟨Z761,Z4775,Z761,Z761⟩,⟨Z1749,Z6867,Z1749,Z1749⟩,⟨Z3041,Z7297,Z3041,Z3041⟩,Z3882⟩,⟨⟨(R u21 (R Z1067 u17 17) 21),Z5219,(R u21 (R Z1067 u17 17) 21),(R u21 (R Z1067 u17 17) 21)⟩,⟨(R u48 Z2035 48),(R Z6983 u89 89),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z3317,Z7422,Z3317,Z3317⟩,Z4155⟩⟩,⟨⟨⟨Z308,Z4410,Z308,Z308⟩,⟨Z1406,(R (R Z6193 u10 10) u74 74),Z1406,Z1406⟩,⟨(R u48 Z2361 48),(R Z7121 u89 89),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3540,Z7596,Z3540,Z3540⟩⟩,⟨⟨(R (R Z591 u10 10) u44 44),Z4638,(R (R Z591 u10 10) u44 44),(R (R Z591 u10 10) u44 44)⟩,⟨(R u96 Z1561 96),(R Z6765 u82 82),(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u119 Z2823 119),(R (R (R Z7213 u10 10) u74 74) u82 82),(R u119 Z2823 119),(R u119 Z2823 119)⟩,⟨Z3763,(R Z7789 u118 118),Z3763,Z3763⟩⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z4906,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨(R (R (R Z1815 u67 67) u97 97) u115 115),Z6891,(R (R (R Z1815 u67 67) u97 97) u115 115),(R (R (R Z1815 u67 67) u97 97) u115 115)⟩,⟨(R u108 Z3092 108),Z7322,(R u108 Z3092 108),(R u108 Z3092 108)⟩,Z3998⟩,⟨⟨(R (R (R Z1146 u82 82) u85 85) u118 118),Z5271,(R (R (R Z1146 u82 82) u85 85) u118 118),(R (R (R Z1146 u82 82) u85 85) u118 118)⟩,⟨Z2128,Z7016,Z2128,Z2128⟩,⟨Z3339,Z7455,Z3339,Z3339⟩,Z4211⟩⟩⟩,⟨⟨⟨⟨Z158,Z4275,Z158,Z158⟩,⟨(R u32 Z1218 32),Z5460,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2206,(R (R (R Z7048 u10 10) u74 74) u118 118),Z2206,Z2206⟩,⟨Z3433,(R Z7499 u82 82),Z3433,Z3433⟩⟩,⟨⟨Z360,Z4486,Z360,Z360⟩,⟨(R u96 Z1445 96),Z6409,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u57 57),Z7155,(R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u57 57),(R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u57 57)⟩,⟨Z3635,(R Z7695 u89 89),Z3635,Z3635⟩⟩,⟨⟨Z651,Z4714,Z651,Z651⟩,⟨(R u96 Z1606 96),(R Z6800 u82 82),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨Z2965,(R (R Z7250 u10 10) u74 74),Z2965,Z2965⟩,Z3832⟩,⟨⟨Z1014,Z5064,Z1014,Z1014⟩,⟨Z1860,Z6917,Z1860,Z1860⟩,⟨(R Z3156 u117 117),(R Z7365 u118 118),(R Z3156 u117 117),(R Z3156 u117 117)⟩,Z4062⟩⟩,⟨⟨⟨(R Z191 u67 67),Z4326,(R Z191 u67 67),(R Z191 u67 67)⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z5610,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨(R u112 (R u108 Z2273 108) 112),(R Z7071 u89 89),(R u112 (R u108 Z2273 108) 112),(R u112 (R u108 Z2273 108) 112)⟩,⟨Z3463,(R Z7532 u82 82),Z3463,Z3463⟩⟩,⟨⟨(R u65 Z450 65),Z4538,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1489,(R Z6726 u118 118),Z1489,Z1489⟩,⟨Z2665,(R (R (R Z7177 u10 10) u74 74) u89 89),Z2665,Z2665⟩,⟨Z3680,(R (R Z7725 u89 89) u118 118),Z3680,Z3680⟩⟩,⟨⟨Z705,Z4757,Z705,Z705⟩,⟨(R u96 Z1648 96),(R Z6837 u89 89),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨Z2998,(R (R (R Z7278 u10 10) u74 74) u118 118),Z2998,Z2998⟩,Z3868⟩,⟨⟨(R u21 Z1045 21),Z5200,(R u21 Z1045 21),(R u21 Z1045 21)⟩,⟨Z1984,(R Z6949 u82 82),Z1984,Z1984⟩,⟨Z3234,(R Z7402 u82 82),Z3234,Z3234⟩,Z4118⟩⟩,⟨⟨⟨Z287,Z4363,Z287,Z287⟩,⟨Z1369,Z6105,Z1369,Z1369⟩,⟨Z2318,(R Z7092 u82 82),Z2318,Z2318⟩,⟨Z3508,(R Z7565 u82 82),Z3508,Z3508⟩⟩,⟨⟨Z548,Z4586,Z548,Z548⟩,⟨(R u32 Z1533 32),(R (R Z6749 u10 10) u74 74),(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2737,(R (R (R Z7197 u10 10) u74 74) u118 118),Z2737,Z2737⟩,⟨Z3721,(R Z7760 u118 118),Z3721,Z3721⟩⟩,⟨⟨(R (R Z773 u80 80) u111 111),Z4782,(R (R Z773 u80 80) u111 111),(R (R Z773 u80 80) u111 111)⟩,⟨(R Z1760 u97 97),Z6873,(R Z1760 u97 97),(R Z1760 u97 97)⟩,⟨(R Z3049 u115 115),Z7305,(R Z3049 u115 115),(R Z3049 u115 115)⟩,Z3886⟩,⟨⟨(R u21 Z1099 21),Z5226,(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨(R u48 Z2044 48),(R Z6990 u89 89),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z3321,(R Z7438 u89 89),Z3321,Z3321⟩,Z4166⟩⟩,⟨⟨⟨Z316,Z4426,Z316,Z316⟩,⟨(R Z1410 u89 89),(R (R Z6221 u10 10) u74 74),(R Z1410 u89 89),(R Z1410 u89 89)⟩,⟨(R u48 Z2402 48),(R Z7126 u89 89),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3560,Z7602,Z3560,Z3560⟩⟩,⟨⟨(R (R Z612 u74 74) u80 80),Z4650,(R (R Z612 u74 74) u80 80),(R (R Z612 u74 74) u80 80)⟩,⟨(R u32 Z1574 32),Z6773,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u119 (R (R Z2836 u115 115) u117 117) 119),(R (R Z7218 u10 10) u74 74),(R u119 (R (R Z2836 u115 115) u117 117) 119),(R u119 (R (R Z2836 u115 115) u117 117) 119)⟩,⟨Z3769,Z7796,Z3769,Z3769⟩⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z4924,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z1821,(R Z6896 u118 118),Z1821,Z1821⟩,⟨Z3105,Z7330,Z3105,Z3105⟩,Z4011⟩,⟨⟨(R Z1173 u55 55),Z5418,(R Z1173 u55 55),(R Z1173 u55 55)⟩,⟨(R Z2134 u97 97),Z7024,(R Z2134 u97 97),(R Z2134 u97 97)⟩,⟨Z3375,(R Z7469 u118 118),Z3375,Z3375⟩,Z4222⟩⟩⟩,⟨⟨⟨⟨(R (R Z164 u2 2) u3 3),Z4290,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨(R u96 Z1232 96),Z5469,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R Z2214 u44 44),Z7053,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3439,(R (R Z7516 u82 82) u89 89),Z3439,Z3439⟩⟩,⟨⟨Z378,Z4502,Z378,Z378⟩,⟨(R u96 Z1452 96),Z6533,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R (R (R u113 (R Z2521 u97 97) 113) u115 115) u117 117),Z7160,(R (R (R u113 (R Z2521 u97 97) 113) u115 115) u117 117),(R (R (R u113 (R Z2521 u97 97) 113) u115 115) u117 117)⟩,⟨Z3642,(R (R Z7700 u89 89) u118 118),Z3642,Z3642⟩⟩,⟨⟨Z660,Z4733,Z660,Z660⟩,⟨(R u32 Z1629 32),(R Z6805 u82 82),(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨Z2973,(R (R Z7255 u10 10) u74 74),Z2973,Z2973⟩,Z3852⟩,⟨⟨Z1023,Z5069,Z1023,Z1023⟩,⟨(R (R u101 (R Z1918 u97 97) 101) u117 117),Z6925,(R (R u101 (R Z1918 u97 97) 101) u117 117),(R (R u101 (R Z1918 u97 97) 101) u117 117)⟩,⟨Z3181,(R Z7378 u118 118),Z3181,Z3181⟩,Z4074⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4334,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨Z1314,Z5666,Z1314,Z1314⟩,⟨(R u112 (R u108 Z2280 108) 112),Z7076,(R u112 (R u108 Z2280 108) 112),(R u112 (R u108 Z2280 108) 112)⟩,⟨Z3488,(R Z7537 u82 82),Z3488,Z3488⟩⟩,⟨⟨Z519,Z4550,Z519,Z519⟩,⟨(R (R Z1514 u85 85) u89 89),Z6733,(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨Z2670,(R (R Z7182 u10 10) u74 74),Z2670,Z2670⟩,⟨Z3688,Z7734,Z3688,Z3688⟩⟩,⟨⟨(R (R Z721 u80 80) u110 110),Z4763,(R (R Z721 u80 80) u110 110),(R (R Z721 u80 80) u110 110)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6843 u118 118),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z3009,(R (R (R Z7284 u10 10) u74 74) u118 118),Z3009,Z3009⟩,Z3872⟩,⟨⟨(R u21 Z1052 21),Z5209,(R u21 Z1052 21),(R u21 Z1052 21)⟩,⟨(R (R Z2001 u37 37) u55 55),(R Z6957 u82 82),(R (R Z2001 u37 37) u55 55),(R (R Z2001 u37 37) u55 55)⟩,⟨Z3250,(R Z7408 u82 82),Z3250,Z3250⟩,Z4130⟩⟩,⟨⟨⟨Z292,Z4378,Z292,Z292⟩,⟨Z1376,Z6129,Z1376,Z1376⟩,⟨Z2340,Z7098,Z2340,Z2340⟩,⟨Z3517,(R Z7582 u89 89),Z3517,Z3517⟩⟩,⟨⟨(R Z560 u67 67),Z4610,(R Z560 u67 67),(R Z560 u67 67)⟩,⟨(R u96 Z1547 96),(R (R Z6754 u10 10) u74 74),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2748,(R (R (R Z7202 u10 10) u74 74) u82 82),Z2748,Z2748⟩,⟨Z3739,Z7776,Z3739,Z3739⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4803,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1765,Z6881,Z1765,Z1765⟩,⟨(R Z3073 u44 44),(R Z7310 u82 82),(R Z3073 u44 44),(R Z3073 u44 44)⟩,Z3978⟩,⟨⟨(R u21 Z1105 21),Z5239,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R u48 Z2050 48),Z6995,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z3325,Z7444,Z3325,Z3325⟩,Z4186⟩⟩,⟨⟨⟨(R Z323 u3 3),Z4442,(R Z323 u3 3),(R Z323 u3 3)⟩,⟨(R u32 Z1414 32),Z6255,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u48 Z2406 48),Z7131,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3579,Z7615,Z3579,Z3579⟩⟩,⟨⟨Z628,Z4666,Z628,Z628⟩,⟨(R u32 Z1578 32),(R Z6782 u89 89),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R Z2865 u55 55),(R (R Z7224 u10 10) u74 74),(R Z2865 u55 55),(R Z2865 u55 55)⟩,⟨Z3794,(R Z7826 u118 118),Z3794,Z3794⟩⟩,⟨⟨(R (R Z985 u67 67) u115 115),Z4935,(R (R Z985 u67 67) u115 115),(R (R Z985 u67 67) u115 115)⟩,⟨(R Z1839 u44 44),(R (R Z6901 u10 10) u74 74),(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨Z3121,(R Z7346 u89 89),Z3121,Z3121⟩,Z4022⟩,⟨⟨(R u119 Z1192 119),Z5433,(R u119 Z1192 119),(R u119 Z1192 119)⟩,⟨Z2144,(R Z7030 u118 118),Z2144,Z2144⟩,⟨Z3386,(R Z7474 u118 118),Z3386,Z3386⟩,Z4231⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z4254,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u32 Z1203 32),Z5438,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2170,(R (R (R Z7039 u10 10) u74 74) u82 82),Z2170,Z2170⟩,⟨Z3397,(R Z7482 u118 118),Z3397,Z3397⟩⟩,⟨⟨Z346,Z4462,Z346,Z346⟩,⟨(R u32 Z1425 32),(R Z6307 u89 89),(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u48 Z2411 48),Z7138,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3616,Z7630,Z3616,Z3616⟩⟩,⟨⟨(R Z639 u9 9),Z4686,(R Z639 u9 9),(R Z639 u9 9)⟩,⟨(R u96 Z1599 96),Z6791,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u113 Z2930 113),(R (R (R Z7241 u10 10) u74 74) u89 89),(R u113 Z2930 113),(R u113 Z2930 113)⟩,⟨Z3817,(R Z7836 u118 118),Z3817,Z3817⟩⟩,⟨⟨Z991,Z4989,Z991,Z991⟩,⟨Z1847,(R (R Z6907 u10 10) u74 74),Z1847,Z1847⟩,⟨Z3134,Z7353,Z3134,Z3134⟩,Z4039⟩⟩,⟨⟨⟨Z182,Z4303,Z182,Z182⟩,⟨(R u96 Z1242 96),Z5492,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u108 Z2224 108),Z7061,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3452,(R Z7522 u82 82),Z3452,Z3452⟩⟩,⟨⟨Z391,Z4518,Z391,Z391⟩,⟨Z1466,Z6707,Z1466,Z1466⟩,⟨Z2628,(R Z7166 u118 118),Z2628,Z2628⟩,⟨Z3652,(R (R Z7713 u89 89) u118 118),Z3652,Z3652⟩⟩,⟨⟨(R Z670 u69 69),Z4738,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u32 Z1637 32),Z6816,(R u32 Z1637 32),(R u32 Z1637 32)⟩,⟨Z2989,(R (R Z7262 u10 10) u74 74),Z2989,Z2989⟩,Z3859⟩,⟨⟨(R Z1036 u82 82),Z5158,(R Z1036 u82 82),(R Z1036 u82 82)⟩,⟨Z1924,Z6937,Z1924,Z1924⟩,⟨(R (R Z3206 u118 118) u128 128),(R Z7389 u118 118),(R (R Z3206 u118 118) u128 128),(R (R Z3206 u118 118) u128 128)⟩,Z4091⟩⟩,⟨⟨⟨Z261,Z4343,Z261,Z261⟩,⟨(R (R (R Z1354 u74 74) u82 82) u89 89),Z5955,(R (R (R Z1354 u74 74) u82 82) u89 89),(R (R (R Z1354 u74 74) u82 82) u89 89)⟩,⟨(R u108 Z2292 108),(R Z7082 u82 82),(R u108 Z2292 108),(R u108 Z2292 108)⟩,⟨Z3496,(R Z7551 u82 82),Z3496,Z3496⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z4566,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u32 Z1520 32),Z6739,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R Z2676 u115 115),(R (R (R Z7188 u10 10) u74 74) u82 82),(R Z2676 u115 115),(R Z2676 u115 115)⟩,⟨Z3704,Z7740,Z3704,Z3704⟩⟩,⟨⟨Z747,Z4771,Z747,Z747⟩,⟨(R (R Z1735 u2 2) u50 50),Z6855,(R (R Z1735 u2 2) u50 50),(R (R Z1735 u2 2) u50 50)⟩,⟨Z3032,(R (R Z7292 u10 10) u74 74),Z3032,Z3032⟩,Z3879⟩,⟨⟨(R u21 (R Z1063 u17 17) 21),Z5215,(R u21 (R Z1063 u17 17) 21),(R u21 (R Z1063 u17 17) 21)⟩,⟨(R u119 (R u101 Z2019 101) 119),Z6969,(R u119 (R u101 Z2019 101) 119),(R u119 (R u101 Z2019 101) 119)⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7416,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩,Z4146⟩⟩,⟨⟨⟨(R Z297 u69 69),Z4398,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z1403,(R Z6151 u118 118),Z1403,Z1403⟩,⟨(R u48 Z2352 48),Z7106,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3525,Z7590,Z3525,Z3525⟩⟩,⟨⟨(R (R Z587 u10 10) u44 44),Z4627,(R (R Z587 u10 10) u44 44),(R (R Z587 u10 10) u44 44)⟩,⟨(R u96 Z1558 96),(R (R Z6761 u10 10) u74 74),(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R Z2759 u50 50),(R (R (R Z7209 u10 10) u74 74) u82 82),(R Z2759 u50 50),(R Z2759 u50 50)⟩,⟨Z3760,(R Z7782 u118 118),Z3760,Z3760⟩⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z4810,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨(R (R Z1791 u3 3) u51 51),Z6886,(R (R Z1791 u3 3) u51 51),(R (R Z1791 u3 3) u51 51)⟩,⟨(R u108 Z3081 108),(R Z7317 u82 82),(R u108 Z3081 108),(R u108 Z3081 108)⟩,Z3990⟩,⟨⟨(R (R (R Z1143 u82 82) u85 85) u118 118),Z5258,(R (R (R Z1143 u82 82) u85 85) u118 118),(R (R (R Z1143 u82 82) u85 85) u118 118)⟩,⟨(R (R Z2109 u9 9) u57 57),Z7003,(R (R Z2109 u9 9) u57 57),(R (R Z2109 u9 9) u57 57)⟩,⟨Z3333,Z7451,Z3333,Z3333⟩,Z4202⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z4266,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u32 Z1212 32),Z5442,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2203,(R (R Z7044 u10 10) u74 74),Z2203,Z2203⟩,⟨Z3428,(R Z7492 u82 82),Z3428,Z3428⟩⟩,⟨⟨(R (R Z352 u67 67) u69 69),Z4474,(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,⟨(R u32 Z1432 32),(R Z6373 u82 82),(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u48 Z2469 48),Z7144,(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨Z3620,(R Z7690 u89 89),Z3620,Z3620⟩⟩,⟨⟨Z647,Z4706,Z647,Z647⟩,⟨(R u96 Z1603 96),(R Z6796 u82 82),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2958,(R (R (R Z7246 u10 10) u74 74) u89 89),Z2958,Z2958⟩,⟨Z3829,Z7852,Z3829,Z3829⟩⟩,⟨⟨Z1005,Z5059,Z1005,Z1005⟩,⟨Z1854,(R (R (R Z6912 u10 10) u74 74) u118 118),Z1854,Z1854⟩,⟨(R Z3152 u117 117),Z7360,(R Z3152 u117 117),(R Z3152 u117 117)⟩,Z4054⟩⟩,⟨⟨⟨(R Z188 u67 67),Z4318,(R Z188 u67 67),(R Z188 u67 67)⟩,⟨Z1255,Z5591,Z1255,Z1255⟩,⟨Z2235,Z7066,Z2235,Z2235⟩,⟨Z3458,(R Z7528 u82 82),Z3458,Z3458⟩⟩,⟨⟨(R (R Z405 u80 80) u104 104),Z4530,(R (R Z405 u80 80) u104 104),(R (R Z405 u80 80) u104 104)⟩,⟨(R u21 Z1484 21),Z6718,(R u21 Z1484 21),(R u21 Z1484 21)⟩,⟨Z2648,(R (R Z7173 u10 10) u74 74),Z2648,Z2648⟩,⟨Z3660,(R Z7721 u89 89),Z3660,Z3660⟩⟩,⟨⟨(R Z694 u10 10),Z4751,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R u96 Z1643 96),(R Z6832 u89 89),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2995,(R (R (R Z7273 u10 10) u74 74) u118 118),Z2995,Z2995⟩,Z3863⟩,⟨⟨Z1040,Z5194,Z1040,Z1040⟩,⟨(R u101 Z1957 101),Z6945,(R u101 Z1957 101),(R u101 Z1957 101)⟩,⟨Z3211,Z7397,Z3211,Z3211⟩,Z4106⟩⟩,⟨⟨⟨(R Z270 u2 2),Z4358,(R Z270 u2 2),(R Z270 u2 2)⟩,⟨Z1360,(R Z6045 u82 82),Z1360,Z1360⟩,⟨Z2308,(R Z7088 u82 82),Z2308,Z2308⟩,⟨Z3503,(R (R Z7559 u82 82) u118 118),Z3503,Z3503⟩⟩,⟨⟨Z541,Z4578,Z541,Z541⟩,⟨(R u32 Z1530 32),Z6745,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u49 Z2686 49),(R (R Z7193 u10 10) u74 74),(R u49 Z2686 49),(R u49 Z2686 49)⟩,⟨Z3710,Z7752,Z3710,Z3710⟩⟩,⟨⟨Z762,Z4777,Z762,Z762⟩,⟨Z1752,(R Z6869 u118 118),Z1752,Z1752⟩,⟨Z3044,Z7298,Z3044,Z3044⟩,Z3883⟩,⟨⟨(R u21 (R Z1068 u17 17) 21),Z5222,(R u21 (R Z1068 u17 17) 21),(R u21 (R Z1068 u17 17) 21)⟩,⟨(R u48 Z2038 48),(R Z6985 u89 89),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z3318,(R Z7434 u89 89),Z3318,Z3318⟩,Z4158⟩⟩,⟨⟨⟨Z309,Z4414,Z309,Z309⟩,⟨(R Z1407 u89 89),(R (R Z6205 u10 10) u74 74),(R Z1407 u89 89),(R Z1407 u89 89)⟩,⟨(R u48 Z2362 48),(R Z7122 u89 89),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3553,Z7598,Z3553,Z3553⟩⟩,⟨⟨(R u108 Z600 108),Z4639,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨Z1570,Z6766,Z1570,Z1570⟩,⟨(R u119 Z2833 119),(R (R (R Z7214 u10 10) u74 74) u82 82),(R u119 Z2833 119),(R u119 Z2833 119)⟩,⟨Z3764,(R Z7790 u118 118),Z3764,Z3764⟩⟩,⟨⟨Z936,Z4921,Z936,Z936⟩,⟨(R (R (R Z1817 u67 67) u97 97) u115 115),Z6892,(R (R (R Z1817 u67 67) u97 97) u115 115),(R (R (R Z1817 u67 67) u97 97) u115 115)⟩,⟨(R u108 Z3094 108),Z7323,(R u108 Z3094 108),(R u108 Z3094 108)⟩,Z4002⟩,⟨⟨Z1148,Z5292,Z1148,Z1148⟩,⟨(R Z2130 u97 97),(R Z7017 u118 118),(R Z2130 u97 97),(R Z2130 u97 97)⟩,⟨Z3351,(R Z7456 u118 118),Z3351,Z3351⟩,Z4214⟩⟩⟩,⟨⟨⟨⟨Z159,Z4278,Z159,Z159⟩,⟨(R u32 Z1219 32),Z5464,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2209,(R (R Z7050 u10 10) u74 74),Z2209,Z2209⟩,⟨Z3434,(R (R Z7512 u82 82) u89 89),Z3434,Z3434⟩⟩,⟨⟨Z365,Z4490,Z365,Z365⟩,⟨(R u96 Z1446 96),Z6413,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u113 Z2508 113),Z7156,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3637,(R Z7696 u89 89),Z3637,Z3637⟩⟩,⟨⟨Z654,Z4722,Z654,Z654⟩,⟨(R u96 Z1607 96),(R (R Z6801 u82 82) u118 118),(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R (R Z2967 u50 50) u57 57),(R (R Z7251 u10 10) u74 74),(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩,Z3847⟩,⟨⟨Z1015,Z5065,Z1015,Z1015⟩,⟨(R u108 Z1864 108),(R Z6918 u82 82),(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨(R Z3157 u117 117),Z7367,(R Z3157 u117 117),(R Z3157 u117 117)⟩,Z4063⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4327,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1307,Z5636,Z1307,Z1307⟩,⟨(R u112 (R u108 Z2274 108) 112),Z7072,(R u112 (R u108 Z2274 108) 112),(R u112 (R u108 Z2274 108) 112)⟩,⟨Z3464,(R Z7533 u82 82),Z3464,Z3464⟩⟩,⟨⟨(R (R Z455 u74 74) u89 89),Z4542,(R (R Z455 u74 74) u89 89),(R (R Z455 u74 74) u89 89)⟩,⟨Z1502,Z6729,Z1502,Z1502⟩,⟨Z2666,(R (R Z7178 u10 10) u74 74),Z2666,Z2666⟩,⟨Z3683,(R (R Z7726 u89 89) u118 118),Z3683,Z3683⟩⟩,⟨⟨(R (R Z718 u74 74) u80 80),Z4758,(R (R Z718 u74 74) u80 80),(R (R Z718 u74 74) u80 80)⟩,⟨(R u96 Z1649 96),Z6839,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2999,(R (R Z7280 u10 10) u74 74),Z2999,Z2999⟩,Z3869⟩,⟨⟨(R u21 Z1046 21),Z5201,(R u21 Z1046 21),(R u21 Z1046 21)⟩,⟨Z1995,(R Z6950 u82 82),Z1995,Z1995⟩,⟨(R Z3235 u55 55),(R Z7404 u82 82),(R Z3235 u55 55),(R Z3235 u55 55)⟩,Z4122⟩⟩,⟨⟨⟨Z288,Z4366,Z288,Z288⟩,⟨Z1371,Z6109,Z1371,Z1371⟩,⟨(R Z2319 u37 37),(R Z7093 u82 82),(R Z2319 u37 37),(R Z2319 u37 37)⟩,⟨Z3509,(R Z7578 u89 89),Z3509,Z3509⟩⟩,⟨⟨Z550,Z4594,Z550,Z550⟩,⟨(R u32 Z1534 32),(R (R (R Z6750 u10 10) u74 74) u82 82),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2738,(R (R Z7199 u10 10) u74 74),Z2738,Z2738⟩,⟨Z3724,(R Z7762 u118 118),Z3724,Z3724⟩⟩,⟨⟨(R (R Z774 u80 80) u111 111),Z4784,(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,⟨(R Z1761 u97 97),(R Z6875 u118 118),(R Z1761 u97 97),(R Z1761 u97 97)⟩,⟨(R Z3051 u115 115),Z7306,(R Z3051 u115 115),(R Z3051 u115 115)⟩,Z3927⟩,⟨⟨(R u21 Z1101 21),Z5228,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨(R u48 Z2045 48),(R Z6991 u89 89),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z3322,(R (R Z7439 u89 89) u118 118),Z3322,Z3322⟩,Z4174⟩⟩,⟨⟨⟨Z320,Z4430,Z320,Z320⟩,⟨Z1411,(R (R Z6225 u10 10) u74 74),Z1411,Z1411⟩,⟨(R u48 Z2403 48),(R Z7127 u89 89),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3561,Z7603,Z3561,Z3561⟩⟩,⟨⟨Z618,Z4654,Z618,Z618⟩,⟨(R u32 Z1575 32),Z6776,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u119 (R (R Z2839 u115 115) u117 117) 119),(R (R Z7220 u10 10) u74 74),(R u119 (R (R Z2839 u115 115) u117 117) 119),(R u119 (R (R Z2839 u115 115) u117 117) 119)⟩,⟨Z3771,(R Z7818 u118 118),Z3771,Z3771⟩⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z4926,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z1822,Z6898,Z1822,Z1822⟩,⟨Z3108,Z7331,Z3108,Z3108⟩,Z4014⟩,⟨⟨(R u119 Z1181 119),Z5423,(R u119 Z1181 119),(R u119 Z1181 119)⟩,⟨(R Z2135 u97 97),Z7025,(R Z2135 u97 97),(R Z2135 u97 97)⟩,⟨Z3378,Z7471,Z3378,Z3378⟩,Z4223⟩⟩⟩,⟨⟨⟨⟨(R (R Z165 u2 2) u3 3),Z4294,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨(R u96 Z1235 96),Z5470,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u108 Z2217 108),(R Z7054 u82 82),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z3445,(R (R (R Z7517 u82 82) u89 89) u118 118),Z3445,Z3445⟩⟩,⟨⟨Z379,Z4506,Z379,Z379⟩,⟨(R u96 Z1456 96),Z6541,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u113 Z2550 113),Z7161,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3644,(R Z7702 u89 89),Z3644,Z3644⟩⟩,⟨⟨Z663,Z4734,Z663,Z663⟩,⟨(R u32 Z1630 32),(R Z6807 u89 89),(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨Z2978,(R (R Z7256 u10 10) u74 74),Z2978,Z2978⟩,Z3854⟩,⟨⟨Z1024,Z5070,Z1024,Z1024⟩,⟨(R u101 (R (R Z1919 u69 69) u97 97) 101),Z6929,(R u101 (R (R Z1919 u69 69) u97 97) 101),(R u101 (R (R Z1919 u69 69) u97 97) 101)⟩,⟨Z3182,Z7380,Z3182,Z3182⟩,Z4078⟩⟩,⟨⟨⟨(R u21 (R u1 Z206 1) 21),Z4335,(R u21 (R u1 Z206 1) 21),(R u21 (R u1 Z206 1) 21)⟩,⟨Z1316,Z5757,Z1316,Z1316⟩,⟨(R u112 (R u108 Z2281 108) 112),(R Z7077 u118 118),(R u112 (R u108 Z2281 108) 112),(R u112 (R u108 Z2281 108) 112)⟩,⟨Z3489,(R Z7538 u82 82),Z3489,Z3489⟩⟩,⟨⟨Z522,Z4551,Z522,Z522⟩,⟨(R Z1515 u89 89),(R Z6734 u82 82),(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨Z2672,(R (R (R Z7183 u10 10) u74 74) u118 118),Z2672,Z2672⟩,⟨Z3697,Z7735,Z3697,Z3697⟩⟩,⟨⟨(R (R (R Z723 u74 74) u80 80) u110 110),Z4765,(R (R (R Z723 u74 74) u80 80) u110 110),(R (R (R Z723 u74 74) u80 80) u110 110)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6849,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z3018,(R (R (R Z7285 u10 10) u74 74) u118 118),Z3018,Z3018⟩,Z3873⟩,⟨⟨(R u21 Z1056 21),Z5211,(R u21 Z1056 21),(R u21 Z1056 21)⟩,⟨(R Z2002 u55 55),(R Z6958 u82 82),(R Z2002 u55 55),(R Z2002 u55 55)⟩,⟨(R u119 Z3252 119),(R Z7409 u82 82),(R u119 Z3252 119),(R u119 Z3252 119)⟩,Z4131⟩⟩,⟨⟨⟨Z293,Z4379,Z293,Z293⟩,⟨Z1378,Z6133,Z1378,Z1378⟩,⟨(R u101 Z2341 101),Z7100,(R u101 Z2341 101),(R u101 Z2341 101)⟩,⟨Z3519,(R (R Z7583 u89 89) u118 118),Z3519,Z3519⟩⟩,⟨⟨(R Z562 u67 67),Z4614,(R Z562 u67 67),(R Z562 u67 67)⟩,⟨(R u96 Z1548 96),(R (R Z6755 u10 10) u74 74),(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2749,(R (R (R (R Z7204 u10 10) u74 74) u82 82) u89 89),Z2749,Z2749⟩,⟨Z3741,(R Z7777 u118 118),Z3741,Z3741⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4806,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1770,Z6882,Z1770,Z1770⟩,⟨(R Z3075 u44 44),(R Z7311 u82 82),(R Z3075 u44 44),(R Z3075 u44 44)⟩,Z3979⟩,⟨⟨Z1112,Z5240,Z1112,Z1112⟩,⟨Z2083,Z6998,Z2083,Z2083⟩,⟨Z3326,Z7446,Z3326,Z3326⟩,Z4190⟩⟩,⟨⟨⟨(R Z326 u3 3),Z4446,(R Z326 u3 3),(R Z326 u3 3)⟩,⟨(R u32 Z1418 32),Z6257,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u48 Z2407 48),(R Z7132 u118 118),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3591,Z7616,Z3591,Z3591⟩⟩,⟨⟨Z632,Z4670,Z632,Z632⟩,⟨(R u32 Z1579 32),Z6784,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R (R (R Z2892 u104 104) u118 118) u128 128),(R (R Z7225 u10 10) u74 74),(R (R (R Z2892 u104 104) u118 118) u128 128),(R (R (R Z2892 u104 104) u118 118) u128 128)⟩,⟨Z3799,Z7830,Z3799,Z3799⟩⟩,⟨⟨(R (R Z986 u67 67) u115 115),Z4936,(R (R Z986 u67 67) u115 115),(R (R Z986 u67 67) u115 115)⟩,⟨(R Z1840 u44 44),(R (R Z6902 u10 10) u74 74),(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨(R Z3127 u57 57),(R Z7347 u89 89),(R Z3127 u57 57),(R Z3127 u57 57)⟩,Z4023⟩,⟨⟨(R u119 Z1193 119),Z5434,(R u119 Z1193 119),(R u119 Z1193 119)⟩,⟨(R (R Z2159 u10 10) u44 44),Z7034,(R (R Z2159 u10 10) u44 44),(R (R Z2159 u10 10) u44 44)⟩,⟨Z3388,Z7477,Z3388,Z3388⟩,Z4234⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32869 ok32869)
