import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H2_R1_H3_R1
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
private def s18281 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 7600959373956556062766) (lf 57349) (lf 57349)) (node (lf 1417261) (lf 666607514997129224) (lf 1417261) (lf 1417261)) (lf 47834326425623) (lf 3408145)) (node (node (lf 11476787339) (lf 9298113878533520130106) (lf 11476787339) (lf 11476787339)) (node (lf 11437512784544570728470) (lf 6272568603073497448462) (lf 11437512784544570728470) (lf 11437512784544570728470)) (lf 6376054863) (lf 3293523)) (node (node (lf 29139004497941) (lf 1157503178686709768) (lf 29139004497941) (lf 29139004497941)) (node (lf 12819226783) (lf 115459727441956) (lf 12819226783) (lf 12819226783)) (lf 16980517069) (lf 9297933711458680799248)) (node (node (lf 10551960966121102950414) (lf 1157518573728776228) (lf 10551960966121102950414) (lf 10551960966121102950414)) (lf 6375989319) (lf 13872528070710259286072) (lf 9371783744745506291740))) (node (node (node (lf 1543577607) (lf 9371927869829187059758) (lf 1543577607) (lf 1543577607)) (node (lf 61026184060971) (lf 115457848393736) (lf 61026184060971) (lf 61026184060971)) (lf 9076798002144061571222) (lf 3490077)) (node (node (lf 95118293082253) (lf 9298122893429356281928) (lf 95118293082253) (lf 95118293082253)) (node (lf 12416622761) (lf 137448483930126) (lf 12416622761) (lf 12416622761)) (lf 761945) (lf 3285391)) (node (node (lf 954862087519248530) (lf 1157518572118163468) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 1515681) (lf 16509747250) (lf 1515681) (lf 1515681)) (lf 140203907735727) (lf 9372080975723843518480)) (node (node (lf 1319069) (lf 1157562554597195818) (lf 1319069) (lf 1319069)) (lf 5436465169) (lf 9372081034554964132026) (lf 7600959365160463040542))) (node (node (node (lf 22541129293831) (lf 9298113875234985246772) (lf 22541129293831) (lf 22541129293831)) (node (lf 3288719405) (lf 5534689831825006821388) (lf 3288719405) (lf 3288719405)) (lf 14564368585) (lf 3277107)) (node (node (lf 113811198713999) (lf 9298140911126400680014) (lf 113811198713999) (lf 113811198713999)) (node (lf 1548349) (lf 1107963581578412046) (lf 1548349) (lf 1548349)) (lf 9445732885817342951584) (lf 3449251)) (node (node (lf 100615985488019) (lf 1157555955648282638) (lf 100615985488019) (lf 100615985488019)) (node (lf 1468220762355195910) (lf 137455463252086) (lf 1468220762355195910) (lf 1468220762355195910)) (lf 1990867) (lf 8043618169236979400728)) (node (node (lf 12282355847) (lf 1157560358258262098) (lf 12282355847) (lf 12282355847)) (lf 1728595) (lf 9445881521099733975230) (lf 9150512894450206359592))) (node (node (node (lf 110511187435657) (lf 9298122883533751631926) (lf 110511187435657) (lf 110511187435657)) (node (lf 16174686377) (lf 115458116829196) (lf 16174686377) (lf 16174686377)) (lf 6241869853) (lf 3260743)) (node (node (lf 44531361898505) (lf 9150666042126304673878) (lf 44531361898505) (lf 44531361898505)) (node (lf 1564735) (lf 10066739222) (lf 1564735) (lf 1564735)) (lf 8121032777) (lf 3383707)) (node (node (lf 101715094462601) (lf 11409825834) (lf 101715094462601) (lf 101715094462601)) (node (lf 14027399305) (lf 1071965570348154950) (lf 14027399305) (lf 14027399305)) (lf 69827109511255) (lf 9298140881439586730008)) (node (node (lf 101716168319113) (lf 630578721601978376) (lf 101716168319113) (lf 101716168319113)) (lf 12544200349672429731860) (lf 3293443) (lf 8855364991469339918380)))) (node (node (node (node (lf 1138823) (lf 8043708253324154880046) (lf 1138823) (lf 1138823)) (node (lf 97318390292645) (lf 8781316786604770230280) (lf 97318390292645) (lf 97318390292645)) (lf 103366625961301253300994070) (lf 3522833)) (node (node (lf 42332338626565) (lf 8855419042361449857082) (lf 42332338626565) (lf 42332338626565)) (node (lf 16577454263) (lf 675618016410648590) (lf 16577454263) (lf 16577454263)) (lf 6375989279) (lf 3490133)) (node (node (lf 46732801155093) (lf 1157540562082611208) (lf 46732801155093) (lf 46732801155093)) (node (lf 499761) (lf 137449960325156) (lf 499761) (lf 499761)) (lf 138554573144268) (lf 7896026197850478526480)) (node (node (lf 105014031999119) (lf 1157555957124677668) (lf 105014031999119) (lf 105014031999119)) (lf 61028197523471) (lf 1153058410315055288) (lf 9298113862040845713436))) (node (node (node (lf 4764917767) (lf 7379517383576880857140) (lf 4764917767) (lf 4764917767)) (node (lf 11142328850567662002190) (lf 137448081276936) (lf 11142328850567662002190) (lf 11142328850567662002190)) (lf 1777753) (lf 3178789)) (node (node (lf 774704907479523466) (lf 9372026963314640552008) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 16711622825) (lf 9076563774274997141518) (lf 16711622825) (lf 16711622825)) (lf 1827025) (lf 3441009)) (node (node (lf 47830836387863) (lf 1157562552583929868) (lf 47830836387863) (lf 47830836387863)) (node (lf 2105505) (lf 130855172161606) (lf 2105505) (lf 2105505)) (lf 9372026984762366017742) (lf 7379409281792660979736)) (node (node (lf 3557138469) (lf 141303753916466) (lf 3557138469) (lf 3557138469)) (lf 5436416017) (lf 1711438235534327868) (lf 9372080983420424912926))) (node (node (node (lf 22541666230281) (lf 9371909858729212428340) (lf 22541666230281) (lf 22541666230281)) (node (lf 3288702993) (lf 7305577262904345001996) (lf 3288702993) (lf 3288702993)) (lf 14564270233) (lf 3506485)) (node (node (lf 113811198828687) (lf 9372026966613175435342) (lf 113811198828687) (lf 113811198828687)) (node (lf 4094074925) (lf 90169885884436) (lf 4094074925) (lf 4094074925)) (lf 16242262246) (lf 3219847)) (node (node (lf 6715326495144419672198) (lf 1157533965818052628) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 127008023060679) (lf 8781596028473365381162) (lf 127008023060679) (lf 127008023060679)) (lf 16712098005) (lf 9298059816646293913624)) (node (node (lf 126456052433064) (lf 141303753916520) (lf 126456052433064) (lf 126456052433064)) (lf 185823505596499) (lf 1056895) (lf 9371927866530652176424))) (node (node (node (lf 900803498022609030) (lf 9372062982216054931510) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 168229171806259) (lf 137448349712396) (lf 168229171806259) (lf 168229171806259)) (lf 6241755165) (lf 3457353)) (node (node (lf 82209907429036952849072140) (lf 9298239996915272777818) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 4228309023) (lf 130851950936086) (lf 4228309023) (lf 4228309023)) (lf 62129453998121) (lf 6715299469142098378768)) (node (node (lf 7969822190145161576584) (lf 13288874054) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 1486237360290627594) (lf 1684412239320891446) (lf 6715326497336932417564)) (node (node (lf 1342097980676988938) (lf 5534662808028219293704) (lf 1342097980676988938) (lf 1342097980676988938)) (lf 14295916693) (lf 3416479) (lf 9298113870836938735660)))) (node (node (node (node (lf 872488965) (lf 9371873826633658515502) (lf 872488965) (lf 872488965)) (node (lf 11611234469) (lf 6272568599774962565128) (lf 11611234469) (lf 11611234469)) (lf 135804116164807) (lf 3408153)) (node (node (lf 42333143932933) (lf 9298239979323086733370) (lf 42333143932933) (lf 42333143932933)) (node (lf 8120639543) (lf 90169483231246) (lf 8120639543) (lf 8120639543)) (lf 17114587355) (lf 3375457)) (node (node (lf 117108257235091) (lf 1107974028146950152) (lf 117108257235091) (lf 117108257235091)) (node (lf 1564861) (lf 11409358890) (lf 1564861) (lf 1564861)) (lf 138554572898476) (lf 8043618164838932889616)) (node (node (lf 999903581619609742) (lf 93469293297706) (lf 999903581619609742) (lf 999903581619609742)) (lf 122609439662223) (lf 68727731871803) (lf 9297933719155262193694))) (node (node (node (lf 13355786375) (lf 7896107282434980642868) (lf 13355786375) (lf 13355786375)) (node (lf 12819226795) (lf 5460875833932270125068) (lf 12819226795) (lf 12819226795)) (lf 8120901717) (lf 3260715)) (node (node (lf 1171471) (lf 9372081008709192351820) (lf 1171471) (lf 1171471)) (node (lf 138001394393259) (lf 7748524301755060109326) (lf 138001394393259) (lf 138001394393259)) (lf 1810641) (lf 3539313)) (node (node (lf 100615582834835) (lf 738678859104550926) (lf 100615582834835) (lf 100615582834835)) (node (lf 1671368) (lf 130855977467986) (lf 1671368) (lf 1671368)) (lf 9372026984762097385646) (lf 7895990173451506008088)) (node (node (lf 11544101029) (lf 141300532576326) (lf 11544101029) (lf 11544101029)) (lf 16174948559) (lf 2089087) (lf 9297996775047603634216))) (node (node (node (lf 79791760605864921497911300) (lf 9372080995515052818484) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 11879702701) (lf 9076464693983683182604) (lf 11879702701) (lf 11879702701)) (lf 1126021967399051474) (lf 3375425)) (node (node (lf 7600842271574581174410) (lf 9298122900026426048596) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 8389107741) (lf 130851816718356) (lf 8389107741) (lf 8389107741)) (lf 16040911047) (lf 3342715)) (node (node (lf 7896026205551489900678) (lf 1157562553120800788) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 1646665) (lf 1126008766681628722) (lf 1646665) (lf 1646665)) (lf 16711852213) (lf 9371873814539030609944)) (node (node (lf 1384489) (lf 1157562559697469558) (lf 1384489) (lf 1384489)) (lf 133605361377491) (lf 2105599) (lf 7822230229749414133804))) (node (node (node (lf 1006739467) (lf 9371846811632964010042) (lf 1006739467) (lf 1006739467)) (node (lf 11363464596172608667668) (lf 9076870017950147264524) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 14832804045) (lf 3244363)) (node (node (lf 7674638256168252850316) (lf 9372081016405773746266) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 8523341855) (lf 7305676347593705472022) (lf 8523341855) (lf 8523341855)) (lf 1925291) (lf 6862891436130552741904)) (node (node (lf 10478164998020239958028) (lf 1319016) (lf 10478164998020239958028) (lf 10478164998020239958028)) (lf 1679437) (lf 140204310192311) (lf 6862963500321660567580)) (node (node (lf 96218878664843) (lf 7748272096877392019464) (lf 96218878664843) (lf 96218878664843)) (lf 14832803989) (lf 3547567) (lf 9372026947921477763116)))) (node (node (node (node (lf 2483134469) (lf 9371900848231422787630) (lf 2483134469) (lf 2483134469)) (node (lf 12684992677) (lf 90169080578056) (lf 12684992677) (lf 12684992677)) (lf 122609976533143) (lf 3522841)) (node (node (lf 112709673787531) (lf 8855365006862502707272) (lf 112709673787531) (lf 112709673787531)) (node (lf 8120639513) (lf 115458251046926) (lf 8120639513) (lf 8120639513)) (lf 17114587343) (lf 3514795)) (node (node (lf 117108525703317) (lf 1157507577001721868) (lf 117108525703317) (lf 117108525703317)) (node (lf 1548465) (lf 13288128562) (lf 1548465) (lf 1548465)) (lf 62129856700463) (lf 7600959357463881646096)) (node (node (lf 270365) (lf 1157540564364312618) (lf 270365) (lf 270365)) (lf 1071978771065200782) (lf 139105067229371) (lf 9297942726354516951070))) (node (node (node (lf 1237127) (lf 9298086853637220974644) (lf 1237127) (lf 1237127)) (node (lf 12819226767) (lf 639588116256112652) (lf 12819226767) (lf 12819226767)) (lf 14564384981) (lf 3506477)) (node (node (lf 43433863667727) (lf 9298122896727891165262) (lf 43433863667727) (lf 43433863667727)) (node (lf 137451705696443) (lf 945833994053369870) (lf 137451705696443) (lf 137451705696443)) (lf 2105561) (lf 3309943)) (node (node (lf 118208171548823) (lf 945844441963970574) (lf 118208171548823) (lf 118208171548823)) (node (lf 47834058006599) (lf 16509747304) (lf 47834058006599) (lf 47834058006599)) (lf 16175194321) (lf 9297969744653746339864)) (node (node (lf 11745435783) (lf 115459526295634) (lf 11745435783) (lf 11745435783)) (lf 14027432081) (lf 140204578889919) (lf 9371846801737359360040))) (node (node (node (lf 92919001325703) (lf 9371846809433940754486) (lf 92919001325703) (lf 92919001325703)) (node (lf 11879686313) (lf 90169349013516) (lf 11879686313) (lf 11879686313)) (lf 137453719216338) (lf 3522881)) (node (node (lf 9346855575561) (lf 9372026969911710318676) (lf 9346855575561) (lf 9346855575561)) (node (lf 12685058221) (lf 7748524305053594992660) (lf 12685058221) (lf 12685058221)) (lf 1892551) (lf 3441021)) (node (node (lf 84628054252200188107210772) (lf 1157560354231730198) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 12101532535098593320968) (lf 1108016358136594482) (lf 12101532535098593320968) (lf 12101532535098593320968)) (lf 136355683926196) (lf 9371900836136794882072)) (node (node (lf 12416524453) (lf 6272523563778688778248) (lf 12416524453) (lf 12416524453)) (lf 1089990970954113170) (lf 3195139) (lf 8043618180232095678508))) (node (node (node (lf 122891) (lf 8855364999165921312826) (lf 122891) (lf 122891)) (node (lf 12148056213) (lf 7748299121773691174926) (lf 12148056213) (lf 12148056213)) (lf 16980353181) (lf 3490125)) (node (node (lf 14161191059) (lf 1319041) (lf 14161191059) (lf 14161191059)) (node (lf 17114325179) (lf 9224263832052555104278) (lf 17114325179) (lf 17114325179)) (lf 16175161549) (lf 7526983229984559317008)) (node (node (lf 8117414157133615890572) (lf 16510099574) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 1810637) (lf 9150697582724241866934) (lf 9371765730346996776988)) (node (node (lf 1053944579064430763) (lf 9224011622776840503304) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 48934106587159) (lf 3178765) (lf 9297969756748374245422))))) (node (node (node (node (node (lf 90117) (lf 8855337970971087274030) (lf 90117) (lf 90117)) (node (lf 24741897609229) (lf 7305577260705321746440) (lf 24741897609229) (lf 24741897609229)) (lf 65426781003799) (lf 3440913)) (node (node (lf 93468018966667) (lf 8043744288718243676218) (lf 93468018966667) (lf 93468018966667)) (node (lf 12416639127) (lf 675618012786769934) (lf 12416639127) (lf 12416639127)) (lf 8523604055) (lf 3342675)) (node (node (lf 46731190542357) (lf 725160912994074632) (lf 46731190542357) (lf 46731190542357)) (node (lf 17114325167) (lf 11006705700) (lf 17114325167) (lf 17114325167)) (lf 16980517037) (lf 9371720687753653223440)) (node (node (lf 10551960982613844549654) (lf 891802896977936420) (lf 10551960982613844549654) (lf 10551960982613844549654)) (lf 7449731143) (lf 113643749955258445145505848) (lf 9371864809538799108124))) (node (node (node (lf 4764803079) (lf 9150666020136072118318) (lf 4764803079) (lf 4764803079)) (node (lf 61027123585067) (lf 9127657480) (lf 61027123585067) (lf 61027123585067)) (lf 9076770979996205891734) (lf 3359007)) (node (node (lf 112710479126669) (lf 9371909869724328706120) (lf 112710479126669) (lf 112710479126669)) (node (lf 12416622745) (lf 7305676343195658960910) (lf 12416622745) (lf 12416622745)) (lf 106390194915959185433296928) (lf 3309935)) (node (node (lf 954862087519273109) (lf 1157540562351046668) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 2105529) (lf 16778215474) (lf 2105529) (lf 2105529)) (lf 132507191861423) (lf 6715317487938654404632)) (node (node (lf 1319065) (lf 141301337702450) (lf 1319065) (lf 1319065)) (lf 7583965261) (lf 9298289549712696230074) (lf 9371900839435329765406))) (node (node (node (lf 13745036271621) (lf 9371900851529957670964) (lf 13745036271621) (lf 13745036271621)) (node (lf 3288719377) (lf 81373255860236) (lf 3288719377) (lf 3288719377)) (lf 16711885013) (lf 3309875)) (node (node (lf 96217938911371) (lf 9371927887421373104206) (lf 96217938911371) (lf 96217938911371)) (node (lf 4094124085) (lf 9076870019049658892302) (lf 4094124085) (lf 4094124085)) (lf 1925351) (lf 3473785)) (node (node (lf 118208171532435) (lf 1107974028549603342) (lf 118208171532435) (lf 118208171532435)) (node (lf 1468220762757849094) (lf 7748398213060121411620) (lf 1468220762757849094) (lf 1468220762757849094)) (lf 16846348531) (lf 9297996766251510611992)) (node (node (lf 15503646895) (lf 1157562557281550418) (lf 15503646895) (lf 15503646895)) (lf 50033618231379) (lf 9445881521099197104318) (lf 8855401018067335692328))) (node (node (node (lf 110512261177481) (lf 9298140897932261146678) (lf 110512261177481) (lf 110512261177481)) (node (lf 16174686353) (lf 9396092940) (lf 16174686353) (lf 16174686353)) (lf 6241820749) (lf 3293511)) (node (node (lf 44531361882121) (lf 9372026971011221946454) (lf 44531361882121) (lf 44531361882121)) (node (lf 4228341815) (lf 108861718052886) (lf 4228341815) (lf 4228341815)) (lf 8121032745) (lf 3408255)) (node (node (lf 119307280507017) (lf 17248370730) (lf 119307280507017) (lf 119307280507017)) (node (lf 14564270217) (lf 9224444009022999085138) (lf 14564270217) (lf 14564270217)) (lf 69827109511223) (lf 9371927857734559154200)) (node (node (lf 828759099802157192) (lf 8781280757807751200776) (lf 828759099802157192) (lf 828759099802157192)) (lf 1531274456747122708) (lf 3318163) (lf 9371873825534146887724)))) (node (node (node (node (lf 1204359) (lf 8855364992568851546158) (lf 1204359) (lf 1204359)) (node (lf 11879686315) (lf 9076464691784659927048) (lf 11879686315) (lf 11879686315)) (lf 119311441748167) (lf 3211543)) (node (node (lf 24740957921293) (lf 9150566947541339553850) (lf 24740957921293) (lf 24740957921293)) (node (lf 16577388695) (lf 8781325797102559870990) (lf 16577388695) (lf 16577388695)) (lf 8523603999) (lf 3539285)) (node (node (lf 46732801187861) (lf 141296371826696) (lf 46732801187861) (lf 46732801187861)) (node (lf 466993) (lf 11408916522) (lf 466993) (lf 466993)) (lf 138554573144236) (lf 9371765723749927010320)) (node (node (lf 122606218043535) (lf 1157560355171254308) (lf 122606218043535) (lf 122606218043535)) (lf 131405666967751) (lf 2056315) (lf 9372026939125384740892))) (node (node (node (lf 9597689991) (lf 7600878312461798129716) (lf 9597689991) (lf 9597689991)) (node (lf 11879702699) (lf 7748398197666958622728) (lf 11879702699) (lf 11879702699)) (lf 5973401685) (lf 3457321)) (node (node (lf 918820095555379338) (lf 9372081006510169096264) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 16711622809) (lf 891790796242960398) (lf 16711622809) (lf 16711622809)) (lf 2105567) (lf 3457393)) (node (node (lf 47832447000599) (lf 725160913396727822) (lf 47832447000599) (lf 47832447000599)) (node (lf 9445588753034933305504) (lf 135253218738246) (lf 9445588753034933305504) (lf 9445588753034933305504)) (lf 9372026984762366017710) (lf 7895918115857467949080)) (node (node (lf 10773132750418941878276) (lf 141304022384690) (lf 10773132750418941878276) (lf 10773132750418941878276)) (lf 7583965201) (lf 2072827) (lf 7600842277067709333544))) (node (node (node (lf 40133852274697) (lf 9298140896832749518900) (lf 40133852274697) (lf 40133852274697)) (node (lf 7583703085) (lf 7748299120674179547148) (lf 7583703085) (lf 7583703085)) (lf 16711884953) (lf 3359031)) (node (node (lf 6420178585566483398790) (lf 9372062995410194464846) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 8389107765) (lf 93468420816916) (lf 8389107765) (lf 8389107765)) (lf 860197) (lf 3244411)) (node (node (lf 7895918115861830975622) (lf 1157540562887917588) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1035941177416278150) (lf 9076743933653255077930) (lf 1035941177416278150) (lf 1035941177416278150)) (lf 16980533429) (lf 9371846792941266337816)) (node (node (lf 126455515512966) (lf 141304022384744) (lf 126455515512966) (lf 126455515512966)) (lf 120410953392339) (lf 1056893) (lf 9372026945722454507560))) (node (node (node (lf 900812294115631238) (lf 9372080996614564446262) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 1482805) (lf 7305676342096147333132) (lf 1482805) (lf 1482805)) (lf 8389369885) (lf 3490121)) (node (node (lf 82209907429036952849072136) (lf 9372026973210245202010) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 8523341879) (lf 135249997512726) (lf 8523341879) (lf 8523341879)) (lf 66527500509225) (lf 6862873421732043227152)) (node (node (lf 7969822190145161560200) (lf 17248600134) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 181424653697034) (lf 1684415537855774774) (lf 7526983236581629083676)) (node (node (lf 1342104577746755594) (lf 6272532570977943535624) (lf 1342104577746755594) (lf 1342104577746755594)) (lf 1777877) (lf 3449251) (lf 9371900847131911159852)))) (node (node (node (node (lf 1409359877) (lf 7896161322331974303790) (lf 1409359877) (lf 1409359877)) (node (lf 12684992683) (lf 675614714251886600) (lf 12684992683) (lf 12684992683)) (lf 118211661586583) (lf 3424537)) (node (node (lf 42334217805837) (lf 9372026955618059157562) (lf 42334217805837) (lf 42334217805837)) (node (lf 3825639449) (lf 93468018163726) (lf 3825639449) (lf 3825639449)) (lf 14967038159) (lf 3408225)) (node (node (lf 99516339626131) (lf 1157560353292206088) (lf 99516339626131) (lf 99516339626131)) (node (lf 1564849) (lf 130853293113386) (lf 1564849) (lf 1564849)) (lf 1957999) (lf 8855274904083629555728)) (node (node (lf 8191210140627843072142) (lf 141298653085738) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 131405532684431) (lf 69827243499579) (lf 9371720695450234617886))) (node (node (node (lf 10134610055) (lf 9298059832039456702516) (lf 10134610055) (lf 10134610055)) (node (lf 11745452175) (lf 5534662810227242549260) (lf 11745452175) (lf 11745452175)) (lf 5973385241) (lf 3309867)) (node (node (lf 25840603766799) (lf 8043744299713359953998) (lf 25840603766799) (lf 25840603766799)) (node (lf 138001528610987) (lf 891790798524825614) (lf 138001528610987) (lf 138001528610987)) (lf 2105565) (lf 3211639)) (node (node (lf 118207768879251) (lf 1157515273717448718) (lf 118207768879251) (lf 118207768879251)) (node (lf 1736904) (lf 135254024044626) (lf 1736904) (lf 1736904)) (lf 9372022478413690945710) (lf 8043564126041450856472)) (node (node (lf 12080971941) (lf 1157555959406379078) (lf 12080971941) (lf 12080971941)) (lf 14027448465) (lf 69827243729007) (lf 9371783751342576058408))) (node (node (node (lf 79791760605869319544422404) (lf 8043618185729653817398) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 11879702697) (lf 9224038646573628030988) (lf 11879702697) (lf 11879702697)) (lf 122060556427474) (lf 3408193)) (node (node (lf 7600842271574581174406) (lf 9371909876321398472788) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 12685107381) (lf 135249863294996) (lf 12685107381) (lf 12685107381)) (lf 1958119) (lf 3375485)) (node (node (lf 7896026205551422750854) (lf 10805755926) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 57729796874311) (lf 1071972167417741362) (lf 57729796874311) (lf 57729796874311)) (lf 16980287669) (lf 7896161310237346398232)) (node (node (lf 57727112224777) (lf 5239505895649074839560) (lf 57727112224777) (lf 57727112224777)) (lf 1089990970954121427) (lf 2105597) (lf 7896017206044386557996))) (node (node (node (lf 2885787659) (lf 8043699252721969889338) (lf 2885787659) (lf 2885787659)) (node (lf 12416622757) (lf 6272559595874242691086) (lf 12416622757) (lf 12416622757)) (lf 14832803997) (lf 3260747)) (node (node (lf 7674638256168252850312) (lf 9372063014101892137072) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 12819325111) (lf 7748398205363540017174) (lf 12819325111) (lf 12819325111)) (lf 16846282987) (lf 9371648630159615164432)) (node (node (lf 85837127663781805736230924) (lf 2105448) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 1495245659191222284) (lf 9372063017957968363734) (lf 9371720694350722990108)) (node (node (lf 102815948431499) (lf 639585920856735752) (lf 102815948431499) (lf 102815948431499)) (lf 1745045) (lf 3383707) (lf 9372080991117006307372)))) (node (node (node (node (lf 2483200005) (lf 9298122879135705120814) (lf 2483200005) (lf 2483200005)) (node (lf 11611185293) (lf 93467615510536) (lf 11611185293) (lf 11611185293)) (lf 135804116066455) (lf 3375389)) (node (node (lf 95118293049483) (lf 9150512912042392404040) (lf 95118293049483) (lf 95118293049483)) (node (lf 12416639157) (lf 9530310670) (lf 12416639157) (lf 12416639157)) (lf 14966972575) (lf 3539297)) (node (node (lf 117110136316053) (lf 10805673996) (lf 117110136316053) (lf 117110136316053)) (node (lf 1548449) (lf 14093533234) (lf 1548449) (lf 1548449)) (lf 69826438094895) (lf 9371864802941729341456)) (node (node (lf 270361) (lf 141298653528106) (lf 270361) (lf 270361)) (lf 8781650092566125265038) (lf 140204578791643) (lf 9297978755151535980574))) (node (node (node (lf 13355901063) (lf 9371873829932193398836) (lf 13355901063) (lf 13355901063)) (node (lf 16040583343) (lf 7305550241306580729868) (lf 16040583343) (lf 16040583343)) (lf 14564384969) (lf 3359023)) (node (node (lf 81605370723237347941498886) (lf 9371909873022863589454) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 1126004373065261226) (lf 9076743918260092289038) (lf 1126004373065261226) (lf 1126004373065261226)) (lf 1777825) (lf 3375481)) (node (node (lf 100615582834823) (lf 88520216346638) (lf 100615582834823) (lf 100615582834823)) (node (lf 1468220762757857351) (lf 16778215528) (lf 1468220762757857351) (lf 1468220762757857351)) (lf 1153054011731607728) (lf 8043600154838469885976)) (node (node (lf 15503581353) (lf 141301337882706) (lf 15503581353) (lf 15503581353)) (lf 16174948553) (lf 140204578824383) (lf 9371864816135868874792))) (node (node (node (lf 110511187370119) (lf 7896134305132256542774) (lf 110511187370119) (lf 110511187370119)) (node (lf 11879686289) (lf 93467883945996) (lf 11879686289) (lf 11879686289)) (lf 137453853434066) (lf 3547567)) (node (node (lf 26939175854093) (lf 9372081013107238862932) (lf 26939175854093) (lf 26939175854093)) (node (lf 16980091061) (lf 945837292588253204) (lf 16980091061) (lf 16980091061)) (lf 8121098345) (lf 3506557)) (node (node (lf 84628054252200188107210760) (lf 11007172644) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 14027399367) (lf 1126030756914511922) (lf 14027399367) (lf 14027399367)) (lf 138554707181748) (lf 8043744270026546003992)) (node (node (lf 11342749833) (lf 630578717978099720) (lf 11342749833) (lf 11342749833)) (lf 1744981) (lf 3219847) (lf 9297996777246626889772))) (node (node (node (lf 352267) (lf 9298086856935755857978) (lf 352267) (lf 352267)) (node (lf 846777897163456660) (lf 666610817155891214) (lf 846777897163456660) (lf 846777897163456660)) (lf 6376087639) (lf 3195219)) (node (node (lf 14161207443) (lf 17247830049) (lf 14161207443) (lf 14161207443)) (node (lf 12819292335) (lf 93469494558756) (lf 12819292335) (lf 12819292335)) (lf 16175161517) (lf 7895918111459421437968)) (node (node (lf 1302559) (lf 17248993398) (lf 1302559) (lf 1302559)) (lf 14832738445) (lf 9372063017957162926262) (lf 7527109337371195686940)) (node (node (lf 1053937981860438154) (lf 5534689829625983565832) (lf 1053937981860438154) (lf 1053937981860438154)) (lf 65427317907539) (lf 3244303) (lf 8043618181331607306286))))) (node (node (node (node (node (lf 90119) (lf 9371846805035894243374) (lf 90119) (lf 90119)) (node (lf 90671650296583557193433100) (lf 7748299118475156291592) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (lf 65427317907479) (lf 3457297)) (node (node (lf 1155085) (lf 9298122885732774887482) (lf 1155085) (lf 1155085)) (node (lf 16577405111) (lf 7305586271203111387150) (lf 16577405111) (lf 16577405111)) (lf 6376054815) (lf 3391829)) (node (node (lf 29138736029701) (lf 10805641224) (lf 29138736029701) (lf 29138736029701)) (node (lf 516153) (lf 130852890460196) (lf 516153) (lf 516153)) (lf 16174915757) (lf 7379481334988652527632)) (node (node (lf 10551960982613844549646) (lf 1157533966891794468) (lf 10551960982613844549646) (lf 10551960982613844549646)) (lf 5302181903) (lf 13872528070709319761976) (lf 9371873816738053865500))) (node (node (node (lf 1543626759) (lf 9372026949020989390894) (lf 1543626759) (lf 1543626759)) (node (lf 61026049810447) (lf 130851011411976) (lf 61026049810447) (lf 61026049810447)) (lf 9076798002144061472918) (lf 3408159)) (node (node (lf 112711552868493) (lf 9298140907827865796680) (lf 112711552868493) (lf 112711552868493)) (node (lf 16711622837) (lf 7748398200965493506062) (lf 16711622837) (lf 16711622837)) (lf 1827037) (lf 3375473)) (node (node (lf 1237015) (lf 88520082128908) (lf 1237015) (lf 1237015)) (node (lf 1450145) (lf 115462009143366) (lf 1450145) (lf 1450145)) (lf 131407411798191) (lf 7895909108658213191704)) (node (node (lf 1319057) (lf 17247830066) (lf 1319057) (lf 1319057)) (lf 5436448785) (lf 2072701) (lf 9372026940224896368670))) (node (node (node (lf 40133315338245) (lf 8043744285419708792884) (lf 40133315338245) (lf 40133315338245)) (node (lf 7583703087) (lf 6272559594774731063308) (lf 7583703087) (lf 7583703087)) (lf 14564368537) (lf 3326259)) (node (node (lf 113810124955787) (lf 9150666037728258162766) (lf 113810124955787) (lf 113810124955787)) (node (lf 4094124077) (lf 9224443971639603740686) (lf 4094124077) (lf 4094124077)) (lf 1990887) (lf 3506553)) (node (node (lf 118209782145171) (lf 1157562552718147598) (lf 118209782145171) (lf 118209782145171)) (node (lf 118211393167559) (lf 945849385739501610) (lf 118211393167559) (lf 118211393167559)) (lf 16577880275) (lf 9371783742546483036184)) (node (node (lf 15503646855) (lf 141303216980072) (lf 15503646855) (lf 15503646855)) (lf 185823237144659) (lf 9445881518900173848766) (lf 9150566937645734903848))) (node (node (node (lf 110512261243017) (lf 9371927874227233570870) (lf 110512261243017) (lf 110512261243017)) (node (lf 168228903354419) (lf 130851279847436) (lf 168228903354419) (lf 168228903354419)) (lf 8389369941) (lf 3342663)) (node (node (lf 44533509398537) (lf 9372081014206750490710) (lf 44533509398537) (lf 44533509398537)) (node (lf 4228341791) (lf 115458787917846) (lf 4228341791) (lf 4228341791)) (lf 66528037642313) (lf 3539327)) (node (node (lf 6789122479188201341064) (lf 1318962) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 972891882211819656) (lf 66528440148023) (lf 9372026936926361485336)) (node (node (lf 1400875) (lf 9076428662987640897544) (lf 1400875) (lf 1400875)) (lf 1745107) (lf 3326211) (lf 7896161321232462676012)))) (node (node (node (node (lf 1204363) (lf 9150512897748741242926) (lf 1204363) (lf 1204363)) (node (lf 103915460059301) (lf 9224038644374604775432) (lf 103915460059301) (lf 103915460059301)) (lf 135804250415303) (lf 3277079)) (node (node (lf 42333143965709) (lf 9298140900131284402234) (lf 42333143965709) (lf 42333143965709)) (node (lf 1107989974287310998) (lf 9076473702282449567758) (lf 1107989974287310998) (lf 1107989974287310998)) (lf 14967070935) (lf 3359063)) (node (node (lf 46732801122309) (lf 1071945231127920648) (lf 46732801122309) (lf 46732801122309)) (node (lf 466977) (lf 108863060230186) (lf 466977) (lf 466977)) (lf 131957100478636) (lf 7527109330774125920272)) (node (node (lf 122608365592727) (lf 1125990077601628196) (lf 122608365592727) (lf 122608365592727)) (lf 114912858267791) (lf 69827377979483) (lf 9372080982320913285148))) (node (node (node (lf 10134560903) (lf 9371765743541136310324) (lf 10134560903) (lf 10134560903)) (node (lf 11879702671) (lf 8781596009781667708936) (lf 11879702671) (lf 11879702671)) (lf 8120901719) (lf 3195179)) (node (node (lf 918828892453707914) (lf 9372026965513663807564) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 1531963) (lf 945833992576712718) (lf 1531963) (lf 1531963)) (lf 1826977) (lf 3482023)) (node (node (lf 47832447049751) (lf 10805690382) (lf 47832447049751) (lf 47832447049751)) (node (lf 14295867593) (lf 137452242026566) (lf 14295867593) (lf 14295867593)) (lf 8855513644349823500462) (lf 8043555118842196099096)) (node (node (lf 99517413531813) (lf 1157540566243360838) (lf 99517413531813) (lf 99517413531813)) (lf 14027448525) (lf 2072765) (lf 9371765736944066543656))) (node (node (node (lf 40134926016521) (lf 9371927873127721943092) (lf 40134926016521) (lf 40134926016521)) (node (lf 3288670225) (lf 666609717644263436) (lf 3288670225) (lf 3288670225)) (lf 1794139) (lf 3522871)) (node (node (lf 7600770206283894702214) (lf 9372081009808703979598) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 4094009373) (lf 108861583835156) (lf 4094009373) (lf 4094009373)) (lf 23891607588) (lf 3277179)) (node (node (lf 7896026205551489900690) (lf 88520618999828) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 1035945575462789254) (lf 9224317886243199926314) (lf 1035945575462789254) (lf 1035945575462789254)) (lf 16309199029) (lf 7896134288639582126104)) (node (node (lf 126456052383878) (lf 1157560360137310318) (lf 126456052383878) (lf 126456052383878)) (lf 118211795902611) (lf 1056889) (lf 9372080988917983051816))) (node (node (node (lf 900812294652502150) (lf 8043681238323460374586) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 29140480991253) (lf 7748398199865981878284) (lf 29140480991253) (lf 29140480991253)) (lf 14832853205) (lf 3162443)) (node (node (lf 82209907429036952849055752) (lf 9298276025712291807322) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 4228243487) (lf 137449020801046) (lf 4228243487) (lf 4228243487)) (lf 1958123) (lf 7895891089861657165840)) (node (node (lf 10478164982626875768844) (lf 14094180434) (lf 10478164982626875768844) (lf 10478164982626875768844)) (lf 181425459003402) (lf 140204310421687) (lf 7895918118056491204636)) (node (node (lf 1342104577880973322) (lf 639585917232857096) (lf 1342104577880973322) (lf 1342104577880973322)) (lf 14564368533) (lf 3482023) (lf 9298122878036193493036)))) (node (node (node (node (lf 2483101701) (lf 8043735274921919152174) (lf 2483101701) (lf 2483101701)) (node (lf 11611234445) (lf 7305586267904576503816) (lf 11611234445) (lf 11611234445)) (lf 135804116164759) (lf 3473689)) (node (node (lf 81000834017446539126980612) (lf 9298276008120105762874) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 8120639541) (lf 9529868302) (lf 8120639541) (lf 8120639541)) (lf 17114587351) (lf 3440993)) (node (node (lf 117108525670547) (lf 1157562552315494408) (lf 117108525670547) (lf 117108525670547)) (node (lf 1564833) (lf 135251339690026) (lf 1564833) (lf 1564833)) (lf 69826572574799) (lf 9297996761853464100880)) (node (node (lf 1318945) (lf 1157533967294447658) (lf 1318945) (lf 1318945)) (lf 1071978771065200838) (lf 1702428837122097210) (lf 7379481342685233922078))) (node (node (node (lf 1171591) (lf 9371846808334429126708) (lf 1171591) (lf 1171591)) (node (lf 16040452267) (lf 78074720927756) (lf 16040452267) (lf 16040452267)) (lf 8120901705) (lf 3326251)) (node (node (lf 43432789811215) (lf 8855401038958056620110) (lf 43432789811215) (lf 43432789811215)) (node (lf 104466222637226) (lf 9076689875064563744782) (lf 104466222637226) (lf 104466222637226)) (lf 1810593) (lf 3252619)) (node (node (lf 87421443301511) (lf 1157518572252381198) (lf 87421443301511) (lf 87421443301511)) (node (lf 1736908) (lf 137453047332946) (lf 1736908) (lf 1736908)) (lf 13577380161132323012656) (lf 9297942723055982067736)) (node (node (lf 12081004709) (lf 1157560357452955718) (lf 12081004709) (lf 12081004709)) (lf 14027432137) (lf 115457138711704186097745982) (lf 7600959370658021179432))) (node (node (node (lf 92918464454791) (lf 9371783759039157452854) (lf 92918464454791) (lf 92918464454791)) (node (lf 11879702673) (lf 82472767504396) (lf 11879702673) (lf 11879702673)) (lf 1126021967399051474) (lf 3440961)) (node (node (lf 7600842271574514024582) (lf 9298140914424935563348) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 12685107373) (lf 137448886583316) (lf 12685107373) (lf 12685107373)) (lf 16577781959) (lf 3391869)) (node (node (lf 1253401) (lf 17248206870) (lf 1253401) (lf 1253401)) (node (lf 57729259986953) (lf 1108000964973576242) (lf 57729259986953) (lf 57729259986953)) (lf 138555110080724) (lf 8043735262827291246616)) (node (node (lf 10920724719606218129416) (lf 5534653800828964536328) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 1089988771796639890) (lf 2105593) (lf 8043591158634331406380))) (node (node (node (lf 106507) (lf 9371864826031473524794) (lf 106507) (lf 106507)) (node (lf 103915996881045) (lf 666610813532012558) (lf 103915996881045) (lf 103915996881045)) (lf 16980353229) (lf 3293515)) (node (node (lf 7674638256168252833928) (lf 9372081028500401651824) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12819325103) (lf 891795194289471510) (lf 12819325103) (lf 12819325103)) (lf 16040943787) (lf 6862900443329807499280)) (node (node (lf 990895282853224596) (lf 15973228654) (lf 990895282853224596) (lf 990895282853224596)) (lf 1712333) (lf 9372063017957968363702) (lf 9297969746852769595420)) (node (node (lf 102816082649227) (lf 8781289765007005958152) (lf 102816082649227) (lf 102816082649227)) (lf 1761367) (lf 3211529) (lf 7896017207143898185774)))) (node (node (node (node (lf 1105927) (lf 8855419035764380090414) (lf 1105927) (lf 1105927)) (node (lf 6936768500368374268044) (lf 9127215112) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 9076798002144061571270) (lf 3391773)) (node (node (lf 112710479093899) (lf 9371873840927309676616) (lf 112710479093899) (lf 112710479093899)) (node (lf 12416639145) (lf 130851414065166) (lf 12416639145) (lf 12416639145)) (lf 9371950412022486253726) (lf 3457381)) (node (node (lf 117110136348821) (lf 738678858970333196) (lf 117110136348821) (lf 117110136348821)) (node (lf 2105533) (lf 852018) (lf 2105533) (lf 2105533)) (lf 1648379043718479918) (lf 9371873810140984098832)) (node (node (lf 270353) (lf 1157555957527330858) (lf 270353) (lf 270353)) (lf 5436465229) (lf 9372081034555501134042) (lf 8043618172535514284062))) (node (node (node (lf 1630343) (lf 7896161325630509187124) (lf 1630343) (lf 1630343)) (node (lf 16040452239) (lf 7748272099076415275020) (lf 16040452239) (lf 16040452239)) (lf 16711885015) (lf 3195187)) (node (node (lf 113809185431691) (lf 8855419053356566134862) (lf 113809185431691) (lf 113809185431691)) (node (lf 137451571470506) (lf 9224317870850037137422) (lf 137451571470506) (lf 137451571470506)) (lf 2105553) (lf 3408249)) (node (node (lf 118207768879239) (lf 141296774479886) (lf 118207768879239) (lf 118207768879239)) (node (lf 12027664488512367419398) (lf 135255903092846) (lf 12027664488512367419398) (lf 12027664488512367419398)) (lf 2023667) (lf 9297978751853001097240)) (node (node (lf 12282306695) (lf 1157555960211685458) (lf 12282306695) (lf 12282306695)) (lf 14027399313) (lf 140204310388927) (lf 7896134297435675148328))) (node (node (node (lf 110512261111943) (lf 9150512902146787754038) (lf 110512261111943) (lf 110512261111943)) (node (lf 16174686381) (lf 9395650572) (lf 16174686381) (lf 16174686381)) (lf 6241869909) (lf 3211591)) (node (node (lf 44531361898509) (lf 9298140915524447191126) (lf 44531361898509) (lf 44531361898509)) (node (lf 12684992669) (lf 90170020102166) (lf 12684992669) (lf 12684992669)) (lf 7584161865) (lf 3539325)) (node (node (lf 84628054252200188107194376) (lf 17248321572) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 14564270279) (lf 1126035154961088562) (lf 14564270279) (lf 14564270279)) (lf 138555109834932) (lf 9298122867041077215256)) (node (node (lf 12416524425) (lf 7305541231908302716936) (lf 12416524425) (lf 12416524425)) (lf 1531274456747122770) (lf 3227907) (lf 9371783753541599313964))) (node (node (node (lf 9597722763) (lf 9371873833230728282170) (lf 9597722763) (lf 9597722763)) (node (lf 1499191) (lf 8781316789903305113614) (lf 1499191) (lf 1499191)) (lf 8523604059) (lf 3227987)) (node (node (lf 115458788458643) (lf 1157502079175065608) (lf 115458788458643) (lf 115458788458643)) (node (lf 12819292319) (lf 11006263332) (lf 12819292319) (lf 12819292319)) (lf 16980467917) (lf 9371657637358869921808)) (node (node (lf 52231030431759) (lf 16778535034) (lf 52231030431759) (lf 52231030431759)) (lf 1679501) (lf 9372058511608756486326) (lf 8043618171436002656284)) (node (node (lf 1053944578930204810) (lf 81372987424776) (lf 1053944578930204810) (lf 1053944578930204810)) (lf 52232641470487) (lf 3293455) (lf 8855274920576303972398))))) (node (node (node (node (node (lf 141837671120900) (lf 7896134300734210031662) (lf 141837671120900) (lf 141837671120900)) (node (lf 11068316686594672459788) (lf 666607518621007880) (lf 11068316686594672459788) (lf 11068316686594672459788)) (lf 65426780905495) (lf 3490065)) (node (node (lf 15944059559941) (lf 9371909862027747311674) (lf 15944059559941) (lf 15944059559941)) (node (lf 12819292311) (lf 7748308128972945932302) (lf 12819292311) (lf 12819292311)) (lf 8523604047) (lf 3424597)) (node (node (lf 46730922074117) (lf 945844441561317384) (lf 46730922074117) (lf 46730922074117)) (node (lf 516145) (lf 135250937036836) (lf 516145) (lf 516145)) (lf 16980222125) (lf 6862999522521609830416)) (node (node (lf 86441664369572614550765582) (lf 141298250874916) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 7449731087) (lf 16712130777) (lf 8043735265026314502172))) (node (node (node (lf 4764852231) (lf 9372080992216517935150) (lf 4764852231) (lf 4764852231)) (node (lf 11142328850567662002218) (lf 135249057988616) (lf 11142328850567662002218) (lf 11142328850567662002218)) (lf 9076798001593970114710) (lf 3473695)) (node (node (lf 112711552966797) (lf 9371927884122838220872) (lf 112711552966797) (lf 112711552966797)) (node (lf 12416524441) (lf 765690008958222350) (lf 12416524441) (lf 12416524441)) (lf 1827033) (lf 3408241)) (node (node (lf 30238650343447) (lf 141296640262156) (lf 30238650343447) (lf 30238650343447)) (node (lf 2105521) (lf 13288407110) (lf 2105521) (lf 2105521)) (lf 131407143362735) (lf 9297861658262689251352)) (node (node (lf 1351717) (lf 141303216980018) (lf 1351717) (lf 1351717)) (lf 7583965257) (lf 14020102025499227422780) (lf 9372062969021915398174))) (node (node (node (lf 40133852209157) (lf 9298122882434240004148) (lf 40133852209157) (lf 40133852209157)) (node (lf 3288703017) (lf 666609714020384780) (lf 3288703017) (lf 3288703017)) (lf 16711885001) (lf 3424565)) (node (node (lf 113811198697611) (lf 9298239990318203011150) (lf 113811198697611) (lf 113811198697611)) (node (lf 8389107771) (lf 9224480000436622770190) (lf 8389107771) (lf 8389107771)) (lf 1990891) (lf 3187075)) (node (node (lf 118209782210711) (lf 10805739540) (lf 118209782210711) (lf 118209782210711)) (node (lf 113812943986823) (lf 945849387216158762) (lf 113812943986823) (lf 113812943986823)) (lf 16846315731) (lf 7896107267041817853976)) (node (node (lf 100067236446342) (lf 135250735710312) (lf 100067236446342) (lf 100067236446342)) (lf 185823505580115) (lf 2105473) (lf 9298140890235679752232))) (node (node (node (lf 756688309946753158) (lf 9372026953419035902006) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 168229171789875) (lf 135249326424076) (lf 168229171789875) (lf 168229171789875)) (lf 8389369933) (lf 3408201)) (node (node (lf 82208726765350394861289480) (lf 9150666044325327929434) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 4228309039) (lf 10067181590) (lf 4228309039) (lf 4228309039)) (lf 66528037642281) (lf 5829855753602429288464)) (node (node (lf 7969822190145161576596) (lf 2105394) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 181425459019852) (lf 69826975031351) (lf 9372080980121890029592)) (node (node (lf 32438747504683) (lf 9224002615577585745928) (lf 32438747504683) (lf 32438747504683)) (lf 14295916693) (lf 3350935) (lf 8043735273822407524396)))) (node (node (node (node (lf 9799024774) (lf 9298086850338686091310) (lf 9799024774) (lf 9799024774)) (node (lf 95119232770189) (lf 82472499068936) (lf 95119232770189) (lf 95119232770189)) (lf 122609976631495) (lf 3326231)) (node (node (lf 42334217707533) (lf 9371927876426256826426) (lf 42334217707533) (lf 42334217707533)) (node (lf 3825655833) (lf 9224047654872394416142) (lf 3825655833) (lf 3825655833)) (lf 14967070927) (lf 3318163)) (node (node (lf 99516071190675) (lf 1157555955245629448) (lf 99516071190675) (lf 99516071190675)) (node (lf 96718788214909369626001440) (lf 115460130095146) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (lf 138554170245292) (lf 7822257235954015617040)) (node (node (lf 999903581619609750) (lf 1157562554194542628) (lf 999903581619609750) (lf 999903581619609750)) (lf 131406606491847) (lf 69827377979451) (lf 6862963501421172195358))) (node (node (node (lf 1122439) (lf 9297996781644673400884) (lf 1122439) (lf 1122439)) (node (lf 16040468655) (lf 9076870015751124008968) (lf 16040468655) (lf 16040468655)) (lf 5973401625) (lf 3244331)) (node (node (lf 918828892453732493) (lf 9372062994310682837068) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 67623924949035) (lf 78072305303566) (lf 67623924949035) (lf 67623924949035)) (lf 1810649) (lf 3506545)) (node (node (lf 10256777044238889312262) (lf 17248141326) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 14228750536) (lf 14093713490) (lf 14228750536) (lf 14228750536)) (lf 9372026984762365821102) (lf 9297933715856727310360)) (node (node (lf 98967590600869) (lf 108862456528966) (lf 98967590600869) (lf 98967590600869)) (lf 14027448521) (lf 16980353213) (lf 8043618178033072422952))) (node (node (node (lf 40134926082057) (lf 9372026952319524274228) (lf 40134926082057) (lf 40134926082057)) (node (lf 7583703057) (lf 8781316788803793485836) (lf 7583703057) (lf 7583703057)) (lf 8255135827) (lf 3350935)) (node (node (lf 7600842263877932630150) (lf 8043744303011894837332) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 8389107757) (lf 9932963860) (lf 8389107757) (lf 8389107757)) (lf 16577847527) (lf 3309947)) (node (node (lf 7896026202252887867526) (lf 141297177133076) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1035945575865442438) (lf 9224480015829785559082) (lf 1035945575865442438) (lf 1035945575865442438)) (lf 16980582613) (lf 9298086838244058185752)) (node (node (lf 126456052433030) (lf 1157562559160598638) (lf 126456052433030) (lf 126456052433030)) (lf 120410819158163) (lf 1056881) (lf 6862999537914772619308))) (node (node (node (lf 1138699) (lf 9298059835337991585850) (lf 1138699) (lf 1138699)) (node (lf 11363464596172608782356) (lf 8781596011980690964492) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 14832853197) (lf 3195211)) (node (node (lf 79724190736521) (lf 9372063002007264231514) (lf 79724190736521) (lf 79724190736521)) (node (lf 8523341871) (lf 765694403380854806) (lf 8523341871) (lf 8523341871)) (lf 2056427) (lf 5829873768000938803216)) (node (node (lf 10478164998020239958036) (lf 17248698450) (lf 10478164998020239958036) (lf 10478164998020239958036)) (lf 181425459019786) (lf 135805995245751) (lf 9371657643955939688476)) (node (node (lf 102816082665643) (lf 7305550239107557474312) (lf 102816082665643) (lf 102816082665643)) (lf 1810645) (lf 3514795) (lf 9298140892434703007788)))) (node (node (node (node (lf 1409392645) (lf 9298113871936450363438) (lf 1409392645) (lf 1409392645)) (node (lf 11879686309) (lf 7748308125674411048968) (lf 11879686309) (lf 11879686309)) (lf 135804653068487) (lf 3490073)) (node (node (lf 95117487743115) (lf 9372062984415078187066) (lf 95117487743115) (lf 95117487743115)) (node (lf 8120639529) (lf 108861181181966) (lf 8120639529) (lf 8120639529)) (lf 14967038111) (lf 3490145)) (node (node (lf 99516339658901) (lf 1157506477490077708) (lf 99516339658901) (lf 99516339658901)) (node (lf 2105535) (lf 137450362978346) (lf 2105535) (lf 2105535)) (lf 69826572574767) (lf 9371783738148436525072)) (node (node (lf 270367) (lf 945849391041364010) (lf 270367) (lf 270367)) (lf 999913480378695822) (lf 1702429936633724986) (lf 7822203200455068467230))) (node (node (node (lf 13355835527) (lf 7896134304032744914996) (lf 13355835527) (lf 13355835527)) (node (lf 131403384971407) (lf 6272532573176966791180) (lf 131403384971407) (lf 131403384971407)) (lf 8120901657) (lf 3391789)) (node (node (lf 43433863553039) (lf 9150548944137946316878) (lf 43433863553039) (lf 43433863553039)) (node (lf 1126004373065261226) (lf 9224263827654508593166) (lf 1126004373065261226) (lf 1126004373065261226)) (lf 1777873) (lf 3277175)) (node (node (lf 100615985504407) (lf 1157533965415399438) (lf 100615985504407) (lf 100615985504407)) (node (lf 1630279) (lf 15972810856) (lf 1630279) (lf 1630279)) (lf 13577380161131920359472) (lf 7896017195049270280216)) (node (node (lf 12282355881) (lf 1157562556476244038) (lf 12282355881) (lf 12282355881)) (lf 16174948557) (lf 115457138711701987074490430) (lf 9150485872852442087464))) (node (node (node (lf 110510650499207) (lf 9298059833138968330294) (lf 110510650499207) (lf 110510650499207)) (node (lf 16174686383) (lf 6272568601973985820684) (lf 16174686383) (lf 16174686383)) (lf 137453853442267) (lf 3506497)) (node (node (lf 1187857) (lf 9371927890719907987540) (lf 1187857) (lf 1187857)) (node (lf 12685107357) (lf 7748398204264028389396) (lf 12685107357) (lf 12685107357)) (lf 2023655) (lf 3416479)) (node (node (lf 13745439023113) (lf 141297311350806) (lf 13745439023113) (lf 13745439023113)) (node (lf 12101460473106039095304) (lf 1126015363751493682) (lf 12101460473106039095304) (lf 12101460473106039095304)) (lf 138555110080692) (lf 9298113859841822457880)) (node (node (lf 11879653541) (lf 76974940848136) (lf 11879653541) (lf 11879653541)) (lf 1089990970819895442) (lf 2105585) (lf 9297969755648862617644))) (node (node (node (lf 2885804043) (lf 8043708259921224646714) (lf 2885804043) (lf 2885804043)) (node (lf 12685058213) (lf 7305577264003856629774) (lf 12685058213) (lf 12685058213)) (lf 14832738461) (lf 3342667)) (node (node (lf 10134659219) (lf 9372081032898448162936) (lf 10134659219) (lf 10134659219)) (node (lf 12819325087) (lf 1125982378402398230) (lf 12819325087) (lf 12819325087)) (lf 16846250155) (lf 7379409277394614468624)) (node (node (lf 990895282853224588) (lf 17248927854) (lf 990895282853224588) (lf 990895282853224588)) (lf 14027432077) (lf 9372063017957968232630) (lf 7896026204447548293148)) (node (node (lf 837765199746654346) (lf 9076437670186895654920) (lf 837765199746654346) (lf 837765199746654346)) (lf 48934106587207) (lf 3326217) (lf 8043591159733843034158)))) (node (node (node (node (lf 1006706695) (lf 9298140893534214635566) (lf 1006706695) (lf 1006706695)) (node (lf 1433647) (lf 108860778528776) (lf 1433647) (lf 1433647)) (lf 8191327264458147414166) (lf 3440925)) (node (node (lf 112711552835723) (lf 8855401035659521736776) (lf 112711552835723) (lf 112711552835723)) (node (lf 12416639129) (lf 135249460641806) (lf 12416639129) (lf 12416639129)) (lf 778329) (lf 3211631)) (node (node (lf 954848893111279762) (lf 1157515273583230988) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 1515697) (lf 15972810802) (lf 1515697) (lf 1515697)) (lf 1648386740299874350) (lf 9372026932528314974224)) (node (node (lf 1319071) (lf 1157560355573907498) (lf 1319071) (lf 1319071)) (lf 5436465225) (lf 9372081034555501134010) (lf 9371783745845017919518))) (node (node (node (lf 1122313) (lf 8043735278220454035508) (lf 1122313) (lf 1122313)) (node (lf 8781505959783715651726) (lf 639588119879991308) (lf 8781505959783715651726) (lf 8781505959783715651726)) (lf 14564384921) (lf 3227955)) (node (node (lf 113810124972175) (lf 9150566958536455831630) (lf 113810124972175) (lf 113810124972175)) (node (lf 137451705688234) (lf 1071934784022577166) (lf 137451705688234) (lf 137451705688234)) (lf 1712289) (lf 3424633)) (node (node (lf 118209782161559) (lf 1071945231530573838) (lf 118209782161559) (lf 118209782161559)) (node (lf 1468216364308684806) (lf 137454926381166) (lf 1468216364308684806) (lf 1468216364308684806)) (lf 2056435) (lf 9371765728147973521432)) (node (node (lf 15503646889) (lf 1108000967859552338) (lf 15503646889) (lf 15503646889)) (lf 16174948497) (lf 9445881521099734106334) (lf 8855364989270316662824))) (node (node (node (lf 92919001391241) (lf 9371900852629469298742) (lf 92919001391241) (lf 92919001391241)) (node (lf 11879653521) (lf 108861046964236) (lf 11879653521) (lf 11879653521)) (lf 8389369947) (lf 3227975)) (node (node (lf 26939175854089) (lf 9371927891819419615318) (lf 26939175854089) (lf 26939175854089)) (node (lf 16980091037) (lf 93468555034646) (lf 16980091037) (lf 16980091037)) (lf 7584161833) (lf 3359103)) (node (node (lf 84122774184073) (lf 11408850977) (lf 84122774184073) (lf 84122774184073)) (node (lf 13490512009) (lf 9076743949046417866822) (lf 13490512009) (lf 13490512009)) (lf 2023543) (lf 9371909843336049639448)) (node (node (lf 97318121808009) (lf 7748263089678137262088) (lf 97318121808009) (lf 97318121808009)) (lf 12544200349672429731860) (lf 3260675) (lf 9298059827641410191404))) (node (node (node (lf 11476770955) (lf 8043735281518988918842) (lf 11476770955) (lf 11476770955)) (node (lf 65424633258007) (lf 9076464695083194810382) (lf 65424633258007) (lf 65424633258007)) (lf 6376087583) (lf 3277139)) (node (node (lf 1220629) (lf 725157614459142152) (lf 1220629) (lf 1220629)) (node (lf 17114325175) (lf 108862657576996) (lf 17114325175) (lf 17114325175)) (lf 15772262573) (lf 6862963493724590800912)) (node (node (lf 10551816850933027094542) (lf 17249026170) (lf 10551816850933027094542) (lf 10551816850933027094542)) (lf 1695823) (lf 13872528070710259417144) (lf 9297996768450533867548)) (node (node (lf 1053944579064422538) (lf 6272559592575707807752) (lf 1053944579064422538) (lf 1053944579064422538)) (lf 65426781003847) (lf 3375377) (lf 9371783754641110941742))))))
set_option maxRecDepth 524288 in
private def p18281 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x174c2aa84c70a1504662eb85d1023213943dc41198bae174408c88a897370c9c1918be08f77139c3dd4b8d8bae174c2854b6980fa2fca2f6c5ed0c0904d62558329062e04d40c748af8dc2188a359c6c90d6522b60ed81b290eb17542e985d10a7a15cc2ba855707ea09f41358869878a2e3413248678baa174426a857490cb113c60347b989d61f2a08cc4e70f71045e2ea85d30232045c2ae404d809a242a42fc56511c504562ea85d30ba223dc2b288e4809f175c2ea85d111e61d943e588a909d6013c48541138baa174c08a81130ab921661f9833490ab0ae40ff482d86460c741f9827a8f77012448547ad806603ca3d3c4bd06520c9c05780ad00fa03ca3c9c19917bd1e0e27a8b6880bb12f425c805d17d51cfe2ea85d1115e175c45685d3063a0c5c288873f0ef214245fd84ef17ca1eec15b84e710ca21d237ec5d30bae1bf4288473f8e7e1de62eb85d50ba6155c26385088e7f02142e985d70ba217542598329063a142426385550e7e2fbc3c1476f8c3a1b5c308473f8ba2174c45885c7033211ac16885a90db617bc31081708d5717b435546fd864e0c745fd821c8497049418581270ef203fc14785d70baa174c2e885c709660ca418e873f0f521e943d384e5183216143b786bf02f217ac35485370496093c3c980a10df919a62c283590d861ab4334473f824a1cfa3bcc5d70ba212ac1948317074e0ea41cf87a50e3e232405f81928e7f12ac1948317031d1c2e01a800e861721542e885d510d2175c2e98509182a306c07f8b9b0ba2175443485d710ce174c43585c7097a0ca4193882d0ef2066423582d1183216a4185829705321b5436d87ad0e7e17a42f786a70c4214dc0b983a70756021442c870b00ca03d2416cc1b01fe175c2e988550a12142c5cd85d10baa21a443385c7183a161435e86bf0d8a17a42f585ef0daa1aa430b882d0e7e066c0ae803f18261c2c12783ab0a6d20b62e985d110d6171c08c811710be20b42328c1f859616a260ec299052a1cfc08b882c9837175c2e988550a12142c2e884b306520c7460d8779014e05e260dcb9b0ba2175443485d710ce174c43585c709720ca4191846b05a216a460c86d506160a5c14c85e90f5a1cfc353816b0a6e01941d3885898330b4423585850b521af460bc6d70da93056218843510be0cb442c4c13897a0ca419380a501e92dce2e985d50a822dca30cc5f10c312e6e2e885d510d2175c5cd4865934a266c15789ca90ab13bc27885d30ba221ac25984ab063a0c5c15d845710aa2194608c59112fd14c61be85108a5f14c4261852e981f12e4194832302ce00b40b54c0d8102003a605c0f7031d302603c836a980f0abc5c74c058bae174c276850898070f2433fc0070cfe1a842ef4c0188a616725ffc4d1069d2ff622783c697f7175c2e984f10a112fe617b819097ef11dc0b94bf589560e5a5f9c317095606425f8c4a3178e1b7c3484bef823a05d216bc2d7034205d25f6c1a105ae0bcc1954b7d8a7e13223d0c65d06811e5627a852a8d2f1a5c05b80b50f291a5e3d080b310011946328830e8af714f42ba4347868e003a2bbc577098a15ea305cb7d0c151a162f586be88ef128c30e86d70d250f7e23d83de8857068423b80a702ed0f7e21583c309460f7c34986798dae1a1231cc5ef0d2e128a1b9c4a7072d081e233820706e618e434c86788ca3194436fc6e10dbd2fae01e836497d3111c2c44be789de143a5f2c25905b206b410e498d931a263c1954be3834605a425c832a97c306b40f14bdf82e609c430f86478d82191a5eec54309912f6e27b84c897b313642644bd787e6047a0b2c1a302c9264e27784c89323264c4c8832a8b7716ec2954bd585e60ad25e9c03d001d2f460ec81b297432e843054bcf8d4218c25e6c37106d92dee1b58b7b03d505a60d18168978b19c433e46b58d1e1b3a2fdc2d1178916de35a85fa87fb172424185b687f30ff41fc84a29797133c26445db8cba176c337836a979313cc2644bc181f22f025e3c5c90b6d2f162e5846b061e05cc3298bc38dae18725e0c3e707ad1b2e35a86ca8d1b1b843464bbf84f206d2306c6a10c1923362eb85d30ba2233428b88c6977b12f41948327014a03c2331c68f0cc52eee1b78bb996f607b25dbc4cb13012ed61b2833291c3175c2ea88e08bcf179c31a45e38c66178600385e30bc12ece5bb833e97630d0c2f38664975f0f6c19a4bad867e0d441984bab8cba176c337836e97532e8c1a148e189d213ac4704ba786862e961e48ba38cba2e86364867a8ce31ad43384b938ba617442778b93173f14fc2ce4b9d8cfa0f1a5cac5d70ba62e525cdc4db10cd1a063478680973307bc2854b978d4219fa5cac2110a152e4e3638b91896612ac2294b8f879209a45c6c6810d1e190a5bec6c90c7926d64e6838313690f3e1e7800e8d8f151c5be46298d8e18a22fcc6c70bf12e2e2ea85d307d215525c4c6a10c812e1e00386710d6a17725c2c0ef005601f40674b838c66178c33a8b8180f60db25bfc56511952df62ea85d316e52d9603d8b6496f718cc5bcc68f0ce92dde5b6866e96eb17542e884110ae50316062800e96e70f942aa481d8bae174440e88210a2a0dba5b8c07d001d2dbe31981ec96db1b2432e462f8d6a18ba5b5c41307b12da62eb85d1046a14aa5b3c34106a20cca5b2c38306dd) (ReplayFast.packedGroup 6 0x17442ea85d7014223ca02cc5d10baa175c47982950b8e1af42c085850c2201543b2826b00b2026c04e40a1826604c44718565061502762e985d50aba0ca419184b902d600fc2af86930cce17442eb88f508d6066447985c709560f944a5809d065a22a408c805f0e3e0ea4251835707f60cdc20e88e2813b17442eb873f06620234030871e8137174c2ea826b00b70fcc2ae40598ba217542eb88f3052a174c47a82d108d6013c1938323122e24643c9815f034e23f40f181d30f95015614a8199086e04040ac404f8ba617442eb88f50baa23cc04280590eca066c21b8299009e213c02d805502f9016e2e985d10bae23d42ea88f3009e213c04d87a500b21d9414c8437010a171c1918317024a049c185828d0abe160435e85e90c3a016c02a878a80b7066c235810102e5015602a84b306520c740ba805b0226003a027c0550bae174404e84bd009e12e4050836509b2072c0e687cb01361e942ea88f300b21d9414c84370336174c47a85c706460c5c07781a7016e0a342af853d0ae616042aa83450d7e0cb446485eb0e7e12241ce869501cd02de26c80550ba217542eb88f300b21d9414c84370336049405b871f009209340ad81d50c2a1ab431540b7897a0ca419380f3016e2dc40a2834e81df17442eb809d0f960c8c18e81168143027402785d10bae1f2c02a805906460c741af806701de028408bc27b048e045a050cb73013a17442eb809b0f4a175447980590eca10dc04285d311ea171c25e84b3095606c410780a1177a1e2c39f833508d60b442a6852509a60e6c5f0845308ed14962e985d10bae23d4168846b01361e9402a85d511e601643b28437010a171c25984ab064e0c5c0e584c9047e13cc292845117c211de23b88ea809f015402c806d009d091e07f85d10bae026c3d280550baa23cc02c8765053210dc0cd85d311ea171c18e8317024a03dc0ac800f0c2601fc2f582b50caa224c16382e5061e0934123871f012e1fc2088c411051902760888279013a045e2e885d701361e9402c87650baa174c1918317105a2dcc2aa853d051a0c2c0938346813b216402a805901ee003c04e8bd6822317442eb809b0f4a01643b2808509660ca4191831d04f6069c0d687f102220c2c0938175022e1e2a233c5d50ba215ea1a3c5d10baa175c47984b909562564210885e840b15042aa41118ba617442eb88f5059e026c3d285d511e601643b28299033602142e3831d062e06dc41282ed04820c3c32985e90c6e08140f281e7022103063608612816f12f41948327018203ca04dc0b700aa0c8c18b809b068e0a340a0800e868f0c5c255832901360a2c0c7409b861602dc02a809b001d05f63c5846b020205cc3b7815882871954187409b8ba217542eb88f309560ca418b809b0aca238c0a1818e816f0ca45b4409b89560ca418b818f024a17442ea85d711e601643b28299086e174c47a85c709660ca418e831701ee05d43c5858108d60b4435d86bd0be617a432586d50502169c171858b0572224a02bc5d70ba213443ca4055813600d42e885d50bae23cc25e8329064e03cc02b80551829026e25e803d006a2fd404d85d10bae1c7c46481b9104a14bc05b8941070624da073c4670945026e2e885d70e3e002c00480590eca066c04287cb00920934017804f02fa17ac30180ed01ce0e8405888c9068e026a0bec0490ba217542eb88f3053210dc0cd84bd0972184c0ad812506ca002c00485d70ba212ac1948317068e00dc4648901032602d43d240e587c217bc344409b8ba2175c25e8327065203cc38f84ab07420e5c4644059810a174c2e885d711ea175447985c7097a0ca4193805902fa303c09a802d027604f4019809b01fe1e94185857711c603cc3c5819705220ba421684850aca1c7c23582d10bf62fdc072891282fb01640be85d70ba2175447981330262238c18585770aca25ea2f8c5f10c9905f602c8125010a175c2e88329001e01fc03e805b17e61e2c3d28117061604fc47184850ba617442eb88f505a211ac0cc85c7063a0c5c0b8861b0c4217cc2f786230db6060c2d382e50b160aec44941178ba617442eb88f505a211ac0cc85c7096612ac17481710c3618842f985ef0c461b6c0c185a708fe162c22b88ea82230ad4449409b822e303a02cc32706460c7418b805917c5016e2e985d7013501662eb85d10baa23cc0be8111001e016402d8c15823225ca088c329064612e40b385d30baa0444087855c82fb0ca419184b902ce03fc2e985d10bae12ac18b807d03261e940be878b0137027404d851082fb065c03f80850ba617442eb88f50baa23cc2e3831d08d60b440b9861d0bd2194c60a87f102fa1f2c14b8247061e0ba4172830b17aa224a0bec5d10baa175c479806500be22a438f824902f930562e985d10bae23d42358197010a05cc30e85e90c0201f403f803f064e0c5c04b809f0e3e1cfc1d280ed04862094602823e82fb175c2e885d311ea11ac1d485c7086a066434984a3090a238c329860105a212e419180ed01d200fc025817d0eca0c3c0b48291027e0c2a609c1e30c0200fc0764477833211fc23b81708a6f1a6430b4245848a14da026c4e900992fbe2eb85d109a608f42954beb93620e0c4e244a1852a307c250858482e70b440b94be18bae17441d1839d11912f7e25e84b907e62ed23dcc5d70baa)) (q (ReplayFast.packedGroup 6 0x174425e84b9064e0c8c0f183650f9a013445541138ba617442ea88f7097212ac191831708420a34472830b0aca04b44ac41118826052a077c6db0d321882073c53d0991038e08a88e50ece04ac4ac40e18bae174c261850a809f2e4c027405789b2264a027c317063a0ae402b804f01c2131c0fe821112ba132c4b940e1809e13c402780570baa174c0fe85570aaa0844416404f8966015c2ea85d30956013c07084550a820f3c2aa40e1809e12cc02b85d50ba612ac29f8555079e114a027c0550ba203744478329097212ac191831712fe013c227896f01b6059c0c789550e8a1e7c09381290616044444340db81f615045b5405780ae020418e8317056a037c02a80dd16e6036a02ac5d30ba2015206fc5d30ba212cc255845708a613bc2a3859e81bb258c4bf82af12cd036e2e8888f12de113c4bf405780ae020c05bc5d70ba613c428540a1805617542e8889709ce1eca02bc083095612f40f8805707320c9c19184d90696072c1af821103c502762e985d1104e208460887fe8137026c37980930e05026e046808f0ee5013e2ea85d3064e0c741f9855d0f7209e410e402b8bae17442598329063a013c01581770f1501661af806880ab13bc2d0402b897a013c2e885d50bae23cc1938317063a0c8c02a812500562f8c3b28299086e0ca407a871f0ba623d4168846b0332171c25c84ab16e616a436a85e90d261af42c0855f0842238c20184051246242407184a28057015409285d30ba2175c47a82d108d6175447985c7097212ac01f809b11b202843b2843705320274015873f065a22a41f2824b0b52306436a81190bd21af42c0855f0842238c01781bf0806101c1a689ac805712f41938329009e17442eb81990ba623d423582d1007e01640b8808d0e3e03c401580930fe20dc405087650baa23cc21b8299013a04044278055024a171c19183170dfa14242d481ad09861b542f486bd0b02157c14681cc80b318842f786db00b102760cc809c8143015409285d30ba2175c47a82d108d606642e384b906520c8c0b380ff02de18842f786db0b51026e2e885d50bae23cc21885d311ea015409282d108d6066425c8329064602843b2816701fe05bc04d861e814310c40cc8299020602760ae876f02dd026e2f5868707c5017e0158c0c80b3174c2e885d700b101562eb85d100aa17a436a85d300b323d4168846b0b8e16a202ac5d30ba2175c47a82d10332013c2ea88f3097a0ca4193861100aa213c02c8765086e0a640ad8159007e040c07a88d90e3e012402587cb1152017c0d381ad0fe2022c124832d0e7e0e94103405f864e0c8c0f140598ba2175c02a884f0d7a175447985d309720ca4191831700b2059c08d88d90862017c148830b051a14f42aa405f86520c8c25c8167062e17442ea85d711e6171c2c0855f051a0c2c1a385411715016635e804f0ba217542eb88f30b8e12f4194832700b2238c216809b0e3e03d405b805f0f960a5c49380a10b05026e2e885d50bae23cc02c88e3085a015442786930c4a174c47a846b0332013c2e3809d01360c1414b82910f960c2c06d813702be1e9424284a3030e038406e88fc81371af42e885d700aa213c2ea88f300b2238c216809d0ca6174c47a82d10332171c18e8317061e026c08785810aca0c2c09b813b0f4a003c17682e5104a224c0fa82b48137194c0cc85d30ba2175c47a82d10b8e1af404e830f0d26036c6078329064612e40b580d70ba217542eb88f3085a171c03580df001e026c2c040df8ba217542eb88f3085a174c47a846b0332171c25e84ab01be1e9424282ed094620941d088c9018e0d7c1cb40df8bae17442558329026e0c2c17182e7112620940618bf881b70ca419184b902d600fc2e885d50bae23cc21686930c02174c47a846b0332171c03288a90752128c075848501622fcc3d2409d8bae1744191831d049a09243e587f1035a09ec0af8b9a80b317442eb86530ba623d416881990baa23cc2e38139026604fc09e87a506160a44174830f0ba2175c02a884f0c4a066402784bd06520c9c02c871f01e202c40bf4059809e175c2e8824d0492090c3e587f1104a2f940f8800e80ab194c31286110ba617442eb88f505a2066402785d511e6171c25e8329064e0a5402a876500b2127c2168431086a238c46c88a901be04e409f87a506160ba41878187016203c438f80db0139037e25c832906460fcc0b340db8bae174425c8323060e093406d87cb030e01943d2813902d102762e885d70baa23cc02c8435115210b4471849f0c2201543b282950ca618942e988f505a2066402785c7123204e409f87a506160ba41878187049a037c3e5806511f901662e885d70baa23cc30880550eca0a5413586bd0c0206642e384b906520c8c2c0858500b203fc085816b181e059c46c803f0136003c04e80b70e3e03bc07380ec81df175c2e883a507521cfc19688a881cf013c2eb85d1064e0c7412482430fe220940f888ad043902de02f80610231027619483230ba2175c2ea88f30c2201543b284b900b203fc0b382950ba623d42e386bd0b02194c31282d10332013c25e83270142238c09c813f0f4a0c2c174817f061e02c406d809c81431a4c31285d30ba2175c47a846b0332013c2ea88f30b8e12f419483270aca0c2c09b87a5090a128c0c080b101ba0276078871e8137) (ReplayFast.packedGroup 6 0x132c4c543a5889e25ba1cec4cb13110d5e2ea85d1005623bc27387c8852f175c2e9802b11d2163c44442478baa091c14b43478bae174409d43458ba6174445c88bb0b1a22ca0adc5d30ba2056c02588870b1a2212184cb8706dd0c1e2d98596848f136c26f824682b7174c2e8815b11050c1626d888a85d32ec432242e784ca09ac2ab42e5813a130c49e84cb172a24ca0eac5d70ba2075440342e390b6158c45b42978bae0a5a04ec5d1098a130c2e9809d0b3e0c7418b82b4852f1f0c470889e852300a4203824c84b718d42cb864f0da109361a1824b800e197436485d884931b243d0424789ba1eda121c07b0ba61744408880f0b1e16345dd42078f7e1f0427287b483eb16cc28f41f38bae1754406880b09ca20020eac8bb0a2e22d20e9c6c90d3d061e265898c83032dcc4e0415b91ba163c46f404b8b261644025409d813a056c4b1417f82fa230c2c788c082f7137c473415b8986175c2e9807b0a12142c1b8820102b502764b1821f063a0c5c15d84c30bae174c0bd807b0a12142c1b88201013904f609e821c82fb174c2e8887710fa163443d417b843e175c2e8852f06fe130c2e985090a160dc410080dd02f301ec5bd416f896612ac22b409f813e05ba070c4bd0956134c26c8394813f0dfc26185d70ba6142c070896300de130c2eb85d3040214241b8836b0cea1a3c31981eb055a027a0b7c4c30bae174c285820101c2258c03784c50986175c2e985d10a120dc40b7859f0b3a0ab42268173970607aa0b7c5d70ba6130c070850906e208044b1806f02de087c0adc1e90c661a3c33a815b170105be18e80e1062e0aec2eb85d3098614241b8816f0402258c037809d813a19d4347863302e5027625984ab08ae2e041b58977013a05d628d8519005502762eb809d0a2a1ff42c9897e82e703740f5416f840203844b1806f098a130c2eb85d30ba214bc10f81e90a1218cc1b8868f0cea2e04226859d02b5057e5b989c282b7057c4bf40e182b6174426284c30ba6167c0f980e082b7020425e84c30bae174c2e884ab02b613441cb852f03e2142a0adc08102b624bc1c3897682b712ac04084bd073225dc25984ab08ae25fc0ad815f889e2dcc4b7415b8bae174c2e888bd1182230c28b858f101207d443b413d8986175c2e9837d0a1104ee400889d0a2e226209cc6970e3104de12d80f0826b14741b58b790d4504ce24885c481d3061431186e10bfe186c074830902e104c61da846f098104661de80f0822f06840bc411582a6053401682a302d5044e2768532821f00cc06540f38a0e0cd2076c42f02520562071c5cb08ca16a206fc5411781029e11981fe813f037402ac0df00a9016e26a805a80c301fc007405d89e22e5202dc54516e9013634c86068097013419484b3063a05d402685d30ba2175447b802b065212f4193805b181e1d9c030804b013e22ac07a805d0e421eec3e640618ba617442ea88f70f1a00ac03080e31155027e2e885d3009a016c607876700121e3419484bd09720c9c02588ab06ca029c01b80f30155012e2e885d3009a303c3b385d511ee0a6401585c7065212f419384e5013e253c02581570e421eb44ab405b8ba2174c02d88ab0056174c2e885d511ee038e272897280b717442e9805b10a21e3402685d511ee00ac19484bd09720c8c030816b06ca1d9c02780a70f4e2e6c3e684e712e5029e5b9804d0baa174c2e884b309560cb446d8555020614fc4a5895108a2113c47840618ba617442ea88f700c20a5c14c87cd00ca1d9a030c35f007e2dcc02685d30ba2175447b802b0b8e12e425580610ece10dc07184e70f9a018c390824f0756043c2c0855f083a239407688b1065a236c081894b014e2522076c19908d2023407686090c0a196c356869b0c2a128c202815a821f00ac1d5824f0ba617442ea88f7086e066435f86c50d821a64301861701da0574046810311620cb446d40e38ba617442ea88f700c21d9c21b835f007e2dcc0cc804d0056171c25c84ab129e26ec2c281030d7e1b1446d86c10d320cb434a86171162056c1d18469024a0fe420f88e480c30d7c01f8b730332174c2e885d511ee00ac2e3806100ca1c843e6824f0756139c4dd89b1014e27242bf853d0d7e1554360832d0c0622c404680ec814f174c2e884b90956157c1ff841d11c9016e2e985d10f1a01342ea88f70056171c19484b9064609ac14a855d00b61d9c0b5803f013e22ac1968778813f0e9c27284350cd1016e2ea85d3009a174447b802b0202136c4a7404d809a0fcc3dc404d8baa174c2e8832909560c5c02d809f07e615742aa82790a8214f405385d30ba212e42558323062e10740268113051a1ea4435813501c501362e985d1065212f41938033005a03c40268720814f00ec01b811303261ea204fc3f300b617542e985d1065212f42558327063a0c5c2ae8279043a027c04081f101e2064441387210f5202cc497409f80b6013c2ea85d30aaa15742e880a7013e1d9a053c10f001d027e25584b90a8214f420e85d30ba20ca418b8155013e1ea4605800e813f05ec08980f70295016e2e885d310b2029439080a70f1a027c04281150baa174c13c805a822b00ac1d5824f033a03fc2e985d10baa23dc25984ab064e0c8c08a800f01f2114c478846102da25cc30e84e70dae304c3e64115807a00bc026c02b0ba6))) (q (q (ReplayFast.packedGroup 6 0x76c494821d131e080c3f046b793621ad625e869909560e542eb85d509ba1384411817511891ab62778b7c8d4300bc0e543478bae17441a3817510061454402469f80e607a234ec073055e159234dc0230cd51a6604e85d70ba213b4295469589da14a2349c46d08ad1a4606486888d1f00f40e7468986020642343c065054e05aa33ac35d066519ae125833e8cd30354066825584aa03d22fec21f0bf9199e1c1836a8cbb0bec146465b836206cc100826b0a31196611c8287038d10fe21f816a8caf178c0f546018042180232ac27f04d1194e16c8251065519464b7896d065516ee279823b0b75193e2f181e88bdf009c2f7464d8ca216d2325c3b9026d183e201860e8c3f187c33b460f84fe183a322c38307f5190610f81ec8c772e24275438b87161872099c5a30b3e0bfc09945ef870a17ba31bc62f03d514660f5851904cd17be2f7833e8c6b0f94199462b87ca0cd22fdc5fb079118961b78bc5078d188e2798b7c8c2f185c1b54405880a18ca310c67f0789187e2f381e88c3b0d6c1a546178c2e19ca30dc22503d1185e5cb83c486770e0c19d447186660cc421c8471098118561a883db0665184e198833506a20f6c1a08ba30789183e0ab801300421836097860d09d5182e2f0864304c9182614e828c8c0f13cc2698b7c8c0b09cc5e8427584ea06d2117c4d3045e075c0e5437b86f60cd2300c0130bc117fe01483408bfb09f40e745fb978a2e022fbc23d039517d60f582670be7080413581b48bdf0dac1a1c35106e20cc2124c2490b8104360138342820f000408681070b9f0994305812e8b9b0d7c018806886870e141a140e9833203a21fdc02907f512862e684a081db066c07642458b9e09122c2c5cd0b0905c60cc817082db06640b645b58b9216d20aec19b02b905660cd81588b53172c2d445358b9e14d22f5c6990cd5001e32780068bd3193c32245e58c9e183a2efc64f0bed133635684cc8bbb1b0434345d98d9217d2266c69d0999128e34d84a28b8b1a4c25145c38d22128a187c657061d001e2f280068b8317640034183832e060a0c2c197030903ae0ce80ea8267174409945bf8baa2fa209bc1a5026d04660d281188b4f0b2c07145a182ea233207ac1a501e903c60d280f082ef06840bb4193833e064a0c7c19f031d14ee2eb853a82d7068c0b541678346059a2c4c5d10b89160e2ea85888323067c0c845818ba2170a2bfc5d10b81119e2e885be885b01fc216442b813a119a16ec2dd085515ee0be89948aef134c3c1456584d214640f54563861e196c32c452584d207b428ccbcf0c8113a62688393006e0d3a272c371175d07561ed844d078d00161ff844f03aa0014244c36f08ef2f141e441d587fe075211bc6e10c7505f6278817d1362132c23b417d89e205f2053c081014d07562278ba682fb104c0be8237013a12f4255839509d20754244838305ca272c4a280270a3230241b88bfa85cb13dc18541d582fa12f411b84ab072a13a41c181d50ba213dc2e984b305c7114c5cf41d5897212ac20e85d70baa27444e582e505c622dc0ea88b509ce06dc3de430b8a8e1322171c30b0baa174417144318baa174401588cb09ca22720bec4e90b1608dc25e84b309560e54218838308ae05f2244c09d06460c5c0408233006a05fc244870b02820a3228fc5970d6a19d2216c4f108590c1618282968a33175c2ea866f0d92197419f84e109ba2312275c5df000d05fe1198035039d05f60be804b02fd13a611b89768863162c21844df8056175c2e984de82ff174c2e8817e89bf21e42c788c6893f13c4264448981020352242c0d9017511de5ca898488d32db431e4413813a039a11bc09d0ba2175c27a852b097a14a42558237072d101634785fc87f7101c1a1430b8baa17441fd8b7f06150fee2b0856710b90e9601c800e868b17740034207805e003a0adc3cb066504f62eb8207027a13ac2738898827b175c2ea88c509d2226a04ecb730139038635086b6813f1a84366409d89b202742698405013a134c26b815b01c2027c1fd822508260c9c18b80b1047e12ac25e839b0986175c2ea85d309720c74405880d03e6139c1b287ab03b604f4285415b895612f404e80b109a60e6c25c84d7083a0c9c18b809f047e101426b84d30bae17542e888b5117622dc0ea89cd138a158c273885b037e1ef204fc4c30956174426285d3013e12cc600409f89ae027c1728345095612f404e80b109a60e6c2e985d10966115420283a502fd027e04f84c3068a07fc0e184b90956135c20e84d30966115425584bd013a02c41cd85d50ba2056c20289d105c70b8c45d40e181c227321a2c4ab09ae12f404e80b109a60e6c26185d70ba612cc22a840508d22e6425c84ab083a174c2e883451022203c404858d05c911a625584b308aa12e420e85d70baa174410f834505ca0e9445f88bd1186158428b89cc868b07541a289ce840f175c2ea820687f70fec4cf42e5936e0b944e84431863a0c5c15c442d842a07f2209c9b113920ffc4dd4405870e0e144d94345896612ac22a834487f726641ff899487f30c5c18e82ba86532db431642e587fe270a070c9b307fe26f204ec92f013e00d40078035013a08cc04f832909560c5c17280fb01c2063c06a42e58ba2131426185d305ca2e442ce42e585ca027404f84c3063a0c5c1198854879f) (ReplayFast.packedGroup 6 0x6dc2ba8135138a0c144e5413586a20d542188915121e16cc48940b780820d4449380b706aa04f448f81db11f902de2658926812b13bc263829900820d44026821f013a17542e8898703020b8c09e405b80960a640be804106a2013410f899b06620df41b8892100ea267426e8134809712f42558395072e13b45f74041809617542e98b73137601044cd8095098e13b42778555138a272c1ed844f00b62e7204ac04b0082266c03d8b731376013410f809d0bae174c5c6850916fa08041b889cb03d2113c5c1404180962dcc4dd809d02fa13c402e8bfb016e2df44c3837106fa08044e589270486113c03a801906be05bc1b6890b04d619b433b85f90c52001c04a804103550c160fa89c885cf01740be804d013a12f425583270646078c2bb823303720d7c173404b852e13c4209804a85c706dc2ba42b780f62eea14bc04b02bf013404e85d50ba6174418e83170a7a10ac2b9855507b6104c27781b7056e0a5c05089ab10ea057a14bc4b309560f2c228404b8ba6174425984ab052e0f0402584ef05c50b9e1cc834a82f701ec0bd404b809625fa14bc04b052e057a14cc09d0bae174434a42978d8e13bc026821f0bae174c2e8853f171a14242cf859d040207bc1b8844d13322e0403d861e844314fc2ab41f189da13220bdc61f06d505be2ea85d30ef20cb42ae404b82f607942c5816f07f207c4025829709b60b9a025c5d70baa174c025858d1122136c44a41f18b1605ec0f2829881430c14050417b809a05ec0be84f104422e340f88bd2814302840258356844305ec278804d0bae174c5cc800b02f605f4216804f044215dc4bb43058bae17542e9830500961634448889509ce1ec2182c5d3052e0b9c27387c70b1e1eba173c5d50ba623b42c7888a844305ec02e85b3079d05ee2c5899f02f626741108299805605bc1fc84db0baa1744477804b112d05ee04e85d70ba213b4294837f02f615ec5b98005133105ee60283710ba213b404e85d70a520dfc5c6858b0baa174c25984ab063a0c5c1c98935099230242a08673056e11444cc8b97089e0f1c0bd829707b6132c26d855d130206b43e2425b813a0c9c18b823f006a0732122c2211339090e2c5804d013a174c2e884b3095613c405b84c903de150422882450096090a122c5d30ba221b4453858f1149090e438858d10dd088e04e85d70ba20dfc34a89b4830326244c581f5131d05d612d81ec81ff00c41a6404d81fe027424f804c822f13c410a807f03f5016e03d85d70ba618bc338836f170205d40f48201022d0136026809d00b6060401e81cb044616cc07f804d0bae17542e985550aae013c41681ad0a61088e18b805b048609f40c080ff013a1324277831d056e1a642ea85d30ba212cc255899d134e0abc1228897112a1634111888a848b0abc2e884b309562dcc22889bd089e301c2b0888e8487013404e868e84472dcc2284181809a027434780ff013a132427789ab13421a644e7827d01ba060202dc0ff013a1324277805b12fd060603d85d70ba6091202dc05b133e26a4157822301fe027426484ef063a0c5c15b824307820602121c5d5096612ac22889c1089e0c1202dc04d01fe027426484ef0baa174c2e884b309560c9c191831d062e016c433857308a209f41fa82431322266422783c90d0617a4173424381fe0134433809d0ba217542b983f504fa016c34c85d70ba601ec12189bd13460abc122c5250aca09a40ba82010c8614445bc83710289090e03d844f180e269c1e4867d0ce20dbc0ba881c8447013407f809d099213bc2ea85d1134a266c4e582231392016c4338573137609f41fa88648447013434c89c501fe02742eb85d50ba600f40e581f30aaa155c1b8882d035a14420bdc5d70baa138c0bd41f3939616cc39f837d009d051603d836a81ff0274026803d03961a3c29e85410a7e03fc2eb85d3098e142c10085090d3217541be804f044607cc027831706460a3404e84bd09560ccc1a5834d07b60e641fa8145001e01bc04083c50442037431b867c844727042d989c2844326842d9899e83e70cb42ae835f173506762ef8664822f0dc4288404d809a03fe34c8976809b01341c1896a809b12f425c869909560e540f9834706ca05f404e85d70ba60c9c18e804d09de1424285837d043a03060ed86a0809b090c25e869909560e540be804d1342266c2ea85d101fe00ac26d88ca809b12f434c84ab072a090c2d084b903e60d1c1b2803f02fa17542e8822304420894060806300ca091407f802b1196013426d8b85127903fe18e83170a2e137a060c09d0d4101362ea85d10b8e12cc18e802b11961c743a8819d075603ac14c84370c060134060830f02ba0b4407f81170f090916112803f0ba20c9c18e86bb128a145c5c281db125208744c782030fc5090e25e869909560e542eb85d51016203426d84bd0d3212ac1ca817d013a090a0f9c4bd0d3212ac1ca817d013a0d4435b8383048a07cc121c99b04861ab44e542458d6e0e0c25e869909560e540be809d0d6a266c112893d006a072c1228b930d7909160be899b0442088c47d85a10baa17442e384b906460e9c28b824511961abc35886a70d5210d42f58c170d0a0d64250803f10762f7c5cd816b0fc61d4416782990ac51af64e5831d062e137e15b84de8d77175c193831d134224541128945170a)) (q (ReplayFast.packedGroup 6 0x86c4ad80b7855e0794190831b064a0c542bb844f03d6194431880df1712162c4a340a9923606940cf81a10fba1dc43c780af09160bc4230837102f202dc1d080e8812725f41578085011e024c1be891a81270684047807301161e042c683490efd023e10081a5034202bc48d808f01161dea042c97d015202144b281a503420c8418d8325062a068c15786eb0de21c1c080894701be113c32840858636067c0d0897d034a02a423b809303ca23e40ca83250346154c4b282af0dea1bfc37586f10e1e11fc283850308c210cc08185d70e26251c1d182790b8a08745e1808502d916464ad84cb12e102a64be81a50e22026e1578964812725f419081a506360c9418a809312b6113c32880df128e259413d82af04da1c1a049c1a112fa069423b82010152246c2c885d70126026c2c986f08baf1c342c9871a8b23246c03981a508ee0d2627e84bb095a0c8418d8325062a113c32883e50bae15041e983d706660d241fa80fb12d2109419d84cf12e902a618d81a112fa0c840d28325062a034c2a9854b0152003422783d70ca111de23b85910b1a1c5a23bc7150b261c821b6c47706d904fe245813e86770e0c199833506a20dc42ed833a82d711140b545eb8466072a28ec2250a39179e1f583ef03e5179614583ce8bbf13bc29f85ab0b45175e2a084c881ff0d7c07f45d5803e0e1c18444ab89e212aa2e9c92d00e2246a2e8c403171d171e4838355137116860d281a300cd162e13682668af701d448d4111833e068c07d81108aef01ec4b045738c7609a214fc29f03990a86150829b03990b6626382d905b6143a069c21b036902ee236848d01750346068800901a515c6033806d077a04da2b7c6fb024e1bb22b0c027070a0932213c29b0365108e21384a7084514c621d841c8a53086410b81aa8a470d3c296852f09e6063a286c03509a617da079c0f30ab913fe26b8bdc89cf00e414381ce89c710041e244df89a600bc0ed8135018208bc0d9823b0056136e01784db054606ca26dc06702320102260c2110a1912f62238443066512e624c849785fe15fa098c48d026110d6108850e8827125c344420f841e012c2098435036912ce227862489570024238c1fd03f606c40da843105a611c221ac2d30869128627a81fa88e30bd421ac253035510c60da82a1036110ae0f081b28827083c02582a103690b8e01e82e287770eec29d43f983b60f321e7c03509a608f40e743cd83620b640d942bd807a0d3a106c4f1041a0c640da82db05790f2e22783c8876f00bc0ee81c6874f1364347405382ae014a1cec44f09110cae0408233006a13d4269832b014d0d660ff82d503f50d5e115826104ba072c00481fa852f0a5c097434789ea134c2994131887604c2109c213056207f2195c1cb03f60bcc14e8322864f07fc0fd832384b20b540d5431d8396071c26182f303fd0b9e01a82e6862f06940d1802f03b6019a182c1a5033e0b9e11980ca82a313540a842578762148c12b853a85c713641a542bf89860af628782ab8a160a661db853a852f17943324263887a160a12dc0fb082a15141ea4247820210bc0ac418f892a091a0a3c0d3092e051c17e818e848f0bfc2b8857e848b112c155816a8487098c07a41518076106c1a7414d829a002c0a842238a862f2a015c02b0ca5082e0158470826300ac098420380562fb20f9c02b098106ae015832a830f0af418882be8303082c0fd417d805607ec0e581cf04160a74195417b804e0cfa0b7c8410e72040c3ba415f91aa212c0848760827f0bc42da413d8eda049c39240dd8ed204a439140c78a862f6a05dc3cb08a502de05a80b302f5028610f8524813b0cfc1a18144812b02040fd405d807a073202dc0770175015601c81ca809f0d441c2802717663022026c03d0699012e10781b0808300bc0ed806c8057010414b802a808315dc020402b808200ac2bb899a80570104276802b00960dfc026821f0bae174c60280b70a150106027805500822edc4cd4041809a00ac02a809d00b61324277804106a20cc41b8804b06fe087c03d81450cee179c06e81ec809f01041a8805506620134015809d00b6132427f84ef06fa0dc401e804b06fe087c2ea85d1036206dc2ba804f01ba091403d8bb90289016e020835100aa0cc41be8371009a00ac04e803d069a0fd402584bd09560e64063837f043e175c2e984c70a1608040bd83331242003c1ed83cd00ea185c4cc4055805602740208351009a00f41a684ab0bae174c25984f100ba0b9c264850b03de015402d8095130e02841e88450812b00ac01e809d00aa13c42648bfb06e2132c4e281f30a7a272202dc32706460c7418b81871395015602685d70ba613c428581ef00a9012e0208351013a00f41a5402b80b600ac5c989b68057016c4d8804b053226cc0be80410bae175427084dd005623140af85b30445016e025829900820d4402d8beb06720e0c1aa890f06620df404a84ff073a04d60ed81b0812b0134193831702fa012c14c823f006a01041a8809d0bae174c25c84ab063a142c264821d03b6096c03682470ade04fc212405b809a087c2eb85d300b602542858509016f08041b8817a812b01041a8809509fe0cc204ac4ef098e016c03d804b05320104026821f013a175c2ea85d30ba214441b8817b06d619bc0e9837d016e080c04a81b103b6) (ReplayFast.packedGroup 6 0xfc40f946a389261082239c4bd0b05111622281cf060206aa16bc47305ad19ce0e7802f03c511160e68253039d04ce277813284bf111433940f584be03d2350c2af15f91a6e01681488d33113c59642218b56088234ac4c30a111a3e2a0855a8c2f0bec179861687730ee4198468783be06c2342c4d90181138e271861508d50e8e14d83a288db16ac27785df0b3e124423684528cff08ec27346738236059a1abc4f509a60d5c295466f9612113c580466d8072052221ac4f10869194e15f84c88ca32c1c2d98b048c6f0a8c0a4420983ae082230bc4f103fd11e601a81c682ef11e40bb45f18be21b92104c209036118262a0800b02620f521ebc54107ad16de132863d16da03a2152c53f0ab6155422382a50b0515662a083e507a90b6e1aa869a84f715642aa82db04f504c6199833502620f5a242c5b709090c7e13c81b2848700bc121406389a2018a060c02f0181014e009805285cf0c7c173459d89ae185a20bc037082d11862698460868f13d41a3445b80f2116a0cac195030700d40c14285806a3032053c17f0426029c14282f30c11015e29f805685ab0b5415a43278b561672142c4d7006a08cc0c18285064d18a61088bbe864f084c1198617064d189e2d58be68857290c07b8a5484e709cc215462597460d022e2c53f0b89090e1fc831703b604d410482428c3f135c0634617851208e40e745ed80ea29aa1dfc44f07060efa121c2430355027e1ed853d1712027c13385ed0b29174613f85d088cf125423346138b6605d2308c53f17b5180e13f8403015117162d5855a879301c452b40a9889e02a42e283c88c03114c02445ff842206c2238c4f108e1175e26a85d68ae701ec15785728a37146c2cb45f9889e0abc15b436f80f60dba238c00d042211c218ec315096a0c6c15c831c8193135400580c88bab113c279c0790ba9032607b80c8861713cc18545f795d603dc56942a1941e03dc4fe425185720122060c31707f203040ed8135039a06cc12882fb054206aa2f7c2a10055014e0108052865709dc0da42638ab61554152826281930cac07380c902a2126c34445ed8b4a09ac2ad45eb95c603ec59240c982a20cac06480e68bb72ba407d8b3086570a2c20d832b039a040c0a6439187220e340f94417882e0e441a745d7882e0e3c1a74535844a193a031c4e9072608f41e7850d00c614d40a3406389d20e4c11e83cf0a1a051c031834a8b8b1a0435c40a1801602822ddc27f01511036206834c8b232c6c07d8ae08b172c0407d8adc8b030abc0f6457f965e03ec57344fb89f62b9a1b5cbb306d50466033811900d915ae30c86dc80d70d4403544ab84fa0f3a06bc023095501ae06b806a8ac3073c14e81ca8a6b097c263452783b61432292cba9078902860e681cb04fa0282291c0f715910a1614281ce8a2f10045d2846a89f703dc56744f981ee2b4226fc3ff0681136e11980e6898f072c0e7829d03c512ae0148a1288ff00a423f416582ca019a245c0230052285a23fc4011752138a23bc0290cfe138a235c4010bfd118611a81ce82cb05940b3844900d5116e03d8a9288b30fd40b6442786a20dfc17143bf880200a45d343ab805217821d1c2f303550e860e7860903950e5e17982f5074d0d261818580868f08d41ac412f974204ba195c41b00760d3218ec455009105f6278817c860b01e42f742f180f21582173c1db09b50b362688522857b0c5c26f420f85ea083a077c3ad01dd093e14e842682e701ec0b9422389e6088a123c293048d090e118831c811b13c40464213806a17aa0fac3f3066506ee10884aa832b0cac1e7418589ee084a0c1c081060905e604082e682e3134c2dd40e78072039a088c03b022105b626c82bc809b13640264127877e090a081c4490d0d040610881b481df0ebc19840eb88b6129422c40e9880e0d02073c4d70516073a06fc21b0361036e5598383157d02de33c8610816b11ac2d4409b8a7a022a046c21103f102161ff861280b3134c2c440498bbe01244b084f1010a01244b084f1014e12b418a809b0afe0c840d284bf064a068c046823509a60d1c0fc81ff072e084400481cb00b2078a046c1a1125a12b418a809b0afe25e40248961085a246c4be81a5097e25d42d9838703ea1a8c5bc839918121c740468784810b087c04240b389e2039a04dc04912c2024e278808f89ae039a042c1f904221642024c4ad062a021427680490afe133c073408b899e07c2042c4ad062a1604024c085033e25f40d1809300921314263853d12ca25e4157879d0e82223c04582f1091616cc44489750756023c29586a5043e22bc0c2818300ee049c292404992fa07940428093016e026c024408f849e14d2024c19f03461e743a0888f09160bc40458889049e0eac04781850c4e17b435580eb0a6a012428b87af03761fea047c19f0f3a0c9418a80b1016a02cc43b87fb0a4e08fa045c1a10efa022c3ec85030a0a2234439846b05a2023406d408b83421df404782cd01161404446846b01b716a40778170816f024c04280db016e132427c84fb011e1f6206dc09b12f902de4478889099213b44ba85170a2a0ada049c09312c902a62d9856a812725f4042832106360c9418a82af012602a403981eb0c6618bc05b844f12b6194406f8947002e0d1418b89050c02008c4a980db12d102a6157891b0152)))) (q (q (q (ReplayFast.packedGroup 6 0x19520bdc61b07120ca40bd41478726051c09382cc838306cc036825f066505f60e081c302f9017626c805c83f713c410885ff03fa07ec0da843104a6092a16cc3b506c9082e16c81b4821f043c10580d4863b139c14383010cd903861fd84070cc203842dd431b85a60bcc15c43178b920b0c2c9864c862b2bfc17dc4cb164d02be17980ae85a3051403d8b86816b0b4405a42f1890e0ba61cf863885cb09841dd4295852a16120aec29302b90aee36c85dd07b909a62c1853d0ab5097622f85a884970b4c17a8058843b08d427a81ff09a611841798090828f0e4c0a384e8841f00f426c81cb00ba06cc0d8817d85f605f209dc3e50275082e1d980f483db165c0f685b1043e044a102c44f055e12cc1e3867d0c5e1b2c28d81ec83e70df419a41bb8bc61a7a0aec10902b906ae53482af14b906960d283790669069625884a50219002607c83e70011068e2498331075a02220d0c54107ca00220cfc4390839060e59a82af163504c603c83850739002600483d4809f0cd41998371009d033e006800b019d0026004813082fb00242f7413d80120fb209dc0090c1104e600483a2825b00242224115801211c2088c0090721043600485e681bb002429440bb801206ea057c009064502ae004820e812300240be402b801200aa044c0090415021e004811480ff00240f94059801206aa024c25d0775011e227836c808b235446b858f10fd010e03c8385004e092a00cc4ef09fd0026256831b096a0c54088804300120f942bd800907b6011c4b4804501761ac401484ad096a114c02482ad003217842e084eb0c662db45cb83c5017600a400c81a5033e09341bf810d1272060c0688641132d002602284bb001212b4023842500b201fc04389690aee02ec022801900521ac42e08b6d017600a45b340878176011425d8009095a011c212805900fe00640c185d3010e00a435885c1125a2db40864087808e25a203fc54707a5016602284bb095a12d4190858308a616ac102404786360c540238049056a0ae427b8009008a0c8414684d9007a0e9c5ec8059069e07bc12b85990a15011e25684b508ae114c2a38bd9095a12d42778456808b12b418d84b5062a04e430f811080330064021c37d00fd006600c891b002e01140448042808b246c00c8045008d019e199837106a202e200cc2bb0032256a023c01700220c5c48140458176002425d84ad064206940cf81a1062a068c0338047051a1084022404780ce135c09d4045808a011c09480dd010e1ba2023c1a503421ddc0438708808b02ec0d2819f0342068c096813d010e15ba021c04306660c5c1f989028087067c0d18047008601143944089897612fc00b801101120cb405581a50342068c2e6890304f2048a044c1a5033e068404886ef01121daa048c1a5033e024404386f881570c5c1b2407f834a068405780ab00fe0872128c403180506fe2f08b6e82f312141a2415b846a128208fc0270bc1044622b8250818f0f941eb40bb8012254a033c0f9023d011e0d2819f03461bdc02386e680b3002425d84ad018e0b9421040518d4e014202bc033181900264b28059062e002402b81111306132c4d7405980ae044425d84bf06ca18d2004c05701f606940cf81a300b200b434d8067037e0024024831b062a0ad417282b88013015c07d800900b200b40d1819f02960fd41038317089a01bc1a880bb0cea009c1c28bab067902ee02b80fb0222016401681a3033e1a6c0d28067029606fc0db83d1095a12fc25a80d108ae2f241ca405980ae002408886968013015c07d81a5033e068c18e800900de052c03483f5023e02ec0ad892b11fe0bc400980070cca01641a0415b834a067c18d831502f20ad40ad40bb80ae03ec18e819f034600240a4814b04fa0fd40378027070a09a41568049089a02ec19783710649047e0d081a307ce047a134c3f505d209a2192c385021a2ddc1b4431d80ae03ec1d242f18046009c47f413b863a031c1f840b987060daa02bc31d00ae068c0cf80b90072052426b858881730a2c02b40598d5623fa02bc31d0a7e015c19b84bb095a06940cf84bf064a068c20e814d007218ec300800d01ee130c0df84d300b2070c2d0853b01961a5419983db0172171c09d891111fe24341ff8389004e149209dc355138e253449d83ff00260bc205cc4bf066e12b41cd84bb083a02e449c8943127e0ffc09d889f0a2a228a31dc4bb095a067c0d1841d0072052a02bc05712d11806300831c8c2318ec133405780ae0c72300c61107e10c76256831c8b131844352421d843a04e626b81390a87150c4c9421d82720fc42a3821d062e12b418d8315056a1abc27785890d2a1802358c401080e26fa357c4d303e11aae1aa893a8d53004c353c5d90b81056e0ad80488497092c0bd46a581f60fc20b9c2ad02e51a7613f869c8c03167c283833087e312b418d84b5062a180210ec21d07e11a5e25d84bf06c91a5625d84bf17b20d921f8c13909de0fc426484bf064a134c29d85ab0d290fc609c84ad096a151c22983f0827312b425a845702710876192831b06fa0872300c2b50c0119d649884cb12750aee48e84cb12490166256831509fe016205cc1a5033e02e209cc04906360c5415d40b98d2e04e438280b90ded04e60d2819f02710fc618d8315056a01221f6c3ed06f619d40f943ed87da) (ReplayFast.packedGroup 6 0x10320f3c2a7053d0796118805883c701ec2c0412385ba048a0e5c03d09b206e607f835f01de094c1a540ef81de1872087c033021d06de03d8204835311b4074419b805216da0a3c037028d029e04080a6827f04fc0da419985ea0c820bdc07702f5065e1a3821c80c700d403141938a4e0af20c8c0770c350606268838a82df08ac1ab40af89a602ba0afc46f04bd0576269867e82b7135420b41598af212542ba414386fa086c09f80d2828308ac0c0413f83620cd419885530a22143c27682e4816b02d419840cd8016003406a80cd027e0ee412a413f801600341b48668815f002c0068461046a056c27a81cb0ac202bc0ff412b86fe0e72094c1e3053a0e9a090c493092a14ca08bc30305ea167a085c5a30922167a078c2f5005503b601a8a3881d316ac00c82a506650396237848d00fd038e2468425095e115a062c54507b102ae21680ab022d02fe1598058816f09e409040b589e217fc17284c08147101c010815706aa0a5c0744099807a13640e5408b804600442f040698a7a13242788082809316ac198862700921422026c3db09650116130853b065e111c2258443087a10a4253808b09da144c15483950b0e156c2e284c50a820ebc022804d00d202d439b87470eba169c23286d30db61b7c05b825701461cc404c875a816f1724299874d047a0bc40cb86890e5502d6130806909da10a425384af0a2602d43f6884711420b2408480b70a6622e40db8861017e117422a88dc817f0bac1cf84870526066c2e482f1074a2fc4324861904de09fc0ac40b785260424164819b0b9210a412b80a310362374177824108ba158c34583e2816b066c2e4842904c211940ae87d310620b3c07186d30db61b7c178883704ae028c3fa884501330bbc23e858d0b6901a6472884902ba1d7a026c3950552022c130853b065e10f4221844b088e161c02284a70b8a156c26283af009a150421484af0a2601a412b81b7047608f402c82c1013202dc05a80bf08a223c205fc19b0b961194071815d017e1b6c41d848105d102d602c82c1016a0314072845110c503962e4819b08ca038c0ae86db05e220aa062c85702ba20a205ac56705d60a3c09580b50be20a0205bc0b7018a1b4c07184510ec1031636f80b508a21cea05bc4510ec502d62b3839281330164160845d0786026405a85c9016e1d2439e874f0ace0ce45af40b7818a02dc41982cd1071031609281290256064c3cd40b590d621443b3812b016d02661e1845d018901a62768429094e144c08983ad014601a422e83c3013202d4062c2bb04b902fe41a815d0e9502d61e1845d016a20cc42887390b92066c05f8203024605bc06240bf8ff21f5c0fc80ed105d02d604c83c308ba02d405f828d05e60bf40fc80e50336042414980b707c204a42ee87a90f3209041d140e58ece03c439a40bf813211ec1e1845d024a02dc3b387490e6a172405f830d01ca080c0fc80f18e8603b60f38593169903961e1845d02461c9c08580c587be2b6c1a98ad8817f117409280b70e6a090417785c9017e080c39381990216039418740bf8e6a090417781f90e86079c4af8316816f042414983e1016e056205ac3c308ba1cbc3f987df0336042414985c907be0f841d4868b0e02186407681590f22049417e80bf03250266160805905e6026405a82c905861f6a05ac0990fae0b144174099859e0b2c16387ce80d301a404c82cf05961f5204cc7ef0592212a034c06902be207c3b088f10fde212c177824103360a4c2e481430c8e06a4138406988ca16a436986df046e01a43fb884d0faa0bbc120822901620c8a034c15d0e661d8c39682ef0482120c2da82270b1e07940c38740808b098429d84a70b8a156c26283af0a82144c03481b7037a028c06280f101321f9c3aa88d5107e235c40a819b0b960a4c24182ef0482158c1cd86dd008a02d4101878681e303c43f482c9108103c616782cb0fa10266078819b013103c63ac80f10ead026609f87eb11b6210c40c85cb04ba0a4c12086dd0ac60b84176828d01321e8a09fc47b04c214ec28985c901e21fa4420881705260bbc120830f062e14dc44082f304060a343c48125048d03c623d82610a76144c2c6825d0da61b7c09f85b505c20bbc14687970133050404c40c591a21f9441e88d30ea6204c46782cf03360a4c177824108fa16341cd40a3894e12bc228409984c214ec2ad84c502260bf406284a7032101a6130853b09da143c1e783ad037206d40f18689029a01a407880990146081c09180fc875f09842908497075b06d4339432f85520eb2045c2610a760cbc04543ad8136160a197c2a9013616fa045c2610a76022c282832e81170aa42a484430116160a0aec1090526169c165815d0db200fc32381e3034e09c20aec15d0ad6169a1d2c5c9090e128a0aec43302b90e8e2e482ef02850e6e2e4864c872b14042a7833487270bac1fe4391895212dc20f437b86e22eb21bbc01713b10c9e29f84ef064d0dce01480e886d7086c1bb862686d30ebc1de80cc86830d34351834a867b00cc5b841a3809a068c171432d87fe0f12194c0350b390c962468456864712dc1b942d38cc62de4182418189e2060209cc2d302710c860f782d4859b1204217819b073e0ce42e1868d0811097e24783ad00fd094e249808884970d5402941fd86f601fa0e1c3fb08d2)) (q (ReplayFast.packedGroup 6 0x288c02f8a9a80630f6c292401580ea01ec52d4009802a02cc00440158d5a00240638031002a019c0308b2b16822ccc54f82cb15d50186033806100c5019e109817f01020a74062401580621ab4063809f0012019c04c8091002a00f41af80ff05c60d0424984b7073102465848b0716022b743018b048063031c35680090062018c0dc8063012201862658b3b15362c9c1148b2e8063031c356800900c200c404c8091002b132c59d8a2315362cdc59780150ba9018600486ad018e02640488039006202840308a1880c7018c58340c782520022062c617051902863378a19160a13cc548406396122bfc5808063000a0654582409f851e2bf204cc03d01321182033c03d042608cc0408031098e0c4c18c8259057207da031cb09160e2bfc548822916010186008801314b2148c03040098012027c03380a1018e01ec03180e7018a03240958297055e113c17d840107960e7433e837f0c5e1b2c0f640c581920a5c0b782fb00520abc2658257159e04ec00d80c48257132c16040e7851e019a031c0c70142019c04f803d051e03240318031053d03262658ae680c7018c14b40c785ae019a050c5430011019e04f800915f62b7403d8afd0d5a2c240338b010cde031c57f80c901422862064c07b018e2bfc01e8021057a00440098a591592032458285d7030204f2064c03d03fe0abc0db821d07b62a440ad818b03f9031e1df8401160a2194098827d079e2a42033c07b0a8a057c57f81f100ce2c12053c3830a4a0f6c19d409f8012157c14580e7014e087c054816d00f6150c07580c7030e03240b7809f052e113c15781e30bf205d442986330c620e0c1c082eb178e2de43408b890dc62e041e58bfd04ce19e41fb84630549027e59682630d32078c31986310d02027c5fe40c98a860a3c063c0a901ce087c5848b0115fe2bf42fc8383056d02a6073828b007203240a8827109361a42004c009044d02861af80ff02560b8a031c2af002a06fa004c0630d5a002405080a9059e1ab40318009014202a4018807b09960942054c3c115fa2c24350866f0ba22b72050cafb162e2c2c56f844f080609fc1e580a90cf61a0c5898b6d0bd209941368acb03ea0fcc1a8833506e60dc458682d906d90026356806300120aec16f816f05c20a3c03d80c70a820f9431a80f906a20b3415780a103ba16fc13d42e18d5a018c00482bb05be0a3c170854107ca18d42648335076a13f41b284470aa90b8659a8b2515ca122c510827f002a15ca166cb2d15da0b3456a42df8d5a018c00482bb05c2057c0188a21002a0b7a170c28f05750b7e01e8b3515ca060c0df8a2085772bf45848b010d422b7432a827f0c7a2db4359815f15fe101c1b9856909c22c0a004c06315f62c3c5858adf02be2c342a0863500120d441668aca80c7018c113416d85ae2bea031c6ad00c605b415d82d7059f132c5938b3b163a0ffc114800510ca2a6c2558b36857705b409286ad09962cbc2bf80c6831f03ec063416d80c61ab457f8afb15fa2c240b6844f07fe08a40028c07152212ac582416d824a2c042c580c680c7089c35682bb02da0b5c03d8031078203ac01c818709962cec2278b1d14460abc00a818f018a2cdc00f8063153505b601886ad05760f040758039030e2bec57e8b090cde2864350816d00c60604548801f018a00440098a59059e2b2216ec03516e1011e02383430a2d094659d8a2315ce113c00a825085b3018c22d42d789962c42128c02104a10b3e09e841905010b36136819a8597100409842c7889e0c22048c4f101210af618482bd1805063e01e85b30c26223c10f818f074d05b65848651058e223c1bf846702d906fe01080c580f615cc2fe81be814f10540624091814e00e427882330102139c1ac8090859309fc30542c78a3e0dba162c383067d0b0e19e8a6285832c9c59d8b37077e2b9a15dc2bb02be05ba15dc15f160108561be8215085a02b416b8334833b0674029425f82de2c02113c1b9160d00161c18004818f0f942ac80c704be0c920dcc4cb167100c601881b882df132c597415f8576057a094c541093d026611a84d3007a072c0c7809902de04a20acc1490826053a079c279177e0fcc079408989ae15d42bc81590692039c1c8822701110af61bf845880cb09e45df81f500ca048e1f981230669096e31086150491031626b854501f6096c14580c50afa1244349859b0991066e13f819a840b0b6419940f183b600bc09a80f1038d057e09d806d0c5608140af834e85771044207840b07ca097c0c5807e856f0e1458285e51521052e1b1814a80cf00a41f280670c55036e06d8387070a2d82152c26d07c50a7e2658a22852f132c59d4293855e2bb2147c4cb1639095624c8254819b134c066412b87ea04aa140c38f17fd05de16f817684e3106c0a9426f86620cd4060844106c9098e5868b19055e2cb2036c3e50a820f4a016c02d00d9097e2a0826308ea18aa0c5c35b0665052e1b0807e819b15040f8403b86b60d7401d807f022210640c580cd029509761f280e884af151400442558ada125a129c1d703b20162123cb230483113c58d42378cbe19f4271423180f228d208fc077023d08ae03c85e0831f063c25c834e84530e1400240a5814a192a113c43b083d08761c38225056d08161ae840b0699080e0398a5e80b7101402d41ff86ba) (ReplayFast.packedGroup 6 0x2de004853f0b56077c0b0802f03b622b40fb8313013e03c409940b5816e002427782610a7e16ac18981e1016a07f42268049021a02fc55240b789de002405b82610a7e16ac18981e1016a07f42268049021a2aa405fc201019102de1ff80090286098408680490c0a0c4c0f080bf06e21134095836c814b097407f80a502ed01b6257806c814b0684005860501f602dc09a81db02ca029431540a384fe028a139c27f0b9d08ce03980110042044a050c35501410836551802313d5056e012815b1509079610480bf011b0824139808d041a079204ac233012909ce11a808c8417008c0ba41af845e1abc10c820a82a7080c2f641498292054c21f82a3035d08be01c822f02ba016414184d302ba094c0e6410d80920dd40864271853618da121c1db048606cc0fb829b046611e20b3c211055610d205fc2b1017d04de0b2857102ce04da136c24f050e0372134c25301ba09d2133c0c1035103c609c80f084c3181406e81b1036a060613b82528243069430284ed09a6068c01e818106ba08bc03f8281024208ec06e832b00b108c631283ca80e301ec038421b80ee14d20d3c1a70351078619382f90bbd0586139816083bf13bc2d580df04360dac28581df0a75058606e832b046100b60b081e1029600b20d7c2a7035d097e093852e84b3004c00b89dc83e707cc4ff801306ed0936113824d1409095e03a8a6084ab01d45324167896e059a0cfc531033e0cca128ca0300222922126c227002e277a124c01313c108c602c80dd0d0d08ae5898223162908a600b89d6844f004c0088a4a843b004c0088a5284270e1c0bc41f380260044522417787ca18ac199837906ea0d94036c4a70876115c03641138bc2190c15782670be6195a07cca110116295a05bc0b701f205dc13c80d281f30fa413c868e808b0374276853d099e16f4089852b0762140c0228556816f03e41f480b6823b047403b8073146504761e48a80815b07cc1be821b01a604740564185830a2b12038c44f02522de4340807083ff113c5b2410587e62efc0fa831f10b209e407985070209077600881dc811701d404541fd8d5e194a028c01100a1039e13f80e6804b00a4012412384f2048a0fbc2e7001100ee1af803a820b111c08241ef89ca2ff202dc02700b5013603c804f070a01320cac385004e0ffc0ca852480371994341801a8123009c03c80618b820d145b686710609016e03c8385058d00c60138389044a016c0c840098012024200dc4df0c2a0cb2004c01b0012018401884d300be097c54e8229167d056e01189e881b3009c01189f880e3056c5fe4051803e01c406c8050804b009401089ee83db13b40f8852b04aa14b20f3c4d306150436277853f01d216ac085810c826704cc0e341e3805206120eec073037106fe01482c8837300a406241b796a2191457b41a98352067401884cb166d06a60c5819d89a600220bcc01f00e205e20cac3db009d063e01383890499011e200844f008d062e0188b04830f0ffc05340c7800e199433b80c682f300440bc41858802029a0bfc07b05a20d0c3354169802205a20bac3ff04b505ce1c4851c82df18bc11b416980460d54124415f97fa113c0adc3db179a0cd20a8c01f0455038606981b50422020a01bc03701c104f60f38168827704f4009801713c504c609d813082830504009801713b505065008011148d04f65278011141104ee009801713a904c64fd8011148104be09789e5002e282a097c0110026294205ac4f1042202d42ff850b04c20a62095c07500f201ec51b41298c8618cc15785f48247048c5df406580ca0c7a083c075046104161548268809313bc02440ff89b2057a073c4030002041c43483c5020a04ba070c38d0c3903261b88172818f0e0c1bd8666818b100412d40a1833a11aa04fc4ef0a7e16ac08b40998a7e06a2040c01105b5015e2f482648063006c0048081012200c414b80050996015a018cb09000a00c2048c0090132132c26c8afe8103018412f405f89ae134c59e405789ae2ce2018c4d7160d006e004801b00be015a00dc0910996027c0048061003602440b784d716720ffc19b80810706144c00684c5098606a407485ab030a0504159803107e6194c02c802301fa07bc14183b71445027e04880090996026626c8b268123144c00484d915fe02441c1800909b22bfc0308b0109ae2c1c1ff801b001a13142618185028206a407485ab07e6194c159803101fa07bc02c802305060edc50c406789a61364594401b8036015c004805f8996017a031c07514cd017e2698b0480af018c004401b80ae132c0338081164e006c013802300bd02065938061165e002426b8b3907fe0e0c2898b1100f6122422680610012131426180808037018458e8067164e0e0c5978057001213140d480e9055a0f6c1f9847f159e2b9c00d826d04ce190c16985e1153601d4161405780ce002457f838309ae2c1c048806116020ffc57e8009098a06a407482ad0062070c013805681230184580800909ae2c1c1ff83830a2613142618afb00f612242268081835216ac19382f905aa0ad418c865280af2b7402b8a9080cf1364004406389a62cda030c00909ae0184265825d00122c245838afd09b22bfc2698b05070603840c78adc80c3002426b800904ba2cec59c84d909a62c9c59b8383163a03840c78ae680bf))) (q (q (ReplayFast.packedGroup 6 0x76c32d400d84562c5a002c06d03520014092804480170d440aa8040800b001404f8049161a00b40068025000a0124005807f0352297c58c8a97043208bc0388043165a01a40158a1e805b001402485ea801b001404f8049161a002c00481a9026a001404f804900fe054c52f8a1f1632029c0a880690252010c03386231659002e0d48143004a06a4005800d036209b40e3823904c1003601281a9001a076c0168260809300940d4820f01ee068c0818143034a00ec0234043800a2ca2016c2390312043a002c0430092009407d81a900c600b4060804b09a6135c5878b13000a2c52016c1a9001a00b40fd8a1a805b00940d4804900c600b427d857f1622004c057805b166e2a6c00284db00ad00b6011802501f606a40248063001600341aa8085005a065c587804d04622a4c1ff85e5162900b601281a90092018c58985db005a013459e84db153902161aa80230706021419f844f0cbe19843388b9703de0d9a031c00d03f62c5a021c049004a06a407b807b0116018c5a08ad51676135c0608a290046004c1aa80c700862cfc2f28aa080c702cc01280fb00f606a415780710cb6076c0318a208167012404581a916461644590804d152a0ca413040ad82860502031c02500f603ec0d480f70046018c089408b804a03ec024807b0352050c0568b1b166a060c53081290cb6022c0ed8a20815b009407d804900f606a41ff80ad048e2c8c2fd800506e206bc58f40ad832a00241ff81a90286002c0388b3b14d205a4514826103b61962024c02500560122053c0a704520a82053c013002210aa024c049014e181c2ed40a7804a03ec0248a21010b15fc1c1802501f606a404282db0286095a042c02501f606a407b806382860932024c04900c60ffc1c181a9013e021450d807b014b1224130844d03c102161ff8023014e02141be801480c7012400c80578706009407b85f71672289c009802305b605fc03180571629012600c80490c0e2cf2024c0250c0e00b627c8a250026008c105808506fa0952015c1a90182134c26284c3026a076c456800b04da01240e383790a0e045c0cc802b021600b2025c00d0096090a051c0c1024607d4224813c813f04540d4407f828606a202bc00d042900960128057034e062a02bc06d008b041407e40258c0e06a403f814300ae134c0608045024202fc01280a30262018203fc00b001a06740fd809f066e02940a184d3018214341e7823d03b209f40f68539024e09bc06580cf06e2141403f837f036a09a41358131015a099457780d705a102b63218b79028a03e2052c19d0446002c00684d30182143411e81e703b20e8407e807f02e202b409380ca813f067404f8ae2814700340fd8af115ea2be403885ea813f08f41e784d30182050c0a34053804a056a025c1db0095008601086a900a502561088095001100960588027004a007c50a408f84b2094200dc01b025d01fe18882fd025901b62a083e501fe0ccc315806d03520ed43028365018204d426b850708e61552036c3e5066609740364069844a084a00ec0e704fe100401484770c160424306400980120294023801d152d011e004860504c2011c1cb808c808f0024107803d09b203fc0d18143020a09840d280ef06ba040c03f8083001e03f40c68419050e053200ec337008a027c54c80a30012098414484d700ae04140a18045066e02cc29e808f003a002c0e783030afa0fd405a825b014e04ea00ec08f00120414051853d066e011413082890112091426b8057028601a4059800f063a007408e8047030902d601180d9041a01c44f640698012050c05184d700d1028e0048605066e023c022809f014602ac314821103f602340da80b500de0ab41358a950c220286050824c814700240a18009008a023c19b809f08b6028c54a40b5804603644fa89f1000a27da051c337020a028c01180d9041a01c44f840a381462af4552824d0225028e050834502ea19c45618ac703fe2aa2050c12f030e04ea047c0450012076c06088ad026a037c2ff84d704d6080405b8a9502562a4c28c82af1541015e0a1806f03f604aa022c00901ca074405f80b50c0e134c06084ed019a01141358277045e056c04780d300ae27cc53d8ac115722abc0648a8880af015c55d89f714fe0284546405780ae27c453c8aad01462a1a02bc0dd13da27a413f8057003503761ff835501ba08c454740dd86aa066c0508a7481a7056c55889ef14ee2aac5428ab50193055c2018272808b033406e800901ca074405f80b50c0e134c06080d3008a09840da810102ba08040ad80f1023a04cc0b080f301922aaa0b0cabd147a2ab41198aa4826727e44fb89ed13d61a744e9411d823a04c45418a8f02262a02079c0a11462077453940f1956627cc51f8ab9154e0774544404583b201140da40dd801203940ec823b01ba06d400480e504760602072c0e504c20022072c00909a613b411d81c905fe14ac0d881b303e214142a68334819327bc55b8a85147608cc55140bf820a002205ac1210011027e27784ff016e002404f826b036607642398220813f02d45588aab0012027c13286430d02098407481d503c1027e0048ab504fa09fc542809f03b211cc079826101d2012408681e102d60fac1ba80e505ee053204fc27f150a00e413e80090bfe06c40e38217013e08fa05ac0190169) (ReplayFast.packedGroup 6 0x11e40d6817f0706155c2d58b3e802f001400a80730046000c1008013002e05d400480050046086c02f4017800a01b40018201004600540398657055a06a4089801309a6002410d804316c50056036807f14c2000c011801309ae01fc016801502ea299a001c06d004600fc00984d709a601fc00f80030141004e0d48267003e004c058801700fe18140008091026200e40e681cf00360212009c02d002e099c03f8201003e06a43028001001200d400781cd039e005400d821f0186016c09880130046283a00bc00100620f3c00480050062188c00f826700fe080403b8029046e06e4317814103d60abc10e89e7002e2832014c06d000a007c014826700fe09340254031800a01fc1008001006200dc01d803d006a073c10f816f03d100f60188008807700b400a4037805a01b400f826700fe0804000824d002a01b401480130b82087c2ec81cf039200d40e889f114f2092c55c4031800a01b400f802904ce01fc03b8031049a0182018c00500ee01fc100801f046e00c40dc403389a6135c5174021800a0abc149802115a900ae04e8004801706a40ed83f90015006e081816b06650006000801b065209840d4401b835200ac01681a90002021c0828015049e09f432e828d05fa0bcc17f8033003200dc01d801d0086006a01dc06d0066108c0d48001049e0a3417f82f305fa041401a800f03b607040b28043034a052c05e806a803b01b450789fd14420074513401b80da0014011801b04d606d4100856503560a4c0ee8182806f001400c808b007e008c0a0817f06fe0e0c068825f163d00ce0d48001049e0a3417e865d006a136434281a3041e00dc1ae8059034a0442018c62f032204ea000c07f005a00040418066800306a4000813504da00040d488ad053604d40ed802f003200c403f85710236013c0044031835204d40ed802f006204da000c033000200ec002801901ae00f4025c07700c100f6036800501ae2ab4541807b018900ee01581a8806700040d4801f015900c60d48063005e076c04740018352050c00f81a90c0a006413e8031036609ac13286430c7e18bc01d800100660022000c1a9036609ac13e82650c861a0431e8b6d09c606c40be8001000600f426b81c5003609b409b403d84ce0154098403b800a01b40d481b1040200240c88033049a064c5984033823e0012018c02d037a020c007401b80da099430585e900360932015c28704c1007e08281a88027193c0024011800a01cc0dd400d806200160168004801701140e3400580da00340028a2b05ae2d0c0058019007a003c046810500de2bcc03e8ad6801701b400682d71686050c00a806d001a0b5c5a1814300da00340028a2b00462d140058b4b05ae2d0c53680110b822db45a3835504c2015c162831115e600ac5a4400b80da003416b8b43000a28ac0a18261020a29b41448329044e01d4552801f00ba018400c400580da003416b8b430182135c5a584d31692018c03781cb003204d445681db005e01941308143042e2d1456b8a6d0016005c5798005050e2a9408c81c7031e058c18083f5009500360068012804b18142394013802605b401280190012009c03c8061009a06540a181f30182064c26b80b7169d00360068013820a05b2006cb11001a021c00a80250032134c0b684d71596021c5898a5b162a0e0c00b80810522286c0198ade801b00341338a1a801b2b2c0098b11004a00640118087002a0b6c10580070cee1a0c1c1815f001900960d48685004a023450880250286023410781d103460d4401d8a5700a22a0201dcadf041e068c082810303b213640548069007611cc12983ef04ee16bc2ae408d841e068c26c8105020601a413040258d0a00f4007806f09b2049450d807d01462b2a00cc315004a050c0168019007e018c0458082804b02340a18203005a006401282ad0086098a00ccb19003201b45924019943e00640468071165900660368019165602340a18203005a04141308605013203a4566816b06220bdc5ea860f00b62b8a047c165012e04d2046c02d1619022e0d48b1901162874031806f0a4e2c7c00281e315c1022e0368b1a80fb06a410781a303a20d44010405d80ba07441d3821f02f2109c028406b81d6127202cc0d101aa01f407a4031806201ac0bd403380c600160ed803303620f340d9826d038e01140618004808301041248a4c8083005c0088a06801706a4456826b0082002c0cd4057805217045b683ab0d72101c13f81bf06e615a430684e1086e0a5426686c2808b08b411c8058808300a42038272805b06a405d81a90c0a02bc04580a70412027c01684f1042202ac0fd80410bfe0384046809303ca04d42d285ad0aa6152c129826b055a0c6c17b8bd9012a014c04785e10d9e011405980b5017d011602280e300ad023e09d808f025e05040988389038502fe00386110cca2d6c0db8b5c816b113c2ca40b3849a178430886cf16ae2d545a98241060d02be0d4820909ea08d423080af036a04e40fc40af842206a2053c6290351027e0d480ab0116041a002c00504e102560028148811700141424087800a0b72042c00502b101a6002831c80cf00145e94063800a081a02dc0050cd9015e00283d6809700140434049800a053a022c00507a9003e002800e8087181c086404189e2059a016c4f1012900ae11781a8804b)) (q (ReplayFast.packedGroup 4 0x460d48003036206d413b8253003e04d4302801b00d2135c008401380da001c00881a9000604d4029801f0032028400280070352000c09a8053003e00640d881d10b8205fc2ec838301b60e144fa8a7d04962a2a008c06d000e06a400181b1036a09dc129801f026a181400d800100720254024818d033d003e00281a9003e01ec0038019000604d400e808a801b00d402281ce801701b400381a9000606c40da827704a6000409a85b90afa15d41c884bd0aa22ed2003c1a90002000c0da82770c0a0e9c02280468007000c00c8001074e06a4003860504320112003c003008e0062001c02d00fe002c05880030106018a001c00500da002c013800d00e6000c00984d300fe080400f8007006628b409d817480170034001801309ae134c0d486050002002c004800500da01cc5108005066e022c0d4807114522894513838307fe0292006c00300fe06a43028001001a275c005c02f00160022006c06d00fe004c26b84d30402007c0038a6f032a29c2003c005004e06a410d819102f618b40e9817309ba010401781db0019000e002801309ae134c03f802300060044003806f00e601dc076800e800f01b41a280070ce21994015838316a605d45ac4011800a005403982010046000c00981a909ae009426984c500020044089821f002e) (q (ReplayFast.packedGroup 2 0x43028143001601ec007800d0012004c027854d0d5d003e002807b001606a40a1801f0022001c00c80030362075c0e881b504d604d426982bf002616ac2a9800f027e0ccc011837106a202e409d8b1f0226008405f400b80da004400381a90002000c09a81b509ae14f404d800b011204fc25e85510409) (ReplayFast.packedGroup 0 0x281a9000e006400181b504ee))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18281 : (runProg 6 (evenMask 217) (s18281,get4 s18281 0) p18281).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H2_R1_H3_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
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
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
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
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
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
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1637 := (m.upC 31 0 [27, 15] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1647 := (m.upC 31 1 [30, 63] (by decide))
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
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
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
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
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
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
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
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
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
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2548 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2641 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2643 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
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
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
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
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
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
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6301 := (m.poolC false [12, 20] [15] 0 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [15] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  intro h9 h13 h37 h50 h66 h77 h83 h89 h98 h101 h116 h118 h122
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u13 := negOk (f:=f) (i:=13) (fun eq => h13 ((cell (p:=z) (x:=12) (s:=0) (by decide) (by decide)).mp eq))
  have u37 := posOk (f:=f) (i:=37) ((cell (p:=z) (x:=36) (s:=0) (by decide) (by decide)).mpr h37)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := posOk (f:=f) (i:=83) ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mpr h83)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u101 := negOk (f:=f) (i:=101) (fun eq => h101 ((cell (p:=z) (x:=36) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u19 := (R u83 Z936 83)
  have u32 := Z1625
  have u96 := Z1626
  have u34 := (R u98 Z1712 98)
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
  have u54 := (R u118 Z2734 118)
  have u58 := (R u122 Z2946 122)
  have u81 := (R u113 (R u83 (R u65 Z872 65) 83) 113)
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s18281 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z5543,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1095,(R Z6753 u89 89),Z1095,Z1095⟩,Z2204,Z3393⟩,⟨⟨(R u65 Z232 65),Z5736,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1385 u19 19),Z7056,(R Z1385 u19 19),(R Z1385 u19 19)⟩,(R u48 Z2406 48),Z3704⟩,⟨⟨Z471,Z5960,Z471,Z471⟩,⟨(R u96 Z1606 96),(R (R Z7404 u13 13) u77 77),(R u96 Z1606 96),(R u96 Z1606 96)⟩,(R u118 Z2774 118),Z4811⟩,⟨⟨(R Z746 u13 13),Z6356,(R Z746 u13 13),(R Z746 u13 13)⟩,(R u37 Z1988 37),(R Z3075 u58 58),Z5147⟩⟩,⟨⟨⟨(R u1 Z90 1),Z5580,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1152,(R (R Z6786 u13 13) u77 77),Z1152,Z1152⟩,Z2238,Z3456⟩,⟨⟨Z287,Z5777,Z287,Z287⟩,⟨(R u96 Z1450 96),(R (R Z7081 u13 13) u77 77),(R u96 Z1450 96),(R u96 Z1450 96)⟩,(R u48 Z2461 48),Z3823⟩,⟨⟨(R Z510 u66 66),Z6056,(R Z510 u66 66),(R Z510 u66 66)⟩,⟨(R u96 Z1653 96),(R (R (R Z7442 u13 13) u77 77) u89 89),(R u96 Z1653 96),(R u96 Z1653 96)⟩,Z2822,Z4903⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z6492,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,(R u48 Z2039 48),Z3155,Z5269⟩⟩,⟨⟨⟨Z147,Z5636,Z147,Z147⟩,⟨(R u32 Z1203 32),Z6901,(R u32 Z1203 32),(R u32 Z1203 32)⟩,(R u112 Z2279 112),Z3559⟩,⟨⟨Z336,Z5830,Z336,Z336⟩,⟨Z1519,(R Z7161 u116 116),Z1519,Z1519⟩,(R u112 Z2487 112),Z3861⟩,⟨⟨Z550,Z6156,Z550,Z550⟩,⟨(R (R Z1789 u33 33) u51 51),(R (R Z7488 u13 13) u77 77),(R (R Z1789 u33 33) u51 51),(R (R Z1789 u33 33) u51 51)⟩,(R u122 (R u113 Z2927 113) 122),Z5007⟩,⟨⟨(R u83 Z979 83),Z6648,(R u83 Z979 83),(R u83 Z979 83)⟩,Z2083,Z3260,Z5394⟩⟩,⟨⟨⟨Z185,Z5696,Z185,Z185⟩,⟨(R u96 Z1245 96),(R (R Z6939 u13 13) u77 77),(R u96 Z1245 96),(R u96 Z1245 96)⟩,(R u48 Z2352 48),Z3647⟩,⟨⟨Z360,Z5857,Z360,Z360⟩,⟨Z1572,(R (R (R Z7296 u13 13) u77 77) u89 89),Z1572,Z1572⟩,(R u50 Z2642 50),Z3881⟩,⟨⟨Z599,(R (R Z6302 u13 13) u77 77),Z599,Z599⟩,⟨(R u98 Z1857 98),(R Z7783 u116 116),(R u98 Z1857 98),(R u98 Z1857 98)⟩,Z3005,Z5049⟩,⟨⟨Z1029,(R Z6725 u116 116),Z1029,Z1029⟩,(R Z2159 u58 58),Z3325,Z5484⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z5561,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1122,Z6760,Z1122,Z1122⟩,Z2211,Z3399⟩,⟨⟨Z260,Z5743,Z260,Z260⟩,⟨(R u83 Z1404 83),(R Z7062 u116 116),(R u83 Z1404 83),(R u83 Z1404 83)⟩,(R u48 Z2410 48),Z3713⟩,⟨⟨Z475,Z6004,Z475,Z475⟩,⟨(R u32 Z1633 32),(R (R Z7410 u13 13) u77 77),(R u32 Z1633 32),(R u32 Z1633 32)⟩,(R u118 (R Z2781 u114 114) 118),Z4843⟩,⟨⟨Z767,Z6388,Z767,Z767⟩,Z1996,(R Z3103 u116 116),Z5176⟩⟩,⟨⟨⟨(R u1 Z103 1),Z5588,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z1173 u19 19),(R (R Z6792 u13 13) u77 77),(R Z1173 u19 19),(R Z1173 u19 19)⟩,Z2242,Z3488⟩,⟨⟨(R Z294 u66 66),Z5785,(R Z294 u66 66),(R Z294 u66 66)⟩,⟨(R u96 Z1457 96),Z7116,(R u96 Z1457 96),(R u96 Z1457 96)⟩,(R u112 Z2474 112),Z3828⟩,⟨⟨Z519,Z6100,Z519,Z519⟩,⟨(R u96 Z1657 96),(R (R Z7457 u13 13) u77 77),(R u96 Z1657 96),(R u96 Z1657 96)⟩,Z2834,Z4927⟩,⟨⟨(R u50 Z901 50),(R Z6528 u89 89),(R u50 Z901 50),(R u50 Z901 50)⟩,(R u48 Z2048 48),(R (R Z3184 u54 54) u58 58),Z5312⟩⟩,⟨⟨⟨Z158,Z5642,Z158,Z158⟩,⟨(R u32 Z1215 32),Z6908,(R u32 Z1215 32),(R u32 Z1215 32)⟩,(R u112 Z2286 112),Z3569⟩,⟨⟨Z346,Z5834,Z346,Z346⟩,⟨(R u32 Z1530 32),(R (R Z7188 u13 13) u77 77),(R u32 Z1530 32),(R u32 Z1530 32)⟩,(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114),Z3868⟩,⟨⟨Z559,Z6200,Z559,Z559⟩,⟨Z1799,Z7669,Z1799,Z1799⟩,(R u122 Z2975 122),Z5019⟩,⟨⟨(R u83 (R Z984 u81 81) 83),(R Z6668 u116 116),(R u83 (R Z984 u81 81) 83),(R u83 (R Z984 u81 81) 83)⟩,(R (R (R Z2109 u9 9) u33 33) u57 57),(R u48 (R u32 Z3274 32) 48),Z5411⟩⟩,⟨⟨⟨(R Z189 u66 66),Z5706,(R Z189 u66 66),(R Z189 u66 66)⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R Z6945 u13 13) u77 77),(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,(R u48 Z2363 48),Z3656⟩,⟨⟨Z377,Z5864,Z377,Z377⟩,⟨(R u32 Z1578 32),(R (R Z7303 u13 13) u77 77),(R u32 Z1578 32),(R u32 Z1578 32)⟩,Z2647,Z4739⟩,⟨⟨Z616,(R (R Z6314 u13 13) u77 77),Z616,Z616⟩,(R u37 (R Z1893 u33 33) 37),(R (R Z3023 u51 51) u57 57),Z5061⟩,⟨⟨(R (R Z1065 u17 17) u53 53),Z6732,(R (R Z1065 u17 17) u53 53),(R (R Z1065 u17 17) u53 53)⟩,(R u122 Z2172 122),Z3331,Z5492⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z5565,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u118 Z1128 118),Z6767,(R u118 Z1128 118),(R u118 Z1128 118)⟩,Z2229,Z3433⟩,⟨⟨Z265,Z5748,Z265,Z265⟩,⟨(R u32 Z1420 32),(R (R Z7068 u13 13) u77 77),(R u32 Z1420 32),(R u32 Z1420 32)⟩,(R u112 Z2430 112),Z3758⟩,⟨⟨Z489,Z6022,Z489,Z489⟩,⟨(R u96 Z1643 96),(R (R (R Z7428 u13 13) u77 77) u116 116),(R u96 Z1643 96),(R u96 Z1643 96)⟩,(R u118 (R Z2786 u114 114) 118),Z4854⟩,⟨⟨(R Z774 u77 77),(R Z6450 u89 89),(R Z774 u77 77),(R Z774 u77 77)⟩,Z2021,Z3115,Z5220⟩⟩,⟨⟨⟨(R u65 Z118 65),Z5611,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u83 Z1185 83),Z6884,(R u83 Z1185 83),(R u83 Z1185 83)⟩,(R u48 Z2254 48),Z3522⟩,⟨⟨Z300,Z5816,Z300,Z300⟩,⟨Z1501,Z7138,Z1501,Z1501⟩,(R u112 Z2478 112),Z3832⟩,⟨⟨Z541,Z6114,Z541,Z541⟩,⟨(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114),(R (R Z7470 u13 13) u77 77),(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114)⟩,Z2838,Z4973⟩,⟨⟨(R (R (R Z932 u66 66) u81 81) u114 114),(R Z6580 u116 116),(R (R (R Z932 u66 66) u81 81) u114 114),(R (R (R Z932 u66 66) u81 81) u114 114)⟩,(R u112 Z2064 112),Z3211,Z5371⟩⟩,⟨⟨⟨Z164,Z5652,Z164,Z164⟩,⟨(R u96 Z1229 96),Z6915,(R u96 Z1229 96),(R u96 Z1229 96)⟩,(R Z2342 u101 101),Z3614⟩,⟨⟨Z350,Z5841,Z350,Z350⟩,⟨(R u32 Z1535 32),(R (R Z7198 u13 13) u77 77),(R u32 Z1535 32),(R u32 Z1535 32)⟩,(R u113 Z2613 113),Z3872⟩,⟨⟨Z563,Z6232,Z563,Z563⟩,⟨Z1818,(R Z7704 u89 89),Z1818,Z1818⟩,(R u122 Z2988 122),Z5035⟩,⟨⟨Z989,Z6712,Z989,Z989⟩,Z2121,(R u112 (R u96 Z3300 96) 112),Z5436⟩⟩,⟨⟨⟨(R u1 Z195 1),Z5716,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1333 u58 58),Z7032,(R Z1333 u58 58),(R Z1333 u58 58)⟩,(R u112 Z2385 112),Z3665⟩,⟨⟨Z403,Z5868,Z403,Z403⟩,⟨(R u32 Z1582 32),Z7334,(R u32 Z1582 32),(R u32 Z1582 32)⟩,(R u118 (R u113 Z2714 113) 118),Z4757⟩,⟨⟨(R Z695 u13 13),(R (R (R Z6326 u13 13) u77 77) u116 116),(R Z695 u13 13),(R Z695 u13 13)⟩,Z1924,Z3044,Z5091⟩,⟨⟨Z1071,Z6741,Z1071,Z1071⟩,(R u98 Z2180 98),Z3339,Z5505⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z5571,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u118 Z1139 118),(R (R Z6779 u13 13) u77 77),(R u118 Z1139 118),(R u118 Z1139 118)⟩,Z2233,Z3439⟩,⟨⟨Z277,Z5764,Z277,Z277⟩,⟨(R u32 Z1432 32),(R (R Z7075 u13 13) u77 77),(R u32 Z1432 32),(R u32 Z1432 32)⟩,(R u112 Z2435 112),Z3763⟩,⟨⟨Z498,Z6040,Z498,Z498⟩,⟨(R u96 Z1649 96),(R (R (R Z7435 u13 13) u77 77) u89 89),(R u96 Z1649 96),(R u96 Z1649 96)⟩,Z2797,Z4860⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z6468,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,(R Z2027 u101 101),Z3138,Z5233⟩⟩,⟨⟨⟨(R u83 (R u65 Z128 65) 83),Z5630,(R u83 (R u65 Z128 65) 83),(R u83 (R u65 Z128 65) 83)⟩,⟨(R u83 Z1191 83),(R Z6890 u89 89),(R u83 Z1191 83),(R u83 Z1191 83)⟩,(R u112 Z2269 112),Z3533⟩,⟨⟨Z320,Z5826,Z320,Z320⟩,⟨(R (R Z1515 u77 77) u89 89),(R Z7152 u116 116),(R (R Z1515 u77 77) u89 89),(R (R Z1515 u77 77) u89 89)⟩,(R u112 Z2482 112),Z3856⟩,⟨⟨Z545,Z6142,Z545,Z545⟩,⟨Z1770,(R (R (R Z7477 u13 13) u77 77) u116 116),Z1770,Z1770⟩,(R u118 Z2869 118),Z4989⟩,⟨⟨(R u83 Z968 83),(R Z6630 u116 116),(R u83 Z968 83),(R u83 Z968 83)⟩,(R u112 Z2071 112),Z3250,Z5381⟩⟩,⟨⟨⟨Z175,Z5671,Z175,Z175⟩,⟨(R u96 Z1238 96),(R (R Z6932 u13 13) u77 77),(R u96 Z1238 96),(R u96 Z1238 96)⟩,(R (R Z2346 u77 77) u101 101),Z3619⟩,⟨⟨Z354,Z5849,Z354,Z354⟩,⟨(R u96 Z1556 96),Z7258,(R u96 Z1556 96),(R u96 Z1556 96)⟩,(R u113 (R u83 Z2617 83) 113),Z3876⟩,⟨⟨Z588,Z6288,Z588,Z588⟩,⟨(R Z1844 u34 34),(R Z7728 u89 89),(R Z1844 u34 34),(R Z1844 u34 34)⟩,(R u122 (R Z2996 u114 114) 122),Z5041⟩,⟨⟨(R u83 Z1017 83),Z6719,(R u83 Z1017 83),(R u83 Z1017 83)⟩,(R Z2135 u97 97),Z3319,Z5459⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z5728,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R u122 Z1353 122),Z7046,(R u122 Z1353 122),(R u122 Z1353 122)⟩,(R u112 Z2390 112),Z3677⟩,⟨⟨(R u65 Z441 65),(R (R Z5895 u13 13) u77 77),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u96 Z1602 96),Z7369,(R u96 Z1602 96),(R u96 Z1602 96)⟩,(R u118 Z2763 118),Z4775⟩,⟨⟨Z723,(R (R Z6342 u13 13) u77 77),Z723,Z723⟩,(R u118 (R u98 Z1967 98) 118),Z3049,Z5137⟩,⟨⟨(R Z1090 u81 81),Z6747,(R Z1090 u81 81),(R Z1090 u81 81)⟩,Z2193,Z3372,Z5519⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z5547,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1101,Z6755,Z1101,Z1101⟩,Z2205,Z3394⟩,⟨⟨(R (R Z244 u77 77) u101 101),Z5738,(R (R Z244 u77 77) u101 101),(R (R Z244 u77 77) u101 101)⟩,⟨(R u83 Z1394 83),(R Z7057 u89 89),(R u83 Z1394 83),(R u83 Z1394 83)⟩,(R u48 Z2407 48),Z3706⟩,⟨⟨Z472,Z5962,Z472,Z472⟩,⟨(R u96 Z1607 96),(R (R (R Z7405 u13 13) u77 77) u116 116),(R u96 Z1607 96),(R u96 Z1607 96)⟩,(R u118 Z2775 118),Z4812⟩,⟨⟨(R Z747 u13 13),Z6366,(R Z747 u13 13),(R Z747 u13 13)⟩,(R u37 Z1989 37),Z3077,Z5164⟩⟩,⟨⟨⟨(R u1 Z92 1),Z5581,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1163,(R (R (R Z6787 u13 13) u77 77) u116 116),Z1163,Z1163⟩,Z2239,Z3460⟩,⟨⟨Z288,Z5778,Z288,Z288⟩,⟨(R u96 Z1451 96),Z7109,(R u96 Z1451 96),(R u96 Z1451 96)⟩,(R u48 Z2471 48),Z3824⟩,⟨⟨(R Z511 u66 66),Z6076,(R Z511 u66 66),(R Z511 u66 66)⟩,⟨(R u96 Z1654 96),(R (R (R Z7443 u13 13) u77 77) u89 89),(R u96 Z1654 96),(R u96 Z1654 96)⟩,Z2823,Z4909⟩,⟨⟨(R u112 (R u96 Z822 96) 112),(R Z6508 u89 89),(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,(R u48 Z2044 48),Z3156,Z5297⟩⟩,⟨⟨⟨Z152,Z5637,Z152,Z152⟩,⟨(R u32 Z1209 32),(R (R Z6902 u13 13) u77 77),(R u32 Z1209 32),(R u32 Z1209 32)⟩,(R u112 Z2280 112),Z3560⟩,⟨⟨Z340,Z5831,Z340,Z340⟩,⟨(R u32 Z1520 32),Z7168,(R u32 Z1520 32),(R u32 Z1520 32)⟩,(R u113 Z2511 113),Z3862⟩,⟨⟨Z551,Z6162,Z551,Z551⟩,⟨(R (R Z1791 u33 33) u51 51),Z7505,(R (R Z1791 u33 33) u51 51),(R (R Z1791 u33 33) u51 51)⟩,(R u113 Z2930 113),Z5010⟩,⟨⟨(R u83 Z980 83),Z6652,(R u83 Z980 83),(R u83 Z980 83)⟩,Z2084,Z3261,Z5404⟩⟩,⟨⟨⟨Z186,Z5700,Z186,Z186⟩,⟨(R u96 Z1247 96),(R (R (R Z6940 u13 13) u77 77) u116 116),(R u96 Z1247 96),(R u96 Z1247 96)⟩,(R u48 Z2359 48),Z3649⟩,⟨⟨Z366,Z5859,Z366,Z366⟩,⟨(R u32 Z1573 32),(R (R Z7298 u13 13) u77 77),(R u32 Z1573 32),(R u32 Z1573 32)⟩,(R u50 Z2643 50),Z3882⟩,⟨⟨Z600,(R (R Z6304 u13 13) u77 77),Z600,Z600⟩,⟨(R u98 Z1859 98),Z7829,(R u98 Z1859 98),(R u98 Z1859 98)⟩,Z3006,Z5050⟩,⟨⟨(R Z1041 u116 116),Z6727,(R Z1041 u116 116),(R Z1041 u116 116)⟩,(R (R Z2162 u34 34) u58 58),Z3326,Z5487⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5562,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u118 Z1125 118),Z6762,(R u118 Z1125 118),(R u118 Z1125 118)⟩,Z2217,Z3424⟩,⟨⟨Z261,Z5744,Z261,Z261⟩,⟨(R u83 Z1406 83),Z7064,(R u83 Z1406 83),(R u83 Z1406 83)⟩,(R u48 Z2411 48),Z3715⟩,⟨⟨Z478,(R Z6008 u116 116),Z478,Z478⟩,⟨(R u32 Z1636 32),(R (R (R Z7423 u13 13) u77 77) u89 89),(R u32 Z1636 32),(R u32 Z1636 32)⟩,(R u118 (R Z2782 u114 114) 118),Z4848⟩,⟨⟨Z768,Z6396,Z768,Z768⟩,Z2009,Z3105,Z5189⟩⟩,⟨⟨⟨(R u65 Z115 65),Z5590,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u83 Z1175 83),Z6822,(R u83 Z1175 83),(R u83 Z1175 83)⟩,(R u48 Z2243 48),Z3512⟩,⟨⟨(R Z295 u66 66),Z5788,(R Z295 u66 66),(R Z295 u66 66)⟩,⟨(R u96 Z1458 96),(R Z7119 u89 89),(R u96 Z1458 96),(R u96 Z1458 96)⟩,(R u112 Z2475 112),Z3829⟩,⟨⟨Z522,Z6102,Z522,Z522⟩,⟨(R u96 Z1658 96),(R (R Z7459 u13 13) u77 77),(R u96 Z1658 96),(R u96 Z1658 96)⟩,Z2835,Z4931⟩,⟨⟨(R Z904 u17 17),(R Z6532 u89 89),(R Z904 u17 17),(R Z904 u17 17)⟩,(R u48 Z2050 48),(R u122 (R u118 Z3189 118) 122),Z5332⟩⟩,⟨⟨⟨Z159,Z5645,Z159,Z159⟩,⟨(R u32 Z1216 32),Z6910,(R u32 Z1216 32),(R u32 Z1216 32)⟩,(R u112 Z2287 112),Z3572⟩,⟨⟨Z347,Z5836,Z347,Z347⟩,⟨(R u32 Z1532 32),(R (R Z7190 u13 13) u77 77),(R u32 Z1532 32),(R u32 Z1532 32)⟩,(R u50 (R u49 Z2526 49) 50),Z3869⟩,⟨⟨Z560,Z6208,Z560,Z560⟩,⟨(R Z1814 u97 97),Z7671,(R Z1814 u97 97),(R Z1814 u97 97)⟩,(R u122 Z2979 122),Z5020⟩,⟨⟨(R u83 (R Z985 u81 81) 83),(R Z6672 u116 116),(R u83 (R Z985 u81 81) 83),(R u83 (R Z985 u81 81) 83)⟩,Z2110,(R u48 (R u32 Z3280 32) 48),Z5414⟩⟩,⟨⟨⟨(R Z190 u66 66),Z5707,(R Z190 u66 66),(R Z190 u66 66)⟩,⟨Z1307,Z6973,Z1307,Z1307⟩,(R u48 Z2364 48),Z3658⟩,⟨⟨Z378,Z5865,Z378,Z378⟩,⟨(R u32 Z1579 32),(R (R Z7305 u13 13) u77 77),(R u32 Z1579 32),(R u32 Z1579 32)⟩,Z2648,Z4740⟩,⟨⟨Z617,(R (R Z6316 u13 13) u77 77),Z617,Z617⟩,(R (R u37 (R Z1894 u33 33) 37) u53 53),(R (R Z3025 u51 51) u57 57),Z5064⟩,⟨⟨(R (R Z1067 u17 17) u53 53),Z6736,(R (R Z1067 u17 17) u53 53),(R (R Z1067 u17 17) u53 53)⟩,(R u122 (R u98 Z2176 98) 122),Z3333,Z5493⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z5566,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u118 Z1130 118),(R Z6768 u89 89),(R u118 Z1130 118),(R u118 Z1130 118)⟩,Z2230,Z3434⟩,⟨⟨Z267,Z5749,Z267,Z267⟩,⟨(R u32 Z1425 32),(R (R Z7070 u13 13) u77 77),(R u32 Z1425 32),(R u32 Z1425 32)⟩,(R u112 Z2432 112),Z3759⟩,⟨⟨Z491,Z6024,Z491,Z491⟩,⟨(R u96 Z1645 96),(R (R Z7430 u13 13) u77 77),(R u96 Z1645 96),(R u96 Z1645 96)⟩,Z2787,Z4855⟩,⟨⟨Z775,(R Z6452 u89 89),Z775,Z775⟩,Z2022,Z3121,Z5221⟩⟩,⟨⟨⟨(R u65 Z125 65),Z5615,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u83 Z1186 83),Z6885,(R u83 Z1186 83),(R u83 Z1186 83)⟩,(R u48 Z2255 48),Z3524⟩,⟨⟨Z308,Z5823,Z308,Z308⟩,⟨Z1507,(R Z7139 u116 116),Z1507,Z1507⟩,(R u112 Z2479 112),Z3852⟩,⟨⟨Z542,Z6116,Z542,Z542⟩,⟨(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114),(R (R Z7472 u13 13) u77 77),(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114)⟩,Z2839,Z4974⟩,⟨⟨(R (R (R Z933 u66 66) u81 81) u114 114),Z6588,(R (R (R Z933 u66 66) u81 81) u114 114),(R (R (R Z933 u66 66) u81 81) u114 114)⟩,(R u112 Z2065 112),Z3222,Z5372⟩⟩,⟨⟨⟨Z165,Z5658,Z165,Z165⟩,⟨(R u96 Z1232 96),Z6916,(R u96 Z1232 96),(R u96 Z1232 96)⟩,(R (R Z2343 u77 77) u101 101),Z3615⟩,⟨⟨Z351,Z5842,Z351,Z351⟩,⟨(R u96 Z1546 96),(R (R Z7200 u13 13) u77 77),(R u96 Z1546 96),(R u96 Z1546 96)⟩,(R u113 (R u83 Z2614 83) 113),Z3873⟩,⟨⟨Z564,(R (R Z6234 u13 13) u77 77),Z564,Z564⟩,⟨Z1824,(R Z7714 u89 89),Z1824,Z1824⟩,(R u122 Z2991 122),Z5036⟩,⟨⟨Z1005,Z6713,Z1005,Z1005⟩,(R Z2130 u97 97),(R u112 (R u96 Z3306 96) 112),Z5437⟩⟩,⟨⟨⟨(R u1 Z200 1),Z5720,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u122 Z1348 122),Z7041,(R u122 Z1348 122),(R u122 Z1348 122)⟩,(R u112 Z2387 112),Z3666⟩,⟨⟨Z404,Z5870,Z404,Z404⟩,⟨(R u96 Z1599 96),Z7336,(R u96 Z1599 96),(R u96 Z1599 96)⟩,(R u113 Z2718 113),Z4767⟩,⟨⟨Z697,(R (R (R Z6328 u13 13) u77 77) u116 116),Z697,Z697⟩,(R (R Z1950 u34 34) u54 54),Z3046,Z5101⟩,⟨⟨Z1076,(R Z6742 u116 116),Z1076,Z1076⟩,(R u122 (R u98 Z2182 98) 122),Z3341,Z5508⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z5575,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u118 Z1140 118),(R (R Z6781 u13 13) u77 77),(R u118 Z1140 118),(R u118 Z1140 118)⟩,Z2235,Z3451⟩,⟨⟨Z281,Z5765,Z281,Z281⟩,⟨(R u96 Z1440 96),(R (R (R Z7076 u13 13) u77 77) u116 116),(R u96 Z1440 96),(R u96 Z1440 96)⟩,(R u112 Z2436 112),Z3764⟩,⟨⟨Z501,(R (R Z6042 u13 13) u77 77),Z501,Z501⟩,⟨(R u96 Z1650 96),(R (R (R Z7437 u13 13) u77 77) u89 89),(R u96 Z1650 96),(R u96 Z1650 96)⟩,Z2807,Z4875⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R Z6472 u116 116),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,Z2028,Z3145,Z5256⟩⟩,⟨⟨⟨(R u65 Z129 65),Z5631,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u83 Z1192 83),Z6892,(R u83 Z1192 83),(R u83 Z1192 83)⟩,(R u112 Z2273 112),Z3536⟩,⟨⟨Z323,Z5827,Z323,Z323⟩,⟨(R Z1516 u77 77),Z7156,(R Z1516 u77 77),(R Z1516 u77 77)⟩,(R u112 Z2483 112),Z3858⟩,⟨⟨Z546,(R Z6146 u116 116),Z546,Z546⟩,⟨(R (R Z1786 u33 33) u51 51),(R (R (R Z7478 u13 13) u77 77) u116 116),(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,(R Z2891 u116 116),Z4997⟩,⟨⟨(R u83 Z969 83),(R Z6632 u116 116),(R u83 Z969 83),(R u83 Z969 83)⟩,(R u112 Z2073 112),Z3252,Z5389⟩⟩,⟨⟨⟨Z176,Z5681,Z176,Z176⟩,⟨(R u96 Z1241 96),(R (R Z6934 u13 13) u77 77),(R u96 Z1241 96),(R u96 Z1241 96)⟩,(R (R Z2347 u77 77) u101 101),Z3620⟩,⟨⟨Z356,Z5852,Z356,Z356⟩,⟨(R u96 Z1558 96),(R Z7272 u116 116),(R u96 Z1558 96),(R u96 Z1558 96)⟩,(R u50 Z2639 50),Z3878⟩,⟨⟨Z590,(R (R Z6294 u13 13) u77 77),Z590,Z590⟩,⟨(R u98 Z1845 98),(R Z7729 u89 89),(R u98 Z1845 98),(R u98 Z1845 98)⟩,(R u122 (R Z2997 u114 114) 122),Z5042⟩,⟨⟨(R u83 Z1018 83),(R Z6720 u89 89),(R u83 Z1018 83),(R u83 Z1018 83)⟩,Z2136,Z3320,Z5462⟩⟩,⟨⟨⟨(R u37 (R u1 Z213 1) 37),Z5730,(R u37 (R u1 Z213 1) 37),(R u37 (R u1 Z213 1) 37)⟩,⟨(R Z1354 u89 89),(R Z7047 u116 116),(R Z1354 u89 89),(R Z1354 u89 89)⟩,(R u48 Z2402 48),Z3699⟩,⟨⟨(R u65 Z447 65),(R Z5930 u116 116),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u96 Z1603 96),(R (R Z7399 u13 13) u77 77),(R u96 Z1603 96),(R u96 Z1603 96)⟩,(R u118 Z2764 118),Z4778⟩,⟨⟨Z724,(R (R Z6344 u13 13) u77 77),Z724,Z724⟩,(R u98 Z1968 98),Z3050,Z5139⟩,⟨⟨(R Z1091 u81 81),Z6748,(R Z1091 u81 81),(R Z1091 u81 81)⟩,Z2201,Z3385,Z5537⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z5550,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1116,Z6757,Z1116,Z1116⟩,Z2208,Z3395⟩,⟨⟨Z247,Z5741,Z247,Z247⟩,⟨(R u83 Z1395 83),Z7059,(R u83 Z1395 83),(R u83 Z1395 83)⟩,(R u48 Z2408 48),Z3708⟩,⟨⟨Z473,(R (R Z5970 u13 13) u77 77),Z473,Z473⟩,⟨(R u32 Z1628 32),(R (R Z7407 u13 13) u77 77),(R u32 Z1628 32),(R u32 Z1628 32)⟩,(R u118 Z2776 118),Z4816⟩,⟨⟨(R Z748 u13 13),Z6368,(R Z748 u13 13),(R Z748 u13 13)⟩,(R u37 Z1990 37),(R Z3078 u58 58),Z5171⟩⟩,⟨⟨⟨(R u1 Z99 1),Z5583,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1164,(R (R Z6789 u13 13) u77 77),Z1164,Z1164⟩,Z2240,Z3462⟩,⟨⟨Z289,Z5781,Z289,Z289⟩,⟨(R u96 Z1452 96),Z7111,(R u96 Z1452 96),(R u96 Z1452 96)⟩,(R u112 Z2472 112),Z3826⟩,⟨⟨Z512,(R Z6078 u116 116),Z512,Z512⟩,⟨(R u96 Z1655 96),(R (R Z7454 u13 13) u77 77),(R u96 Z1655 96),(R u96 Z1655 96)⟩,Z2829,Z4915⟩,⟨⟨(R u112 (R u96 Z823 96) 112),(R (R Z6512 u89 89) u116 116),(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,(R u48 Z2045 48),Z3158,Z5309⟩⟩,⟨⟨⟨Z154,Z5638,Z154,Z154⟩,⟨(R u32 Z1210 32),Z6905,(R u32 Z1210 32),(R u32 Z1210 32)⟩,(R u112 Z2281 112),Z3561⟩,⟨⟨Z341,Z5832,Z341,Z341⟩,⟨(R u32 Z1521 32),Z7169,(R u32 Z1521 32),(R u32 Z1521 32)⟩,(R u113 Z2512 113),Z3863⟩,⟨⟨Z554,Z6168,Z554,Z554⟩,⟨Z1796,(R Z7636 u89 89),Z1796,Z1796⟩,(R u113 Z2933 113),Z5011⟩,⟨⟨(R u83 Z982 83),(R Z6660 u116 116),(R u83 Z982 83),(R u83 Z982 83)⟩,(R (R (R Z2107 u9 9) u33 33) u57 57),Z3262,Z5409⟩⟩,⟨⟨⟨Z187,Z5701,Z187,Z187⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R Z6942 u13 13) u77 77),(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,(R u48 Z2360 48),Z3651⟩,⟨⟨Z372,Z5862,Z372,Z372⟩,⟨(R u32 Z1575 32),(R (R Z7300 u13 13) u77 77),(R u32 Z1575 32),(R u32 Z1575 32)⟩,Z2645,Z3886⟩,⟨⟨Z612,(R (R (R Z6306 u13 13) u77 77) u89 89),Z612,Z612⟩,(R Z1869 u116 116),Z3009,Z5053⟩,⟨⟨Z1042,Z6729,Z1042,Z1042⟩,(R u122 (R u98 Z2170 98) 122),Z3327,Z5488⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z5563,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1126,Z6763,Z1126,Z1126⟩,Z2223,Z3427⟩,⟨⟨Z262,Z5745,Z262,Z262⟩,⟨(R Z1409 u89 89),Z7066,(R Z1409 u89 89),(R Z1409 u89 89)⟩,(R u112 Z2428 112),Z3716⟩,⟨⟨Z479,Z6014,Z479,Z479⟩,⟨(R u32 Z1637 32),(R (R Z7425 u13 13) u77 77),(R u32 Z1637 32),(R u32 Z1637 32)⟩,(R u118 (R Z2783 u114 114) 118),Z4850⟩,⟨⟨Z769,Z6398,Z769,Z769⟩,Z2010,Z3108,Z5192⟩⟩,⟨⟨⟨(R u65 Z116 65),Z5597,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u83 Z1180 83),Z6865,(R u83 Z1180 83),(R u83 Z1180 83)⟩,(R u48 Z2248 48),Z3519⟩,⟨⟨(R Z298 u66 66),Z5813,(R Z298 u66 66),(R Z298 u66 66)⟩,⟨Z1466,(R Z7121 u89 89),Z1466,Z1466⟩,(R u112 Z2476 112),Z3830⟩,⟨⟨Z531,(R (R Z6110 u13 13) u77 77),Z531,Z531⟩,⟨(R u98 Z1749 98),(R (R Z7460 u13 13) u77 77),(R u98 Z1749 98),(R u98 Z1749 98)⟩,Z2836,Z4961⟩,⟨⟨Z920,Z6576,Z920,Z920⟩,(R u112 Z2058 112),(R u122 (R u118 Z3202 118) 122),Z5362⟩⟩,⟨⟨⟨Z160,Z5646,Z160,Z160⟩,⟨(R u32 Z1218 32),(R Z6911 u116 116),(R u32 Z1218 32),(R u32 Z1218 32)⟩,Z2295,Z3579⟩,⟨⟨Z348,Z5837,Z348,Z348⟩,⟨(R u32 Z1533 32),(R (R Z7193 u13 13) u77 77),(R u32 Z1533 32),(R u32 Z1533 32)⟩,(R (R (R u50 (R Z2548 u34 34) 50) u54 54) u58 58),Z3870⟩,⟨⟨Z561,(R Z6210 u116 116),Z561,Z561⟩,⟨(R Z1815 u97 97),Z7672,(R Z1815 u97 97),(R Z1815 u97 97)⟩,(R u122 Z2982 122),Z5030⟩,⟨⟨(R u83 (R Z986 u81 81) 83),Z6696,(R u83 (R Z986 u81 81) 83),(R u83 (R Z986 u81 81) 83)⟩,Z2113,(R u48 (R u32 Z3283 32) 48),Z5417⟩⟩,⟨⟨⟨(R Z191 u66 66),Z5712,(R Z191 u66 66),(R Z191 u66 66)⟩,⟨Z1315,Z6975,Z1315,Z1315⟩,(R u112 Z2375 112),Z3661⟩,⟨⟨Z379,Z5866,Z379,Z379⟩,⟨(R u32 Z1580 32),(R (R Z7306 u13 13) u77 77),(R u32 Z1580 32),(R u32 Z1580 32)⟩,(R u118 (R u113 Z2708 113) 118),Z4745⟩,⟨⟨(R Z693 u13 13),(R (R Z6322 u13 13) u77 77),(R Z693 u13 13),(R Z693 u13 13)⟩,(R (R u37 (R Z1896 u33 33) 37) u53 53),Z3038,Z5067⟩,⟨⟨(R (R Z1068 u17 17) u53 53),(R Z6737 u89 89),(R (R Z1068 u17 17) u53 53),(R (R Z1068 u17 17) u53 53)⟩,(R u98 Z2177 98),Z3335,Z5497⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z5567,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u118 Z1131 118),Z6770,(R u118 Z1131 118),(R u118 Z1131 118)⟩,Z2231,Z3436⟩,⟨⟨Z270,Z5750,Z270,Z270⟩,⟨(R u32 Z1426 32),(R (R (R Z7071 u13 13) u77 77) u89 89),(R u32 Z1426 32),(R u32 Z1426 32)⟩,(R u112 Z2433 112),Z3760⟩,⟨⟨Z492,Z6028,Z492,Z492⟩,⟨(R u96 Z1646 96),(R (R Z7432 u13 13) u77 77),(R u96 Z1646 96),(R u96 Z1646 96)⟩,Z2795,Z4857⟩,⟨⟨Z777,Z6460,Z777,Z777⟩,(R Z2024 u101 101),(R (R Z3130 u53 53) u57 57),Z5225⟩⟩,⟨⟨⟨(R u83 (R u65 Z126 65) 83),Z5616,(R u83 (R u65 Z126 65) 83),(R u83 (R u65 Z126 65) 83)⟩,⟨(R u83 Z1187 83),(R (R Z6886 u13 13) u77 77),(R u83 Z1187 83),(R u83 Z1187 83)⟩,(R u48 Z2259 48),Z3525⟩,⟨⟨Z309,Z5824,Z309,Z309⟩,⟨(R (R Z1513 u77 77) u89 89),Z7143,(R (R Z1513 u77 77) u89 89),(R (R Z1513 u77 77) u89 89)⟩,(R u112 Z2480 112),Z3854⟩,⟨⟨Z543,Z6124,Z543,Z543⟩,⟨(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114),(R (R Z7473 u13 13) u77 77),(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114)⟩,(R Z2864 u54 54),Z4977⟩,⟨⟨(R (R (R Z934 u66 66) u81 81) u114 114),Z6596,(R (R (R Z934 u66 66) u81 81) u114 114),(R (R (R Z934 u66 66) u81 81) u114 114)⟩,(R u112 Z2067 112),Z3235,Z5374⟩⟩,⟨⟨⟨Z173,Z5662,Z173,Z173⟩,⟨(R u96 Z1235 96),(R (R Z6917 u13 13) u77 77),(R u96 Z1235 96),(R u96 Z1235 96)⟩,(R Z2344 u77 77),Z3616⟩,⟨⟨Z352,Z5845,Z352,Z352⟩,⟨(R u96 Z1547 96),(R (R Z7201 u13 13) u77 77),(R u96 Z1547 96),(R u96 Z1547 96)⟩,(R u113 Z2615 113),Z3874⟩,⟨⟨Z565,(R (R Z6236 u13 13) u77 77),Z565,Z565⟩,⟨Z1828,(R Z7716 u89 89),Z1828,Z1828⟩,(R u122 (R Z2993 u114 114) 122),Z5037⟩,⟨⟨(R Z1010 u19 19),Z6715,(R Z1010 u19 19),(R Z1010 u19 19)⟩,(R Z2133 u97 97),(R u112 (R u96 Z3309 96) 112),Z5438⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z5724,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1350,(R Z7042 u89 89),Z1350,Z1350⟩,(R u112 Z2388 112),Z3668⟩,⟨⟨Z405,Z5871,Z405,Z405⟩,⟨(R u96 Z1600 96),(R Z7344 u89 89),(R u96 Z1600 96),(R u96 Z1600 96)⟩,(R u113 Z2720 113),Z4773⟩,⟨⟨(R Z720 u77 77),(R (R Z6334 u13 13) u77 77),(R Z720 u77 77),(R Z720 u77 77)⟩,(R u118 (R u98 Z1962 98) 118),Z3047,Z5125⟩,⟨⟨Z1082,Z6744,Z1082,Z1082⟩,Z2189,Z3352,Z5515⟩⟩⟩,⟨⟨⟨⟨Z88,Z5577,Z88,Z88⟩,⟨Z1142,(R (R (R Z6782 u13 13) u77 77) u89 89),Z1142,Z1142⟩,Z2236,Z3452⟩,⟨⟨Z282,Z5767,Z282,Z282⟩,⟨(R u96 Z1444 96),(R (R Z7078 u13 13) u77 77),(R u96 Z1444 96),(R u96 Z1444 96)⟩,Z2453,Z3780⟩,⟨⟨Z504,Z6046,Z504,Z504⟩,⟨(R u96 Z1651 96),(R (R (R (R Z7438 u13 13) u77 77) u89 89) u116 116),(R u96 Z1651 96),(R u96 Z1651 96)⟩,(R (R Z2810 u51 51) u53 53),Z4882⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z6480,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,(R u48 Z2032 48),Z3152,Z5263⟩⟩,⟨⟨⟨(R u83 (R u65 Z130 65) 83),Z5632,(R u83 (R u65 Z130 65) 83),(R u83 (R u65 Z130 65) 83)⟩,⟨(R u83 Z1193 83),Z6894,(R u83 Z1193 83),(R u83 Z1193 83)⟩,(R u112 Z2274 112),Z3555⟩,⟨⟨Z330,Z5828,Z330,Z330⟩,⟨(R (R Z1517 u77 77) u89 89),Z7157,(R (R Z1517 u77 77) u89 89),(R (R Z1517 u77 77) u89 89)⟩,(R u112 Z2484 112),Z3859⟩,⟨⟨Z547,(R Z6148 u116 116),Z547,Z547⟩,⟨(R Z1787 u33 33),(R (R Z7484 u13 13) u77 77),(R Z1787 u33 33),(R Z1787 u33 33)⟩,(R u122 (R u113 Z2921 113) 122),Z5000⟩,⟨⟨(R u83 Z970 83),Z6640,(R u83 Z970 83),(R u83 Z970 83)⟩,(R u112 Z2074 112),Z3255,Z5391⟩⟩,⟨⟨⟨Z177,Z5684,Z177,Z177⟩,⟨(R u96 Z1242 96),(R (R (R Z6935 u13 13) u77 77) u89 89),(R u96 Z1242 96),(R u96 Z1242 96)⟩,(R u48 Z2349 48),Z3644⟩,⟨⟨Z357,Z5855,Z357,Z357⟩,⟨(R u96 Z1559 96),(R (R Z7293 u13 13) u77 77),(R u96 Z1559 96),(R u96 Z1559 96)⟩,(R u50 Z2640 50),Z3879⟩,⟨⟨Z591,(R (R Z6296 u13 13) u77 77),Z591,Z591⟩,⟨(R u98 Z1846 98),(R Z7732 u89 89),(R u98 Z1846 98),(R u98 Z1846 98)⟩,(R u122 (R Z2998 u114 114) 122),Z5045⟩,⟨⟨(R u83 Z1023 83),Z6722,(R u83 Z1023 83),(R u83 Z1023 83)⟩,(R (R Z2157 u34 34) u58 58),Z3321,Z5463⟩⟩,⟨⟨⟨(R u65 Z221 65),Z5731,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1360,Z7049,Z1360,Z1360⟩,(R u48 Z2404 48),Z3701⟩,⟨⟨(R (R Z455 u77 77) u89 89),Z5956,(R (R Z455 u77 77) u89 89),(R (R Z455 u77 77) u89 89)⟩,⟨(R u96 Z1604 96),(R (R (R Z7400 u13 13) u77 77) u89 89),(R u96 Z1604 96),(R u96 Z1604 96)⟩,(R u118 Z2768 118),Z4783⟩,⟨⟨Z744,(R (R Z6346 u13 13) u77 77),Z744,Z744⟩,(R u118 (R u98 Z1969 98) 118),Z3051,Z5143⟩,⟨⟨(R Z1093 u81 81),(R (R Z6749 u13 13) u77 77),(R Z1093 u81 81),(R Z1093 u81 81)⟩,Z2202,Z3388,Z5538⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),Z5560,(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33)⟩,⟨(R Z1121 u54 54),(R Z6758 u116 116),(R Z1121 u54 54),(R Z1121 u54 54)⟩,Z2209,Z3397⟩,⟨⟨Z258,Z5742,Z258,Z258⟩,⟨(R u83 Z1403 83),Z7061,(R u83 Z1403 83),(R u83 Z1403 83)⟩,(R u48 Z2409 48),Z3710⟩,⟨⟨Z474,Z6002,Z474,Z474⟩,⟨(R u32 Z1629 32),(R (R Z7409 u13 13) u77 77),(R u32 Z1629 32),(R u32 Z1629 32)⟩,(R u118 Z2780 118),Z4827⟩,⟨⟨Z749,(R Z6380 u116 116),Z749,Z749⟩,(R u37 Z1993 37),(R u122 Z3081 122),Z5173⟩⟩,⟨⟨⟨(R u1 Z101 1),Z5586,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z1170 u19 19),(R (R Z6791 u13 13) u77 77),(R Z1170 u19 19),(R Z1170 u19 19)⟩,Z2241,Z3464⟩,⟨⟨Z293,Z5782,Z293,Z293⟩,⟨(R u96 Z1456 96),(R Z7112 u116 116),(R u96 Z1456 96),(R u96 Z1456 96)⟩,(R u112 Z2473 112),Z3827⟩,⟨⟨Z518,(R Z6080 u116 116),Z518,Z518⟩,⟨(R u96 Z1656 96),(R (R (R Z7455 u13 13) u77 77) u116 116),(R u96 Z1656 96),(R u96 Z1656 96)⟩,Z2832,Z4919⟩,⟨⟨Z883,(R Z6520 u89 89),Z883,Z883⟩,(R u48 Z2047 48),(R Z3181 u58 58),Z5311⟩⟩,⟨⟨⟨Z156,Z5641,Z156,Z156⟩,⟨(R u32 Z1212 32),(R Z6906 u89 89),(R u32 Z1212 32),(R u32 Z1212 32)⟩,(R u112 Z2285 112),Z3566⟩,⟨⟨Z342,Z5833,Z342,Z342⟩,⟨(R u32 Z1523 32),Z7172,(R u32 Z1523 32),(R u32 Z1523 32)⟩,(R u113 Z2515 113),Z3866⟩,⟨⟨Z557,(R (R Z6174 u13 13) u77 77),Z557,Z557⟩,⟨Z1798,(R Z7667 u116 116),Z1798,Z1798⟩,(R u113 Z2936 113),Z5015⟩,⟨⟨(R u83 (R Z983 u81 81) 83),(R Z6666 u116 116),(R u83 (R Z983 u81 81) 83),(R u83 (R Z983 u81 81) 83)⟩,(R (R (R Z2108 u9 9) u33 33) u57 57),Z3264,Z5410⟩⟩,⟨⟨⟨(R Z188 u66 66),Z5704,(R Z188 u66 66),(R Z188 u66 66)⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R Z6944 u13 13) u77 77),(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,(R u48 Z2362 48),Z3653⟩,⟨⟨Z374,Z5863,Z374,Z374⟩,⟨(R u32 Z1577 32),(R (R (R Z7301 u13 13) u77 77) u116 116),(R u32 Z1577 32),(R u32 Z1577 32)⟩,Z2646,Z4734⟩,⟨⟨Z614,(R (R (R Z6308 u13 13) u77 77) u89 89),Z614,Z614⟩,(R (R u37 (R Z1892 u33 33) 37) u53 53),Z3018,Z5056⟩,⟨⟨Z1044,Z6730,Z1044,Z1044⟩,(R u98 Z2171 98),Z3328,Z5489⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z5564,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨Z1127,(R (R Z6764 u13 13) u77 77),Z1127,Z1127⟩,Z2226,Z3430⟩,⟨⟨Z263,Z5746,Z263,Z263⟩,⟨(R u32 Z1419 32),Z7067,(R u32 Z1419 32),(R u32 Z1419 32)⟩,(R u112 Z2429 112),Z3756⟩,⟨⟨Z488,Z6016,Z488,Z488⟩,⟨(R u32 Z1642 32),(R (R Z7427 u13 13) u77 77),(R u32 Z1642 32),(R u32 Z1642 32)⟩,(R u118 (R Z2785 u114 114) 118),Z4852⟩,⟨⟨(R Z773 u77 77),Z6400,(R Z773 u77 77),(R Z773 u77 77)⟩,Z2020,Z3109,Z5211⟩⟩,⟨⟨⟨(R u83 (R u65 Z117 65) 83),Z5606,(R u83 (R u65 Z117 65) 83),(R u83 (R u65 Z117 65) 83)⟩,⟨(R u83 Z1181 83),Z6879,(R u83 Z1181 83),(R u83 Z1181 83)⟩,(R u48 Z2249 48),Z3521⟩,⟨⟨(R Z299 u66 66),Z5815,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨Z1484,(R (R Z7122 u89 89) u116 116),Z1484,Z1484⟩,(R u112 Z2477 112),Z3831⟩,⟨⟨(R Z536 u9 9),(R (R Z6112 u13 13) u77 77),(R Z536 u9 9),(R Z536 u9 9)⟩,⟨(R (R u98 (R Z1759 u97 97) 98) u114 114),(R (R (R Z7468 u13 13) u77 77) u116 116),(R (R u98 (R Z1759 u97 97) 98) u114 114),(R (R u98 (R Z1759 u97 97) 98) u114 114)⟩,Z2837,Z4964⟩,⟨⟨(R (R Z931 u81 81) u114 114),(R Z6578 u116 116),(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,(R u112 Z2061 112),(R u122 Z3203 122),Z5368⟩⟩,⟨⟨⟨Z161,Z5649,Z161,Z161⟩,⟨(R u32 Z1221 32),Z6913,(R u32 Z1221 32),(R u32 Z1221 32)⟩,(R u37 Z2312 37),Z3613⟩,⟨⟨Z349,Z5838,Z349,Z349⟩,⟨(R u32 Z1534 32),(R (R (R Z7196 u13 13) u77 77) u116 116),(R u32 Z1534 32),(R u32 Z1534 32)⟩,(R u113 Z2612 113),Z3871⟩,⟨⟨Z562,(R Z6212 u116 116),Z562,Z562⟩,⟨(R Z1817 u97 97),Z7687,(R Z1817 u97 97),(R Z1817 u97 97)⟩,(R u122 Z2984 122),Z5034⟩,⟨⟨(R u83 (R Z988 u81 81) 83),Z6700,(R u83 (R Z988 u81 81) 83),(R u83 (R Z988 u81 81) 83)⟩,Z2116,(R u48 (R u32 Z3284 32) 48),Z5432⟩⟩,⟨⟨⟨Z194,Z5715,Z194,Z194⟩,⟨(R Z1330 u58 58),Z7018,(R Z1330 u58 58),(R Z1330 u58 58)⟩,(R u112 Z2376 112),Z3663⟩,⟨⟨Z380,Z5867,Z380,Z380⟩,⟨(R u32 Z1581 32),(R Z7332 u89 89),(R u32 Z1581 32),(R u32 Z1581 32)⟩,(R u118 (R u113 Z2712 113) 118),Z4751⟩,⟨⟨(R Z694 u13 13),(R (R Z6324 u13 13) u77 77),(R Z694 u13 13),(R Z694 u13 13)⟩,(R (R u37 (R Z1897 u33 33) 37) u53 53),Z3041,Z5072⟩,⟨⟨Z1070,Z6739,Z1070,Z1070⟩,(R u122 (R u98 Z2179 98) 122),Z3337,Z5501⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z5570,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u118 Z1134 118),Z6772,(R u118 Z1134 118),(R u118 Z1134 118)⟩,Z2232,Z3437⟩,⟨⟨Z276,Z5751,Z276,Z276⟩,⟨(R u32 Z1431 32),(R (R Z7073 u13 13) u77 77),(R u32 Z1431 32),(R u32 Z1431 32)⟩,(R u112 Z2434 112),Z3762⟩,⟨⟨Z497,Z6036,Z497,Z497⟩,⟨(R u96 Z1647 96),(R (R Z7433 u13 13) u77 77),(R u96 Z1647 96),(R u96 Z1647 96)⟩,Z2796,Z4858⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z6466,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,(R Z2025 u101 101),(R (R Z3131 u53 53) u57 57),Z5228⟩⟩,⟨⟨⟨(R u65 Z127 65),Z5626,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1190,Z6889,Z1190,Z1190⟩,(R u48 Z2261 48),Z3528⟩,⟨⟨Z310,Z5825,Z310,Z310⟩,⟨(R Z1514 u89 89),Z7144,(R Z1514 u89 89),(R Z1514 u89 89)⟩,(R u112 Z2481 112),Z3855⟩,⟨⟨Z544,Z6136,Z544,Z544⟩,⟨Z1765,(R (R (R Z7475 u13 13) u77 77) u116 116),Z1765,Z1765⟩,(R Z2866 u54 54),Z4985⟩,⟨⟨(R u83 Z967 83),Z6600,(R u83 Z967 83),(R u83 Z967 83)⟩,(R u112 Z2070 112),Z3236,Z5379⟩⟩,⟨⟨⟨Z174,Z5670,Z174,Z174⟩,⟨(R u96 Z1236 96),Z6920,(R u96 Z1236 96),(R u96 Z1236 96)⟩,(R (R Z2345 u77 77) u101 101),Z3618⟩,⟨⟨Z353,Z5846,Z353,Z353⟩,⟨(R u96 Z1548 96),Z7231,(R u96 Z1548 96),(R u96 Z1548 96)⟩,(R u113 (R u83 Z2616 83) 113),Z3875⟩,⟨⟨Z567,(R Z6272 u116 116),Z567,Z567⟩,⟨(R Z1840 u34 34),(R Z7717 u89 89),(R Z1840 u34 34),(R Z1840 u34 34)⟩,(R u122 (R Z2994 u114 114) 122),Z5040⟩,⟨⟨(R u83 Z1016 83),(R (R Z6716 u13 13) u77 77),(R u83 Z1016 83),(R u83 Z1016 83)⟩,(R Z2134 u97 97),(R u112 (R u96 Z3310 96) 112),Z5441⟩⟩,⟨⟨⟨(R u1 Z206 1),Z5727,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u122 Z1351 122),Z7044,(R u122 Z1351 122),(R u122 Z1351 122)⟩,(R u112 Z2389 112),Z3670⟩,⟨⟨(R u65 Z434 65),Z5872,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u96 Z1601 96),(R Z7352 u89 89),(R u96 Z1601 96),(R u96 Z1601 96)⟩,(R u113 Z2725 113),Z4774⟩,⟨⟨(R Z721 u77 77),(R (R Z6336 u13 13) u77 77),(R Z721 u77 77),(R Z721 u77 77)⟩,(R u118 Z1966 118),Z3048,Z5132⟩,⟨⟨(R Z1089 u81 81),Z6746,(R Z1089 u81 81),(R Z1089 u81 81)⟩,Z2191,Z3359,Z5516⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z5579,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1148,(R (R Z6784 u13 13) u77 77),Z1148,Z1148⟩,Z2237,Z3454⟩,⟨⟨Z283,Z5775,Z283,Z283⟩,⟨(R u96 Z1445 96),(R (R Z7080 u13 13) u77 77),(R u96 Z1445 96),(R u96 Z1445 96)⟩,(R u48 Z2457 48),Z3820⟩,⟨⟨(R Z507 u66 66),Z6048,(R Z507 u66 66),(R Z507 u66 66)⟩,⟨(R u96 Z1652 96),(R (R (R Z7440 u13 13) u77 77) u89 89),(R u96 Z1652 96),(R u96 Z1652 96)⟩,(R (R Z2813 u51 51) u53 53),Z4900⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z6488,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,(R u48 Z2035 48),Z3153,Z5267⟩⟩,⟨⟨⟨Z141,Z5633,Z141,Z141⟩,⟨Z1198,(R Z6895 u116 116),Z1198,Z1198⟩,(R u112 Z2275 112),Z3557⟩,⟨⟨Z335,Z5829,Z335,Z335⟩,⟨(R (R Z1518 u77 77) u89 89),(R Z7159 u116 116),(R (R Z1518 u77 77) u89 89),(R (R Z1518 u77 77) u89 89)⟩,(R u112 Z2485 112),Z3860⟩,⟨⟨Z548,Z6154,Z548,Z548⟩,⟨(R (R Z1788 u33 33) u51 51),(R (R Z7485 u13 13) u77 77),(R (R Z1788 u33 33) u51 51),(R (R Z1788 u33 33) u51 51)⟩,(R u122 (R u113 Z2924 113) 122),Z5001⟩,⟨⟨(R u83 Z971 83),Z6646,(R u83 Z971 83),(R u83 Z971 83)⟩,(R u112 Z2076 112),Z3258,Z5393⟩⟩,⟨⟨⟨Z184,Z5692,Z184,Z184⟩,⟨(R u96 Z1244 96),(R (R Z6937 u13 13) u77 77),(R u96 Z1244 96),(R u96 Z1244 96)⟩,(R u48 Z2351 48),Z3645⟩,⟨⟨Z359,Z5856,Z359,Z359⟩,⟨(R u96 Z1561 96),(R (R Z7295 u13 13) u77 77),(R u96 Z1561 96),(R u96 Z1561 96)⟩,(R u50 Z2641 50),Z3880⟩,⟨⟨Z593,(R (R Z6301 u13 13) u77 77),Z593,Z593⟩,⟨(R u98 Z1848 98),Z7780,(R u98 Z1848 98),(R u98 Z1848 98)⟩,Z2999,Z5046⟩,⟨⟨Z1027,Z6724,Z1027,Z1027⟩,(R Z2158 u34 34),Z3323,Z5471⟩⟩,⟨⟨⟨(R u65 Z226 65),Z5733,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1376,Z7051,Z1376,Z1376⟩,(R u48 Z2405 48),Z3703⟩,⟨⟨Z459,Z5958,Z459,Z459⟩,⟨(R u96 Z1605 96),(R (R Z7402 u13 13) u77 77),(R u96 Z1605 96),(R u96 Z1605 96)⟩,(R u118 Z2770 118),Z4802⟩,⟨⟨(R Z745 u13 13),(R (R Z6348 u13 13) u77 77),(R Z745 u13 13),(R Z745 u13 13)⟩,Z1977,(R Z3074 u58 58),Z5146⟩,⟨⟨(R Z1094 u81 81),Z6752,(R Z1094 u81 81),(R Z1094 u81 81)⟩,Z2203,Z3392,Z5541⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18281 ok18281)
