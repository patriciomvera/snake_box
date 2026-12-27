import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H4_R1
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
private def s31274 : Store4 := (node (node (node (node (node (node (lf 1106053) (lf 8043681215233716191248) (lf 1106053) (lf 1106053)) (node (lf 92919941079177) (lf 9298239987019668127816) (lf 92919941079177) (lf 92919941079177)) (node (lf 120410282221707) (lf 8781343808202534502408) (lf 120410282221707) (lf 120410282221707)) (node (lf 111225898279995991730552880) (lf 130853024677926) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 42334217707533) (lf 7822320292945868685340) (lf 42334217707533) (lf 42334217707533)) (node (lf 1071952929991475342) (lf 1157536164036034568) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 14027448525) (lf 1098987170125365260) (lf 14027448525) (lf 14027448525)) (lf 3383707)) (node (node (lf 3557007381) (lf 9371846801737359360040) (lf 3557007381) (lf 3557007381)) (node (lf 4094074925) (lf 141300532297748) (lf 4094074925) (lf 4094074925)) (node (lf 990912328639266970) (lf 11006148628) (lf 990912328639266970) (lf 990912328639266970)) (lf 3195205)) (node (node (lf 86441664369572614550798350) (lf 9298077843139431333934) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 125908377215173) (lf 115460130742314) (lf 125908377215173) (lf 125908377215173)) (node (lf 15638241445) (lf 111061009776666) (lf 15638241445) (lf 15638241445)) (lf 927848735286345744))) (node (node (node (lf 11208302727) (lf 7379400274593406222360) (lf 11208302727) (lf 11208302727)) (node (lf 163830319906859) (lf 9372062994310682837068) (lf 163830319906859) (lf 163830319906859)) (node (lf 51132458639373) (lf 1098971776693911560) (lf 51132458639373) (lf 51132458639373)) (node (lf 1693423836756377656) (lf 8781541999571487998020) (lf 1693423836756377656) (lf 1693423836756377656))) (node (node (lf 95118293049477) (lf 8855220868584682405918) (lf 95118293049477) (lf 95118293049477)) (node (lf 1387141674337476644) (lf 765700456734605324) (lf 1387141674337476644) (lf 1387141674337476644)) (node (lf 48933972254741) (lf 7231817309306648477710) (lf 48933972254741) (lf 48933972254741)) (lf 3408153)) (node (node (lf 117658348617862) (lf 9372080988917983051816) (lf 117658348617862) (lf 117658348617862)) (node (lf 4228341807) (lf 909815645750247450) (lf 4228341807) (lf 4228341807)) (node (lf 14832803997) (lf 1044942872669356052) (lf 14832803997) (lf 14832803997)) (lf 3342667)) (node (node (lf 1319065) (lf 7822320306140008218676) (lf 1319065) (lf 1319065)) (node (lf 179225630408775) (lf 17248583748) (lf 179225630408775) (lf 179225630408775)) (node (lf 66527500509225) (lf 8781397866791225835556) (lf 66527500509225) (lf 66527500509225)) (lf 1144052856904466556))) (node (node (node (lf 110510650499207) (lf 7600959361861928157208) (lf 110510650499207) (lf 110510650499207)) (node (lf 24741897609229) (lf 9150666044325327929434) (lf 24741897609229) (lf 24741897609229)) (node (lf 61028197556295) (lf 1098956383799328780) (lf 61028197556295) (lf 61028197556295)) (node (lf 1040443) (lf 14094483526) (lf 1040443) (lf 1040443))) (node (node (lf 96216999387275) (lf 9298140884738121613342) (lf 96216999387275) (lf 96216999387275)) (node (lf 12416639143) (lf 141296773791758) (lf 12416639143) (lf 12416639143)) (node (lf 122609976631495) (lf 7305676343195658960910) (lf 122609976631495) (lf 122609976631495)) (lf 3195173)) (node (node (lf 50029859676187) (lf 9298059827641410191404) (lf 50029859676187) (lf 50029859676187)) (node (lf 17114325167) (lf 1157533966891794468) (lf 17114325167) (lf 17114325167)) (node (lf 14967038159) (lf 1071984262045827092) (lf 14967038159) (lf 14967038159)) (lf 3514795)) (node (node (lf 125906229502117) (lf 8855337977568157040698) (lf 125906229502117) (lf 125906229502117)) (node (lf 48933166964805) (lf 17248632906) (lf 48933166964805) (lf 48933166964805)) (node (lf 9150666052578913616040) (lf 8781559996377811468324) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 6420178585559972954128))) (node (node (node (lf 7379454317793297612932) (lf 7379454319987958022172) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 61026049810447) (lf 725157614459142152) (lf 61026049810447) (lf 61026049810447)) (node (lf 131405532684431) (lf 1098962980869193740) (lf 131405532684431) (lf 131405532684431)) (node (lf 1056895) (lf 16376512622) (lf 1056895) (lf 1056895))) (node (node (lf 9346855575561) (lf 7379517376979811090472) (lf 9346855575561) (lf 9346855575561)) (node (lf 12416622761) (lf 115458251431950) (lf 12416622761) (lf 12416622761)) (node (lf 16711885013) (lf 1044950571801182222) (lf 16711885013) (lf 16711885013)) (lf 3309867)) (node (node (lf 15944730714125) (lf 9372026947921477763116) (lf 15944730714125) (lf 15944730714125)) (node (lf 2105505) (lf 909818394999078950) (lf 2105505) (lf 2105505)) (node (lf 1810593) (lf 8781397861293667696666) (lf 1810593) (lf 1810593)) (lf 3506545)) (node (node (lf 127005875314855) (lf 9298239979323086733370) (lf 127005875314855) (lf 127005875314855)) (node (lf 114912455598217) (lf 6051171642093026263048) (lf 114912455598217) (lf 114912455598217)) (node (lf 62129856700463) (lf 93469628776486) (lf 62129856700463) (lf 62129856700463)) (lf 8043555114444149587984)))) (node (node (node (node (lf 1597575) (lf 7600977371862391160848) (lf 1597575) (lf 1597575)) (node (lf 128104447402121) (lf 9372081006510169096264) (lf 128104447402121) (lf 128104447402121)) (node (lf 8634058124478226456770) (lf 7231862342004387381256) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 139104933028021) (lf 107763548586026) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 1207006484530167821) (lf 9371927859933582409756) (lf 1207006484530167821) (lf 1207006484530167821)) (node (lf 3288719377) (lf 141303619846152) (lf 3288719377) (lf 3288719377)) (node (lf 14027432137) (lf 1044950571666964492) (lf 14027432137) (lf 14027432137)) (lf 3326217)) (node (node (lf 46731190542357) (lf 8855364989270316662824) (lf 46731190542357) (lf 46731190542357)) (node (lf 8389107741) (lf 141303216979988) (lf 8389107741) (lf 8389107741)) (node (lf 6241820749) (lf 115459861299220) (lf 6241820749) (lf 6241820749)) (lf 3162439)) (node (node (lf 122606218076303) (lf 9150512897748741242926) (lf 122606218076303) (lf 122606218076303)) (node (lf 117111747289221) (lf 1157555957527330858) (lf 117111747289221) (lf 117111747289221)) (node (lf 1099005867796758692) (lf 8781695098869074690074) (lf 1099005867796758692) (lf 1099005867796758692)) (lf 927848737299611694))) (node (node (node (lf 13355835527) (lf 7895918115857467949080) (lf 13355835527) (lf 13355835527)) (node (lf 96218878664843) (lf 9371927887421373104206) (lf 96218878664843) (lf 96218878664843)) (node (lf 114912724082829) (lf 945864782526332936) (lf 114912724082829) (lf 114912724082829)) (node (lf 136905641238713) (lf 1098989372906750020) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 6346382602072256233604) (lf 9297996769550045495326) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 16443187381) (lf 891801246301208588) (lf 16443187381) (lf 16443187381)) (node (lf 134704738771155) (lf 6125057700878335901710) (lf 134704738771155) (lf 134704738771155)) (lf 3375389)) (node (node (lf 1253401) (lf 7822203208151649861676) (lf 1253401) (lf 1253401)) (node (lf 4228309023) (lf 1157552657918656538) (lf 4228309023) (lf 4228309023)) (node (lf 6376087639) (lf 909835981346619412) (lf 6376087639) (lf 6376087639)) (lf 3473749)) (node (node (lf 1315079681447624741) (lf 9372080995515052818484) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 127007486189767) (lf 1157552660871446598) (lf 127007486189767) (lf 127007486189767)) (node (lf 136904835915945) (lf 945849391242362916) (lf 136904835915945) (lf 136904835915945)) (lf 7379382255796850196496))) (node (node (node (lf 92918464454789) (lf 9298077831044803428376) (lf 92918464454789) (lf 92918464454789)) (node (lf 90671650296583557193433100) (lf 9372063002007264231514) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 61028197523471) (lf 891789696731086860) (lf 61028197523471) (lf 61028197523471)) (node (lf 2072701) (lf 130855172161606) (lf 2072701) (lf 2072701))) (node (node (lf 96217938911371) (lf 9372080983420424912926) (lf 96217938911371) (lf 96217938911371)) (node (lf 12819292327) (lf 1157515273717448718) (lf 12819292327) (lf 12819292327)) (node (lf 5973401685) (lf 8781415869095107444750) (lf 5973401685) (lf 5973401685)) (lf 3162407)) (node (node (lf 6107160603) (lf 8855355984270085161004) (lf 6107160603) (lf 6107160603)) (node (lf 516145) (lf 141301338374180) (lf 516145) (lf 516145)) (node (lf 761945) (lf 15972810772) (lf 761945) (lf 761945)) (lf 3309929)) (node (node (lf 1026915284316102788) (lf 8855355991966666555450) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 57729259970569) (lf 1157555961688080488) (lf 57729259970569) (lf 57729259970569)) (node (lf 130857655943338) (lf 1071972171041849380) (lf 130857655943338) (lf 130857655943338)) (lf 7895918111459421437968))) (node (node (node (lf 10403029131) (lf 7527046286976412385308) (lf 10403029131) (lf 10403029131)) (node (lf 91277957943850287122137102) (lf 725164211529007112) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 8781587041621250719886) (lf 90169349013516) (lf 8781587041621250719886) (lf 8781587041621250719886)) (lf 2105599)) (node (node (lf 82209907429036952849072140) (lf 7379535391378320605224) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 16711622825) (lf 141303619895310) (lf 16711622825) (lf 16711622825)) (node (lf 6241869899) (lf 8781695092272004923406) (lf 6241869899) (lf 6241869899)) (lf 3391797)) (node (node (lf 85837127663781805736280076) (lf 7379508373079091216430) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1663171) (lf 1157552658723962918) (lf 1663171) (lf 1663171)) (node (lf 2105553) (lf 8560054946807259938842) (lf 2105553) (lf 2105553)) (lf 3408249)) (node (node (lf 1035923583082487942) (lf 7600977402648716738632) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 7969930299079227113608) (lf 747672307484491784) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 132507192090799) (lf 8781532975879558823974) (lf 132507192090799) (lf 132507192090799)) (lf 7600842263873569800208)))) (node (node (node (node (lf 11074084997) (lf 9298077826646756917264) (lf 11074084997) (lf 11074084997)) (node (lf 828755251310133384) (lf 9371873843126332932172) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 8634058124478159274122) (lf 90169080578056) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1135043461982748884) (lf 8560199070791429079082) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 112710479093899) (lf 7379454321087469649950) (lf 112710479093899) (lf 112710479093899)) (node (lf 7583703081) (lf 88520081440780) (lf 7583703081) (lf 7583703081)) (node (lf 14027399313) (lf 130851279847436) (lf 14027399313) (lf 14027399313)) (lf 3326221)) (node (node (lf 14429708441) (lf 8855419032465845207080) (lf 14429708441) (lf 14429708441)) (node (lf 16980091067) (lf 747686059164614682) (lf 16980091067) (lf 16980091067)) (node (lf 6241755165) (lf 882798990016725012) (lf 6241755165) (lf 6241755165)) (lf 3342663)) (node (node (lf 8191210140627843104910) (lf 9298140893534214635566) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 7822338331541218279556) (lf 891820489163980868) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16040911047) (lf 130852219371546) (lf 16040911047) (lf 16040911047)) (lf 927853686511222860))) (node (node (node (lf 1122313) (lf 6420241640352802766872) (lf 1122313) (lf 1122313)) (node (lf 129205167055019) (lf 9372081009808703979598) (lf 129205167055019) (lf 129205167055019)) (node (lf 990906280989769924) (lf 945866981549621256) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 9445854496202495295672) (lf 134154513055812) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 7527046286980775231620) (lf 8043681222930297585694) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 134702591025317) (lf 115459526590476) (lf 134702591025317) (lf 134702591025317)) (node (lf 990910679573217476) (lf 8560027918612425900046) (lf 990910679573217476) (lf 990910679573217476)) (lf 3490077)) (node (node (lf 10330573028833030774792) (lf 9371729710346070769708) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 12819325111) (lf 17248239642) (lf 12819325111) (lf 12819325111)) (node (lf 6376054815) (lf 13288128532) (lf 6376054815) (lf 6376054815)) (lf 3490135)) (node (node (lf 160532187676709) (lf 9371864823832450269238) (lf 160532187676709) (lf 160532187676709)) (node (lf 127007083520135) (lf 17248600134) (lf 127007083520135) (lf 127007083520135)) (node (lf 136905372803241) (lf 93469494558756) (lf 136905372803241) (lf 136905372803241)) (lf 6198808649475800924176))) (node (node (node (lf 110512261111941) (lf 9372080980121890029592) (lf 110512261111941) (lf 110512261111941)) (node (lf 846771849111306380) (lf 9372081028500401651824) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 114912858267791) (lf 134149813993484) (lf 114912858267791) (lf 114912858267791)) (node (lf 140754468700348) (lf 127556905664586) (lf 140754468700348) (lf 140754468700348))) (node (node (lf 113811198828687) (lf 8855211866882985787432) (lf 113811198828687) (lf 113811198828687)) (node (lf 3825639449) (lf 1157518572252381198) (lf 3825639449) (lf 3825639449)) (node (lf 5973385241) (lf 8781532962685419290638) (lf 5973385241) (lf 5973385241)) (lf 3326247)) (node (node (lf 120407194820747) (lf 8043708252224643252268) (lf 120407194820747) (lf 120407194820747)) (node (lf 1564857) (lf 141303620075556) (lf 1564857) (lf 1564857)) (node (lf 1827037) (lf 8560027925209495666714) (lf 1827037) (lf 1827037)) (lf 3342701)) (node (node (lf 30239724216359) (lf 8855364999165921312826) (lf 30239724216359) (lf 30239724216359)) (node (lf 119310502125765) (lf 17248927854) (lf 119310502125765) (lf 119310502125765)) (node (lf 8389238829) (lf 130852890460196) (lf 8389238829) (lf 8389238829)) (lf 7527028265980833103888))) (node (node (node (lf 11476787339) (lf 7600842270470639566876) (lf 11476787339) (lf 11476787339)) (node (lf 105015105904783) (lf 1157516372826439688) (lf 105015105904783) (lf 105015105904783)) (node (lf 5436465229) (lf 8781397853597086302220) (lf 5436465229) (lf 5436465229)) (lf 3219847)) (node (node (lf 114908697059469) (lf 9297996775047603634216) (lf 114908697059469) (lf 114908697059469)) (node (lf 12685107355) (lf 90170758299668) (lf 12685107355) (lf 12685107355)) (node (lf 121510733439131) (lf 16375726094) (lf 121510733439131) (lf 121510733439131)) (lf 3522871)) (node (node (lf 990895282853224602) (lf 8855274920576303972398) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 1459212463857270853) (lf 11141390374) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 1925349) (lf 945863684222648346) (lf 1925349) (lf 1925349)) (lf 3506553)) (node (node (lf 26940786663461) (lf 8855365006862502707272) (lf 26940786663461) (lf 26940786663461)) (node (lf 1486237360290627659) (lf 1044909887320129544) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 9372026984762366017710) (lf 108862791794726) (lf 9372026984762366017710) (lf 9372026984762366017710)) (lf 8855220860888101011472)))) (node (node (node (node (lf 13221798021) (lf 9298239956233342550032) (lf 13221798021) (lf 13221798021)) (node (lf 1400875) (lf 9298140910026889052236) (lf 1400875) (lf 1400875)) (node (lf 5167996941) (lf 8560036922513145774088) (lf 5167996941) (lf 5167996941)) (node (lf 1135041811574325428) (lf 1099005863836581930) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 112709673787525) (lf 9371720695450234617886) (lf 112709673787525) (lf 112709673787525)) (node (lf 1491124) (lf 738678858970333196) (lf 1491124) (lf 1491124)) (node (lf 117661972979906) (lf 909805195020632078) (lf 117661972979906) (lf 117661972979906)) (lf 3457297)) (node (node (lf 12282224775) (lf 9298239969427482083368) (lf 12282224775) (lf 12282224775)) (node (lf 12684992669) (lf 882794047985975322) (lf 12684992669) (lf 12684992669)) (node (lf 16980353243) (lf 134151827439636) (lf 16980353243) (lf 16980353243)) (lf 3162443)) (node (node (lf 270361) (lf 9372026949020989390894) (lf 270361) (lf 270361)) (node (lf 1630279) (lf 115461875572804) (lf 1630279) (lf 1630279)) (node (lf 1908841) (lf 7305658340891777351716) (lf 1908841) (lf 1908841)) (lf 1135039060579942512))) (node (node (node (lf 40134926082057) (lf 7600842268271616311320) (lf 40134926082057) (lf 40134926082057)) (node (lf 1053937981860438154) (lf 9372081013107238862932) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 990904631520952460) (lf 14093975560) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 1024091) (lf 16376168516) (lf 1024091) (lf 1024091))) (node (node (lf 43432789811215) (lf 7600977379558972555294) (lf 43432789811215) (lf 43432789811215)) (node (lf 1396149973103861798) (lf 134151224262668) (lf 1396149973103861798) (lf 1396149973103861798)) (node (lf 188022797303895) (lf 7453232281387094294542) (lf 188022797303895) (lf 188022797303895)) (lf 3440927)) (node (node (lf 972878685320454280) (lf 8043618180232095678508) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 12819292335) (lf 1157518573728776228) (lf 12819292335) (lf 12819292335)) (node (lf 14967070935) (lf 13556596756) (lf 14967070935) (lf 14967070935)) (lf 3408225)) (node (node (lf 99517145063557) (lf 9150666024534118629430) (lf 99517145063557) (lf 99517145063557)) (node (lf 8486466154191170060422) (lf 1157552661139882058) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 9150666052579048063144) (lf 107763145932836) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 7895909104260166680592))) (node (node (node (lf 110512261243017) (lf 7600770212876601507868) (lf 110512261243017) (lf 110512261243017)) (node (lf 1433647) (lf 93469293944874) (lf 1433647) (lf 1433647)) (node (lf 113813078204559) (lf 7231817308207136849932) (lf 113813078204559) (lf 113813078204559)) (node (lf 140754603065566) (lf 15570976872) (lf 140754603065566) (lf 140754603065566))) (node (node (lf 7600842271574581174410) (lf 8855220874082240544808) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 12416639157) (lf 1157533965415399438) (lf 12416639157) (lf 12416639157)) (node (lf 14564384969) (lf 108861181181966) (lf 14564384969) (lf 14564384969)) (lf 3522857)) (node (node (lf 981871590655615114) (lf 8855419034664868462636) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 1548449) (lf 882796797234806822) (lf 1548449) (lf 1548449)) (node (lf 1826977) (lf 7231871359099246788634) (lf 1826977) (lf 1826977)) (lf 3342703)) (node (node (lf 161631833538599) (lf 9150566947541339553850) (lf 161631833538599) (lf 161631833538599)) (node (lf 128107668906183) (lf 6124949611188743929864) (lf 128107668906183) (lf 128107668906183)) (node (lf 200119438377004) (lf 7453250308979743342630) (lf 200119438377004) (lf 200119438377004)) (lf 7379472327789397770256))) (node (node (node (lf 13624500363) (lf 8043618171436002656284) (lf 13624500363) (lf 13624500363)) (node (lf 131403384938639) (lf 1157532865501102088) (lf 131403384938639) (lf 131403384938639)) (node (lf 5436448785) (lf 945863683283124236) (lf 5436448785) (lf 5436448785)) (lf 3449251)) (node (node (lf 936836693155217544) (lf 7896107275837910876200) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 12550758555) (lf 93469293232148) (lf 12550758555) (lf 12550758555)) (node (lf 999920078253867210) (lf 882795691481792532) (lf 999920078253867210) (lf 999920078253867210)) (lf 3506497)) (node (node (lf 34636696870927) (lf 8855337970971087274030) (lf 34636696870927) (lf 34636696870927)) (node (lf 178126521466949) (lf 891806195512819754) (lf 178126521466949) (lf 178126521466949)) (node (lf 1925315) (lf 945864783734292506) (lf 1925315) (lf 1925315)) (lf 3244411)) (node (node (lf 57727112224777) (lf 8855401035659521736776) (lf 57727112224777) (lf 57727112224777)) (node (lf 181425459019851) (lf 6272586614173472079880) (lf 181425459019851) (lf 181425459019851)) (node (lf 9372022478413690945710) (lf 1071972171176067110) (lf 9372022478413690945710) (lf 9372022478413690945710)) (lf 9371765723749927010320))))) (node (node (node (node (node (lf 1138821) (lf 9150485859658302554128) (lf 1138821) (lf 1138821)) (node (lf 128104447402149) (lf 9372026963314640552008) (lf 128104447402149) (lf 128104447402149)) (node (lf 129206375243915) (lf 1098962980600758280) (lf 129206375243915) (lf 129206375243915)) (node (lf 140753663541456) (lf 16375922726) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 42334217805837) (lf 9371864809538799108124) (lf 42334217805837) (lf 42334217805837)) (node (lf 1071961176664260750) (lf 115459526557704) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 14027448521) (lf 108861046964236) (lf 14027448521) (lf 14027448521)) (lf 3178761)) (node (node (lf 5704491029) (lf 8855355982071061905448) (lf 5704491029) (lf 5704491029)) (node (lf 4094074909) (lf 111061479538708) (lf 4094074909) (lf 4094074909)) (node (lf 999919527894007962) (lf 765703198936973332) (lf 999919527894007962) (lf 999919527894007962)) (lf 3227973)) (node (node (lf 10551960982613844549646) (lf 9371864819434403758126) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 117111478853765) (lf 141301338423338) (lf 117111478853765) (lf 117111478853765)) (node (lf 16443547845) (lf 1044950572606488602) (lf 16443547845) (lf 16443547845)) (lf 981891930814890000))) (node (node (node (lf 13355786375) (lf 6420178589958019465240) (lf 13355786375) (lf 13355786375)) (node (lf 163831125213227) (lf 9372081008709192351820) (lf 163831125213227) (lf 163831125213227)) (node (lf 5167947789) (lf 93467615510536) (lf 5167947789) (lf 5167947789)) (node (lf 13872528070709319761976) (lf 108864805060676) (lf 13872528070709319761976) (lf 13872528070709319761976))) (node (node (lf 112710479093893) (lf 7379508364282998194206) (lf 112710479093893) (lf 112710479093893)) (node (lf 1387141674337476628) (lf 1157518572118163468) (lf 1387141674337476628) (lf 1387141674337476628)) (node (lf 1531274456747122708) (lf 945840593672814606) (lf 1531274456747122708) (lf 1531274456747122708)) (lf 3424537)) (node (node (lf 117659959279768) (lf 6862972516317008347180) (lf 117659959279768) (lf 117659959279768)) (node (lf 4228341791) (lf 1157536165243994138) (lf 4228341791) (lf 4228341791)) (node (lf 16980353229) (lf 1071964470836232212) (lf 16980353229) (lf 16980353229)) (lf 3391821)) (node (node (lf 1319057) (lf 9371864822732938641460) (lf 1319057) (lf 1319057)) (node (lf 179226167279687) (lf 909835987185123398) (lf 179226167279687) (lf 179226167279687)) (node (lf 1621357445551554600) (lf 1098969579549671460) (lf 1621357445551554600) (lf 1621357445551554600)) (lf 6198790635077291409424))) (node (node (node (lf 92919001325703) (lf 7822320290746845429784) (lf 92919001325703) (lf 92919001325703)) (node (lf 3020251173) (lf 9298239996915272777818) (lf 3020251173) (lf 3020251173)) (node (lf 43435743043599) (lf 78074720927756) (lf 43435743043599) (lf 43435743043599)) (node (lf 8523571259) (lf 8781695123058330501190) (lf 8523571259) (lf 8523571259))) (node (node (lf 96216999387271) (lf 9371927861033094037534) (lf 96216999387271) (lf 96216999387271)) (node (lf 12819292327) (lf 725164211931660302) (lf 12819292327) (lf 12819292327)) (node (lf 14967038163) (lf 7453250295785603809294) (lf 14967038163) (lf 14967038163)) (lf 3227941)) (node (node (lf 3959660571) (lf 9371846803936382615596) (lf 3959660571) (lf 3959660571)) (node (lf 17114325151) (lf 909817295487451172) (lf 17114325151) (lf 17114325151)) (node (lf 17114587351) (lf 134155988697108) (lf 17114587351) (lf 17114587351)) (lf 3539297)) (node (node (lf 125906229436549) (lf 9150485882748046737466) (lf 125906229436549) (lf 125906229436549)) (node (lf 57729259987013) (lf 141302815146088) (lf 57729259987013) (lf 57729259987013)) (node (lf 16040943819) (lf 1098989370759266340) (lf 16040943819) (lf 16040943819)) (lf 7379409277394614468624))) (node (node (node (lf 7379454317793767399558) (lf 6420241642551826022428) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 34637770711055) (lf 1157503178686709768) (lf 34637770711055) (lf 34637770711055)) (node (lf 131406606491791) (lf 84671790792716) (lf 131406606491791) (lf 131406606491791)) (lf 1056893)) (node (node (lf 26939175854093) (lf 8855256902879259574312) (lf 26939175854093) (lf 26939175854093)) (node (lf 12416622745) (lf 1157552657113350158) (lf 12416622745) (lf 12416622745)) (node (lf 14564368537) (lf 1071972169565454350) (lf 14564368537) (lf 14564368537)) (lf 3326251)) (node (node (lf 85835946946058649289785356) (lf 9298276000423524368428) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1153025970829459616) (lf 115459862306854) (lf 1153025970829459616) (lf 1153025970829459616)) (node (lf 1777873) (lf 91269800181786) (lf 1777873) (lf 1777873)) (lf 3539313)) (node (node (lf 127004935774343) (lf 9372026955618059157562) (lf 127004935774343) (lf 127004935774343)) (node (lf 128107668906181) (lf 6272532570977943535624) (lf 128107668906181) (lf 128107668906181)) (node (lf 69826438094895) (lf 7453367402570055188518) (lf 69826438094895) (lf 69826438094895)) (lf 6862972500923845558288)))) (node (node (node (node (lf 1597579) (lf 7896125277042280857616) (lf 1597579) (lf 1597579)) (node (lf 101716168319113) (lf 8043708269816829296716) (lf 101716168319113) (lf 101716168319113)) (node (lf 8043708269824413548682) (lf 7305649318299359805448) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 136905641074869) (lf 7453376411968333201450) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 95117487743115) (lf 9372026939125384740892) (lf 95117487743115) (lf 95117487743115)) (node (lf 7583703087) (lf 17248092168) (lf 7583703087) (lf 7583703087)) (node (lf 16174948557) (lf 1071972169431236620) (lf 16174948557) (lf 16174948557)) (lf 3178765)) (node (node (lf 46732801155093) (lf 9150512894450206359592) (lf 46732801155093) (lf 46732801155093)) (node (lf 12685107381) (lf 17248976916) (lf 12685107381) (lf 12685107381)) (node (lf 8389369941) (lf 1044926379994693652) (lf 8389369941) (lf 8389369941)) (lf 3211591)) (node (node (lf 12819095695) (lf 9298086850338686091310) (lf 12819095695) (lf 12819095695)) (node (lf 125907840311429) (lf 141303620124714) (lf 125907840311429) (lf 125907840311429)) (node (lf 16040927463) (lf 1099005862762840090) (lf 16040927463) (lf 16040927463)) (lf 981891932828155950))) (node (node (node (lf 1368199) (lf 6346436649659320827928) (lf 1368199) (lf 1368199)) (node (lf 129204361732267) (lf 9150666037728258162766) (lf 129204361732267) (lf 129204361732267)) (node (lf 121509793849541) (lf 8781541966586139164680) (lf 121509793849541) (lf 121509793849541)) (node (lf 136904835801273) (lf 111063828348996) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 7526974222789667537028) (lf 9371783745845017919518) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 12685058213) (lf 1157533965281181708) (lf 12685058213) (lf 12685058213)) (node (lf 121510330785989) (lf 6272631653468280750094) (lf 121510330785989) (lf 121510330785989)) (lf 3391773)) (node (node (lf 31337759285257) (lf 7895990184446622285868) (lf 31337759285257) (lf 31337759285257)) (node (lf 8523341879) (lf 1157555956453589018) (lf 8523341879) (lf 8523341879)) (node (lf 6376087631) (lf 115462009045012) (lf 6376087631) (lf 6376087631)) (lf 3490133)) (node (node (lf 1315079681447624741) (lf 8855337975369133785142) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 113812943986823) (lf 1071965573770756166) (lf 113812943986823) (lf 113812943986823)) (node (lf 128108608430249) (lf 8560054952304818077732) (lf 128108608430249) (lf 128108608430249)) (lf 7600743184681767469072))) (node (node (node (lf 110510650499205) (lf 9371864807339775852568) (lf 110510650499205) (lf 110510650499205)) (node (lf 95119232770189) (lf 9372081016405773746266) (lf 95119232770189) (lf 95119232770189)) (node (lf 114912858300615) (lf 115458116321292) (lf 114912858300615) (lf 114912858300615)) (node (lf 139104664395965) (lf 16376184902) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 113810124955787) (lf 6420241649148895789096) (lf 113810124955787) (lf 113810124955787)) (node (lf 3825655861) (lf 747686058359308302) (lf 3825655861) (lf 3825655861)) (node (lf 8120901719) (lf 93468018163726) (lf 8120901719) (lf 8120901719)) (lf 3211559)) (node (node (lf 50031738740763) (lf 9150503889449974857772) (lf 50031738740763) (lf 50031738740763)) (node (lf 499769) (lf 1044925284308811812) (lf 499769) (lf 499769)) (node (lf 761937) (lf 1998868) (lf 761937) (lf 761937)) (lf 3178861)) (node (node (lf 1026919682362613892) (lf 9298077849736501100602) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 99135754527527676485877768) (lf 141303620632680) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 8389533773) (lf 14094204964) (lf 8389533773) (lf 8389533773)) (lf 8043492064049366286352))) (node (node (node (lf 11476770955) (lf 9371720694350722990108) (lf 11476770955) (lf 11476770955)) (node (lf 105015105904807) (lf 738678858701897736) (lf 105015105904807) (lf 105015105904807)) (node (lf 8781650092566125297806) (lf 6272640659568023879692) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 2105597)) (node (node (lf 82209907429036952849072136) (lf 8043618178033072422952) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 1531963) (lf 10805690382) (lf 1531963) (lf 1531963)) (node (lf 52232909840411) (lf 1099005861957533710) (lf 52232909840411) (lf 52232909840411)) (lf 3424565)) (node (node (lf 85837127663781805736230924) (lf 9371765740242601426990) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1728707) (lf 1071947981584711718) (lf 1728707) (lf 1728707)) (node (lf 1712289) (lf 8781415875692177211418) (lf 1712289) (lf 1712289)) (lf 3424633)) (node (node (lf 1035927981128999046) (lf 8855355999663247949896) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 8560262142083443769480) (lf 882780298318872584) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 131407411798191) (lf 107763280150566) (lf 131407411798191) (lf 131407411798191)) (lf 7822203192758487072784)))) (node (node (node (node (lf 13221568645) (lf 9371864802941729341456) (lf 13221568645) (lf 13221568645)) (node (lf 1044936279962468516) (lf 9298122895628379537484) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 1679437) (lf 6272640657369000624136) (lf 1679437) (lf 1679437)) (node (lf 1135043461982748852) (lf 1098989371161919530) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 112711552835723) (lf 6420241643651337650206) (lf 112711552835723) (lf 112711552835723)) (node (lf 7583703057) (lf 141296639574028) (lf 7583703057) (lf 7583703057)) (node (lf 16174948497) (lf 16375709708) (lf 16174948497) (lf 16174948497)) (lf 3293455)) (node (node (lf 12282175623) (lf 9150566937645734903848) (lf 12282175623) (lf 12282175623)) (node (lf 12685058221) (lf 1157516374034399258) (lf 12685058221) (lf 12685058221)) (node (lf 8389369885) (lf 891806189405683732) (lf 8389369885) (lf 8389369885)) (lf 3457353)) (node (node (lf 1318945) (lf 9371927869829187059758) (lf 1318945) (lf 1318945)) (node (lf 8412634141899923931268) (lf 1157533969039278148) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16040911015) (lf 16375824410) (lf 16040911015) (lf 16040911015)) (lf 1144026468625399884))) (node (node (node (lf 22541666230281) (lf 7527046284777389129752) (lf 22541666230281) (lf 22541666230281)) (node (lf 129204361715851) (lf 9298239993616737894484) (lf 129204361715851) (lf 129204361715851)) (node (lf 8117504253868195217548) (lf 1098989368880218120) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1040509) (lf 14094467140) (lf 1040509) (lf 1040509))) (node (node (lf 7527046286980976582788) (lf 8855337962174994251806) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 134702859460773) (lf 141301338177548) (lf 134702859460773) (lf 134702859460773)) (node (lf 1098999269854716114) (lf 8781388847497343172622) (lf 1098999269854716114) (lf 1098999269854716114)) (lf 3522845)) (node (node (lf 84628054252200188107194376) (lf 9371765739143089799212) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 12819325103) (lf 747687708901818404) (lf 12819325103) (lf 12819325103)) (node (lf 8523604047) (lf 115462277513236) (lf 8523604047) (lf 8523604047)) (lf 3539287)) (node (node (lf 99517413531813) (lf 9371873831031705026614) (lf 99517413531813) (lf 99517413531813)) (node (lf 127008023109831) (lf 115462278225994) (lf 127008023109831) (lf 127008023109831)) (node (lf 132506789159081) (lf 945863684893736996) (lf 132506789159081) (lf 132506789159081)) (lf 6420169578360718196752))) (node (node (node (lf 92919001391241) (lf 6346391615862070296604) (lf 92919001391241) (lf 92919001391241)) (node (lf 103365704237220) (lf 9372081032898448162936) (lf 103365704237220) (lf 103365704237220)) (node (lf 131405666967695) (lf 9395404812) (lf 131405666967695) (lf 131405666967695)) (node (lf 8523735135) (lf 130855440597066) (lf 8523735135) (lf 8523735135))) (node (node (lf 6420178585566483398790) (lf 7379481348182792060968) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 8120639541) (lf 882794047180668942) (lf 8120639541) (lf 8120639541)) (node (lf 8120901705) (lf 107761669537806) (lf 8120901705) (lf 8120901705)) (lf 3424553)) (node (node (lf 120409073901723) (lf 8855364991469339918380) (lf 120409073901723) (lf 120409073901723)) (node (lf 1564833) (lf 17248321572) (lf 1564833) (lf 1564833)) (node (lf 1827033) (lf 1098968479366938650) (lf 1827033) (lf 1827033)) (lf 3211631)) (node (node (lf 1324087980348211239) (lf 9298086856935755857978) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 128106595147973) (lf 2105588) (lf 128106595147973) (lf 128106595147973)) (node (lf 200119438671948) (lf 16375906340) (lf 200119438671948) (lf 200119438671948)) (lf 8043537100045640073232))) (node (node (node (lf 13624270987) (lf 7895990175650529263644) (lf 13624270987) (lf 13624270987)) (node (lf 131404458746027) (lf 765700456466169864) (lf 131404458746027) (lf 131404458746027)) (node (lf 7583965263) (lf 91268860657676) (lf 7583965263) (lf 7583965263)) (lf 3252619)) (node (node (lf 114908697059465) (lf 9371783751342576058408) (lf 114908697059465) (lf 114908697059465)) (node (lf 103916399583387) (lf 141298250317844) (lf 103916399583387) (lf 103916399583387)) (node (lf 122610245066955) (lf 115459055894548) (lf 122610245066955) (lf 122610245066955)) (lf 3350935)) (node (node (lf 8117414157133615939724) (lf 9297996778346138517550) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1459212463857270853) (lf 17248337958) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 1876163) (lf 8781532969282489057306) (lf 1876163) (lf 1876163)) (lf 3539321)) (node (node (lf 22542605918217) (lf 9150512912042392404040) (lf 22542605918217) (lf 22542605918217)) (node (lf 1486237360290627659) (lf 134149545558024) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 8855513644349823500462) (lf 945866983562887206) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 9297942718657935556624)))) (node (node (node (node (lf 882795696314450053) (lf 9372026932528314974224) (lf 882795696314450053) (lf 882795696314450053)) (node (lf 32438747504683) (lf 9298239989218691383372) (lf 32438747504683) (lf 32438747504683)) (node (lf 5436448837) (lf 91268592222216) (lf 5436448837) (lf 5436448837)) (node (lf 9298276040562678857908) (lf 127554758180906) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 95118293082253) (lf 7379481342685233922078) (lf 95118293082253) (lf 95118293082253)) (node (lf 1523892) (lf 1157515273583230988) (lf 1523892) (lf 1523892)) (node (lf 119860996235458) (lf 115458250539022) (lf 119860996235458) (lf 119860996235458)) (lf 3490065)) (node (node (lf 14429905055) (lf 9372026945722454507560) (lf 14429905055) (lf 14429905055)) (node (lf 16980091053) (lf 1157532866709061658) (lf 16980091053) (lf 16980091053)) (node (lf 14832853149) (lf 11408850964) (lf 14832853149) (lf 14832853149)) (lf 3195211)) (node (node (lf 270353) (lf 9372062977818008420398) (lf 270353) (lf 270353)) (node (lf 47834058006599) (lf 1157552660737228868) (lf 47834058006599) (lf 47834058006599)) (node (lf 66528037642313) (lf 7453232293481722200100) (lf 66528037642313) (lf 66528037642313)) (lf 1144046259834699888))) (node (node (node (lf 1188989886728896521) (lf 7379508360984463310872) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 1053944578930204810) (lf 9150666042126304673878) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 990906280989720716) (lf 130851011411976) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 1024059) (lf 8560199086184591867974) (lf 1024059) (lf 1024059))) (node (node (lf 43433863553039) (lf 8043699237328807100446) (lf 43433863553039) (lf 43433863553039)) (node (lf 170428463513655) (lf 141303619878924) (lf 170428463513655) (lf 170428463513655)) (node (lf 119311441748167) (lf 945847190742679566) (lf 119311441748167) (lf 119311441748167)) (lf 3490079)) (node (node (lf 1269787) (lf 9297996777246626889772) (lf 1269787) (lf 1269787)) (node (lf 12819292319) (lf 882795697723179044) (lf 12819292319) (lf 12819292319)) (node (lf 14967070927) (lf 127557442535444) (lf 14967070927) (lf 14967070927)) (lf 3440993)) (node (node (lf 125906229469349) (lf 9372026953419035902006) (lf 125906229469349) (lf 125906229469349)) (node (lf 8486466157489704943750) (lf 1071967772794011722) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 8855486620552901755048) (lf 945864784405381156) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 8043483056850111528976))) (node (node (node (lf 6198790635083801870468) (lf 9371657643955939688476) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 34637770743847) (lf 141300800765985) (lf 34637770743847) (lf 34637770743847)) (node (lf 122609439694991) (lf 7305604284502109274124) (lf 122609439694991) (lf 122609439694991)) (node (lf 140754602934462) (lf 15973630062) (lf 140754602934462) (lf 140754602934462))) (node (node (lf 7600842271574581174406) (lf 9150368779262130241576) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 12416639145) (lf 909815644944941070) (lf 12416639145) (lf 12416639145)) (node (lf 16711885015) (lf 945866981952274446) (lf 16711885015) (lf 16711885015)) (lf 3162411)) (node (node (lf 981886983952629915) (lf 9298140892434703007788) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 2105533) (lf 1157532867514368038) (lf 2105533) (lf 2105533)) (node (lf 1810649) (lf 7305658335394219212826) (lf 1810649) (lf 1810649)) (lf 3441009)) (node (node (lf 100617059377319) (lf 9298140900131284402234) (lf 100617059377319) (lf 100617059377319)) (node (lf 119310502125705) (lf 7305541231908302716936) (lf 119310502125705) (lf 119310502125705)) (node (lf 1957999) (lf 945849391376580646) (lf 1957999) (lf 1957999)) (lf 7527046280379342618640))) (node (node (node (lf 1155085) (lf 9297996768450533867548) (lf 1155085) (lf 1155085)) (node (lf 131404458745999) (lf 891801246032773128) (lf 131404458745999) (lf 131404458745999)) (node (lf 7583965257) (lf 7453376395475658784780) (lf 7583965257) (lf 7583965257)) (lf 3482023)) (node (node (lf 221205) (lf 8043681228427855724584) (lf 221205) (lf 221205)) (node (lf 855787295844155546) (lf 141298653020180) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 8191345281055680184474) (lf 115459727065108) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 3522881)) (node (node (lf 52228882915343) (lf 9150485876150976970798) (lf 52228882915343) (lf 52228882915343)) (node (lf 117111747322053) (lf 1157533967294447658) (lf 117111747322053) (lf 117111747322053)) (node (lf 128658297356482) (lf 8560181047596826542106) (lf 128658297356482) (lf 128658297356482)) (lf 3416479)) (node (node (lf 89464347826477860678582280) (lf 9150548940839411433544) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 120410416455883) (lf 7305604282303086018568) (lf 120410416455883) (lf 120410416455883)) (node (lf 1974385) (lf 134154512810022) (lf 1974385) (lf 1974385)) (lf 7527172381168909221904))))) (node (node (node (node (node (lf 1597573) (lf 9298059812248247402512) (lf 1597573) (lf 1597573)) (node (lf 101716168335497) (lf 9298276015816687157320) (lf 101716168335497) (lf 101716168335497)) (node (lf 129207314800843) (lf 84671522357256) (lf 129207314800843) (lf 129207314800843)) (node (lf 140753663492304) (lf 8781532978078582079530) (lf 140753663492304) (lf 140753663492304))) (node (node (lf 1206988891270283277) (lf 8043708243428550230044) (lf 1206988891270283277) (lf 1206988891270283277)) (node (lf 1071961176664227982) (lf 1157552656710696968) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 16174948559) (lf 1098989369148653580) (lf 16174948559) (lf 16174948559)) (lf 3211529)) (node (node (lf 5704687637) (lf 9298077839840896450600) (lf 5704687637) (lf 5704687637)) (node (lf 8389107765) (lf 14094180372) (lf 8389107765) (lf 8389107765)) (node (lf 8389369947) (lf 882796790993436692) (lf 8389369947) (lf 8389369947)) (lf 3293509)) (node (node (lf 10671579279) (lf 8043708253324154880046) (lf 10671579279) (lf 10671579279)) (node (lf 125907571875973) (lf 1157552658992398378) (lf 125907571875973) (lf 125907571875973)) (node (lf 16443547813) (lf 134154512711706) (lf 16443547813) (lf 16443547813)) (lf 927848736225869854))) (node (node (node (lf 1171591) (lf 7379409281792660979736) (lf 1171591) (lf 1171591)) (node (lf 163831125229611) (lf 8855419053356566134862) (lf 163831125229611) (lf 163831125229611)) (node (lf 100344237589254090412032012) (lf 945863683014688776) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 13872528070709319761976) (lf 945866985576153156) (lf 13872528070709319761976) (lf 13872528070709319761976))) (node (node (lf 112711552835717) (lf 9371765731446508404766) (lf 112711552835717) (lf 112711552835717)) (node (lf 11363464596172608667668) (lf 882794047046451212) (lf 11363464596172608667668) (lf 11363464596172608667668)) (node (lf 12544200349672429617172) (lf 1098962981003411470) (lf 12544200349672429617172) (lf 12544200349672429617172)) (lf 3490073)) (node (node (lf 117659959230598) (lf 7527055302971760164908) (lf 117659959230598) (lf 117659959230598)) (node (lf 8523341883) (lf 115459526705178) (lf 8523341883) (lf 8523341883)) (node (lf 14832738461) (lf 134153572483092) (lf 14832738461) (lf 14832738461)) (lf 3391829)) (node (node (lf 1351717) (lf 9298239976024551850036) (lf 1351717) (lf 1351717)) (node (lf 179226167328839) (lf 1157536168196784198) (lf 179226167328839) (lf 179226167328839)) (node (lf 1621361843598065704) (lf 91270471270436) (lf 1621361843598065704) (lf 1621361843598065704)) (lf 6346364587667236257808))) (node (node (node (lf 110512261111943) (lf 8043681219631762702360) (lf 110512261111943) (lf 110512261111943)) (node (lf 3020251149) (lf 9372026973210245202010) (lf 3020251149) (lf 3020251149)) (node (lf 61028197556239) (lf 747674506507747340) (lf 61028197556239) (lf 61028197556239)) (node (lf 745531) (lf 127556637229126) (lf 745531) (lf 745531))) (node (node (lf 113809185431687) (lf 9372026940224896368670) (lf 113809185431687) (lf 113809185431687)) (node (lf 1564855) (lf 1157509776159227918) (lf 1564855) (lf 1564855)) (node (lf 14430134471) (lf 945849389765967886) (lf 14430134471) (lf 14430134471)) (lf 3309861)) (node (node (lf 6107144219) (lf 7600977387255553949740) (lf 6107144219) (lf 6107144219)) (node (lf 516157) (lf 1157536165915082788) (lf 516157) (lf 516157)) (node (lf 14967038111) (lf 15570108436) (lf 14967038111) (lf 14967038111)) (lf 3178857)) (node (node (lf 810742502202318980) (lf 7600977394952135344186) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 40136939708425) (lf 141303217799278) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040943787) (lf 111061680865316) (lf 16040943787) (lf 16040943787)) (lf 7526983229984559317008))) (node (node (node (lf 7379454317793767399556) (lf 6862963500321660567580) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 61026049777679) (lf 88519813005320) (lf 61026049777679) (lf 61026049777679)) (node (lf 8781650092566125297862) (lf 6125057699778824273932) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 1056889)) (node (node (lf 26939175854089) (lf 9150404808059149271080) (lf 26939175854089) (lf 26939175854089)) (node (lf 16711622837) (lf 1071945231530573838) (lf 16711622837) (lf 16711622837)) (node (lf 16711885001) (lf 134154512613390) (lf 16711885001) (lf 16711885001)) (lf 3391789)) (node (node (lf 85837127537679366701088780) (lf 9372062976718496792620) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1614019) (lf 141301338390566) (lf 1614019) (lf 1614019)) (node (lf 2105561) (lf 7231889373497756303386) (lf 2105561) (lf 2105561)) (lf 3252619)) (node (node (lf 819750800968704134) (lf 9298276008120105762874) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 128106595131529) (lf 945833996200296456) (lf 128106595131529) (lf 128106595131529)) (node (lf 1648379043718479918) (lf 945863685027954726) (lf 1648379043718479918) (lf 1648379043718479918)) (lf 7379481334988652527632)))) (node (node (node (node (lf 106661890015364) (lf 8043699229632225706000) (lf 106661890015364) (lf 106661890015364)) (node (lf 128105521160357) (lf 8855365009061525962828) (lf 128105521160357) (lf 128105521160357)) (node (lf 8634004080183119200394) (lf 945846090828382216) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 139104664330421) (lf 1098987172138631210) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 112709673787531) (lf 9372080982320913285148) (lf 112709673787531) (lf 112709673787531)) (node (lf 3288702993) (lf 725157614727577612) (lf 3288702993) (lf 3288702993)) (node (lf 14027432081) (lf 14094008332) (lf 14027432081) (lf 14027432081)) (lf 3244301)) (node (node (lf 46732801187861) (lf 8855401018067335692328) (lf 46732801187861) (lf 46732801187861)) (node (lf 12685107373) (lf 1318932) (lf 12685107373) (lf 12685107373)) (node (lf 6241820701) (lf 1071947978161569812) (lf 6241820701) (lf 6241820701)) (lf 3227975)) (node (node (lf 14966579343) (lf 9371873826633658515502) (lf 14966579343) (lf 14966579343)) (node (lf 125908377182341) (lf 11409825834) (lf 125908377182341) (lf 125908377182341)) (node (lf 15638257863) (lf 127553684439066) (lf 15638257863) (lf 15638257863)) (lf 1144021519950659638))) (node (node (node (lf 1630343) (lf 6420223625954293252120) (lf 1630343) (lf 1630343)) (node (lf 129205167038635) (lf 9298239990318203011150) (lf 129205167038635) (lf 129205167038635)) (node (lf 112713566560397) (lf 1098987169856929800) (lf 112713566560397) (lf 112713566560397)) (node (lf 1153058410180837560) (lf 1044950575425060932) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 7527046280383705464964) (lf 7600959365160463040542) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 16443220149) (lf 909815644810723340) (lf 16443220149) (lf 16443220149)) (node (lf 134705007206611) (lf 7231862345302922264590) (lf 134705007206611) (lf 134705007206611)) (lf 3440925)) (node (node (lf 48932092846089) (lf 8855220876281263800364) (lf 48932092846089) (lf 48932092846089)) (node (lf 4228243487) (lf 141303619993626) (lf 4228243487) (lf 4228243487)) (node (lf 6376087583) (lf 1071965570347876372) (lf 6376087583) (lf 6376087583)) (lf 3539285)) (node (node (lf 160531650773029) (lf 9150485880549023481910) (lf 160531650773029) (lf 160531650773029)) (node (lf 127008023060679) (lf 1157555959406379078) (lf 127008023060679) (lf 127008023060679)) (node (lf 132506789388489) (lf 8781415881189735350308) (lf 132506789388489) (lf 132506789388489)) (lf 7895891089861657165840))) (node (node (node (lf 92919001325701) (lf 7896134288639582126104) (lf 92919001325701) (lf 92919001325701)) (node (lf 103915460059277) (lf 9298276037806919712880) (lf 103915460059277) (lf 103915460059277)) (node (lf 131405666967755) (lf 1044912086343385100) (lf 131405666967755) (lf 131405666967755)) (node (lf 140754468896956) (lf 14094516298) (lf 140754468896956) (lf 140754468896956))) (node (node (lf 113811198697611) (lf 7527046293573482151976) (lf 113811198697611) (lf 113811198697611)) (node (lf 3825655833) (lf 1157516373229092878) (lf 3825655833) (lf 3825655833)) (node (lf 5973401625) (lf 945863683417341966) (lf 5973401625) (lf 5973401625)) (lf 3227943)) (node (node (lf 120409073885339) (lf 9298077842039919706156) (lf 120409073885339) (lf 120409073885339)) (node (lf 96718788214909369626001440) (lf 1157552658589745188) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 729169) (lf 6125057707475405668378) (lf 729169) (lf 729169)) (lf 3244397)) (node (node (lf 1026919682631049348) (lf 9371864826031473524794) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 99135754527527676485861384) (lf 17248878696) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 8389533741) (lf 8781695104366632828964) (lf 8389533741) (lf 8389533741)) (lf 6346436645261274316816))) (node (node (node (lf 13624254603) (lf 7379481341585722294300) (lf 13624254603) (lf 13624254603)) (node (lf 96218744414351) (lf 1157515273314795528) (lf 96218744414351) (lf 96218744414351)) (node (lf 8781650092566125265038) (lf 7231871351402665394188) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 2105593)) (node (node (lf 82209907429036952849055752) (lf 8855274917277769089064) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 3959775259) (lf 17248141326) (lf 3959775259) (lf 3959775259)) (node (lf 6107521051) (lf 127552879132686) (lf 6107521051) (lf 6107521051)) (lf 3506485)) (node (node (lf 121506572230797) (lf 7600896323561772761134) (lf 121506572230797) (lf 121506572230797)) (node (lf 1613893) (lf 1157555957258895398) (lf 1613893) (lf 1613893)) (node (lf 9445732885817342951584) (lf 1098971777901871130) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3449251)) (node (node (lf 1035927981531652230) (lf 9298077857433082495048) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 8560262142083443753096) (lf 909801896485748744) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 131407143362735) (lf 7453376409769309945894) (lf 131407143362735) (lf 131407143362735)) (lf 7895990169053459496976)))) (node (node (node (node (lf 11074117765) (lf 7896134284241535614992) (lf 11074117765) (lf 11074117765)) (node (lf 1044936279962468488) (lf 8855419052257054507084) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 5167996997) (lf 7231871349203642138632) (lf 5167996997) (lf 5167996997)) (node (lf 1135043461982617780) (lf 111062083518506) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 86321394720901) (lf 6862963501421172195358) (lf 86321394720901) (lf 86321394720901)) (node (lf 12550856885) (lf 725164211797442572) (lf 12550856885) (lf 12550856885)) (node (lf 120410953392339) (lf 738668406630416398) (lf 120410953392339) (lf 120410953392339)) (lf 3408145)) (node (node (lf 14429659271) (lf 9298140890235679752232) (lf 14429659271) (lf 14429659271)) (node (lf 12685058205) (lf 765700457674129434) (lf 12685058205) (lf 12685058205)) (node (lf 14832853205) (lf 115460129767444) (lf 14832853205) (lf 14832853205)) (lf 3490121)) (node (node (lf 270367) (lf 9150666020136072118318) (lf 270367) (lf 270367)) (node (lf 8412670170696942895236) (lf 909834887673495620) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15503777959) (lf 6272640672762163413028) (lf 15503777959) (lf 15503777959)) (lf 954876383787122766))) (node (node (node (lf 40133852274697) (lf 7895981166252251250712) (lf 40133852274697) (lf 40133852274697)) (node (lf 129205167022219) (lf 9372026969911710318676) (lf 129205167022219) (lf 129205167022219)) (node (lf 936861435992506508) (lf 111059801817096) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 8523849819) (lf 127556503011396) (lf 8523849819) (lf 8523849819))) (node (node (lf 1171471) (lf 9150485867354883948574) (lf 1171471) (lf 1171471)) (node (lf 1098981675520925860) (lf 1157552656979132428) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 1098999269854716100) (lf 90169483231246) (lf 1098999269854716100) (lf 1098999269854716100)) (lf 3359007)) (node (node (lf 12416393353) (lf 7527109346167288709164) (lf 12416393353) (lf 12416393353)) (node (lf 12819325087) (lf 1157516374705487908) (lf 12819325087) (lf 12819325087)) (node (lf 8523603999) (lf 1071967769371164692) (lf 8523603999) (lf 8523603999)) (lf 3318163)) (node (node (lf 95119098552453) (lf 9371900852629469298742) (lf 95119098552453) (lf 95119098552453)) (node (lf 7896134315035445444742) (lf 141301338685514) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 136904835670185) (lf 8560172045895129923620) (lf 136904835670185) (lf 136904835670185)) (lf 7379400270195359711248))) (node (node (node (lf 110511187435657) (lf 6420178592157042720796) (lf 110511187435657) (lf 110511187435657)) (node (lf 103365704237196) (lf 141296371245064) (lf 103365704237196) (lf 103365704237196)) (node (lf 122609439695047) (lf 6125012663782550487052) (lf 122609439695047) (lf 122609439695047)) (node (lf 8523735103) (lf 16376217674) (lf 8523735103) (lf 8523735103))) (node (node (lf 7600770206283894702214) (lf 7600842277067709333544) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 8120639529) (lf 1157532865903755278) (lf 8120639529) (lf 8120639529)) (node (lf 8120901657) (lf 945864782928986126) (lf 8120901657) (lf 8120901657)) (lf 3457321)) (node (node (lf 120409073868939) (lf 9298086849239174463532) (lf 120409073868939) (lf 120409073868939)) (node (lf 2105535) (lf 765703206922960934) (lf 2105535) (lf 2105535)) (node (lf 1827025) (lf 90170288537626) (lf 1827025) (lf 1827025)) (lf 3244399)) (node (node (lf 161631296618535) (lf 9371873833230728282170) (lf 161631296618535) (lf 161631296618535)) (node (lf 110514274869385) (lf 630578715964833800) (lf 110514274869385) (lf 110514274869385)) (node (lf 200119438671916) (lf 7231889380094826070054) (lf 200119438671916) (lf 200119438671916)) (lf 6420241635954756255760))) (node (node (node (lf 11476885643) (lf 7379508363183486566428) (lf 11476885643) (lf 11476885643)) (node (lf 131403384971407) (lf 1157518571849728008) (lf 131403384971407) (lf 131403384971407)) (node (lf 5436465169) (lf 945849389631750156) (lf 5436465169) (lf 5436465169)) (lf 3350935)) (node (node (lf 936836693155233932) (lf 7600959370658021179432) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 12819325099) (lf 91270269943828) (lf 12819325099) (lf 12819325099)) (node (lf 122610245066907) (lf 10334978068) (lf 122610245066907) (lf 122610245066907)) (lf 3408193)) (node (node (lf 990895282853224588) (lf 9371783754641110941742) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 178125984563269) (lf 882798996258062378) (lf 178125984563269) (lf 178125984563269)) (node (lf 1925351) (lf 1098986071553245210) (lf 1925351) (lf 1925351)) (lf 3187075)) (node (node (lf 57727112241189) (lf 9371873840927309676616) (lf 57727112241189) (lf 57727112241189)) (node (lf 181424653697099) (lf 9126969352) (lf 181424653697099) (lf 181424653697099)) (node (lf 9372026984762365821102) (lf 8781559997477323096102) (lf 9372026984762365821102) (lf 9372026984762365821102)) (lf 9371729694952907980816)))) (node (node (node (node (lf 9597689991) (lf 9372062961325334003728) (lf 9597689991) (lf 9597689991)) (node (lf 1342104577880981547) (lf 9372026965513663807564) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 44535388872717) (lf 7231889363602151653384) (lf 44535388872717) (lf 44535388872717)) (node (lf 2039929) (lf 130853293113386) (lf 2039929) (lf 2039929))) (node (node (lf 112710479126669) (lf 7895990176750040891422) (lf 112710479126669) (lf 112710479126669)) (node (lf 1523894) (lf 747686058225090572) (lf 1523894) (lf 1523894)) (node (lf 119861130453186) (lf 134149948211214) (lf 119861130453186) (lf 119861130453186)) (lf 3522833)) (node (node (lf 14429905031) (lf 9298275998224501112872) (lf 14429905031) (lf 14429905031)) (node (lf 16980091037) (lf 891801247240732698) (lf 16980091037) (lf 16980091037)) (node (lf 14832804045) (lf 909834881834975252) (lf 14832804045) (lf 14832804045)) (lf 3244363)) (node (node (lf 1319071) (lf 9372080992216517935150) (lf 1319071) (lf 1319071)) (node (lf 1468220762757857351) (lf 1157555959272161348) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 66528037642281) (lf 945847192219074596) (lf 66528037642281) (lf 66528037642281)) (lf 1135043458626453624))) (node (node (node (lf 1188989886728962057) (lf 9371765728147973521432) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 1053944579064422538) (lf 9372026971011221946454) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 1695823) (lf 16375676936) (lf 1695823) (lf 1695823)) (node (lf 8389353531) (lf 8781560015069509140550) (lf 8389353531) (lf 8389353531))) (node (node (lf 43433863667727) (lf 9298077834343338311710) (lf 43433863667727) (lf 43433863667727)) (node (lf 12416639143) (lf 17248124940) (lf 12416639143) (lf 12416639143)) (node (lf 14564384979) (lf 91268994875406) (lf 14564384979) (lf 14564384979)) (lf 3522847)) (node (node (lf 2080612379) (lf 9371783753541599313964) (lf 2080612379) (lf 2080612379)) (node (lf 17114325175) (lf 1157532867380150308) (lf 17114325175) (lf 17114325175)) (node (lf 17114587355) (lf 16376283156) (lf 17114587355) (lf 17114587355)) (lf 3473761)) (node (node (lf 125905424130181) (lf 9372062982216054931510) (lf 125905424130181) (lf 125905424130181)) (node (lf 1646665) (lf 1157555959674814538) (lf 1646665) (lf 1646665)) (node (lf 9150634525732254580904) (lf 108862657576996) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 6198817656675055681552))) (node (node (node (lf 7379382255801213173892) (lf 6346436651858344083484) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 25841409253391) (lf 725156514947497992) (lf 25841409253391) (lf 25841409253391)) (node (lf 131405532717199) (lf 8559982881516640485388) (lf 131405532717199) (lf 131405532717199)) (node (lf 1153061708313116862) (lf 1999058) (lf 1153061708313116862) (lf 1153061708313116862))) (node (node (lf 7600842271574514024582) (lf 9371729708147047514152) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 12416639129) (lf 1157536164438687758) (lf 12416639129) (lf 12416639129)) (node (lf 14564384921) (lf 8560199055398266290190) (lf 14564384921) (lf 14564384921)) (lf 3195179)) (node (node (lf 981886983818403978) (lf 9371927868729675431980) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 1515681) (lf 891803996489564198) (lf 1515681) (lf 1515681)) (node (lf 1810641) (lf 945847191547985946) (lf 1810641) (lf 1810641)) (lf 3457393)) (node (node (lf 96218610196615) (lf 9371927876426256826426) (lf 96218610196615) (lf 96218610196615)) (node (lf 128106595147913) (lf 639585915219591176) (lf 128106595147913) (lf 128106595147913)) (node (lf 69826572574799) (lf 8560054953404329705510) (lf 69826572574799) (lf 69826572574799)) (lf 7600833256674315042832))) (node (node (node (lf 24740957921293) (lf 9371783744745506291740) (lf 24740957921293) (lf 24740957921293)) (node (lf 855780147877691534) (lf 1157533965012746248) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 5436416017) (lf 945864782794768396) (lf 5436416017) (lf 5436416017)) (lf 3514795)) (node (node (lf 18388041748) (lf 8855337967672552390696) (lf 18388041748) (lf 18388041748)) (node (lf 4094124061) (lf 107762944606228) (lf 4094124061) (lf 4094124061)) (node (lf 999920078253867162) (lf 1071946878649925652) (lf 999920078253867162) (lf 999920078253867162)) (lf 3547567)) (node (node (lf 10551816850933027127310) (lf 9371846805035894243374) (lf 10551816850933027127310) (lf 10551816850933027127310)) (node (lf 125907840344261) (lf 909820594022334506) (lf 125907840344261) (lf 125907840344261)) (node (lf 16443580645) (lf 1098987171064889370) (lf 16443580645) (lf 16443580645)) (lf 3383707)) (node (node (lf 89464347826477860678565896) (lf 8855419050058031251528) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 113813212455051) (lf 945840593270161416) (lf 113813212455051) (lf 113813212455051)) (node (lf 7584211049) (lf 14094221350) (lf 7584211049) (lf 7584211049)) (lf 7600959357463881646096))))) (node (node (node (node (node (lf 1138823) (lf 9371846788543219826704) (lf 1138823) (lf 1138823)) (node (lf 128105521160359) (lf 9372062992111659581512) (lf 128105521160359) (lf 128105521160359)) (node (lf 120410416439435) (lf 6125057697579801018376) (lf 120410416439435) (lf 120410416439435)) (node (lf 139104933028053) (lf 1098986072626987050) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 1207006484530069517) (lf 9298140883638609985564) (lf 1207006484530069517) (lf 1207006484530069517)) (node (lf 3288719405) (lf 1157555955245629448) (lf 3288719405) (lf 3288719405)) (node (lf 14027448465) (lf 111060070252556) (lf 14027448465) (lf 14027448465)) (lf 3293449)) (node (node (lf 29139004497941) (lf 9371864816135868874792) (lf 29139004497941) (lf 29139004497941)) (node (lf 4094009373) (lf 141302814277652) (lf 4094009373) (lf 4094009373)) (node (lf 6241869853) (lf 891803990382395412) (lf 6241869853) (lf 6241869853)) (lf 3342661)) (node (node (lf 12819095707) (lf 8855364992568851546158) (lf 12819095707) (lf 12819095707)) (node (lf 125908377247941) (lf 1071950180607967274) (lf 125908377247941) (lf 125908377247941)) (node (lf 15369543845) (lf 14094123034) (lf 15369543845) (lf 15369543845)) (lf 981891931754414110))) (node (node (node (lf 11208351879) (lf 7600770210677578252312) (lf 11208351879) (lf 11208351879)) (node (lf 102816082665643) (lf 9298140911126400680014) (lf 102816082665643) (lf 102816082665643)) (node (lf 114912724082885) (lf 8560172030501967134728) (lf 114912724082885) (lf 114912724082885)) (node (lf 136905641238745) (lf 8781560013969997512772) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 112711552966797) (lf 8043618172535514284062) (lf 112711552966797) (lf 112711552966797)) (node (lf 12416622757) (lf 1157532865769537548) (lf 12416622757) (lf 12416622757)) (node (lf 119311307530437) (lf 84671925010446) (lf 119311307530437) (lf 119311307530437)) (lf 3522841)) (node (node (lf 117659959279750) (lf 7600842279266732589100) (lf 117659959279750) (lf 117659959279750)) (node (lf 4228309039) (lf 141301338292250) (lf 4228309039) (lf 4228309039)) (node (lf 16980353181) (lf 13153894420) (lf 16980353181) (lf 16980353181)) (lf 3424597)) (node (node (lf 29140078370853) (lf 9372026952319524274228) (lf 29140078370853) (lf 29140078370853)) (node (lf 118211393167559) (lf 115462009790534) (lf 118211393167559) (lf 118211393167559)) (node (lf 136904835915977) (lf 7231889378995314442276) (lf 136904835915977) (lf 136904835915977)) (lf 6420151563962208682000))) (node (node (node (lf 84122371432581) (lf 8855355973274968883224) (lf 84122371432581) (lf 84122371432581)) (node (lf 3020201997) (lf 9298276025712291807322) (lf 3020201997) (lf 3020201997)) (node (lf 61029271330887) (lf 882782497342128140) (lf 61029271330887) (lf 61029271330887)) (node (lf 1702429936700833850) (lf 1099009164250562630) (lf 1702429936700833850) (lf 1702429936700833850))) (node (node (lf 113811198713999) (lf 9372062969021915398174) (lf 113811198713999) (lf 113811198713999)) (node (lf 1499303) (lf 738678859104550926) (lf 1499303) (lf 1499303)) (node (lf 999917878962176198) (lf 8560054940210190172174) (lf 999917878962176198) (lf 999917878962176198)) (lf 3326245)) (node (node (lf 50031738724379) (lf 8043699245025388494892) (lf 50031738724379) (lf 50031738724379)) (node (lf 516153) (lf 115459728089124) (lf 516153) (lf 516153)) (node (lf 778329) (lf 134156391399444) (lf 778329) (lf 778329)) (lf 3211625)) (node (node (lf 1026919682631073957) (lf 8043699252721969889338) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 57729259986953) (lf 2105554) (lf 57729259986953) (lf 57729259986953)) (node (lf 15772246187) (lf 1044950573277577252) (lf 15772246187) (lf 15772246187)) (lf 7600770206279531741200))) (node (node (node (lf 9597722763) (lf 7379472334386467536924) (lf 9597722763) (lf 9597722763)) (node (lf 61027123585039) (lf 141296371138568) (lf 61027123585039) (lf 61027123585039)) (node (lf 8191291231262545068174) (lf 945846091096817676) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 1056881)) (node (node (lf 82208726765350394861289480) (lf 9371765736944066543656) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 12416524441) (lf 1157555955648282638) (lf 12416524441) (lf 12416524441)) (node (lf 1794139) (lf 14094024718) (lf 1794139) (lf 1794139)) (lf 3457327)) (node (node (lf 85837127663781805736280084) (lf 9372080991117006307372) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1630403) (lf 1044926383820439590) (lf 1630403) (lf 1630403)) (node (lf 1777825) (lf 7305676349792728727578) (lf 1777825) (lf 1777825)) (lf 3375481)) (node (node (lf 1035927981531660455) (lf 9372062984415078187066) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 8560262142083443769540) (lf 78074452492296) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1648386740299874350) (lf 8560172046994641551398) (lf 1648386740299874350) (lf 1648386740299874350)) (lf 7527055287578597376016)))) (node (node (node (node (lf 9463472261) (lf 8855355968876922372112) (lf 9463472261) (lf 9463472261)) (node (lf 128104447385737) (lf 9298086866831360507980) (lf 128104447385737) (lf 128104447385737)) (node (lf 8634058123378647646346) (lf 8560027915313891016712) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 134705544077493) (lf 108863060230186) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 95118293049483) (lf 6346436652957855711262) (lf 95118293049483) (lf 95118293049483)) (node (lf 3288670225) (lf 1157503178955145228) (lf 3288670225) (lf 3288670225)) (node (lf 16174948553) (lf 127552744914956) (lf 16174948553) (lf 16174948553)) (lf 3293453)) (node (node (lf 12282224793) (lf 9150548923247225389096) (lf 12282224793) (lf 12282224793)) (node (lf 12685107357) (lf 738678859909857306) (lf 12685107357) (lf 12685107357)) (node (lf 8389369933) (lf 11140382740) (lf 8389369933) (lf 8389369933)) (lf 3293511)) (node (node (lf 14966841503) (lf 8855419035764380090414) (lf 14966841503) (lf 14966841503)) (node (lf 8412670172896167502018) (lf 17248370730) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15638257831) (lf 1099009161297772570) (lf 15638257831) (lf 15638257831)) (lf 927851487487967304))) (node (node (node (lf 13356032135) (lf 7379454317788934766616) (lf 13356032135) (lf 13356032135)) (node (lf 102816082649227) (lf 9372026966613175435342) (lf 102816082649227) (lf 102816082649227)) (node (lf 121509793849485) (lf 108860778528776) (lf 121509793849485) (lf 121509793849485)) (node (lf 1153058409375531192) (lf 1071972173189333060) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 7527046286980976582794) (lf 7822320294045380313118) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 16443154597) (lf 1157536164304470028) (lf 16443154597) (lf 16443154597)) (node (lf 134704470319301) (lf 945846091231035406) (lf 134704470319301) (lf 134704470319301)) (lf 3473693)) (node (node (lf 10330573028833030774804) (lf 9297942734051098345516) (lf 10330573028833030774804) (lf 10330573028833030774804)) (node (lf 8523341855) (lf 10805788698) (lf 8523341855) (lf 8523341855)) (node (lf 6376054863) (lf 134153706717204) (lf 6376054863) (lf 6376054863)) (lf 3424599)) (node (node (lf 160532187643941) (lf 9371846809433940754486) (lf 160532187643941) (lf 160532187643941)) (node (lf 118210990497927) (lf 141303620354118) (lf 118210990497927) (lf 118210990497927)) (node (lf 128108474212521) (lf 1098971778572959780) (lf 128108474212521) (lf 128108474212521)) (lf 5829873768000938803216))) (node (node (node (lf 110511187370117) (lf 9372026936926361485336) (lf 110511187370117) (lf 110511187370117)) (node (lf 103915460010125) (lf 9372063014101892137072) (lf 103915460010125) (lf 103915460010125)) (node (lf 114912858300559) (lf 1071933684510261260) (lf 114912858300559) (lf 114912858300559)) (node (lf 1153060609204125884) (lf 8781695125257353756746) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 113811198697607) (lf 8043555127638289121320) (lf 113811198697607) (lf 113811198697607)) (node (lf 8120639543) (lf 765700456868823054) (lf 8120639543) (lf 8120639543)) (node (lf 8120901717) (lf 8560172033800502018062) (lf 8120901717) (lf 8120901717)) (lf 3309863)) (node (node (lf 102815008776331) (lf 9371864818334892130348) (lf 102815008776331) (lf 102815008776331)) (node (lf 1564861) (lf 1157555957124677668) (lf 1564861) (lf 1564861)) (node (lf 106390194915959185433296928) (lf 945846092036341786) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3309933)) (node (node (lf 1368103) (lf 8043708259921224646714) (lf 1368103) (lf 1368103)) (node (lf 114912455614661) (lf 141303620681838) (lf 114912455614661) (lf 114912455614661)) (node (lf 7583932461) (lf 127554355527716) (lf 7583932461) (lf 7583932461)) (lf 6420223621556246741008))) (node (node (node (lf 10403045515) (lf 7527055294175667142684) (lf 10403045515) (lf 10403045515)) (node (lf 131403384971431) (lf 747686057956655112) (lf 131403384971431) (lf 131403384971431)) (node (lf 8781650092016033906830) (lf 8560036924712169029644) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 2105585)) (node (node (lf 79724190736521) (lf 9150422822457658785832) (lf 79724190736521) (lf 79724190736521)) (node (lf 12685107371) (lf 88521021014036) (lf 12685107371) (lf 12685107371)) (node (lf 121510733439179) (lf 130851414065166) (lf 121510733439179) (lf 121510733439179)) (lf 3359031)) (node (node (lf 990879889489084556) (lf 8043618181331607306286) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 46734412161093) (lf 141303620091942) (lf 46734412161093) (lf 46734412161093)) (node (lf 1892581) (lf 93468823470106) (lf 1892581) (lf 1892581)) (lf 3473785)) (node (node (lf 1384489) (lf 9371864833728054919240) (lf 1384489) (lf 1384489)) (node (lf 1663051) (lf 115457847885832) (lf 1663051) (lf 1663051)) (node (lf 9372026984762366017742) (lf 8781541983078813581350) (lf 9372026984762366017742) (lf 9372026984762366017742)) (lf 8043564121643404345360)))) (node (node (node (node (lf 13221601413) (lf 8043708236831480463376) (lf 13221601413) (lf 13221601413)) (node (lf 1044936279962452104) (lf 9150566957436944203852) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 42336231399437) (lf 945847190340026376) (lf 42336231399437) (lf 42336231399437)) (node (lf 1117027413064843444) (lf 14094254122) (lf 1117027413064843444) (lf 1117027413064843444))) (node (node (lf 95117487743109) (lf 7527046288075924013086) (lf 95117487743109) (lf 95117487743109)) (node (lf 12483739828) (lf 1157509776025010188) (lf 12483739828) (lf 12483739828)) (node (lf 981902380739748034) (lf 882783596853755918) (lf 981902380739748034) (lf 981902380739748034)) (lf 3440913)) (node (node (lf 14429905049) (lf 9371927866530652176424) (lf 14429905049) (lf 14429905049)) (node (lf 16980091061) (lf 1157518573057687578) (lf 16980091061) (lf 16980091061)) (node (lf 14832853197) (lf 1071950177184858132) (lf 14832853197) (lf 14832853197)) (lf 3539273)) (node (node (lf 270365) (lf 9298239972726016966702) (lf 270365) (lf 270365)) (node (lf 8412670172895966150788) (lf 1157536168062566468) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1071984270166769830) (lf 7231871364596804927524) (lf 1071984270166769830) (lf 1071984270166769830)) (lf 981897981551394894))) (node (node (node (lf 40134926016521) (lf 7379481339386699038744) (lf 40134926016521) (lf 40134926016521)) (node (lf 837765199746654346) (lf 9298276022413756923988) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 990906280989769868) (lf 1044950571398529032) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 8523849787) (lf 130855037943876) (lf 8523849787) (lf 8523849787))) (node (node (lf 25840603766799) (lf 9298059819944828796958) (lf 25840603766799) (lf 25840603766799)) (node (lf 1499191) (lf 1157555955514064908) (lf 1499191) (lf 1499191)) (node (lf 1761367) (lf 7231871352502177021966) (lf 1761367) (lf 1761367)) (lf 3408159)) (node (node (lf 14563877001) (lf 7600896322462261133356) (lf 14563877001) (lf 14563877001)) (node (lf 17114325179) (lf 765702107411333156) (lf 17114325179) (lf 17114325179)) (node (lf 105785658223678075989245982) (lf 134153975185428) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 3342687)) (node (node (lf 125905692598437) (lf 9371909859828724056118) (lf 125905692598437) (lf 125905692598437)) (node (lf 8486430125394151096454) (lf 1044946175029739594) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 9150666052579048063176) (lf 8781532974780047196196) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 7600761199080276983824))) (node (node (node (lf 110512261177481) (lf 7379409283991684235292) (lf 110512261177481) (lf 110512261177481)) (node (lf 103365704188044) (lf 10805583892) (lf 103365704188044) (lf 103365704188044)) (node (lf 131405532717255) (lf 6272586616372495335436) (lf 131405532717255) (lf 131405532717255)) (node (lf 14093889002892771967038) (lf 134155989565544) (lf 14093889002892771967038) (lf 14093889002892771967038))) (node (node (lf 7600842263877932630150) (lf 7822203205952626606120) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 8120639513) (lf 891801246435426318) (lf 8120639513) (lf 8120639513)) (node (lf 14564384981) (lf 8560181040999756775438) (lf 14564384981) (lf 14564384981)) (lf 3506473)) (node (node (lf 837756402579759242) (lf 9371873825534146887724) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 1548473) (lf 1157518573862993958) (lf 1548473) (lf 1548473)) (node (lf 2105567) (lf 6272640667264605274138) (lf 2105567) (lf 2105567)) (lf 3309935)) (node (node (lf 161631833489447) (lf 8855419042361449857082) (lf 161631833489447) (lf 161631833489447)) (node (lf 114912455614601) (lf 5682227753418909384712) (lf 114912455614601) (lf 114912455614601)) (node (lf 200118633070636) (lf 7305676356389798494246) (lf 200118633070636) (lf 200118633070636)) (lf 6862963493724590800912))) (node (node (node (lf 13624369291) (lf 9371765730346996776988) (lf 13624369291) (lf 13624369291)) (node (lf 105015105872015) (lf 882794046778015752) (lf 105015105872015) (lf 105015105872015)) (node (lf 7583965261) (lf 93467883945996) (lf 7583965261) (lf 7583965261)) (lf 3416479)) (node (node (lf 936836693155233928) (lf 7822320299542938452008) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 12819325083) (lf 141298384551956) (lf 12819325083) (lf 12819325083)) (node (lf 120410684874907) (lf 747687700647411732) (lf 120410684874907) (lf 120410684874907)) (lf 3440961)) (node (node (lf 1302559) (lf 7600959373956556062766) (lf 1302559) (lf 1302559)) (node (lf 178126521434181) (lf 1157532867782803498) (lf 178126521434181) (lf 178126521434181)) (node (lf 1892547) (lf 107762474844186) (lf 1892547) (lf 1892547)) (lf 3219847)) (node (node (lf 57727112241161) (lf 9371900862525073948744) (lf 57727112241161) (lf 57727112241161)) (node (lf 181425459003467) (lf 6125012661583527231496) (lf 181425459003467) (lf 181425459003467)) (node (lf 9372026984762097385646) (lf 111061815083046) (lf 9372026984762097385646) (lf 9372026984762097385646)) (lf 7379508356586416799760)))) (node (node (node (node (lf 1122439) (lf 9372080975723843518480) (lf 1122439) (lf 1122439)) (node (lf 1342104577880981547) (lf 9298276018015710412876) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 6241755205) (lf 8560054936911655288840) (lf 6241755205) (lf 6241755205)) (node (lf 1693423836756508728) (lf 16375955498) (lf 1693423836756508728) (lf 1693423836756508728))) (node (node (lf 112711552868493) (lf 8043564129339985739806) (lf 112711552868493) (lf 112711552868493)) (node (lf 1482805) (lf 1157516373094875148) (lf 1482805) (lf 1482805)) (node (lf 1744981) (lf 9529622542) (lf 1744981) (lf 1744981)) (lf 3391763)) (node (node (lf 100066162573446) (lf 9372062974519473537064) (lf 100066162573446) (lf 100066162573446)) (node (lf 4228341815) (lf 1157533966220705818) (lf 4228341815) (lf 4228341815)) (node (lf 16980353237) (lf 115461874810900) (lf 16980353237) (lf 16980353237)) (lf 3293515)) (node (node (lf 1319069) (lf 9371765743541136310324) (lf 1319069) (lf 1319069)) (node (lf 1468220762757857351) (lf 141303620337732) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 62129453998121) (lf 8560036937906308562980) (lf 62129453998121) (lf 62129453998121)) (lf 1144050657881211000))) (node (node (node (lf 92918464454791) (lf 7379535382582227583000) (lf 92918464454791) (lf 92918464454791)) (node (lf 1417261) (lf 9372081014206750490710) (lf 1417261) (lf 1417261)) (node (lf 52232104534087) (lf 6051171644292049518604) (lf 52232104534087) (lf 52232104534087)) (node (lf 1040475) (lf 111063962566726) (lf 1040475) (lf 1040475))) (node (node (lf 1216014783430770703) (lf 8043708244528061857822) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 1515703) (lf 88520215658510) (lf 1515703) (lf 1515703)) (node (lf 14564384967) (lf 7231889366900686536718) (lf 14564384967) (lf 14564384967)) (lf 3178789)) (node (node (lf 32437673631771) (lf 7527172396562072010796) (lf 32437673631771) (lf 32437673631771)) (node (lf 12819226783) (lf 891802896977936420) (lf 12819226783) (lf 12819226783)) (node (lf 14967070879) (lf 1720340) (lf 14967070879) (lf 14967070879)) (lf 3490145)) (node (node (lf 99517413499013) (lf 9372080996614564446262) (lf 99517413499013) (lf 99517413499013)) (node (lf 44535120453701) (lf 141303620386890) (lf 44535120453701) (lf 44535120453701)) (node (lf 9150666052579047833768) (lf 945866983428669476) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 6346391609265000529936))) (node (node (node (lf 7379454313395251101828) (lf 6420223628153316507676) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 61026049810471) (lf 1157502079175065608) (lf 61026049810471) (lf 61026049810471)) (node (lf 122609439662223) (lf 8781343810401557757964) (lf 122609439662223) (lf 122609439662223)) (node (lf 2105473) (lf 130857453863016) (lf 2105473) (lf 2105473))) (node (node (lf 1187857) (lf 7379508369780556333096) (lf 1187857) (lf 1187857)) (node (lf 16711622839) (lf 115459526606862) (lf 16711622839) (lf 16711622839)) (node (lf 14564368585) (lf 111060204470286) (lf 14564368585) (lf 14564368585)) (lf 3244331)) (node (node (lf 981886983952621706) (lf 9298239971626505338924) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 2105529) (lf 1157533967026012198) (lf 2105529) (lf 2105529)) (node (lf 2105565) (lf 8560036932408750424090) (lf 2105565) (lf 2105565)) (lf 3482023)) (node (node (lf 127005338443943) (lf 9150666026733141884986) (lf 127005338443943) (lf 127005338443943)) (node (lf 128107132035269) (lf 5682236760618164142088) (lf 128107132035269) (lf 128107132035269)) (node (lf 69826572574767) (lf 8781415882289246978086) (lf 69826572574767) (lf 69826572574767)) (lf 7895981161854204739600))) (node (node (node (lf 42333143965709) (lf 7527172387765978988572) (lf 42333143965709) (lf 42333143965709)) (node (lf 1071961176664260774) (lf 909815644542287880) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 7583965201) (lf 8781541968785162420236) (lf 7583965201) (lf 7583965201)) (lf 3547567)) (node (node (lf 1946361877) (lf 9298059825442386935848) (lf 1946361877) (lf 1946361877)) (node (lf 8389107771) (lf 108862456250388) (lf 8389107771) (lf 8389107771)) (node (lf 999920078253801626) (lf 134151424737300) (lf 999920078253801626) (lf 999920078253801626)) (lf 3178821)) (node (node (lf 10551960982613844549658) (lf 8855355985369596788782) (lf 10551960982613844549658) (lf 10551960982613844549658)) (node (lf 112713432342661) (lf 1157536166317735978) (lf 112713432342661) (lf 112713432342661)) (node (lf 15638241477) (lf 108861986488346) (lf 15638241477) (lf 15638241477)) (lf 3473791)) (node (node (lf 101716168335525) (lf 9150566955237920948296) (lf 101716168335525) (lf 101716168335525)) (node (lf 129207314784459) (lf 8559982879317617229832) (lf 129207314784459) (lf 129207314784459)) (node (lf 7584211025) (lf 127554489745446) (lf 7584211025) (lf 7584211025)) (lf 7822320286348798918672))))))
set_option maxRecDepth 524288 in
private def p31274 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1a5433b86ab02d205ac7c584d5107a3c047c84f7f8cd219b44de856506c20d7c16b8f951efd3e7e049800c9f3b19b43358f9d150a2a242be86109f3b19a433689bd136a133c33589bf0cbe18943b7867b0daa1dac33c86970cde26ec2e589b10b9a24cc2b4855f06b63e4c7c4843b04ae0df41f281a5179607f430d81b311cd3e2603d809f0ff2066c7c44f9b87463e661bb8f979d361c227cac2d505ae239c02c883c9f270a4414988e700ae1fe27c8c56506c20d7c09c4f8f8cd219bc4dd866b137e0dec7c6c5cb13613e2e09d86690cda26f433789bb0cd626fc32f85690abe0d841ad817110ee18940b0876b0b9a172c33c893313621a5c21d809f0ff20a4c7c4c47f01d93e1e2768bb49f0b1a840974f8390ee029c0ba4f819efa1fe40198f7f827220f27bec56906c2027c07c4f7b9ef60de21b8c3711ef71c1c7bcc6c703613dde77b81d69eeb1b147b9c7350e091a9e33f86a69ed70dec3084ebf808a26ce028800c8bef01bc74645f58bee15d42fa496b8cd20d6c2af836102ea21dc3c685690aae2aec5858161165a3dcc7b58ebf1eea25ac0068baf00de01dc5748467177e110c4d94f75961619a41ad855f06c205d443b8f6d01fe20f27b9c66906b6157c1b0817510ee2aec5858161165a3dc617c829c9edb15941b0835f003e04e24b5c6690f1a157c1b0835f06b62c2c0ba887712d6003475f82b51ed60be414b4ebf8cd215941b0835f1d7e00444da8139021220f27b5cb8b157619a41ad8f6d16a125ae55d86690ad20d841ad896b00ea01bc2ca80f51ed607ac3fc820100fa09444994f6f80ea00327b6c251048224ca4b5cb6f0cd20d5403a806f17162ba413e825d12d53dae57486690ad20d8454480f701c21fe27b4c5851d65285e337866d142e172c5204f6780de057a7b2c59107753d8e0c281589ec301a40064f5f8ad2159400b800f07d93d7601d8f5b8d921a0e3ba86829eb3000c2af836106b60564775c09502e91b463688eeb07453d5e1aa802f005209f27aac3550056009413e4f53898a0eea7a8c06f0019053e19a814f03213cfe0d98f3e9e9f06cc10845298cca132c294854e87770d9c1dd4f3389123cca79bc5570cd23cda7a6c483001a3ce41b283e89e970d542ab81909e8701a40564823817602e44114f3386f60fa2796c0691e6600340ab83331e590f461b284830a763d0c1e8856d07f6137c1cb46058cde123c3024f4983ba0842553caa5154e0d8a7a3c37b0a3a10ca7a2c66f0c093d0e28a8517072d2bce5798af106c53d061fd8466904f209c05b8838915b17f42f243d189060f442b6489b915a02ec05c889a915b22b405b89769e7f084410b858f03d93cf61b283949e7706cc10b43d187a2119a79cc3670756003279bc46708da170c2f84f358b9215ea799c06901513cc633f87429e5f19e43b54f179e2e058a796c22703ba09f2795c77b0e491cfe33e873f0a9d3ca63bd86e89e4f085401783ea9e4b2cf459d83629e4715fc1ca4f2185860a7278fc31303662a6654d8a9906c53c7618981b304a11bae0b582a50d5a1db43754f1b8b1e15ea78cc58708613c5e358834d0cfa1be278acaf515ee0d8a5aacb5516ae0d8a57dcaf915f60d8a789c3f51d5f3abc1114f1186660bea330c3690b8e104232bc6610cad3c3e3bd86aa8cc7198c33385d48ef31d943bc4f0d80d6092c0544f0b8b0a15ea784c6db0e971dd43a54f078cde19ac3348a310bbe28b2782c25f04ca2b42781c66f0cd619a44ce89990b96260a780c5690abe007c0068013001e10ea77fc35b0032005c12b48ef8ad20d8404f80f491db19bc33688ef11d2166c4764ee39dc60e8277ec7350e1d1b7e25b81268ce719cc36f4efb84ba089277cc1d5035e3bde75d86c89477019c76246e38cde19b451d46758cea1b8a77ac6e306ea19d43834ef387f23abc1124ef19d460e82777c6750da13bb636883a51dd719d43884ee9898a00b40934ee783de07dc0fa8a8b16a600440e44ee58cde19b42db85b9077a07bc1d081d51dc71c3c39a86ce9dc3162c2db4edf877a0f0c1e38ba11516004c1c94edd802600324dcc66f0cda167c2d089b89477167c2d08a3a9db7004c742471d8eca1c72363c6750d8d3b661b48017085a0e5a76bc35b00da005c216825301613b560d88ed39d761b6a768c01f00193b3e12f82209d9b07d40d74ecb84ca0762764cbd108822ec2763c3c307413b1600b800c9d87042c5854ec18ade19bc33685690aca16341f485c09d7f15942af801909693af625786109d771dd435f468b8eea1a2a75cc04101ed3ade077801d1d6b019c06b4eb38cda19ac15786129d273ab41fc492f8cde19ac749892e9d633a741ba4eaf8dc23ab639a871e8ce319c43658e959d2a0a72755c06700520032754c4411d4f0fe4752c3a51d4739fc38d4ea1882a3a7e1fb83791d3b1c6474dc7750dfd3a6615b829c9d2f013c09c4e95856e0762749c66f0cd6173c2e88996925f24bc2e5892c9d231b7433886cb03a93a3e0338e8d804a0032745c16101113a2600785791d0f019c742c01d00193a0e033800c9d0310541bc4e7f8eee1c2a36fc6df044539f63b286de9cf739bc1124e798af239de262849c9ceb173c2e88a429ce7097c738ce671cdf0764736c6dd1cd71ddc3654e698cde19a413785f09ccf097c1124e6584be0762731c3a707cd) (ReplayFast.packedGroup 6 0x3e16334856506c20d7c4d189b11e5319b43348a2105a619ac511830504ce00540d2855f06c20d6c26a8f29020e220c0b880691f0a3e9633b86e905413e16336866914420b4c3c9865f0ed218942cc8f2700193ca6336866914421354169866b14460c140cd81a5054a1ba433b8f8484cf06943368669144219ac511866f143a15a42b2855f06c20d7c1ad82670b32166c2ce89ef120e1b4c409819b1f2609540d989a3060a05d44418f2907d6085409c8595109639a408385fd16113ca6169803100b2212c26a810702660a9479486a09cd317147344f278ad215941af80451e4d3e5601782149f2719a43378a1d0cd63e8c5114f819f4a268a369c56906c2015c07c42679f2a3e4c33785810cda16e42c586691442241c16a85c11f3a0694334866b14460d6c2af836102ea220c18481970aca0d7c7d4881304ce00c47c042678cde19a450e847f0522197c1aa81fd0da619e434b86f70eb603ac1a68601016a099c1428f029f5319bc3348a1d052219b4510865f0ad20d8407c803100aa07f442586d509aa3e9e33d876f0c493e563348f95134619ac511866f143a3e960d98fa38b9a253a7cec5810cde19b42c782030b713e56334866b144619b451082d3060a069432f82a10dd219dc3b4861e9f273da45e54f8d899618927c4cf6904a13e0e4098f81806626c27bec027001929e65e78b8b0cd20d5413f8b6f04be260a508c375137f3dd40d649bd8d561dec35049bb930602ec50849b58cf61d724d8c139109526be01380f6933f0d7c1ad82b492d70d6c4b581bf001e095a4b5c56906c20d6c00688a50366017c04580f500e20952452c35b04ae01ac12948778cde19b42dc80590b6d20f6337866d17962d4410785c18b8215bc2df47f994fa29e41e18a848e2718941e6876f0ebe1c4a3c6c3650cde19a41af85990ff2166c2d0878d12351fe62cc83650cde19b4334835f149e167c48f878d875e009c006861b8032004c10b43af86be084c10a80111d09010e337866b0cd226fc4dd88a50cd219b44de8043107a0b5c33789bb075e26bc2cd84d308f619ac4df865f0ad2157c31285cb0ede26c433d87130f1a0f3430d836d08751e363348043107a0ebc4d78031006a3df43fc40438cd219bc4dd866b137e21dc2e589b1133e010c3c685650abe12d47b68eff001a024c4b5499f8cd219bc4dd866b114a26fa473c20f039121de334866f137619ac4df88a511ce15f4336866b0cde0ebc2db86130b1e1704334878d06be0d6c7a781b30062094c12b806b001e186c499883c8c3701ec334866f137619b44de83af135e166c269847b0cbe0b5c312876b0cf2186c0cc869710ee026c3fc829301d9186e03d86690cde26ec33689bd075e26bc2cd84d30cd626fc30d85cb0ff2027c4d849339eda0032473c6690cde26ec33589bf0cda26f41d789af0b36172c4d885cd1266134c3c6856506c20d7c473807b013e029c04987f910ee186c16b899e91cf19a433789bb0cda26f41d789af0b362c1c33589bf0b9626c42e689330f1a15a42b2855f06c20d7c1ad825704aa10dc0ba807910ee239c4cfc83d1e0204e2473c1a50cd219bc4dd866d137a0ebc4d7859b09a6197c16b81070c4a267c3b781b30cf6239c36a8291007207f2021c6690cde26ec33689bd075e26bc2cd866b137e1e3402183951dfe22962e68932872b0e5479185831795010e3358669137e19b44de89b50cde26ec1d789af0b361e342b4855f06be172c4d88431087601b403d85cd1266027c05280a70ff221dc45282d505ae0b4c473883d133e0034021802b1e9d0ebe334866f137619ac4df83af1f193dfe336866b0b0618424dbc4b10a17131409243af8cd219bc4dd83af11ce3e24018866b137e15941b0835f0b9a3e0449943af9f1200c4334866f137619ac4df85690aca157c2e68f7f12663df43fc850b086210ec1f683e900da01ec05280a70b3221dc30d86690cda26f43c684cb136e0ebc006461b8cd619a44df83090a2619bc4dd847f0526066c33689bd0cbe0d8430d48a58cd619a44df83090a2619bc4dd847f0526066c33689bd0cbe0d84267861b8c4a1da43b586770cf21aac34b873b02d203a42a7813b02f602d47a588a48a1719a433789bb0cd626fc2e689331efe3e24018866d137a197c2b2855f06c20d7c1ad836d06f626d4267850b0c36166431287690cee1c942528139107a04247c1461b8cd619a44df837b0cda0dfc1be866f13763e2401885cd12661e342b4856506be0d6c1f58217042a00bc0d9859503da186c5e585fd179e09bc7cf82549f1319a433689bd0cde26ec33589bf0ad215941af8f890b3216744738f9307da085c2e685cb0b0e24cc4d881b306f6186c5444f938cd23e4c4d886690cde26ec33585cb137d3e4e334866f137619b44de8f890b3a239c02b87f900b220f402880451f2a3e4c3c685690abe0d841ad8f9d087610dc1bd837d1f463e94499807d10ee05cc03b800c9f4b19a433789bb0cda26f42ce88e70cd60d6c12b896b0366186a7d1c66b0cd226fc336866f13760d6c55d85cd0c3624cc7d0c1b304ad3e76334866f137611fc33689bd09aa066403d8f8f81da1a5c33c8f8b8d4604c27c4c6690cda26f433789bb0cd626fc3c685690abe17342e5893313623dfc7ce8f8f086210ec036807b013e029c3fc887703360a4c28983091f12)) (q (ReplayFast.packedGroup 6 0x19a42b4855708da2a1c2248a2e8cf7009433780e7005a15942b483e91e4e16ac00380010aae0d7c1aa8fd70a1e119c79b842d03ba09f4056824b0421143e07386690cde206c3368a4f0646213c26a819900f619ac528865f145e3f6c4cc85f501760a245738ad901d2111c220869915ba19ec216873d0226143c2a74fdb8cde19a41aa81dd04fa0a147c5c5c50bdd039e334866f1036001c0008323109e066403d891b00660a3c00f87931f1619e434b80ed01ce11d405a8a2f1e723f5a7c5c0330cd219b43378a4f05ae13540cc8f8a9fb3066409980ed0d461db434b472b89da291233ec67d0e553f5e334866f0ad20d8407b881b0aca155c23a847d08f228bc501811308ce10b41f443239eda0c8a7d4c67f0de10c8e7e9807b0cde19a43cd855f0aae0d84006806b00ce01a40368fa91e96222c4628fd50086045c51e85311fae0c8a35ac26116d90c8e33586690cde29441848513032e0d6c1aa81690d521a0435a817f06460bec4f14fd58cd619a43378a510612144c0cb855f0aae0ca47ec81690d521a0435a817f0a5a3f527ecc6690cde157c2ab8fd782823f5627f8a449fa715941b0835f001e04e27d4c55f06c20d6c7d44fd18cde19a42b4855f06c20d6c219840100e601dc1fe8a4501ea05cc7a58a2f1036222c46280b902822b127e7c7710e821a927e6c3c317413f2e5af8b7b04be2eb27e4ca89078a2e7a7bec0731ef926be2cf89ae9f8f2ea45dc844117913f16184816a90270b4c31247f990261fe45c983c717353e06337866d03de16742e08bca937719bc33489bb0b363e024ddc66f0cd226ec5014f3b86be3cea7d2c59d1f493f0e33d86988efb1df435a4fc180f200327dfc4c509313ef609989bd02d53eee23583ba9f731614309484b80d23d2a045c08b0019204e3fc83c91025099e337866b0cd2099c4258a509f6f0d6c7dac25704ce241a7d9c07904a93ec6036800c9f5f22940064f818b42246a510c58503950c16490859b060928765d08415178126ee2ce8900935f00dc54249a38cd619a43368a530cde29442b4856507da28242cd80351509260e4ce85e11461241e33586690cde29441ad82571097173c4b342678cde19a41334813878a2ea23c9c66f0cda17043348a4f109e246c50185a1060b00e454242678b9617444b0422b8cde19b42b4856506be08441f4858f0b6d044e0898fab00f63e042cc82670cda19a4510866f143a197c2b4855706be08ac7b6884b03321354312876b0cf21a5c3ad8305135e204c149847f01da03a43008031016a176c108802f03ba11b44dd430584563e04182857d04ce19a43378a1d0cd6288c2e6894f114a0d6c129866d06aa16e42ba858f0b16184c3c98295004a220e142823c8f270d6c133866d1f0219ac3378669143a241c1488a210b32044c32f822b1eda212c26a86250ed619e437b8199144617344a782530abe0d84021829d044e0be44c18171064e220c184834c8457099c334866f143a19ac51185cd129e229411587930019044e13386690cde28743358a230b9a253c452822b0f26044c006430584ce19a43378a1d0cd6288c2e6894f114a0d6c129822b1f0216643c9866d1442197c2af836106be00347b682b51096268c14d84d505ae0be41828171020e220a4d7c56906c20d7c01f89af04210c1618282a30c4a1ba43bd8768822719b43348a2105ae0b3c425811300853eb6015800c9f470f941c94f9386f23dd67ba81ae9f0719bc336858f041216e252ac0711d0908ae13386690cd6288c3378a1d06b63e8c1158f810b3219b43348a210cd6288c3378a1d0cbe15941b0835f00f6003c52a81390b9a212c4a784d505ae025c31288130ee60a4c23f80ed13df19fc34e422b8cd219ac511866f143a3eac7c9866d0cd228841b0835f006215947d5813910960b5c26a81991f02099c7c189070422163c3358a230cde2874149803513de16bc2e6894f0142220c184822a939b041c585422b86b6099c1298f810b3219a43c9866d1442197c312857b0ed608ac11686791306273437b832106993eae13386690cd6288c3378a1d06b63e8e12b8fa29f0700c433485690aca0d841af8fab01f23e0a7d5c669006219ac511866f143a15941b0835f0272212c0198f939026025c7d14f8184ce19b43348a210cde28741ad8f9304ae3e04483859d1f563d7c007809713de2a1401b88129f5719b43348a210cde28747c089070b3a099c5a68f93114a1e4c006802b16d207cc00f8a849f4b00cc5424f8184ce3e4c452835b04ae19a43c98a7986be085c10980210dd7003c00642678cd219ac511866f143a3e8c7b48f810382099c125866d0cd228843378a1d0dd6241c2ce8bcb1f3a16e42c58a789f0319b43348a210cde287437589070b3a099c00a81cb0b0a16045e546eb834a19a43368a210cd6288c3378a1d0cbe1bac4f784d30b3617344a781b313460c1416986251f4a1da2794c66d0cd6184a375c6690cd6288c3378a1d1f0219a437580591096015c79488129f0b009407b49b18ad20d8405980b100ce03da375c267002a01ec0d2866d0cd228843358a230ad215941b0835f1f0a204c07b80671f56220c0588513061206cc4d182d30dd6041c4d846eb832e1baa7d5c2670cd219ac511866f143a026c7d14f8584ce00542af836106b6037c7c281b3016602b47d4c06902e1) (ReplayFast.packedGroup 6 0x213c02c8f011f660722124c0c9021e044c00886690cde039c3cd856906c20d6c1338255049201fc40d80f500820a3e038800c8493039c7b48aba830715a42af835b00ea01dc0a8c255022310dc7ee410f834a010c33b86e90cd619a43378a51061219b4527810f02a204444d382d305410546064801101ce19bc334879b0cda293c2b483611376170455a801f02c2017c5948f5101e904460648011034a010c33b86e50cd219bc073879b036608044b08151003a099c7d581110019054633586690cde294418480e70ad20d8407a881b00fa0a3454f8249151e086433d411181ce15a42af8073086d043e064856906c2039c334866f0cd629442898197008619dc3558fc50cda293c18486e9034a04444d3810f103603d400e879b12d619a433780c9003a0044073879b0ad2157c1338fab086e0456039800c821f19bc33480df00fa043c4b0411185a60a92087c0110366017c7b68064819319bc33480430cee038c51a86ab021e0324334866f06c20d7c2b28139109e041c4d3856901ce03e440d8a030f2603940d9807d12c1043e334866f0ad20d8407380f9103619ac5288513032e157c7e2807f1f5610ec1bd8a030cd219bc2b4836101ce03e440d856506be04e45338035109d038e334866f0ad20d8407380f910361c94355866b14a2144c0cb866d149e157c26780e31f8a129403f836d08763eaa071c66f0cd215941b0835f0212038a072c6690cde15a41b080e701f2206c2b2835f14be00d4071c139109d0326334866f0ad20d8407380f91036010c33b87230d5619ac52883090a26065c2af855701920db41bd811300fe11e40b4842502760fbc27f872a819315942af8f690969010e33586690cde29440cb80e70cda293c32f85690aca0d84350876901c6269c021884f09aa0b5c098812f0062042407c8a35103600cc01a891b140603940d98961021e03241f6410f86f6174408940e58cbe0d7c10b80c98b321892021c76901ce19a4336866f149e197c2b4836101ca28f42658043103603e43b3805312360b5431140438cd219b43378a4f01ca28f407189a70222010c16a81151235010e334866f01c6269c0728a3d0dea065c33586690cde2944184865f0ed219b452784cb02220d3439c856506c20d7c09c81150086142c31240439eda0d841af85650272037c334866f0f36017c00686690cda19bc52784cb0cd62944289819701ce197c2b4855700862314298832d0a9e266423c84751f5628bc7e880cd07fa0f5423340438cde19a42ab8361021e010c18f832713c62664064814e822b0d841af8565027200c47b686690cda19bc52784cb0e721a543358a510a26065c3cd865f00b20134501847d0a9e14a40758531148a02d44628f4b02a20032088c0e70cde19a43cd856506c20d7c147828d0512246c4b089991e3a08a409c804d12650396334866f0dea19ac5288309032e19b4527865f0222045c08a88c500860b3c194834d0cd219bc07189a70d6e065c073866d149e15a42b2836106be04e407281831036014c07a87670b8202d45838ab502c205f20c1c0e70cde19a43cd828f051a0a2448d89611332013478e822900190396337866900aa016440d828f1235038e37a86b70d4219ac334866f14a20c240cb80e70cda293c32f856906c20b4c15c884f0dee151c2658a3d0222045c462804306520d340c180b501ea206c072866f0cd20d24071818302222312072c6690cde19b452786f709a6280c2658a3d0a8e1a8415c884f05a61bd435b866b14a20c240cb80e70cbe044408b88c500860ca41a68183051e039448d805914bd1d9e029805513751bde334866d0cde293c169865f0ed21882285c04f009a26ea15cc2d3032e1354083812e81cf19a4337835b0abe0d8415c80e70f363d24006806902e2222c036850b118a01ec7ea82c700851bbe0cc8fbc8d0319b43358ebc8cf31db435143238ad20d8406380f6857319a4336866f149e0c8c4278015002e3b0c16b84d50cbe003c1af8fdf042e1664312876b0cf21bdc3b386810dde15f4794850b118a3d240e78fe100860ca415c4ec38cd219bc2b2855f06be0d6c761450b9096039c334866f0f36003400b80150646213c2b2855f06be0d6c7618fd71ed2039c334866d0cde293c191884f05ae1354335865f0aca157c1af800f002e3f7c10b85990afa1894308822b0ed612c433c86f70a163f867a486690cda19bc5278323109e0b5c0cc866b14a2197c14a81db13c6266417f8321069a0a24143881b012e25827efc017001e0c8c337866d0ad215943c98f5f07d216342be85b89faf3da442580e7064619bc334879b0cda19ac1af86130afa00340078f5f042e1e4a7e4cfc9175d212e1b0806710953d26073866f0cd21e6c7eb8f4900193f7613381129faf19a43378323109e19b42b485650abe0d7c1ad8015001e005c10887931ebe0fa42c685b90afa3b0e25a82b5146a3b0c4d34f498cd619a43378a510abe155c1ad835500d601a403682fb09fe278c31e8a448d3315fc2db467b8cde19a41aa80b504ba09f44cc40e781ce00942b48361003e03da073c01f01cd143e33786690ad23cdc2fa40e781ce19a4337881b0646213c2b4835f005a19ec501803508fa009434c873d042a1fe40ee81e31e6e143a39ec66f0cda19a41af858b0b6e15c42c08f490be11a665318a7d0cde))) (q (q (ReplayFast.packedGroup 6 0x157c04d817502e201a43d086eb9ebe0032133c13306b6157c1b0809b02ea05c4034866b0cd21e843754133803e19a43358f6d10a219b4529804306c215a42b2826714123c9c1f5892100523e9407b881e813719ac334866d14a6010c1b0856901363db4428872504ce04cc50480f91e4e207c395cfa512411c9600f809a826719a4335809b1eda2144000800706c215a42b2813304ce28241f5872b005203dc05542678cd219ac7b6885102660db43368a5305ae010c32f83610ad20c1401a8f85103d04ce335866906c215a42b283ed1346282440f87f9005203da04dc6690cd6026c4d4866d14a61e8402183610ad215941af813304ce04e41f688511412268c2cd87f9103e2a1408880f70072019c490821703720032133c1330cd219ac44681970cda294c02185690aca00c413382d709aa1c942cd859d141224841f380570222207c03d829308fe3e3a392c66b0cd219b4529826709aa0b5c018872511191b56211843b1445099e01881330cd619a444681970cda294c021865f0ad21594428826707ce015402c8111103e248403d829308fe167416a80ed17861a6c2628741147e1dc47c642678cd219ac0188133013626a4446866d14a61e84021865f0ad2157c504859b09a61e6c490829105aa18943b7875f0daa07f44b5896704ce091c5118ab5086201b4780479b960e19a4335885113521e840268053001a207c3cd80fb16511e6e335866900d201d455a8f1d00fa259a099c6690cd619b452980430cfe04cc504859b178504ce334866b013626a4446866d14a61e8402183610ad215941af813302720fac4288111002e1cac4d88f3b12423e94045881e8e570114336866b1ed504ce33586690cda294c099847985aa0b5c490805910a104ce018866b0cd219b452980430cbe11e442884d50e5616744908057103e1884021847f052619ac334866d14a613540cb876b0ee21db43a086970d4a03b4099807f0212288c1bd8a388e5719ac334866d14a611e442884d500621c960cb87138cbe1ba631287710e821a9409844798cfe19ac334866d14a6010c02c89210b3a2f0a182c47b0b36134c389409b808a19b4335829f0c25011633586690f42160c2c2857d08f20c14392860f13521cac4b388a5013622347d7866b0cd219b452980430ad215947b68851020e2c1c2cd859d1412248402283ec81370c1433586690f42026c374881e8e5719a433587250c1e26a42c2857d08f20c142c1866d14a61e841b085690aca157c1af835b10361cac0b88069001a008c01083e704261e6a40dc66b0cd219b452985690aca0d7c10b83ed0f3724844dd879a8e5711e42c2857d060a08fc2c185690abe1e4c218806d015219ac334888d0e4a183c4d4866d14a6010c40d8a090b362d3458381a7020e248402988508e4b16142be8479060a1cac392481b8b0a15f423c83050cd619a43368a530086010402b87251242183c2ce89a90f37069c5a647938cd619a402187678b9e288a23cc58308f21a847ee43058cd619a43368a5300860d7c7af8fd3001e2824428821706091cae016866b0cd215f42c185690aca0f9c504801f0ff11c962c2866b0cda15f42c1866914a61e8402185690aca3ebc00689670e4a0f9c504859b169a091c1218ab500d62e12392c7250cd619a43d08fbe8e4b15f42c1866b0cd219b452980430ad215942af84b114722f0c2cd859d141224841f383ed00b2015c0188851103e01140288293008611fc33586690cda294c16b84cf0f420d842af835b022201ec7ec8109111a1bde7b081708deb19bc33685690aae11ac233858b075616da374c00d005a007c372c0430cd619a42b4856506be085c1f589210d6326bc50442cf84862d32088c2cf02220d9c3588fdc8d7b131409046b18d4212962c1866d0cd6129430846ab86ce004c1ea83928d4315a4340c55f087519fe2c186808cf7066416b84d5025e3f3c31246778e821ac2298c58d07d9142e337866d0a610b3e23c811106ce0b3c285800c8a6316342dc452987aa0182285c1bf1e5112961c4800c82970e2421d4147828e222443e814b10b5051e0a388ab0282277223cc35b0b0a095a0b0cab51652058458344038ad2157c21d838b0d010cb61bd843a85430d9c73b411186b60a840388f8902210ca633f86bc82230a8403981108543060c1aa8329022201e47ee840107fa100c15082830abe0d6c1b08173008619ac334832d111a1734435432d86c23d2c2b480f5008619ac334832d0b9a207c4ce8a3100fa02ec547432d808619a44ab8931113225742f08141165504462b4855f02210ca61ad8f6904ad0c7e021866d0cd2279c2ce88f2828f051c09f88c2859f0d6c12b42a585da088a150c66f0cd209262c885ee81cf19ac334899d132618f44ba40438cde19a42af836106b6039c02181751115043e1ad8fa081cb2c8c20c8a9681c7125425840c986b609447ee4043821e0324021867701ce19bc334879b0ad2157c1af835b06aa095c21d843712c2092454c8243154601e478080e301ca28d41bd8a02849319a433780e706b6032412b89610abe15a408784370f360d8403e8245048e206c59c80f900f23c02087c0c901ce0d6c7da81128193043c0648011008619dc392866b0cd219bc528851301ce1e6c3368a4f0ad2157c1ad8249087610dc1b6837b0b0e28d426784a50212) (ReplayFast.packedGroup 6 0x7ea045c267013619ac33487a106c215a402580f5011a1e4c0458966811b19ac33487a10119027601880450cd619a43368a5300860d842b485650abe15342a5847f08ee207c51180f500ae015404f809d00f624844288967111a0b5418386ef021204ca169c04517950a46021866b0cd20a44149892100ae207a133c04504ce2f2a15cc66b0cd215a42ab85db089211b451842678cd219ac13388510cda294c50484d3008611ec022866f0cbe0d7c1ad85c10412083c02982b5103e26a414982d30186176c3008fa70eb9030e2b4855706aa030a133c66b0cd219b45298a0909a600c432f819905ae1ba204dc01f013504ce25a8a38818711b41428132813700b4021866b0cd219b4529809b1412166c2b4855701862b8c5d482671772119c2218a30818719a4335856906c203dc40f809b0cde19b42ab83550b82030c236813303ba0a12099c66b0cd228c4021899d0bc204ca133c6690cd615a41b080f7103e010c3368a53013628242cd80010f422b8c54286e50ff203842c38393085a2ad2061c66f0cda1cf42e0409b8cde19ac33485690aca155c061881f013610f41d5846704ce007c1f5858b1e6e0964061866f0cda15a42b2835f06aa0fac1f4857f0b720774108827d05720c142128ee514e2038454f442594fa038455543058002001c125842d01590ae656c8ee51599026e334866b0186207c33785690aca0d54518809b003e00b401583eb02660a147aa858b1f1504ce3358669146219bc4ce85f501762b9a064c7610e821a6a061c3610ad23ae204dc66b0cd2010c1aa85db0bc226740158284808b19ac334866d14a6010c32f809b0b3201147b6885103320b5c26a86250ed61db434b875b019201ec0618041103e0a4c23f860101da176c01a8033141224842d5826714623f6c09942678ad2155c1d5846c808319bc33683610ad203dc020803f0b81030e064807b0cd619a43368a53008a3db442882d70136166432f84d50c4a1dac3b6875b0d2e066402180b5021e207c06180c5133a28c414584730bc21802087c29308fe03a2064c66b0cd219b452980451eda214416b809b0b32197c26a86250ed61db434b819900860d842b2855f06be0d6c0ba888d0192207c149847f021e099c05a8029004e03a4075807d00fe00d40198967144628244908f4f1e661852133c0430cd219ac02280c9103e0a4c32f866d14a63db442882d70136166426a86250ed61db43ad847f0c02176c2b4855706aa00b4015846d050a260a099c5e11339043e00f804481930d842b480f9003a03d2022c09b0b3219ac334866d14a6197c1b0855f06b6043c018826702ea22340cb804510a20b5c26a86e8808b19ac334835b0abe0d841338175111a065c04d810f01920f9409980310b3201143368a530f4215a402a8059103e248430882d5001a0ae403e807f12ce288c7a380791d66094215cc04308fe0a4c2b4855f06b603b434d87410dae07f40d2825708763f72133c09b021e032409980451f0600c42cc866b0cd219b452987a10086197c1aa807b04ce214402a8059103e24840cd829308fe0b54076869b001a1d0403580670dae1d8413e81fb0c023c144ce42678cd619a43368a5309aa0b5c08780310332026c2cc8712819304cc022809b021e3e0c2cc866b0cd219b452980430cde197c2b4855706aa28242e085b708f6134c2c6858b0192099c428805d05ae03bc312846d050a1dac518899d0eda1784145875b0c01099e33586690f42010c2b4855706aa24cc029806d00d6212c033881f08ca09f44648a31133a02dc2f08ae681930d6c04d810f0cde19b42e0820f008a19ac30981330cd21e841b0855f02ea223406488511266014c40f896b0cd619a42b4855f12ce01f47ee8a9b086e090c03c8aa28193026c087866f0cda1704107866b0cd22824099803114a61e84021865f06c215a42af812905ae017418280f506da0034038807308660322099c10f0062026c2cc80450cd619a43368a530f42010c337865f06c2157c1ad800f1e5205d44468197026628242e0847b09a601340248851103e0b5c14986250ed61db434b80ed00fa25ac4b341338cd619a41ad855f06c2003c0ba888d032e0044018809b0b3219b452980430cbe013c0258851103e0b5c26a829308fe18943b5876d0d2e03b403e825712cd043e04d8599008a19ac334866d14a6197c1b085690aca157c1af813910a204cc33d810f07d204442858131002a084416389b70c2104c6334866b10a21e841b085650abe0d6c7b08171111a042451c84b1098a00344258120821f19ac334866d14a60d841af85650272214426a82d70136166432f86250ee21d043528199026204cc3b5876d0e761da43bd87230ad2157c1ad836d0cfe099c252837b144610940ba80f9111a207c15c8033135224840878fdc884b010c23b866b0cd21e8432f83610abe155c1ad807b1ec205c444685110a9e10941f784fb149613ac59344a58cd619a43d0813304ce197c04d859906c20d7c2b2813910a219b4529867b008a157c1ad8a39072e0424446817501221292133c3831efd04ce336835f0136011433785c10b6e163c7598210811b0234006409b8cd619a43368a530f42010c1b085650abe0d7c1ad809b02e205d4034813304ce04e442887251412166c5428035103e025400647258cd619a41b0813306b6)) (q (ReplayFast.packedGroup 6 0x5aa045c06d081501161ad835f0abe15941b086690cd61e84022808b0306026c03880910186214425a8267013a28e40ba888d021a26a415a80111265030e04e8183008a19ac33483610aca157c1ad84b504ce030a048c183008a19ac334866d14a60d842b485650abe0d6c13380f9103e066c7c8885105ae1354048876d0d4604bc25a80c382ea030a048c6690cd615a41b0826701f2207c0c1804308fe0a4c0cd808b016a15942af869701d6043c01a80331412248421d83e914463f740148fb7036a024204dc08b004a07ec04d808b00ce0822133c09b0116019c33586690f423a14334866b06c20d7c2b2813910a201140c1855f096a28e404d808b0f420d6c5858109111a05c40128f608137060c00780150135082633586690f4200320fecbc904be2da20fdc35b03f609547ee41fb8ad21a040c1c08b03f6060c033807100e605462b4855f06b605420fdc0450cd619a41b085650abe0d7c1ad8013002e00640ba82b5027222344d489cd10a1060e045866b0cd21e8474641618da2075a099c437072104c6136823c818728e4084888c811f19bc336858d07a61a62046c9bf06ed022e046808b011e030c1ee83d3013503b6035800c81370114335866906c215942af835f06b60ad409c84b51352214404d8b0a8187023c046808b008a19ac334866d14a6010c2b2855f06be0d6c15a82d313521674490821707aa016404e84b510a2026e0858a38811f023c021866b0cd2282423d866d14a6134c04583990b360f2c38a87410ee20234022865f06be0d6c15a88131351023e335866914120d842b4803101ee023c40f409180f619ac33487a10ad2157c0fd843b111a01fc511408d834a022c022866b0cd219b4529804306c215a4046881f01ee0244504859b10790246022866b0cd219b4529804307ba015c490859d1795023604580450cd619a43368a5300860d842b2855f06b60234008809102ea223404d83d507ba12d451c8bcb16162aec086859d00fa26a449081b312cd026e335866906b6157c1b0808d002202440ba888d0086037c04d866d14a61e84504805f0b36083c0c18160812300c4021847f0526066c04583990cd619a43368a5300f603b434e86fd0e2e0244504859b09a60f2a048c08b0136011433586690cda294c02183d507ba2c2c5e5859d12420164098408d808a023400a8b0b0cd619a40478a0906c20d7c2b2813910a2037c045809b008a19b452980430abe04cc4468109147212d41e981fd0e55023e334866b06c20d7c2b2813910a2011401a8a88811b19a4335836106be159409c8851034a022c02280430abe0d6c0ba8091111a04240838a39135212d42c3808d00fa01fc4b38a2303660dec490850b0d6102361b6866b0cd219b4529804306be0d5452f826700662824490837b1e3e3f72045c09b0cd619a43d083610ad215942af835f06b6022c07b881f011e082409c817510a222340488109011a28e415c8f3307d63e7400680c31fba162c287822904a90ae604786690cd615a41b0808b01ee207c3368a53008628242cd82b915c62a140708ab485730ae42c386690cd615a41b0808b01ee207c337866d1f3a0c1215cc08f0cd219ac2b48361011603dc40f866f0cda15941f482b914121fe47ce8581060b3b8406142b98ad219ac334855f0876241c5114209811e19a4335856906c2022c07b881f0aca157c1af835b027205d4428888d0412006404680919526299c0708ac0811f022c04d866b0cd21e841b0855706aa023c464819101223d82148c42d00da02aa047c66b0cd2023c446807b0ad20d8404580f7103e19b452980430aca155c1af813910a20244104836d04ce28241f5857f052200cc49085ab03fa2b0458080b701720ae45188ee51612119c57b8e691f3a3b5a148c08b0cd219ac2b4836101ee207c047888d04121594021866d14a601ec1af813910a20db41338a0907d615fc048866f14c629f453380b701720ae40fe899d14622a1c2f685b884cf135423f82930336166c01a80ed079a1a7437e8716841319a4335836106be159409c8851008a15a42af83e9096a282451c80350212299a048c0450cd619a42b48565002e0fa47e48a08811f026c33586690f42023c00680a301421e4c4b3408f8cd219ac021808f01221d9c4b341338cd619a43d083610abe0d6c37b408b8cd619a43368a53008600c4045859b0b3a2824490829100b2015c428881f03320b5c26a847f02663e3a0fec0450cd619a41af835b111a04240838a3913520dec15a81b3016504ce334866b008619b4529808b0b3628242ce892100ae207c02c885106c2157c1ad807b026602740ba888d00fa041c4b381b3135107ee1b0855f06b605cc0c1c183001904ce03d80430cd219ac3368a530116166c504859d12420164428808d013b0114585408d808a19ac33483610abe0d7c1ad8175056a223408389a8811719ac334866d14a6099c23c826705220b4c1f2809d0cd219ac045881f033600c404687410d3603ac07681fb0ec61bf436c875d0ebe1dbc3368a530cbe04cc490805910a2135431241fb80f6010c33586690cbe15a42af860105721b545c9413380f619ac33485690abe0d6c0fe81a50876095c511808112cd0236334866b0116207c13382d307ca027414880310cda294c021865f0dae1d8430085db0186073c104892105aa) (ReplayFast.packedGroup 6 0x272c31a89c68197105458d4065819602d41aa822900ca0a0c0a88b8f0cde15a42af80e700d201dc55786d1177a09840b984371e06091438a41738452039c034864e81cf032c05a8355045201941418b8f0cde19ac1b085690aae0d6c17d86d50dd201b407a80e708da0ff420385951fba1c4c33382610dde032c1148b8f00ca155c2b480b50daa1ba4073846d0b2a01b41aa828307fa101c1ad82fb06c203d47ee86670e26098437240e786b60d8403680b506aa0bec7a582830cde19ac395840102e6098430080e70e2a086c4b641738abe0d6c1b081731656152c3528865112a050449c472b86b60d8405a856901ea0d5417d8f4b050619bc3358fdd0e26098438a87230e4b261c2e6898a8e4717743f880b911411c5649685dd124d1c4e2af835b06c205cc2a58ab70d4a24d4432807f0fad1ba60a88bc08dab032c05a822906b61b5437486d08dab1c4c1ad822906aa0bec06580b500ca0a0c5c7866b0e2a039c36a86010e2f262c31b896c8dab19ac2a586d48c03039c33786010bba263a38ac22900ca032c5c7826117a11c4e114855f0aae0d6c27f86e980da0952032c0cb016a08a45c785750cde19ac1ad83550b2611e403285ed00da01dc1fe840704aa0bec7ee86670db2097437486ef92e217344b946e9819608a45c78593016a11e4036857500ca0ff42f68077080e0d6c12a835505f63f7433386d904ba1b96321866f0cd6263c2e689908db3091454f46678cce097449789248ccf19ac3728b1282a3032c05a8229171e19ac334835507de1b6423c82830dde01a40a886670dd219ec3528261131a262c31a89848cf719a4389895682a3032c05a86ef00d20d5411483ef08f20a0c36c8b8f0cd6055433381510dd21c4c352821b04c225b210dc21b0cf51c4e2b483ef0abe10dc337894512a6249c2ef869c8dd31bbc034856907de157c21b80cb016a0d54114847905062e3c22286e90d3a1a9412e89248ccf1bbc03486668ddf032c05a822907de11e436c8697171d1ba6222844316da16545d64697816a0d5414183ef0abe155c1ad82fb09fe1a5c374896d139e09842d546e987de157c2ab84ff06c202d47a584450b56229c05e896e8d2f19ac334854b04c211144c6867b8c6e262a065c229171e19ac33483610abe155c1ad83550d2e1b64377806700de01cc0658173155e2c8c17d84ff0cf61ba40a346f78ad2155c2c9859508c91bbe34b86d904522e3c335835b06aa2b74036807707fa101c5478ac504aa0bec7ee86e9848a1b9617686810c6a24ea36cc229171e0fbc368806700de0334333869987de157c1ad81510ad210dc337866b0aae0d5417d84ff0dca1b6434c80e5139217344e540e587de13b407246998cde19ac34c46d98dca15a41f7855f086e19ac10d86d90c6e2602372c3ef0abe155c27f866b0dca039427686808dcb0fbc2af855709fe15a421b869a8db30fbc17680e48daf0bb459846d18ad2155c23c846a8d2f1a5c368807317811b564b7863512e519c617682250ce21b72368c69704522e3c2ba835500ca0a0c5738add00da01dc54786d1048a2b14334835b06aa0bec1768923127a178c49b46d186b601b411482548d630f0c1ba46978cf61a5c57646a5848a2ada351c20103911a7620c8ab68d2f01bc0338229171e0fbc2af835b02a215a421b866b0aae0d5417d84ff0d2e1a6c34e86350c86272a34ec66f0cd628542e68a188d3724d432189468d2f0fbc2af855709fe19bc335869701ca0bb4276869993ae17344ed469787de157c2ab84ff0cd61a042768b308d0324e431b895a8cf7199c0338aec8ccf08a4327c35b04a9180630086258bc6178402146018cde039c2ee864312e116ae2768b2a8a970bb4595450b8fce202405e87c484530d84038807500d615a407a80790cde19a42af855709fe142c2c884670bea08a411784370a9616ac5e0855f06b60d840b98abd0c0213b43f0880d01061eea2d5c07100ea01e4035850b0cde19a42b485570b22119c2fa82290a96157c21b822f09fe0d847a58bc10abe0d6c1b08173157a180427685ab12a222140418a0a8c032c7c22184190226282c32189c48b5702e420c88ba8a9715a42af84370aae13fc337866b151e2b7456284ed0832134a285c079178201e42af80750aae13fc1b080711e9601ac2b480f506aa142c576844508862cac5d684ed0b2a0a142a587cb017a1fba2a5c0b90176227a285c0790aae01c42b4846b0abe01d427f83611e960d6c035817301ea19ac334850b16562adc57384ed144e22145148817117e18dc03e80b7139e254411389848a1701e42af80750aae13fc285451188321292285c06b00f201d428584ed164e144433f8b2c8a2313b454b866b0ad2157c2198b1b082e044c31a8a0e8a1719bc3358669144a289c51485df0c6e261411789ce89f719fc5c144eb81f62bea269ca19142a17344a344a5822619bc3358a0d08f717744a285cd141d11e62ba85690aae01942c8846688ef25dc4fa85df13e111ce44d87fc80cb19bc33483550bea17bc2c9827c80c701940008062884b17941fa83cd9d5a1d5a1e5c543098d0c16162829d066a047a169c4811e810ae624485170ad9099e33386008413124407a41fb8c1a147c3274183833e05d2087c22704a9030e009857f1f45027626c8541090615b204dc02501a502460cb830700fa)))) (q (q (q (ReplayFast.packedGroup 6 0x52c05a85770ade155c24e849905a6127c76f83a10e121dd437f83770da922ee27b841091571d9c3eb48a186c215a404b80f4913f19bc33688d5131216744c348998086266c2ce88dc912b084c10a8011111b008c006488b88922ec2444c7630fad2216010800c8f9302ec05e87c89107155c2af84fd0cde19a44358a251452177c5e847d78cda1f5a1b8c66f0cda0dc2404c66d101223b243ec66d10f91f865af844916d9199e1ad835505f50546333815117591f5e3eb87e111b6166c469487d901a244c2cd88fa8e4b19bc33587248d6b1ad412e826517111ad635a8b568ebb08fc110475380ca15dc1af82130eba0852368c14b17522da437186e8876719b41d986d08dc72e1412e8b688daf0e94338ce7f0db9199e222844917490ece33686710dc61b5a0a8c4431779052e576814b0b2a163c0a880650aea09b4013866704720b1c1d946d18ce227ec2ce88f8876715dc1af829903ca25ac79f41bf969e3e4c5ce414b8ea6157c2ab8151037e0ecc27f887d0b1a01942bb857515da00a422c800d081a131424c83b51ebe052a1d9c59100ca15d41aa82f9110615dc0328029001a15d417c823d0da20ecc06881211026055a43ec59100ca15d42af855706aa13f427c82f9047a0a1422c86d08ea706fc2bb875290d73e1c593485b8cda19a40218a490b3a245a428c59f13fd212e337866b0086290c31b89d6837f05440df8aec8bcb0e942f2881f8a221c323fec63f0c66289a3f7c66f0cd211da3aacee303b114463b28754837f2f1c2bb855f0aae06fc24e85110fde207c17c84ff0b2e00940328577001a1ff4425414b8ad2157c0a5484b909615dc032800d0aea216c09080d108191ff61b0856506be1ff240fc577037e1274288859700ca15d411d8025103d213e73587008fdf15dc0df849d0a22165c01287ee903f0034425884e8a2301942ba866f0cd2157c2ab82750bea08f422e82f909fd06fe5d8881f0b2e12dc0df851116e51fbe42588508a230be4012884b0aee0194006857510a2089c42d87ef081a21945e084410a222af2432c55f0aae13fc337866b177a16ac34e84d28fdf09642bb8065004a003421e80d1074a1c3c39a86cf03b2075415b81ef0fde047a42dc0650aee19bc33685690abe0d7c780843b06fe006410885c090a315dc032800d0aea08e4427c35b1dfe095c0da80111d8106fe012884b0aee0194006857506b608ec14d81bf04ad212e2bb8065001a0d7c51d800f002a0844760481f80ca12dc2ba866f0cd2162c13a87670bea08f421e845d05f22ec42bb8065075e207a41ec7770e160e9240fc3a50e161ddc38d881b045218fc1fc8bc090372ca45dc881789da0fe2409cfd306c2157c1ad8174901b19bc33689fd1482168448847d78cde19b43eb48098b3a270a3e2c0250f891ff63f787f1809a04e23f7c66f0cda0d842b2835f1d2e1702338c66f0ce11e6e163812682a305445c746e5845219bc33686a50c6e23b44ef85a113811a96337866d0cd61a920a8c6e5058e054239ecefd074919c648686e313f1054637285950ce20544032857715da009c006873d0f8908a63368669008626ec114859f140d1cf61b085650abe155c1ad84c709ee061408f81591fa605d2372c6710e7a05441aa827f0f362bb403285770aea116401486e508211f862ce859f12f5193e5d483a50e161ddc36e864f043d1f5e4ca88d90b4225e23cdc3550e7a09fc338815100ca15dc1b085690aca155c5768185004a026c00687d7098e1e6c09047d789ee3d623e5c57709ee12723e2c185024d19c61ad835505f619c4377c2c7053919c61aa873d06b60bec3778b730ce22cc23ddc043008a1e862e581128e7b2e3c2c8815100ca15dc2ba85650aae2bb422e84110e7a13dc36884c702a601942bb83610ad20094090800d01aa1e6e7e9804701f11da6337866d0ed226e44d5859d13591cf622e85930cde19a42fa825906b60d5417d829d056e2dcc0ec86cb0eee1b7439e479396520bb473d476b96a6004454547698cde19b447188e50b3623823b3c5910b161d8e03285770ad215941f383eb0ec3004c768475d80223b420a8cb8f02a22f023adc21f0eaf0bac14e47138cd619a44c6898b0def18dc31a8ef286e32424485859b11e908a633686691376247a0a8c15106e22bb438986f70eae16542c78bcd1d922f442fe82288eaf019412c872a8e2705441b88aed00ca15a42ab835504fe1c4c2c684650e5700940c280dc8e270dc41aa827f0e56165c01485770e261d4e73b8bc68e271c4c38fc71f0e6a1b8439ec42504491cae1b886ee8e27139c372843d07f11bbe5e8825f16e51ba677681d88dcb019406e81530da11b5e2cd890e8dab2f4c5e3867f17411b46032857706c2157c1ad8025030a003436880d486e30dc45e046d19dd6055a1b8c5910b160dc45e646a5949a24642d08a008ccf01942bb85690aca0f9c76d83ea86e315bc336866b17622f4c5e386110c263da433f849f053e2d4c5d08243082a0f0c1b8463d8c8618f4022464f847e15bc1228243156a2d34300c01503911096320863b00890ff60b98a290c6e289a114c66f0cd617942128a2d0ea617443bb86dd0441086e0078ed082a305445c741738cd619a44e789d50c6a274a0a8cbc10abe0d6c1aa82fb0cd2155c27f866b0dae2cc427689dd0c66276a073c66b0226) (ReplayFast.packedGroup 6 0x1e40df86e50ae619bc24c81df04520ecc08c870b08920e6c2ee8aed11fa00940fa81f70ed60032385c49f0ae6193c2b48557065611b4012800d071a2e841e187059f320e820dfc57306be06fc10946ff846601e40ba85730ae21984207849b093a10f4209849f070e12dc1d287090eea1bfc1bc8ba08dcb08cc03c81750ae615c40e7864f0aca155c1aa84c70dca0be43b146e58aae08cc03c81750ae615c432785690abe13f4330840f087a11b42098bc3004a00341c58fcd17421c142d5cf9706e908ce5d882330ad2193c2ab846502ea15cc0e7855f05f213fc372849b093a077c25b870b02a23f1c3b9855f0aae13fc3368bbd0b562b9c03883af10fa20342ce88508e17073c1d2870b0e1e1ddc39a871b0d9e206c19581ef03c6075c15b82988dcb157c2ab84ff10d61b943b3877388822f023b3c64f17891b962ab85690c9e1194335866907fb1ff451442318b8e1b8a0b9c1730c7a19ac33483fc82eb08c42e38bb102ea0be4119c5690c9e155c232866f0cd62f445e68bc1088217f402189d10c6e28b2118cbc706d61d9a0bacbc706d601342af85570af6171c27f849d096e05d414e82b7023a046c3278bb10abe155c2e384ff039e19a41b0835b06aa08c412c8233050a076437483af0d9e3f1c0b887350e1e0e8c59883bd028e1b942ee8bd08463155c2b4864f08ca08c43b48bd0846301c406e4175809a2f1c1b5857b045a08c411a85c70c9e04640ba87698abe155c27f856908ca2cc45768bc102a20994276898482eb157c2ab84ff039e19bc1d78b31179a3b9c5e084ed0bfa244208cc64f17a1028603a83610abe0d6c1aa82f9053a057c0ae8119030a00341428237014205d23b3c04d0af51d8e11e82850eaf061401281570242204c0064753830a3d9a1bfc37f07d11c8e0078f608e2f0d7c1ad821104ae007c0288f608d431604350470587423f341e3876115151b8e1b4857a8da30d7c1ad85810afa1b2e15a829a8d271cd4349464f809a15a4334866f0b8a17bc2ab85f104ea119c1b48bc70af6096421e8e690aca157c1af835b0c9e16042bf857d056a12d414c8499056e12dc5b986e9176116fe026866f0cda15a42b2835f04220fa42df46a186be074478082108c9f01342b486690cde17142f785570be209d4233836900f2096421e8e6916e62ec45e685a117420f0c1d0870f0e6a1b3c0ea81f503ee1dac7688a8a8b430db436a43b18ad2159476883eb07210eb639a870506f10e0630784b483c70d7c0dd821283bf15a42b2838107cd0746026866f0cda15a42b285bf0b7215fc78083e8837f08540de8ed0829715a42b2837d07cd019608f87f1001901360e881ef029602d403285770aea15bc336866b0ad2155c1af835b075a0ec42c7859503c6077c0f085a108da003414c829f0372085c009800f056a184424f804d0d4210340a881bf0fde187c130864e8c3f2dec5c283c316ed06fe5de869d037d01361af81d10aee01941d881e3001a078414c81b90b1e085c026829d029602d41b082f91e96047a1d8c1d100ca15dc1af83b10b1a22521d8c14b0762187c44587628c3f1d4c0e843b18762052c05a83ad06aa0a142ab856908da19ac3348479931a18cc4c543b182960eb45b9826517a10eb60e8858b0b261d4a0e8c61f075a07442c68bcc83a307445e3814b016a01942bb85750ad2155c1d8846d08f222ec2ab8569029602d4236835504fa1ad40a8864f97821c4c5c74479829607441d886b50aae15a405a846d06aa09f4335866906b60bec14e82b708f2052c35a87e103b21b2c3bb86dd0da20d6c1aa82fb0c9e152c1768449163d1b465bd84491711193e35a8355016a09f4337866912e225d42ee8225171111e638b898c87632f1c1d681d106aa052c05a827d0cde19a42c585f508f22da45c286e3087a0ec43e584b70da2193c201c2b70ead0ec65c286671d321e4a1d6c59906aa07440a580b504fa2f1c03285770aea15942af87230b221ad45e887d707620ea41d6800d113e12647af8383088a2f04206840309691c8e2cc835503a2052c05a827d171e2dcc12e88888de30d842b480f7001e03d20e8c1d10c3f16542ab8569029602d42c9846d0b1e16845e68bb117a2112419545a18b2a163c03285770ad215941f383eb06e3008476e41d196e62f1c2ba814b016a0d540e882850b222ec42c58bcd0bda01942bb866d0cd60d843b382290656110c5e0840d11763d2c2d0822711de1b9430f83711012167431b88fe8c3f0f0c36a45a1845215bc3358ee70c661b541e188fe86e322d405c8802865719bc1b8832b0b4216744f8432b8cde19b4515859f13e507465e3814b016a01942bb85750cde19b43348361047207442c8858d16e62f345e882650fae0ea444f84451782103445d88ef1e961c8c44c41d196e6052c0e880b50cde19b4334865f0ad2155c3b4846d0b2e16642e0876317620ef4224898d131223543aa832b05aa0aec37886fd0ee6187a3b4c58b11562f320e8cb73029609940e887638b162f420e8c1d10b2e0adc0a580650aea08e405a85770cde19a42fa8bcd176210f445f8763096e045c08e83a5001a1c3c450873500c61b3c54586bf83ee075a0e8c59705320a7c2ba8065047208fc33786690bea2f345d8843d117e12dc1d287630e121da43ba81d10d7e2f4c7b481ab16a522fe5d8843d178e)) (q (ReplayFast.packedGroup 6 0xc057493383b61e4a497c2df0c5924b6273849a924f0ef40f78a108ecf110c3b346738ce61b0a3b3c7670741248612e88d91df5247e1fb891789ce245a48dc4b70745245e24d849f06f1244e26283b88dcb12dc37249118b1615ea487c4d909312436255849a9217379412e8ccc858312bc24c42078b1e081c16081ea9213122c3014907890a180a47dc5fd0b4523e60ac819f02da15b247ac57d0af51a4e34986e0918700bc46148f38cea0882477c3cf076d23b62c683d3076d23960f981ac91c7098411048e18026198246ec4810725230e2c688c291b711041d2439d88820e7246cc2eb1d291aee35d834c91ab139c1fc48c9887a3a9a462c25d03b1230e1e983b885d316ec2db82e9117f136c31648bb8b162282455c2eb02ad22861b2857f0af5227e74e83f49133090c3a6489587860e8a445c25d044122261e383a291070fd421e83b7077a052a43ec3c917f521de2b98f6090d706840ce812090a3110c75283f4904f0ef41d1482380de206e0c2809a8a4f123407b431d8a4e0c740c1481381c2021a406c2430fe11ff61e283a28fe307e40d647e18d1e1b823e5c0691d891e6e1de83748f2707b40f5825903de08843bdced303591dde16381ec8eeb3ac41fa477380d2005c3b6c36500191dae2c38019072d1da612284190bb11d7e01683670ebd1d9e1fa83bd08260e4a3abc3670ead1d961ea802300b91d8e20c83f48ebf00547b0474d84460bac3a64757805a3d823a6c29b053e06c23a3c44307491a6610c86988e8b065c78b469784321a5a099c36502650e561b283948e87208c4134741809a3cda39dc04d1dc9187e032861e8e6b01dc45d473180ca2e3a294c0130a511bf60328fca8ccb01347ed46238cca188a0b4c19702d1059e0cb816682c7065c0b14165832e05920b5c19702d51886332862081d3066c074412f833204ba359c6fd0d651bce3a087308d771d0435d46918de61a42344c6f30d111a3e39a868e8d0f1cd434346e78ebe1b9a397c76d0e5d1c9e3b6872681fb1dec07e47398eca1d32346c7650d191cde3bb87468d0b1ddc342472b8eea1d122a7c7430a9d1be639d854e8d3f1ce42a745378e6e14da1a6c6f9069903f634f80fc8e2f19bc02686690bdd1c3e1b28a3a82ff06540bf4181832a06020bec19502f903ae0cd80ea85a714ec16941fb8cd607ea104c1a304110a4600b829081170da4045410f861a043a385c04d10ed1bee0168f528a1f013428746d189be3cca0a7c19d029d1a8600a8f0c8cc30d94791465d8c4a3c1a07cc1a301f103de0d180f682e3067c0b8439386ca0e4a07ac1a301e905be0cf816e881b0da420646038cde180a1c8c36507210e5e1b2839689330dac24c449786d6125a1c7c365071d0ee61b383b8876b0d9c1da43b786ce0eda24dc36b093510261b4840888230da42084139834204e2205c3690815103e1b4840e8c6319b4318462f8cda18ba316c66d0c5906460ce81908cb719a432e46598cd2196a328c6690cb1193e33586508c9b19ac32640c386ca030a2dfc0790cc112760328b7a88df164c7344469869a153c79886fa87fb061406a43838b2211841bfc02907750d8603380ef015908d60fa81d6845f01bc395422b88de1554234414b882a0dd2050cf9d009a19bc33685b91f0608aa032c0a100ca052a050c0a1176104662be8bae814302842e3807902960dac08c804d0af616042bf857d0b7e3b442e3807906d615a42b2855f06be0d6c00784b5056a095c21d8499053208e420684b7056e096421e86e916dd0286026866d023219bc11785710b7216dc0a5836b0c9e157c2ab835506fe0a1405084ff00ea0be414d823703661c5a050c22f0296013433681190cde15c42dc81ef0b6e0ef41b5849d096e028415b816116e50286117837f06aa0d84327814b06d602842b2849b050a013433681190cde15c42dc85b70abe0d7c1ad829d053208d41168ebf04223ccc0dc8171016221943b48b7286ff052c026866d023219bc2b885b90b6e0dac2af855706be01c41bf84ff05f20a6c0128ebf001a06e4108437f80e2013433681190cde15c42dc85b702960dac2b485650936009475f800d07060fa2117c14b06d6046402685650abe155c2bd857f0afa1b4417c84ff096a126a0e8c3a1037f39fc360414b976206fc2ab855f0296171c27c864f0af215c4050876716e62f04220870a829706fc0a54173814a3eb20a5c1d10c9e0d5414285570ad211b42af817306d201e4208814b04790746026822f02e60da403885650aae131c08c804d0cde19b42af81d106d201c417c875683a313f4207802503a200341bf86a10b6d0dfe2b485651d7e0dfa0b9c7670abe155c27c85690c9e11943358669178211040b982f910d60ff2385c5690c9e155c2328119009a220c772413180e204c237fc07505f208f20bac02b0f35046608c817500ca2dca372c4e707670dac24e43b19f2e0e8a1cdc04d045f0b1c0ef40658dde0dac02683610aca155c1af835505f200ac16381df03d607b40c8822f00c908ce75183f882eb06fc0ba41df84da009c0f641bf8aca155c263804d06c200ac16381ed024e09b47b88f4a82eb04645b9414b85f213f208ccbb1179a073c0ba823300f206fc37286ff0c9e046424a814b17a208a431985fd0d49052e2b985690aca0f9c0a58385076104660e781750466) (ReplayFast.packedGroup 6 0x157c218841306aa0a0c2ab846b009a19bc33687310e4a09845c2808f0b6e12741de85ce8e6315a42af843108260d54141855708d60d7c1ad880904a61cc44758b85011e3e7424e89d316a91cc635a82611f3a2e1233fc5d10cb919ee2b4855f06b6095421b867b0e4a19fc55b8261154519fe20c8245094a2e222e7c44313c50ebe1d7870e809301245e944fb80ca13ea024c0490e6106ce20a8818809301242cc866f0cd615a42b2855f03661e7c33f843107ce20642e785d114012066337866b13d617344f6479f8366090c7b48b48836716642b48565036616841f34229809a0d6c12c895704a609544eb8eb7126106ce02480650cda19ac30982290cde1e7c0d98633140106ce02480650cda19ac309822906b616743198941036623fa3cfc66d0cd618cc50242298cd20d6c11481b31285180612586008f3b1ad457347998f322ce41228a9a8f33090c1238aa28f1b15a42ab846f04da11aa2cfcae7150e0074387454f80221a8a194c22304863da45a940a7809a0d7c1db80231f29012605380430c660122116c029076d06d60da86a88197032c5914049814e19bc335855f0aae012427c8639148506d63be817e81eb0ca42a740498cd619bc0538799009a15ec0538599077a1a9407a85c500ca19ac3378799009a15a42af855706be012410a8217005e0edc2358071001a00540da8437157a03e411640498b8a0194335866f0f3201342b4855f0aae0d6c01183b708d6295474480490022095c21b8abd045b20644af8081143503d6335866f014e1e64026857b0b320ef435285690abe0d6c1aa85c9084a278417d859f0f1a08b412a843712be03d450d478d8b421fe22cfc3bd009a0d7c2cf8215005e244a2cfc3bd009a290207ac22d01ea00744ce801313be10644ee40f58cd619bc2b480f51032020455e422d8ad2155c0078e891346143c2338664814f166c2cf822d0b3617342e583bd0cda19a42b4855f06b60d5421286390c66279c114879f12ca044c52482fb04aa094c21880a5014e027c04981531ed21e3440e8f2d118e2ba405b899a845b0134336866900ca0d9c2e684250c6615ec4f3822d12c9186e01683b68b3f212c2cd83bd0b3e186c2e7879c92d717142bd479d8ad2157c335866d0f39186e336866b0b3215a42af85fd0c361e7650f85a10861186e20984150f3a186c1c9479d973a2e7c335866d12c61e74026835b0af6184c2e281b38366094a425c59b077a1664026866d0cd615a42af884b13be2e5c218836707922a0401183b912d6287c1b78a3713b218e4523496b8cda19ac2e685cb12962efc0898635142e27644b586148c370d7c30d4a418046244a51fc1f503a92476163811e8b3f0ef4336866b0d4a167c2cd891c947b00640064a3b9d361b6a51cca111671279621e86e893b3157c2ab849509f124560fa81ad11e73bdc0ea48f1856e0a7c14c48eb91e60fd2425cbb50cfe2efa18fc84b063d216e1b38f39001a1c5c511431f863e18f442d484b8cde19b4335884b0c7a18d44f089e50b3a23c2425c66b109627642ce89150c6e23aa4ecc66d0cd6291c31b89d8946b01341aa828304fe009c0f54a3197920f0c5d64a2f809a19bc334835504fe09f422e85ee945713dc1504a298abe0d6c27b818302b1289e2b2855f096a1262512c04b01a9288e1aa8029005e0a12505c26503a926ce01183b88737013401781e90ad2155c4d9839b08d526ce1b3804d13660eda504c25f03a91dee3bd822293f706b436289fb0d85281e75683f693ff01bc0c280d293fb012c07c409580de055c04a80d2932f17744cb49fb9d5a39f41fc863d044527e60528f9e93eb00bc10849f39eee06b24e9c06502a2274a4f8c44113c73bc41fa4713888a110456c46fd80ca0d7c1ad83550dfa1c4c5688b5513a71ad439d47138e2624c6130825f15991bf624e86fd0e25202633786691261152e5e48b89009a19bc0f489d30cce23f42a5880893af08044eb49df97722e941e18b968c7318e431f80448c3f0d6c03282510aca15a41f3866f0cd21fbc30f89dd13be0904498c9570e2a24c24efc35f06b60d545a68f2507862d024eec35f06b60d5455a8aab07862a9a4abc6250cde19a44a985df12ad275e01081e88faf1f5c312832a8fdf19bc33487ef0c4a25e42ee897c875f009c1d745ab878616aa4eacf97074116ae2d583a093a72a1c5e481f716d9274659a8b4d169e2ce412f87d6939f013407780c503d2273c5368b3503ee2d324e7c9cf150a07d453849cf83e607e45b446eb80ce1baa4e6c1130c6a0fda4e5c2df0c5d272628a84fe938f00641c949c5805e07b24e1c33f032127065698ad50ad926ee14d829905d60adc73849b981f203524dbc2c703c926c62b9800c935f11041fa49ad8e3a0fd24d5c4dd027124b624f892c9353127c24c49a7887a0e9248fc415123d268e1b58f60933b0dac7a8499986260d8a4cac591076d264e5598ab106c526465938b2506c5263e2458f449313106420a8c6c930b0ce414e49758b1e25d24c1c44307e925ee1e28bfe92ef12141db4975840607a24b9c3c9029525c638e83f692df0abc14c496d856228824b3c7191d363a024b0c0151d052576122808692a3091440948f391e61c8249ec56f076d24ee33a8758927316341db493787f2139c1d984b711b5238624f8e8081670f9447040af8166))) (q (q (ReplayFast.packedGroup 6 0x2640218bbd008a0d7c1148bb9042e17f41b085d1070e2aba20dc5690aae0d54235828310110e1e04c84230fae2e5a1b0c00f06c108a604c804305a9069e1fa8ead0d89029e089866f0cd615a42ab8465094a11ec195841f070d010e20d8bd30b0a160c0218b4f034e2e72021c0a70bfa010a053cbd30b0a160c5a681a71735010e022835f17a6161410985690132157c2c18431099e029c10b866f0aae0d6c1aa80430ba2105420c8f2516ee2a9c121800f06c211ac14182290e29133e022835b04ae22942b98a78834f2f4c2c285690132157c2c18431082a19b433581a70c2a0a7c5e88113008a07bc0d786c50d863ab439c84cf0bba18e41f844cf8ba208fc2eb41a7808a0d7c5e98585042607bc24f81a7014e133c5a78b89048626fc74044cf97a6160c2c281a7093e10542b480990abe10c426785d0834f0d6c12981a704ad1746022835f0426085c04c866f0ad2155c1aa80a712921e64007836108d60a0c252862512fd133e2b480990abe2f4c2c18431082a044c2ee839b913e3a02053c045013215c42b4855700ca029c1cac46b0f1a01c411c437d84862e2a0d3c04506be084c10b809900ca01ac053878d073501165e880450bfa106c5e64119813215a42af837d086101162b480990aae19ac33781a7008a28b423581190f3e00a405a80990cde19ac1ad84cf14360e542e8807b0832095c5a2824712bd174601480b50cd619bc48c857f0ba20f542ea8b5303f22a2a2e8c57f00521a9429944cf813215a42af843708620df403d857f0d4a17521cac0991439069e36585cb0ad202642af81a708620e163198112845b02645e041a78b062f4a022c11917a2013421e81a7088a133c2bf8045070a17f41ca8ae306fa08b21c2c045099e160c2bf81a7087a04643cf804d0c4200a41db837d070a0f542e88bcb0ae619bc0068faf0e1e01c43078799083225222e8c5730cde240c2e88faf11a11886267858317a2069c2228ae8808b133c2bf8bd1034e1114312843d02321e7c2b8804d0cde19ac1aa80450d2617745118919076e0df41c283d5143610642ea885b0c1e01ac03382828c1f2a6c0fc8a5e8bab2b8c299c70f1569133e5e880990cde19ac2b4855f0862133c089865d0bba286a267c41b0ad2157c5e881a7088a10f408c85730aca155c1af835b06aa105420c89c117362a9c01486eb0f41107e1218948883715f45e941a797a2189421e81190f3e0264026866f0cd6296c5a28901008a1a4c2ee8533144624641db83bd12862e5c0d38bb905ab15f45df41a78cde19ac2b480990abe10c450d841b083e19b452682d50b321624267849f0c1e0ddc4d28703034e1ce42ea44cf8cd619b43378a4d0cbe28cc267873f0ee218824a1c0990afe0f545dc81f91501240604c865d0faf160c5df47a1809a0edc51187d68cbb2f4404c85690abe10c436583958bba1e821c3c06516fe110424e432b968a11045a041198f3e0d6c0328253013215a42ab846517a20d5408c8b4516fe090c4048a35058e09fa08cc79f06b601941298bd10cde19ac1958441093a2d041218119008a17744af411981322f4408c8fc70bfa1b2a195c79f06b6019412980990ad2155c2328bd10abe24044ab865d0ba21294218838b06fa0e1c1958394922725544a985cb11d524060328639084a3bcc5c748ff805e07aa47ecf7306ed231e04c884b8b0a2efa41ec415173d1e7e2c28bd28b3b19bc336866b143624142ce8a1e8e830d7c01189f48e2f090c5a946cb8c66010a349c0450cde19ac4cb898a8c3f1ce42eb409981322f1a2a5c0430b9601121c6c07709ee103a05fc2250d2602fa0f1c079047506ee03c823c813315c41aa857303c61cd41ad804d0df6019417d838d00da10340dd829d004a0b1c0068a2f01323ad21c6c38d0ae2078c02686fb00ca15a42af843b081a01cc0dd438d8ae20d542b981e30e6a0d6c02686fb00ca0bec1af85870b061b2a1c0c06d085a10320f1c38d0702078a1c6c573076612642038381001a0e342b983b3080e01341c0800d09ee15a42b2855706aa289c2be854b08b20ee40c883ed009e04822a5c4990c1e0ecc27b835b06aa019417d829a870315c43378569005a00940158065145e1d020f1c61f1096187c14f84c500ca12dc21e85710ae6013433786690ad215941ad8355070215f4307858507ce126c20384f7001a0bec14e82c7023628bc0f185f10e822ec44e8809b0a961e640d8883d0d81152e33785690e8215941f380650cd2003c4e787f90a9623f448085df11a5187e26280650ae215cc1ad835505360a6417d811b00ee13dc5148159001a028c20743818ae615942af899f038612d40068407093506ee2b88573009a0d7c1ad83550e2e1cd437d838105060bec14d829d0f3e0b1c08b884b0376187c2be82b48c3f0d542b88717050606ec2b4856507ce078c30f86f100c6231a30fc5650ad20f9c2b887170ae60034030806d0ff2187c2a541bb8ae21c5c2b485650b0206ec0e183e700c2231e3fc87ef0a95212e1af835b0b0e20762c182b48f3f15942af835f06b6126430784b50b0e0ad21c0c57106aa0d6c2b9873505f60a7414d85650abe001c08e840d09320e1c1c047318ad2155c235866f0cd61cc42fe80430c6628b2398c5690abe10c41aa82830aae11ac1ad87310afe161c5c28b4d04a6090c40447318ad2) (ReplayFast.packedGroup 6 0x1c3c144832104d210dc34e86e702261dfc32b41a7808619bc026866d1f3a02840ee8bc100ca0d6c12985b903de19ac18f8b4f0486254c4aa81ad0b96069a18fcbc1008602840ee80431f3a19b4337804d0b7207bc18f870d0d860e145a0824303590e16021866f009a19b42db8323877a0e8218fce7d0e3a0fd41fc863d044a19fc11141dd80ca039e27d8b8a80832f04021804d0cde19b41af835b06aa001c00080e7063e00b40328049093a2d545c280270b723e7437a804115a2077412984430a1e19ec5c4873101590c7e016802501ce1274032866d0cde0134021831f0b72073c2b4855708ce1994568850f13a50c7e0738043005a01940248b84845b19bc335898b045323ac2e58986844f010c0248ba917822b8c22185690aca0fac2ab84670a1e2f243f78731138e1fe2073c02b005a039a0dbc21912621e72073c043009a009410c835504fa143c0048f34819f01bc1fe40cb85da0892063c5690aca015c369870f07d102664ed813f110d011603a815e808708b402280c700d602642b885690abe010c78c80150496039c11d40438ae219bc334804d0086031c03285ef0cda033c065800107561d0407385c1036e2f32065c5710cde19a402680430be2031c13a80cb0de20114067822704520a6a113c55f06b6089c17c83ae8453031c032835f008a032c026835b056a15f47af83b9098a2f1a065c0450196031a0dbc0c700ca011404c855f0aae0c7c3ab84fe81cf0114063806b00ca15c43378669009a010c2f885ef0ae6089c114888d0645033e0638065005a031c2b480990abe10c41c58045019701ac4d840c78ae219bc334804d008617c412c85ef087a06dc06384130195031e0db85710cd2013433780430bde10f42f88259018e032e38f83f4818f0d6c0738253036e033c02285710cde19a402680430be209642f7843d013219b433581bd018e160c2be84150a96032c5cd8b3d0dee21dc1218f5f12be258c2cd8940818f031c2bf883c818f19a42b8804d0cde010c2f7843d0be209640db81bd01ce01142c480c7165906f627682ed1de5039e0db80cf008a161c2c28015037a20f42b88669009a19bc02185ef087a17c412c83f50e4219d411282eb0c7a039a0dec0990ae6157c2ab8f6109fd06de02281b7002a0e120dbc045036e2ddc2b480990abe10c40de85710cde19a402680430be217bc2b28385001e3f4c1918a75072a106c2e68847101e00d4019881907da240a20dc6690ae2013433780430bde17c419185690132157c218866b0aca212440880350066206448283ed8b5e0fb21caca7506b6094c3ed8833006a00cc51c4385808a0e1403489b1019f15c43378669009a010c2f885ef013215a42ab8f57019e119a1c2c1bd013215a42af855706b60d5458b84ff05f613b407381b70861039e3358113143218dc07341bd882a2ddc0dbc5831715031e1ad858704a6005c2c185710cde19a402680430be217bc04c85690aca157c2ab83551e860c8c063827d08ce00841ea89a309660e4208cc141112d0446337866b09a5011602280590b060e52022c0990ad2157c21b811306b6011412b866b022204645a68ab5048e18cc4a6411986b6095c04c85690abe10dc3348571009a19bc02185ef087a19b42bf857d16a22e7c55d824707ea25244a587191d763a6c0d68375077a3e02088c045013215a42af8437008604442cc835b04ae19ac1af859d129a084c2378798822302642b4855f086e0e12022c0990ad2157c21b85870b0a160402c8113008a2f2c319859c814f091447540458b0216140228bca80b30d7c1ad835508321054553404583de16142c385710cde19a402680430be209642f7843d173e10541fa871b0e3239ac74d8973151208040ea8b6e808715cc02280430b5e3c9c02c81bd014e3dbc02c88c70132010c08c804500b206dc0de85650b5e15a42c383ed00ae029c11488650abe155c27f8585179619bc5cf8b2d0bfa10542768a14814f010c2b28569008a16bc02c85870222026405383ed04020d5413f81bd036e3c9c2b98b8f001a15a42ab846b00de1a645e041118aca15a402180450b5e01642c383e7009a1bec5e340a780b201142b280430b5e15a42c383ed00ae06f40db81190abe0d6c0884059808601142d781190abe0d7c1ad821700a2015c02c8253014e1e64088c0af1e8605c2053c5650ad2010c02285af02220f9c04c855708ca0d6c02c825306be085c02b80510062046405383611e86106c5de8b890d2e167a053c5650ad2010c02285af02220f9c2c1809900b204645e7835b04a6029c5df839588322aea088c35b00b2094c021804506be16bc10b805700a23c9c08c83bd03de02642b983d5072a04447a187991ea2106a1d7c171015d0e565de8b4f173a2e241218387882a2842088c09906aa01641ad8045008616bc1af821707aa162412982131e4e0464026811106c20a0c3bb41118abe155c27f835506b60bec12987990222287434d405980860d7c02285af042e016402882131e4e15cc006855706aa01c403a819112390b560ed811e845301ac0564043808a02640218229036e0b5426742298452019404c8043008a15c402685690aae231c1c38741072a0eda1c3c09906be0b5410942298132010c425809900862dfc5de80450ae615a42af8b450486106c11484370862019c2bf83ae8453)) (q (ReplayFast.packedGroup 6 0x2f4a073c23f0cde19ac73a81108083012402b80430cde013433685b70b720f741af80e7042201042378bd080832f04089841501ce15a42af804900ae023c218866b06b6094c020894d0e2e2e3a089c0570092023c5d0404180ae039c336866f009a010c2dc85b700920f741af8211178210540a585690abe023c21881130c6a0ef4020866b06b6094c0888611093e27641b983bb0e0610f44d6414b808619bc026866d0b6e0ef42dc81ef16a22f3c508846f06f9039e7b480570092023c5cf8bc100ae1664024808f008619bc026866d0b6e16e40f783bd0ad2157c2188f6901ce012402b80430cde013433685b707ba2a22073c41502961c0438186850e3a00f401d89cd0cde19b43358a1b143e0b5c26a847f0526188c13389b50edd03960218f2880af015c0248bcd00862f041b3804d0cde19ac2b4855f171e1b541b684150af610c408985c517a217f43198a1a814307dc0ea40658032072202bc6390abe155c02b84ff00ca2f0402483670082106450e87cb157901965e083f70e4219d4212832917a5015e33585690abe16842188057022618cc50c4057836e2f02028c00f134501260218049179a015c0288043009a19bc33685690aca16e42db820f0b420fa202cc4ed0465015e05081cf00ca2f04021866f0cd215a42ab835508ce09f42fa80e501ce054437e8b8880a301941ad82530142073c021804917820134337866d0ad2157c1af80b500a2069c2dc85b700ae084401883e508620d8402c8799124a1f6c08989490516177c23f8267019203aa0d3c05100ca010c024866f0cd22e1416781a7087a17d47e341a7808601240328b85178210940d98f1280a30284021804900ca2f0412c8051034e2e1416788eb036f105436a41a780860134337866d0b721cec0f7849d1682090c4fd40518142073c032835504fe010c0248041009a19bc336866906be10f42f78579034e06dc333806f001a2f0c2dc85b700a208420d3c06504b2010c0248bc1034e2e1416781b304421b8431c8a06834f02840e780650082010c026866f0cda157c2ab835f0b7216dc1088051133a199c27f81a6836f010c024855f0aae13e45e181a780ca0d6c12980a1039e2f04021804d0cde19b4335865f0ad2157c1af85b90b6e015c108870b07ca10c41b080590f321f6c4198947022624d44a5894d1292066c23a829309aa0b5c2958505064a0bfc234405780860134337866d06be16e42db80570421054603281cf06aa09f4337866b036e261c4c585cd0451039e5e0871302a22b9a072c0650142073c1aa827d0ad2155c233804300922f045c28fc703fa1c9411640c786ca28f2050c227008619bc026866d03ba16dc2dc85690aae039c233846500ca01041ad81a71f3a028413c80c704a61c3c4ff85690abe10dc5e0866b0aae0d6c1aa82fb09fe3f7434d80e50d01069e021866f009a19b40ee85b70b7215a42ab80e708ce01940208bc10aca0d7c1ad835516aa069c10783e906ca1c3c00c800d04aa03340378698844f010c337804d0cda07742db85b90ad2155c073846700ca01045e0856506be0d6c1aa822716aa1b640d3801500ce083c7a6422780ca010c7ce80a10e1e1e620eec0e7008601245b485690aae11942338041009a09e43bb41b380822f0420a84190a662e6a073c0430092039c5b481b3044e0774134422d97922e141aa8ae3050609841164269808601240328b85178219bc2b485650abe0d6c21883e717361054089894511d628344f4825504b2177c51887f91d6e143a0eec2270366010c0248065170a01045e0866f0cd615a42af835b03ba094c4aa89530b962514475843704b2255c387850f1791089e021804917522f0433786691f8e110c2fa827915c507761b281b3008601245d48065170a01045e0804d06b600640ee86a313ae095412c870f0f962b8c59484430379077600c804300922ea40328b8500822f042b485650abe0fac1c98413086e1c3c57182270886096447541b3808601245d48065170a01045e0823f059e091455a80150d4606cc1b2870f0f962b8c1138b29088609640de41b38ad215941f5804300922f042af843117361fe40d940e780ca01045e08043009a19bc33685690aca0d7c1ad83550b7216dc0738b55034e083c1f481dd0db21c3c5af806506aa09f4566850f08861ad439241dd81ce2d7c1aa835f06b601945aa8bc103ba09f4566850f08861ad411641dd81ce2f040ee8419153e19b4337804d008616e41aa835f06b601945aa81a7041e15a42db856507d2010438741dd81ce2d7c336866f009a010c2dc8bc106aa0d7c1ad806516aa069c10785690b6e15941f48019077a19a40ee826904b217d44f88b6c84d32f0402082210dc23ab41fb84ed16ca267458941dd96be0d541af835b00ca2d5413e8acd0a1e110c35a88ea834f010c337804d0cda16dc1de85b903de0d7c59a821104860f941c38b5a81cf010c337804d0cda16e403286691f3a02840d385f504b209e40ed80e70e2e01941ad825317820774337866b122507765e08041009a1e4c5a084431591069e032835b1f3a094c02180a10cde013433685b9008207740d382690656090c499880884d3069c0a88bc1008619bc026866d0b6e0ef47c18f9d014207742dc81ef008215a42af8bad150e2d3c573843f048606b436086c30d0a39f401d82210446) (q (ReplayFast.packedGroup 6 0xcc08f867f10ae218410881db01a61a04436467f83420674535811f00660d740d181070cfe237c451821103b6034c4b48681816e2b1a33fc1a1033a047c1ae819f06c20a54108815711d2224409f8b0e8cdf0d8c1ae81a3033a067c1ac8353154a1a6433787c310ae1a6c4488a91020e1a5c45181b9153119ee07d8a948cdf2a4434c81a3033e19bc07f87b48cdf2a4434c8363154a0d741ac83530d261a6c3378a9d0d0219ec33f82b714ba074c00886c90d3a2a62337c6990d362a441b18aa506ba068c1ac835303421a8c52e835b00c62a6434b866f03b619ea351ca910d461a620fec1fd02d51a8e07f867e8d3b3a6c75d8377021606ba34dc1a3034207bc019806314b91a660d0819f10421a0400083608d2f042408381108d031a0454846938002000c0d1819d0d2d1a0634986990d02068c0d0806306c6006c000819d0242038c421810d15720abc41d40e38ace15840714699834206744128003033e0564422814115291a4e34081a30342018c52e8a9d06c6006c34980010ace06742b08109020e048425b8699006623dc0b084b1098a2aa234cc567034615843ff87f7055e12d2349c001033a06843494681953a00040ce81a115221a04349c2b7023d1a060f780010006068c0ce81a10d021ea441286930d2f096405b80d315191a4e1b18aa506ba0d641a9869314ba004454c81d30d9e1b247b98ebb06ee04340d74693807a3d6c0e9468183de0d8c55280010ace0d740ce83590ac20d4c0d08109020e044454c81b9134212c409084b7098a0584554467f80620d8c552835d0346067c0d087b5104200cc430866f04b219ec15b81db04222a740dc81d3152221d4367810b11f919ee0d0819d0002047a337c19f033a215c0d187b50002000c069866e86c70004001835d034606740cf81a10032004c00b8a5d06c61ed442b88210066218408f821103b6026c337c67b10d90d8e009801714ba0d4c1ae835900322a6433781f306c62a72337c017152203fc337467b816e2a32337c013003200041ae81a1105e19b61b0821086c7005c0e7800106c519ae16e81ea81b70b8416c81ea81b3036400380da8cd301bc0c286678ea619960ab865f8a36060a32ec3dd00460eda32bc29906160a7232ac4491d8d18f6149847f04cd18e61b5836706d215042338563098d189616d81db0429188600f81268c0b181414e860f866a06442ffc4c30bfd181619d811b032217fe29f83b28bd315d42efc1ed03d60a6414e833305c20ab408945d589be135c1dc45d18a3613f2127c24f022507ee18b81fa8b973dcc3a445af80e6116420645a18c0a25dc7a2459f8b86117420642c980560b240f6459d8402004401085810b1e25d40e5854f0b3707ac19c82d9008115b628c864e8a57193c30c4523849608ec0db852a8453148c11445698a7a19622b2c5c706720cc40dd42298452193c188823a8abf3d142f745578b8e10fc2df83b707760eae29c83aa8a9715144e1452b802a092c267852b039914ce12c82388a570c2c089450f8b8a08e21cdc417073514162e381e304720ccc08944fb8a4a060a274c5210305134e0e682e10391133e12580150c020b840e644cb8a8a0642252c0e100751276008820108e9107e20f803a88f7147408c447583920c4c0e5446f8406163c0e4800103d511a601783ba887f01e420644398a9e08042b781ea886b10e42ae8434884b014c09c441f8d121c1a20dc3c506e90ff6010820503c90fc62ca89c487db14ec1e8c54107650ebe11e830d04710eae26c8150874f11141fc41e980f2171c2ca802f037607a411c839586620e2e16d8384870f08f41c2823883c7171c0f14385861a044a1bec2030b1e16f21adc1a3034200841ad436386c22a721adc01106b50d860ce81a112390d7e0ce819f05f2055a1adc20100b50d560d1819d034221343d680b910510cae1d08efd0e910ca600f8f60864b135c190c54102310c7e0008e7f0d0a39ac1d1803d03ae12dc09482b702490bfe20a83f4859f02ac15cc31902e10a2e26d862e8513162c47a4279867a1962134c23d047208b6186825684530c6c3274227844e01fc04187d8844f219c04087b4843f17a43014163868e0d140b181fd937a04ba0a7c545029d07762c081c6836f01ac11c8333047506ce28b851d0935069e07b80aa808301044cc4195808223e20a8c04105710276020809c829701041e84119808215b2089c04106c5039e36381ae81cb104c21e840c81330264460404d828221ea021c67303610106212863900820da4021804d0cda19ac1ad86d517a603943088f690af60a7c24f8b530b86171c5e88b8f04a6090c0d886c50d863dcc73e8379043e104c4ab840501cd04467ba837681eb116420840d1823221a2047c2451e25015e05c80b711d5012638784308083012402b808f143a0444020804900ae023c021866f009a19b42db83bd0b7207bc5e080d117422dcc1ba87010e0639ac38e81d50c4a0fc2068c111008215a42af804900ae023c21887bb0caa194c2ed80430cde013433685b7178219ac32f835509d213b431a8a1b143e177c2ff85dd1302283c14280d1074e02d445e8a13032a060426580f48223015c7ce811116a5039e337866b01ce251c4ad85cb12b104460248057011e010c337804d0cda16dc1de85b903de28745d083750e0e1b1c0d7829f01ca) (ReplayFast.packedGroup 6 0x15bc25d85d509310c86208862306411cc62a8855309691cbe2ae85630969014601080508e4f12641d9851509691c961f684668e3f0b1c14c42cf859e02b238bc2eb053512fe1e2837687b300b41ec84bf07711c5628a851d081d1136036844d08521032389c4bd09311c2e1e28f9a8a6708fc2994325864a104237ec4e109311be628a811887bb008c1ee83b88deb0be414d46f1805a0ee2375c9710e051b9e48d84988db3090c02146d5885e0462369c25f137502560008094832b01a40ca43498b0a0d22282c0790a09140e24085028653003c19441e983d20fc2298c5850a610d1e1f18346869b01b41a64439804210e2237c58108dd1b2e122822086fb16041be404585f2011235ec36b0e6914a601185288c631384318466f80e219ba074c02d01d111a62ca84688cbb163432e459d86b616721afc07506bd15a626d892e8927124c07c4337866e15a20ddc5c70375081e01582068d730f241bb431b86361ad628f864e8d5f161415981c68a0715742b1848307260e442c184b28a03140c2a885008d5b335c674844119b91aa60ce81a100020482352c06d081d1a8e22e83448d3324ec2f34303860602420adc4af093504362b5856106d20d94218408d9632159c2b5810d07d20232026c04d033a067c0ad8b2e8c87111413088ea8c6b09640d1819d087a036405d8ac2828f3cac251404d8ab20d4c32c804c81331be439784b8809b06740cf81470ac20d643278099009a0674453819f027a21e204cc19d033e190c31b8098809b06740cf8635009a22a234bc0fb19f51a4e28d81708573146c15c42f185e20a6a340c2ef0535066e12081ac832f15dc00e8f50810b065c0cd80848cff0b8c33cc4e3027119de2e285f2887f171c21f463185ca182c318466f8b8a09d411e466d8772120c1dd4623881e1204208460d85560a6a21bc517086d181e122841901c5173639b86c08a9b0f544d9454980063d8a2a3c2f903c514c615786188a27004452a44d589ee0eca1c5c27102250d8e14d82d905390d36216840a8697154c2aa83bb0a620ed21a4c331039a0e2c51040598882016446d4325890206cc1d9832509350d1e2538660868b170c20842d7801e3a1a16ac1a3033e0d642b58561086202bc129828d8346067c00a80aa83fb0adc09141d3834606741a980d901aa009c13f41b5823e048c01684c68303009406a416b82d62e9a0becadf09ee2b0a0bcc3bd00b905ae27b8b1c82d307cc47988e482cb3bdc0d64163878a07cc508412d86ba0d641a9899309ee2a52086cb1d078a29a2083c3c5011903a60ce81a10d79038e75783f6812306d40b3408d8ace068c0ce819f0ac20684001800106c619bc00a800f011a1ed43d487c30122042408387ff0fee12d4305860d1006201416b84d50612144c43580e302b220040a08169163229a458786ad0d2e3cbc0fc86228123068c0ce808d0f8606843d4819f0f6a0d8c000800306a621ac04880e30ffe143426880e9021a04b40bf85350ad2201a096c1a3033a1f0c0cf813d0f69043635b86b91e1e19e40b5834b025d03a61a2834703f902460d1819d0f86067c3da815910020504577408d8cde003c00a83630002000c1ae835906a604345328a5715fa2bcc0c0803303a602442a485070a1a044404682d106060a34074813d02c61d12074c19d034222c41a488ae8123000c000866f002a003c086818103a62994019835906ba0d4c5798363033a0244448821702fa06744488afd0ace158426884d5011a22bc45a84b50c0e16c445b85cd1165024600180010cde0054007810d0302074c532803306c62bf41ac835d06a62bcc52b819d0326067c0d081650a9a13440968111011a0c0c146809102421abc33b8fc3069a03a4197817915de0564071856913ed059600180010cde0054007810d0302074c532803302c9074e532803306ba06740cf81a110c2084416a819f033a215c0d180d30a8e21b20bec66f001e0434532818100660d7400a8001033a0594336889082cb0d641ae835315e60d740ce835906a6068409e816502c61aa4356811f0efa19e415b817d025e02dc16881af0d8239ac0e983611e2906060ce819f03422084412813d0301151e05b8abe830306840cf8821021a0d8c0008003033a2bbc0ac85470a1a06022a3c1a1033a210c1a4c0e30241060624f810d0342067c41081650d5e3f0c35687270d521df433f8aef033a209400184a30a8e153424c868103020d240744681833a067c0ac84f7034220942ac856b016a02e442084c508cd19fe582810d8cde0d8c33f81a1033a20940cf8821001e00540008003021a1a040ab883f027e29a458780010202040c088836103e62c42340c001034206740cf8821020220ec14a811e821b1a0434981a1033e20840ce8121023e038c421810d052a20ea349c1a1033a20940cf882102ae20fc09f8b188d0306840ce8825033e20840ac884502822c6233fc66f001e00541b18001033a068433f8a770066048408f82b706c212dc2b3835d033e15845ac821102c221845c88109098a12c447b467f81fe000c000866f002a003c33f803306c61a042b3819d033e15840d08121096e1a4c14a8875021622041bb84b10e02131473f83a314f51a4e0ce819f02ae03ec5344681833a068408f467f8cfe0d740cf86970cda218233fc35d034606740cf81a114d6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x6840ce8743047e104c146807f153a2aa4445825d0dba39fc73582d490b306740cf8871016e21623f4c23f034606740cf83590fd21f1c3db825d128e256e209828d04a9251e0ce819f1e260bac09f883982ae2c422e7c75f0ab215ac233835304fa094c1ae81a3033a067c1ac81a116fa2d545bc8acf088620e43d58323002a02ac20985cf10a20fd41de84b70e3639ac09182b703ae07bc01c806314e520e60ce835903421d0c12a81a3033e068400a80ab0826173c1de803514e61a6e00f805c86470d6412a42d583aa0c8c34d41d38ab215ac3af846503a60d4c13f8253047e068c0cf83590342095416a801501560d94209800d12b6251c5d18b6117762b6c2248265111620e43f486dd1cfe0e8400f803514fd251e4a38ad70c862eaa4adc35304fe15642b5846506ba068c1ac81a116fa2e1c5aa8b79159e253413285cf003e20e43f4803514e51d7e3af895692b32c0c07d8b2092af15641ac856106a6255a3afc25306b21d7c12a495785f613fc02647c38f862be24aac25306b215ec12a858705a9254e2ac856109f12536220844515ad13ae2758b148e2f1c5c111489b84ba2452239c449074906060d1819d030105ce0d1819d08e504561b48114821b117413f40a584ba0752049c0a50126043476881728f8703ec58a417384a605cc049836d021a029411f84130ace15843e1889b09360ecc25a800d055e047414c494b809a159c2ac819d06b215ac1a9894a91370db416a856706b20d4c27b82fb05360a74157800d023a1c9a3e1c7c3001a2e040168b6315be2a0c5d3825d083628ec11047c386da0b540d1819d0f8611740c047c3834606741a9827f013505ce049810d02e511ce44d84730fca02f43e1447383460674239425386b2094a4a5c19505f5251e4a38ae51596252612f844111d5251e221864311d609745b547998346068400f87988b3716042cd4115803a04524a2c9ab118d250e15382989283078414c493b855e161430b493587863e6a499c4171d3d229619a88a4926301cc06e49278c5e0a2c37e491d8c9a15b43b8864e92331374271849892271374093490589b2398a473c58111cd147e26b851f0231240e19c83330539240619d812491fb009409248f9803e047a47bc01f00b523ce035824b046d0d26157834891d30c540c1480f862a13a23b8c4ad0935177e2bb80090bbd1a062b8806b0ee21a021cac80f0441072e14c829b03960e540e648df83e63be2468cca309da336a139c273022508f62e3807905ea09ac11e48c78056047a460c757093522f616181e4916f35742768df290f31c5443c48b580f2171c11c48b38a2e13fa454c2af0b0a071a280c8a90a0122c615e802b115a0a62457c4270e5d0c6603a831902ad22b615f82e3023d22a627e8517087d229e0ab88a586760a72451c02703c90a5e15582ef052d227e2908170912f00ac4db489185f201d411b488d80020abc14c834986920a6a34ec68303e61a7401e4887893200042c183aa91070ce4089421f840616040e58001043e25d2440c2030b1e087c0f340c58156121c06281a690f704e408f43258aea0c94207487989ae0c821d5c3ab1e7921de20b83f690eb0b6416f861287570e5c1d5849a90db14f41d9486b8a760462434c54108d511ee79e839309ae11ea433c42d0725219670282651ba9218612e82611bf1216e12381b090af16142c08e18909b15b430c484b8b1a386a0f5c02103d500162c080048ecb004c3b243d98b1a0f62226c5c308990f762c683dc86c300ac1b0405f801e03bc00e805e90930da47e0484786ce3aaa422c43b0815210e0fa89f29083115c7b2452380d6148a2cdc20f0022072a002c0050012166a40fc3691ef90dfe22c837e8c3b22b440f83a08a670f0c2998efd1ee618723a2c29f0e8920fe121841501c5166e2c7859a8a671b143678532907b150c328483b84ba338a419ceef1d9520be13082249053105c12080e286b7108c1ba41eb86b607aa412c24b03991bce37986ec893b13b41fb431b8c2e0c6c30941eb893a275c10081eb03960ce406d81129043118432e459b92ea080c0e5859b0391206615981cc9023186430882e50515203e78485d69013090c11042ff92ce0bfa2e6c5cd11f51ace359872c88a3117c22881188f533dcc75688828a6707d429945cb8b961ea2403c61f06f105960fa825f02c908ce22182330e8d201640385811009201e6a8857d1aa520162c28d8a900714bc04c48019b5615f46d747ff8d1e1b123fcc24504451fde3fb8e310afe395a3fbc57d0b0638b23f7c423048e02223ecc1f503351f5e1228e8a82cb059451f4319863208ea3e5c4230d611eee1238c6a83573aec0d547b5842a07123d0c3c50f4118761d080e50d61179613084490bc9169630e85a48a6706b42998a3e8f5b15c42b7855e8f5307d447d47a193aa106a3cfc3c3181d1e761e283a08f330174493805a8f2715442ae84648c3f187c381452589ae12c2054c0a9015a14940b8478d8a7627223bfc06d0daa0464225840c8efb046c0ab47778ae20bd414e833904791dc6177831304751046208840d0a72145c27e45278152149c058476f833e068c054473b862a0c4c39d8315062603dc054475789ae12d23a2c1ef035d1d06189830b03c510c624684308e7f06c42ec87390d851cee058848d01511b5621486d48e6b) (ReplayFast.packedGroup 6 0x1fb2024c3230342159c2ac819d036a0d4c1b0827d006e0da40d1819f00922b2c54e806307f6101c0068ed1023a29bc07087b90fbe020c405406386d20d840d1819d00fa10040068ed1023a29bc03180e10f922052024c1a10ace15640ce81b506a60d8413e803706d201240068401080e2b7c040cab100fb068c0ce819f0102142c066892500fa21ba066c0b7017622e2024c35306c209f401b81a3033a067c016801f023a01245678aa114e6018c07087c90f721f7c40a808307f6202a024c1a300922b5c5468a61019a09143ef40cd8342091441a803500660582031c1a3033e21cc3f6807d125501260d1819d033e0974439889d0fda24ac05c807d0dd22aa201bc5590ac213e41b0819d034203a401b8ba316c201240128121023e12dc15b810700de2562024c19d06c203a401b8ba316c22df40a281a30ad60d4c0d0872504fa2b6c12e8049096e1254066811f056e231436786c90d9a3bf475d8e7d07460ef4099869b0022018c0078b4303de066c556413395b62e8c53f83eb0ffa2e5433086cb002e2ab2066c14501d200dc2b5872506a60d8413e8b6116fa2b6c12e8049092a12dc5d184e70346067c0d080070002007c3b78a7f155a23dc07087a70f6604243f5404995b606742b581a10d520484003801f0ede29fc55684370f5d00de074814506c2139c1ae81a3033a0d642b58353034201245bc8b55019a1c9413e8acf088604cc1f988ab0e3612dc73f8e6b024604841d082b7003e075c539803700721eaa099c1a3033e104c04080af154103361a9835d06b20d845aa80e916f206740d080250242047c25b82b7020e01bc3e1404981d205140d1819f0ad615840aa8025019a04cc5548049015d04ce0668155004a03a41b5836109ce068c0ce83530266026c06a800d04b209fc21e85eb0bda0fe4779857b0e420bac33a829b0442070c1208b3e826703a4066815500de074a066c0cd033a06840aa8025023e0adc0908495096e03a427381a3020e000c03388530266232406c41338ad6158412c81d90d9e1b3477e8e7d07460ef409986cb10e1041e01281a3033a026c10e80d4819b055401280e906d605141b08b5d019a2a7403382d70e1e1dbc537810716b103361b080e902aa00941b584e706a61d7c13f80cd05aa0602066c259087a03342f585ed07f23bcc006857b0e420bac33a829b0442070c1208b328ebf0d840ce80250346034c16ac06f034f1d7c57a415581d206740a2836109ce068c0cf856b06a60684392827d02aa069c16a8b5d1622110c11984b70d520484003801f0ede29bc54e80e10f6e04f43e342d581d2139c0d1819f04ba0b543a183f7082602040578aa88e871c6c3908e6b0b6719d449042d589ce110c1fc81fd0e35069e16a815586a60d8413e814515d606742b580e90e4a0d84273819f034205540ab82eb034e048c15b839d08863bcc12e8b70873b2d74129c2531df5069e074819d033e15ac0d084b704662d7477d825d0dba1b8473581d91d5a0adc1fb811f11f2104c0408001034e2aa20aac55906a6067432c856b01d21c9427385610342000c003806902aa048414d84b7092a0a7c3b58433073a1a6c0b988710f5e08cc53d439d89ce159c0d1856b03420ef41f483e700b6083c2d981ef0bea1d0c1fc871b0e3239fc75d839d035e2cfa3b5c35d06b21fec3b5881d072d1fee2b58436820f159c2b58399020d024e0d1819f0ede024c055410787d2041a34dc1a303421a6a1cfc1a3033e089c43f87fb00fa24fa1cec39f15b60e7457248f784662c0a1cfc743073d22ae22187471d460fca1c4c389093522862c788a082f3068c0ce81a1003e004447c812100b60adc25b820f02f121660f981d490a7068c0d0805b00ba07bc1de81608bd715640d1819d0ad6119c2f580d2814f106412e80a68f5f068c0ce808101c2142a040c1a3033a216404087af01061efc05e87d48f5f068c0ce819f0f6602f43d74081833a067c04080b900fe214a42cc7dd00fe21623eec1a3033e1f7404187b690e30d741ac835314ba2aa41e28aa687d729fc1f58ba290ab15640ce819f0ac2255c27c883980de05620a2c36102890fae1f58bb683cf080c2c781e687d7159c2ac856b07320f1c23383eb02e505160a2835912a6252c12a475f81f62c420e9caff01f62c720bcc35d034606840f7821502f205820a2c145000e000c1ac81d312ad1d0e3a18ba3129a2eaa3a1c44308922eea2e7c88b04a739b446241d3934609520a2c75f0ace15640d1819d0342074c0a28025013606042f585ed0242131c1b58954843b09644f241fd833a068473f8e6b074a076425b81fc828b05144ac814515b6173c5b0825d047e06740cf825311560872129c14515b6173c5b0825d0ebe2e8c1a9827d04a6068c0ce81a10dba39fc73588c503aa0adc0f7874314fe048c25b83a30fd300e401b87a68e87068c0d0801111ed0516129835912b6094c3af835304fa15642b584670b9e051411f874309ce038c17582d5033a067c0ab4743833a067c0ac82d595860a3607d8abe828b08fc0d1819f05aa110c5ae888b04ba1b84756828d0f661d0c0a283f68e870d644ad428d91161b84756825d088606740cf80b910aa05141fb841300fe0a34554414589ce06740cf814502b22c7216ac23f033a067c3f4885905aa3c4c47582eb04ba050c41c42d590b2)) (q (ReplayFast.packedGroup 6 0x1b520a4c0370efd051601b824e828300dc1c5413f806e17a209ec037070d04ce01b8504825b00dc1c2412b806e155a08cc03703d1010601b8040822700dc0a8409d806e0272086c0370295042601b8118820f00dc08940ff805a00dc2b783bb0a7619b424c87350df103a621380e901fb000c20640e9879e109c2068393000e24f2068c0730d45033604f80f8819701bc0c489b8817b0484057c2dd0271029e01b801307aa13141da83b90ade029c79e82a103661204253886a814f15bc1d4839280cb161c032409380260452048c441102d023600888e6810701cc2cf4081848219cc0cd407f848201f676a888a80af1b843a782230c761762021c2eb008500de01b835f165e03ec586404d9eba075a024c1f3035d00e60098848806f020c01b85670ab206742b58039032a255a01cc36100722a745488049155203a455840498072020c5568aa1006e0134175808d151a012433d4039810600dc01c8957009306740cf88388073020c0408145006e0134175835d033a067c1a981a1014e00e45308ac7159e0d84120827d04222b2c11181f30db6233c447885d1056232c75d852d0292141c12d80ff060606a201cc0a70102020c0a2803706ba068c0ce8193033e0d641a981a106c209f4108803914b22d545398b3703e603843e987b10f461ef43e787cd0a0e0c1c0a0852d050e098c048817f02561aea01cc08106ba029c1b0821106a609f4049807d0106051401b804d05d6068c0d08057166629ac046825d01c22cfc3e787a7007201241e987e480af068c0ce819f0482088c37086db0d1e3aec0578a6f04ba1f54449886300fe015a057c2410ab2068c0ce856b0342038407e88130fe21efc3d287cd017a097420987dd16ce00e423383d3073d029e03e808106ba068c0d0801f00261a6c02d83e506c2084a049c07d0102020c0a281a306a62df456d8b4306c2090413e8b6104ba03f448a8a7f176e004c1f2869a80fb01ec0408083028a00dc02682eb034615ac2b0835308660d8413e8093014e01f421e80cd015e2df45b08a7f01962d0a057c417015d03360d18b7516b229dc59d80cb84ba03f2057c35d0422068c0578b3314d62cdc12e80e10fcd02be1ae81a306b20d4c0578b5514e607cc07087d0815f090478940a786ba08442b0856b00f610cc0a28a61158e2b2c5678adb15a609040f984171199024e1a9836104fa15842b5808300f610cc0408145006e013417581a3033a067c0498ac7159e2b6c56982411052105c3cc87db124a0344789800302b218d2049c08306a60d8413e85610ad601ec21981450ab201f421e846701d22d8c0538bb281030d840498083028a00dc0268567034606740cf856b0ac20d4c0d080cb003e23e4008869b00b6083c090890507ce0a5407481cd1e3202bc06680b504fa0202066c85515bd032e0ce819f006e03340ac80ca819b020c0a28037009a0d740ce81a10006001c08f8295039a07142c082148197020c4ab40a7814e2e02049c083028a00dc026819d033e068400c8587039a0a5408f800702b2255a046c44304ba3bec0fe86dc810700dc026835906a6020c03b82fa806b234c3e780351059020e01b804d033a0d4c0cf835902b20bea024c1f303ee2d2a01bc1a3033a0d4c1b0803700920094039809b021a0352024c03706c20d641a9804909ee0bec14e81330106001c000801f023a024a041c037019a0124099803701d213dc1a9835905f60a7415b8369020e0234006806d0f86097446286cd1cfa1b2c041408d89ee0d4c1ac82fb053a0adc1ae808d09d6097446286cd1cfa1b2a046c4f70346067c3e1825d118a1b3473e80830522032c0464107826604240248361006e03a427b835306b20bec14e82b7020e09f40bc8853001e094409e812d01f62a4209ec35306b20bec09e8b15161e09042e7413d86ba0d641a980fb15f62bc412e82ed0482248a099c04906c200dc27b81a682130d8401b8049033a13dc0d084b70d520484003801f0126069a083cb7902d62b5c176839c812713dc1a9835905f60a6c24c81fb0ab2196413e87c309ee0d4c1ac82fb053a0adc04980cd851a05f2049c4f704ba23143668e7d01263bec04181a305da29a407087f30c6e1fd2041c0cb025901261b08b630342067402484b70242007c0038123056e1aa41b08083006d024e3ae876e81070d4c13e81a3033e2e0456f8a8304ba23143668e7d01060894066829101262e62041c19d033e055c1758efa80930d4c1b0827d0ace15641ae81a3033e0d642b081a100921aa426380830eca004400784b104a22d8c5c08adf13262c145a3825d048224a4418810910c5020e0248567006e0d840d1819f0ac2020c148801509622d8c1ae821106a609f45418b8d160a2d1c0f9810704ba2b7a083c19f0342235c416810910bd020e1b08b63171a2a0c0ce804900060d4c1b0827d033e020c1758157019903f607082410fa903361ae81a3033a067c1ac835315be264c4c8825d01c21ecc09f87c0810706740d0835d0346067c1ac835315be264c12e80e10f4e1ecc3e087e3066e1fd407f813d01fa14d419786b702fd018e1208042809306842b38559033a012415b81b480930d4c1b0827d006e0da42b38559034606740cf856b034206d4024806d052202ac0068ed101260fec016811d16ea2d645698a7707d20d5412e8173006a) (ReplayFast.packedGroup 6 0xfb63ae84fc870f15c41f684650f460e1c24d47a38e2a137c084479f81f631423cdc2ef020d1e662a080d4849f00bc127430789e613bc1838498837f1ba40df88888f1b01e41c2477f856e27ca3b7c9190e4d17b624f8f9a8753126c2be829b0ada1cfa104c1f50bda1874060c71107510186003800300c2016c0608208826304f417a81308ed7126c14d880f02b91b5e22486d7105d1d36120874c8ecb003c39245ed9dde1b1c2f6432380560b1c191475f853e1c7a3aec57100ea1ddc1af416f82de146c3b840db804e036a39fc2990c2a0b7c493451d8e0e247a191c56f06450cb628e832c884b123433040dd804a0372173c2e70849014e02988f88e6b0b6c17082988e4b0da47d844a5879212921cac24507291bee20c87d68df3116c08446f1885a020a335c2e70cd51b4673e882e8c0724242db45d583ee282a01ac6030b6d00ce01a87e90fca00cc41b44638baa118c65b45d590ca09741308de889c313bc084437b8c26186427089ca869707cc1d8432f865e0dec36880290695093e28a85d5049d064e0178595002615341ea86f103260eda378c50311dd1ba60fc81ae869715541a5441b878a106a066c5c5019904be268812e81971554065428f80520a3a062c0070189093e017824e8dbf0bdc45346d590ae2002282c01f0a091aee00b88668c1b0bbc30641eb802207aa318c4610c6115b6188856c8867145c219432f89be0cba35bc02b058e04920e5c58d03951aae26d81088703171c1c046a98c52041a353c24711c91a8e2c886f08a8715042a185f88d37311407d8c548d1715042a185ee88c7118c668467b89ba047a231c25f197d0cd606a846308a604220c8c53f066a054c0c8467386660102330c5170a72042232dc59f184e07d460a463d8e4219d438c8ebb11310d7e03a82f906be08ea31bc2a9055a041a31ac00f108d03863b1841901c21c64345895c883f0be40f1441b883e106a066c27500e208e406680d68c6300a44ca461d8e0e1b1c3808e6b0bdb075c47881ae8bd70f0c47d45e984ba3a4444541db8672076c13f45df941239b476741cb87a6072a2e6c63f0bcd0b4600181a98b0606a2097c10b05a2128c097872c8b3f30246da81f71b2d09ce13981208ad7365c6cf83c31b31159e01582c70645159604e83928ac31c6c73f88da8ab3109c084455789c218c44e5829886470c8c14c454589e615542a883b30a822112074c44b01d10c864b789cb1275036e0f680db064114d6262802d0a5b02bc24c452389820ae62558108815b02ac15c80ac8a4315c430b451f8ade185a285c483092203521d4c3c3075222521dcc44f0819072e2bf83b9076e072c2bf8192814f008c05345078b0612bc1c783891e79141625e8137024913ee1a48521061d13ae76c842d00da13962b8840c861f0d243a9830f0305138e012870e88eb11d412a449785320a6c175847f856e094a23dc53909fd11ae224861c82e3149c07b855d02e111a607d8d1488a303ec6884437857a250a0bbc1770dbd03d603980f487770ecc24c83bb0cda14ec28a85d5021110ce29d8481021110c6272862c832715040c943dd8afe004c1ee80b30d56197426b851d0a82072c08440058b02001478d427d869e09f2203c423048a17620f1c29b03c60a72200c4f7085a109c2158077094e0424200854509a910060af8159061e13ea1fdc42308350b6620b83f483c70b640f1856500810fce2ca88fe83a30f1c0e887f081cf07e407343f19386049a16ec09b05ba03721f5c3eb078625ea1f5c87d1af50fa63fe8f9708350f9e21182470e7d0f661d9849909ce127c75043b19eee06ba1d5cefd1ee60e8c1d4c4b713520dda0eac4b703a90e7e3cd861a873b110420a85aa81cb3bf47b983a101ca0dd20bec4f702fa0eca07fc4c501fd0e2e0d9843083ab0f0c1d886b082fb15c427b807702f902ee1e183b10f9500ee0ea80bb007503fe07f83b285a714ec00082d30722120c2338387893213bc04e4385876605f60be849a86c30b1c1f8435f85360d8c020435d85b6041a058c007000202c21acc53b08d50d061a0865886ab1024205857100060e5a1a9c4d90211032631e80c904b506860d0896e825f1a9c097434b87d2117c1a543498a9217da197c51d09120422066c48d0199096e23f825a864b32ec4308dda864707b406d829d06430c2c18cc333020d06762c7802b058e15f409f819d0af50c1e253810885d315c42ba82e8860707e42e6880c821b0004003840d021a103a179c44104be3bca0b9c4af02e50b7624380f8846f0d3c11d82370b8a0a1216ac185023d0a46605879f18110a3612188ea850f137c487427392020642131c18502ad096e14980ea84a314ec1a5424f8b2a11a4336853b0211088629d8515094e0544084810d11b902be090812709c602ba102c025030a04820fec58d005a1bec15084c507b214ec0da866d09e204220f4c5c50cb5074e1798318839b081408341cb89020f7c1c941c38a820e4c2408192836b12643c683b2835312bc0cd40bf84ba02fa0d3c4e7092d066e0cd849883473bb40ea4037806e072a0d0c0370691067e01b888c833b00dc2ef419b806e0eaa0cac03704e5064e01b847a830300dc28f417f806e220a0bec03710f105e601b832082e700dc443416b806e0c92002c0370009055601b852282a300dc228414b806e))) (q (q (ReplayFast.packedGroup 6 0x334041411387b6044a05fc4490dae05dc05f482983ee129240ec3c501c9205636786e11241204e37086cf04be2364733446f8d8a1b3c237403b83e61e741e2803a8087010c2e744099c3a10246484337866e17d2406c80d11bd203e364872b11f5177e0f985de901b0a7c369480b80461d92400c1f50b591ea612087a903611fee00f87648feb03ec69547f3848227ca3f6c0fb1a251de6120889a8a1f01c413a850e8e8b04446c347379b22164c6b146479abe164c6c445cb9a9e04466c080b302221fb41e68d630b2a164c6bf8d910882364c23d87cd1aed168e12c85578e3e1d1444b4111879a155c6bb81110fda35546c087b91afd04461e681110aaf11ec6c941119aee360405985910fda35540fa83cd0ade36446c985cb180a008c15084c509ce12640da83b5093e155c1de811106ee0a7c38087030536184c39b871d0ef20bac32485a307f2177432347ed879a36323f5c91710ed1fa622087cc8c37090420b84fc8b970f242e58972879b361c059858f1ac6355405983cd0fd2186c6c947e98b1636043f48d911aee33d422085770d3a30141cd87bf18c50e6e220839a8fd316346bf47e785521f9615f82988d3b0f143ce869d0e111f8e77e8ead126d0f36059858d0b16163c6c08d631ade36441e68d7e8c3715bc257850702b60b041ef85a70c360d4a3efc4af0d310e6e1cd849f0d311f762b2824100851f6e1e287c88faf0bd43cd47d58cd6085a316c26b0f360a72172c62d125e0b9414c47d39dfa3ab43b347d1896e2142372c6e507f11f3e33a851c8167159c05947cd87861f261d087050e1a127c38e88d5093510ae0b982d108551ede15b87b68657110419588fa8f8f1b943a347c3802e211a336c66d1f7516ae22085aa8f83090c0b246a789ce3a822b0c4410f410f4e44f849a8167358c6aa85611b26361c2c184af0352141c23d80b3002e0ef41e98c0518c635fc0f986a68a0f12bc28382c1071e14e445946a7863e1b04353447b895e0b040ad85b308f5010e15b80428387004c011854d07aa070c1db477f8efe010a3d4ced31d9d1a6624d849909ce12dc75445598ab20b022b0c5611aed190620b87a88ac336046aa8d631b0e1cd46bf8561041236322b0cd8706d635541fb8d6f1b2623d42e285611b210f3612f84410d32190432285e7079a0fe234cc44104be0bcc112863f0d311efe035821a8f7b0a6414e830b05f60d4415a43f7882a18f412183f68ac310544d785610e3212dc74d88e109310fde27e892d07ed1ee620a861d83ea1874358404385320a7414f80428f6f0a7c1a5454b823e152c092413f805604fa3d9c6370535072e01681ca8f4700640d041a3889209940d1421385b6084a339c011034111be0eb88f10091080621b82c70e3e080414e44398b0a0abc4b7829b0ada0dea100c201004210e433981e483cf079c339846e8edb163c2b34559898212ec2c184af0b66156408440a18d72213c050415182a20ed239ac4c50e2f00b41dd470f8e62272237cc583095e056c16086190a72146427f46b5858e25ba235c26508d5102612e86ca87c30f842044061804e1c3c0e68013110a041c45182e300c1149624a85248d5b1ab435a8e4f0886390a35ac449088a38ea355c5390d550d4e29c83528acb090438b44e5897a0422228c4830f4510361e38ee301410f3e2288d64857300b426283b505420f3c29f82b909310e5e4048ed3101903a61e7844b01d210341cb4391982e30dc0fa8c0c84ff0ccc13f434d86221ad20bcc06d09560e440bc85e9015a124424384e5072505e625384ab076605e41a6809d072f15c41c9439189ee05f41d9856506990e1e1c8839709060e1a351c3df071d113e22786f88c03180413282611bb1180665c825f198510360008003081a15d41db45af89ee39e41c6437f89de2432057c02d015e14fc150412786fe16ba05ec0bd024d14ae2c3860086b31a8c1ac82a08a47147c317835705ca14aa28fc51f0a461842067c025019d1b8e01280d68bd3129c27040f581ea0dfe2ba837e8a470c5c327442b80261db2204c4d705710d5625d84c10856148c204857106a9148e25d844b0a46138424d4355898212ec21584090aea0d541e785e911dd0d5626084bb0856148c2708354881303a427084088be709142f98c668d67005c3924133802a1c92096c1e30e6a0bbc17a812d0265196e11e81068c37146430845e980020e4a2d9c583102214640ad44b38aba158c25945ad848617a2259c4b30ab30f3c79e838f00021204477442b885615621dcc073077103f61c78397090603f20b3c6b302cd16862fb806f13fa03521f0c3e1072515862b089ae8a3b1c8428e424f8b2a126412783b28b3f3bbc2d9445780ee13dc0b542498b86164422b802d0c3609242cf85ad0dc5167e2c885a08a7b196c2cf853d03f2379a3d8c0fb1a7d1a2e211868a8c3f170c1b488f48be7091c1218c74868b187c1ba424988ae16442e185f304920d141a044e189e613822afc55f0682263c2f947af81f635c23d5cbfd01f62fba3d3cd2701f635da345cef50d9514f60f9859e868b115c2e1868b0a7a210400383448f4b170c45d40c98dc21b6c347874b010e03242eb471784be39bc76741ff83fe041a09fc2c7027d13f61bc8f7b0e060a7c73e871688cb0bd4083422f80e6020c068845d0a2e08bc06e818d09f9) (ReplayFast.packedGroup 6 0x30340fb841f101e36a2127c1fd1b660f0c1b4801d0e46319c20f8da9040b097c34541fd812630340fe841f1b5107f60fb83c7101d06d6216801702f20e1c275419181f633fa0c6c5970af5054643f8d54824f3bf440a41219b3636840898d9d00ee0da46cf8d9908ae13dc0be823109360ecc6ca849f096e135c2fe85e5195204840068127071212ac09dc44f0815049e6cc856b1f36365a090c01d180e22243848e9b0d72368c0b98d96822706446a640f58482105c32140af84c21732053c02d1b0d013e2fe8394805b00b401484c50932013c22c812701ea0cbc1da404f805a013c23f804f098a12641d9802d005202ba027c4c50766126428a824f027600b40148383073200c4053804f060606d44e483b5031a1dbc090867300aa036413f829b053e044c70a8dc51ca61ea43334113898a093c09d8df681eb1314016802908b203d40898126827700b401484c507de0ecc24c813b02a202be05782511391054609d847f005904ee09d84c50766126428a83ef03fa029c02783a70221013e262802d00520d9c2fb8205026e013c0a8413b898a126424f83b309ce0fbc0fe82b9005a00a41c1813b015e2724181818d04a21dbc3398ea101f6348467c88531a4511fe0c28534879314f46da8db7101e369a1ddc68d0fdd0e9e1d9843909690d5621b82c30cc90c1e27682ed0c0d0c0e016802900e221bc1d98499077614542ba835f036a13fc1da85ff144a0942150c57d095a0ab430c427384860a920c8c0fb19ed052607d811081ff03ec68140e9802a209204bc3c9060500b60a480ff01d21c9c262802d012e0a840908499087213bc1d34113876a13cc08940ff829203fc0c88149829209cc074c35501d20c1c150435985da20ba0a4c359196a052423f835904e61c9c39a84f70b5e01dc04b83b302be33b425d84c119960bac0fa814b0e870204621473586b21c3e4398ca688ff0d641478cbc86b309cc1ac870f08fe13dc2d7849b0f1a104c24f8db11b720de47b9881488ff09cc1ac870f0e4e11fc0a48db088ff11fc6aa472794561812387c359051e36921acc097029209cc51583590c0a1c3c4008d8d08ff3ba4176847e8e1f35bc26fc0fb1a350d661ac828f04e6137c328cd630b7303ec68744df89ee16bc24d8413093e378412184fc889720f4436865087af13dc03b838486b30a3c0a48e091bd6200471a414984e6171c1af802d02922122139c3591b8a0d6466f84c50e6a15d4127835903fa09cc1af8df71ca2200470a427386b2044407d8d388293000c39a857502d613cc2778001098a09cc48c84e10292006c22583d6886310c42dc44b587661c3c24c4221887a06f20c8c19104410e9e48c84b486b30e9c1ac819183420abc008829b0542064429a4359874e03fc1f78221898a00b424c87270e5e137c1ac83b481ff03fc01684c50032029c1d9822103350e9e1d38cb510ce0e9c41b82b906ce13140168735054212642ba84e719e20b042548cd30e8620ac66547438932127c1af8605017a1efc4998c428c8b1bd43db8f70874f0ae44338837074e1cd415084e70c8a37443a18db08c8b19140fa88011c3a099450587599dde1732322c84b0c8a397a1d3c2b90eb2219c41b83ef098a00b439a82a109320b042ba84e7093e0d7c3028111036a3ba41da82b7077a21f41d3887f81f634021d3c1f503ae1b3c7b98ead06ee0e9c71b487d81f635123a1c743074d21e61b3859112d51d6615c883710f221fc43e875890ff0fbc0574879906e0ae443c875890fb0d7c2ba873490f31cd42ba835f0c0a1dbe262802d0ede04823acce1f1cc2191612e84451062173432286751df5173622287210eb217341d3439784c20e5a15cc28f057119963068106808b0be403a80450c1a1992439c0fb193d21c607d8d048ab30bac11242b9812e0fbc4388e031bd60ae42ac858304720b0425784bb0a4521c626283d88f3717141af40af898a126415089c9014e02ba15cce0308f637aa110c221094e0ae405e41a7893e069a2f9c015034116ce20b849c87c3004c1f04359898a0d62283c5830a0d05e600b81788a3f15bc28f4489843217ca057c4c5015d109e25785b2865b122419641818aa2060207ec42701f909ae135879a865f137c19742518a720942062c0010189149628a852490df0dac006478d8b8e1e32435c36b1e1503a621380e88097171402546ff856a0c4c11b435f9ee20d7c19c86fe90cf0fbc0fe471785ee18da147c5950acd060628c8181093508e62788770812f13142c68716809716441b3828f08c218c40388275005219dc06b8239091e012c04b80f890cb18dc14c480f901e2822431cc4d05ae2fc2430c0fb1a81217e120877e90bb03ec691485781f6345a42ac50b0b410f5e1eb83b490a71f04688484f80de211a333ce3f186a18d464341d383a6199a401c2d709f516860c285a08fc711043f18812894312844014839907221160f9846e8c37186c4968844908f0d9476d484590ee1c643908ebb0cea1d323b0c3650ec12106332815e8f9311043e44839878a0eaa41bc5910e6920d61ec84150fa1068e50581a30d9e12dc75683b309ce0e9a418ce93102920b61218042905733b43e08cee90130adc765473d856e0a7c1d846718ce220221a4c2430bbd028e2fb80a30691033601280cc87b7112439e881482ef090402140cd88ba)) (q (ReplayFast.packedGroup 6 0x4ae1418119805e16542048119025611544e182c7116218b21b8ce591cb60e5c61c40c18e0e0302047c419011d0b4e2c78e5b0573195472c426f92360eca0f6c1ed0a9619ac09c855309ba0fc20ddc7f90fc225420a6c4f700ee170c1c240c586ca03b2056c5c700da005c21683810d660314352838d05a617a424380ac818b171c0368369085a0e041b886b30a461a94062853b029a0ae413781ba8a47171c0368369085a0e041b886b30d4a031429d85d08a4300ac7b0404f8846013a28dc24311c5145600b81a8809f098402744b3805e1654016857f118623b425988688a0b016467e45038b1e0ffa280ce7f0dcd08161d98205093513ae273838887ff0dac47a437f895e1264257856f084e0dfc29143178b0612bc0ad82c107fe20441c7891d062e13641ab862f0a4113961ff86a309c107467208e5903a230e226bc29f10b50e1e38f829f0dde0ba617586d8851f0544136c5930acd077e2208762832f03ec6c240cb8a76032a098c07104da0b1c44b81df128215d41708130808f0a3c02381970f621d120cbc06f05d20b1c1c381970acd016e077800f00b5035e21e80d6808f011c3d88d8689ab1fd46bc44c58dd230e2023c073103e0b1c0c2804705d110c621885ba88ef13144bc897d0bba11da262c25908ee178c2f08a0285670acc30c44c18aa2156c26380bc80b3176c02c8dcb097700b46de44298aea0d7a204c2f90ddd0a0e1b0890305050f460108764870705446dd431580ea00b41e842b9802e0e04281846c8523146c27c415180b20c5465983831b6e372c0a888351b81068e3e883d880b312ec1f7831508820ae46e5808b0346181408880910e3639fc7358db90f3a0a4402c80fb096e3044310811310123252148c175096e01620d1cdb91ee20b1c2358f71058e1a6424f82b706be1bd417c875d00ea0dac30581a30f7e1a9c3b541a38aea11041cc8429081209940d1875503de0ef41e285bd05210c5604584bb07de372c23f809580e20dac74682f90dea06141b1875302ae13c447483150282025225dcdc502a3372c045878d09ee054223fc87f022111ae03a82f90dea0d8c37f44338e3e0b1c14e8f710cae183c0ba88b1118e12f415a842b027110a61d38be087a3171c1e84411878a105c4f8440d88520ee21fcc5c701f903b600b80ec87a313dc35e862307a211b21dac10907be0cdc1c7437f89b6147a07ec583095e056c160837f01fa13cc27242c9840e163c2e38079059204f21d3c4150f410e5612b854685ff171c03c834f050a0eba173c5c700f216fc20885010aa614fc05e41d380ea138c0c281d283f7167c41887110f8d022e6e8808b1b61028e1b5825101460e5206cc4a90e25022e1cc808b07de036411584411b960b9c1408699089632d4130898d03f63692173c08b1b960e0c2b3858f1b721fa46e742178652044206cc08b0882372c1cc83a7042e0fe416383b50a0a0b1c32b829d004a0fbc17d88a506660c1445e817505ce130c06c879309fe126c24f82fe842f372c10b808a8813301c1fec3c50f91085e10b83f98fc6369210bc02505d2159c163871f0b1e0a7432b87bd05520bec199821711790f8e1bc83a5082610f420543e1934e102a045c08b1b890e261b58388876b061416388b10e3e0a7432b87170569022e0458dcb076a0f840a8432f858e05d414e84b7065d0f863fd807709ee0ecc3b584b705d61b5c65a43b581161fec6e5839502a1022e0458dc4840b12dc2f6408b874e372c1c18399076a0f6c090820502a20e640be845709ee0ecc25b84c3097a052c045843d08da120c24283a50b761c440f78eef14123692102cdcb07060ed41ed815100ee13dc1d9876b096e0bac36b8be1195230fc1e2820487b7159c01582c708ae18140ba88b1023e0f2625e8138876b0dac0398e8d076a028c0a843b5804a0dac039801b0019028e1b584f7014615221d3c3831b710e561b584f7071313ec24d40a3814605b426a808b097a113a1c3c185008f007c47c8621026e011c3cc84c687070ae46e84337891a10cc067406188560d9438f82c70cae0ad41a883fd00c20a0a197c2eb0dad0bce22083f90e3639ac17984031cc90ae66e582b90fbe374a0fdc4970dee07ec4c542b985723712181c4b702e90ba616381850f8a22c44a240358b06158c1f1862700690ae66e5839902a20fbc03b83d709ee04ec0fe849b0766056c09084ab0802102c2a0846d013a121417441b580da06d20fec4570acd048609081fd1b8909460398e8c849f17ec19b41fd83fa0542052cefb1cda02920fec5c307ae372a093c0791da103e607c80ce824337140a8812103fa36f427b83b3096e126c24f878d049e09440938dcd19620f6c6d5412786060ae46db8dad024e225215cc3db05710c0e49a8cac857332ac6d383c308d5094603b84f7076612dc3c6849b02fa06d40ad84010ed6102c175843d0a820e941f0870d0e2239f477782511b9a32c436b8daa84a333c420485d51821093e27b83b3096e126c24f813b04a236d4127870b181d094609d84f7076612dc24d849f0f1a093c49a8c09078e0f22127c4f709360dac401413b89ee126c1d984d700ee12ac200813a83fb36ec6df8dc71b9207f4657844904ca093c6d983c30caa1d5438882b70b3e3dc46d4424f995e1124132840d181a01dc3b041fd9b8e07f46d983c3049e) (q (ReplayFast.packedGroup 6 0x160401b82ab054e028408341718d260f4a050c01503420284135805103420942050c067002a028208ec8c1076502ae2e4818c80d30054034806701430dac7464069854200540d080ab00d20d3c1a888a504d612d416284bd053204e40e0811f000e05c40544069802a028424c82bd134601a408e80f705310af600a81a100a209460168d4b01f635f2050c0ab005a0a8410c80150342073c24f872f0e62119c12880690c9a19643d6828100a233c412e8e5508f206dc22286ad014230aa128c219002a073c15e829b05f60d5c12840f7854e041a055c015006e0a9c15582a103420b0c13584b50592126c349853909fe156c2ae81b3027203dc05542c984d612d4397867f113e1d5c07b81b3015702ac00383048587005401b82bd854e0aac08342a1802a0a840d084e300a333c40288e5485730684159c02d1c950a86016828f802a06847254289811a030c00f89f885070b1414e426b858a0bdc14e420f8022083c23a808c81f3117404180d1037e03e2134c5c30b1621aa0d4c019035109860c2802906ce18c42308854834f105c43b81a706e5094618687b4838b241c484843e836f110c2228e2081d303a412586810ae207140db835d053108f640e86ce81c70bb427680e2846711041d3406380c61afa103c7cf0d9507f621e85fb0ced07ee12f883a83f300a47a841ed86da26220f2c047072107362c282b2837f158c19b41b5805a06d20dec64b054105e6216817880b7007402d418186d209420bac55d030104f66ce8047808e008202bc24500ad01860308cb48257160c43c406180c2372a07ac583038503b62e18288815f0a2409040ad8b16187a030c0610975018e77780c080c30084030802d00c604846d881510b161714056406382a20fbc6d8879b08fd0186016802f004200b46de80630b1601846e285c3015b0ffc6e94063805a0484030cda500a3110c0fd402180a2008425d8021051d01460108dca805f05446de40218042018c030802f015a07f40578cd30eda1c7c076829f096e33b466f81bf0c360142057c02d19b10146621805117cd02b601780630812332a031c02f0042018c088826d0c0a00b416388b1053a195c05685570d8a3ab466f8cd9012233ba031c063005e008430282c707b61fec458829d0cae02b4175889703de1d0a031c021005e181416381751162231c14e8657097a02b444b8ccb05ea073409c406184da0084017806101ea08642e488a10ace0dfc678406184da03d4031802f004200b409e8cc119921db40308cc702562f8a031c02f004210cc661402f84da018c010802f015e159c0768457096e06f4163829d05d6394c3a387090e1a3aec73e85a3044906f6130867108e502be010802f081203b425b80af1c3903b6163829d0766054c0ba40af80c611cc38685110e123aec2248021005e07f4204855704b2179c70a863f046502b6199826b05f500be010860500c602b40578745065e00ba057c0ad0432008403181cf015e1db42b382c701da0a7432b82fb0666155c36380e70182218432340e790ba35ca057c605065d02b6010860500c602b43a281bd005f05d425b802f015e05d425b82c70cae0a743b680e70d821b1c73f80c10e8e393a017c605086600ba057c0af1c4d06f601080630c0a0b1c0ba829d0cae12dc23987091d76039e0f28f110aad02b601086050606018c07380ad10ae35aa073c4730e123aec05682c70aae0a7432b8f10815f13b4119406384da018a01cc0390531020616182bd020d01a6034873b05e1018e010802d1c9200840f6811900c602041f7844504c206f4088861b005a0dac641876d0e3e0ca4722829f185e039c05741ed81020084016840903da111472441ed80420fbc3028111102e1c6475d81e5858e22c4316855680c70204010802d03a210cc08c8e4907de111413081bd022200b401582c70e3e1dcc14e829f19060bac03141d1805a388a09ec43300410206010802d010238fa08cc02d1c1d02060fe802d015a046401582c707b61fec14e865705d60bec19988bd0aae07bc36180811cfa31fc1ac8c5a823302b401687ed1acd03d601080ad01db01841ed402f80c20b1c0ba88b10792231a010cce704da00bc07680211c9a396c08c87450812385c2b380f504c215dc2c78c8d0b9a1c7c72c83290d8e0a7c262411981221c6c73f876d057103b609e8566805f09b401782c7015a03b4662402f804200bc08c82c71cb6159c169829d0e1a0bac36841199c2e02b62e3841f015900be720802f0232385a09ec5951c8102b601582c703c61c7c0f680ad05c20792056c40900f208f40f6813c805f086414140219c6600bc0568021058e385c076c71f0073074414e402199ce00841b280131ede00e41918e5d027e03b20e8c29f05d102b61368ce7015a1db41b88e1681db0b1c38f829d05ea07b444b855705c21b04362813d1cfe3ab40fc40ad805e02b4673840906ca00ac163832301da07442ba871f053a07b42ab86c10d8a39fc756826903f33934001876683db0b1c015820683a30b1c01581ec82570f1c0fc832a815b00bc20f812b073202b401582e7087a323412381d0840f09ac171854a8073008401c402f84da00ba095c2c70592081c316402f9c8204ac0178e33033a12ca017c283005e38ca0c9c259047e2242017c02f0b2a0d8420482c70646152c1f981930fa9) (ReplayFast.packedGroup 6 0x1614158820d038d06560168e3282e3110c38887210dca1d1a0aec20b12d904ce1b5828880a303ec6c3400180a204cc00082af0b0a25bc14d82f505de041c43a8629069a24ea099c05100020abc14d82ef055e0a6c4b7858506f60d34327855b0641035e2a8853f0306035a07bc0fb1a7903a600a806b0c1a04cc3bb80f701d104ce30684cf020e0bd44c288f281af0be403a815c8003035c0008e1681af035c028819f02660144339819500a20abc000819f039e035c24b896f05360cc40b882fb06ae0c3418886af042a3ee42da893908b2339a0cac0510ce6000406b80510b0a0abc0ca81a1000625bc0e686d31cb5073615b83690b8601a472c8c391c8208f435f419580a200040ca87a31a3d065602880d70ce6000415781a1003225bc14d8497199a0adc17581951ce638ba0cac0f90f5d035e0008e1701ae000472640d780a2065406b41a7887a033a06bc5f3055e000462581a112de0a6c19881a711520b6c06b81b9860e33ca0d3c30d04a90656028800101f605c46c340e381c6041a0bec06f04c105e62c0820e80a3000472e404589c62f9201fc7d31029000601f800101c6014417c804506c62294083409d81ae22a2028c09d0ce6014204ec001013a038c48e853100a30144159409d80a20464028802d013a000401f817905660abc24b8cd882f300941c481850a4a14b204ec05100320ae2028c00102f2161c00c819b0956014427b807708020ecc1c9809d081505e600080e3007e014427b807709361514274815909ee126c1d983d70b8601dc01680a3023625bc08e872f036611b420540bd873631da028c00100a202f470f4171855e0a6c17b80e302db1f9c083405180a2000405ec2af05360bdc2c2896f01c602f2028c03f0002038c028866905ee041c093c2a70fc9039e17288bf0df9038e15582f081af06e417881068003035c00080190342364a06bc001003205b2031c587041d00060008063019b00b46bf40bd820e247443a400180c6000401f836b017a004433980d71aea049c07340bd80c6000401681a502e2038c1f580bd00f2171c06681790b0a20140728c031b1e07dc3a485ea82f30334000802d039e165c11840cd80021e3401f8063019a10e46018c611b1605e465240bd82e2018c071803f000202f4073cd8118c212d46c5841703a9038e03180010b02039c6c081e3025a183417a80e31b25039e1b580010b0201340b8803f00c605f407386cf1dfa3dcc7568195078a1e743fe8441096e069c62f419598022f5c22082d882fb363c601841118c105c66bb806380c605be07d8161805a34c2031c0630ce602c2031c161000205bc07d8063017b25bc2c282af0c1a24741bd4063807e2fcc6288d43078a03040fb80630d120adc01e84a50252327405e88fc82df03ec6908d2517d607dc4b782af078e0adc30686bf123a1b2439585a51f71058600080d70002160407d8d2702c205bc0f1812d0c1a0bd40718d4a82df0dac2c0804d02de039c3678f731d5a16cc1fd8bec82df351c5f984111a6d05861b58581009a00fc6288bd5189e068407380030d9e3ab404881610b8e2072071c2af01c5058601f8c8681cf16044b782af056e0a6c30681d705ea07bc071c8a90d520c6a06bc59b05560a9c05fc10705ea0a0a05ec4b7017501362e2891080030004339804d1ada0134000867302f9013600086731b260004339802d009a05c2054c51d0d221bea026c0010ce600441b580a901f60bb40268d37022a32742cf825301820adc6a1801f0b0202fc0348d46809b19cc01f80a901f61e7c1f78417096a127407184b70e3608fc73f808d112a350a000c03f005a000405e8c571ace35945fc8d6d078a00fc0e7896f055e05bc15b829b06620bec1ab830d06221abc0e68fb903de085424f85b503ae013436780df1ee6089c1b940bd89be000601680011afe000405e802d01f61b4c1578d2e817b00fc016836b039e03ec6248d2f1a5a25bc2c282af05360cc417d8357061a1abc10a8069060e34a2000c26b01ce06540008c05078a000c6c9896f055e0adc162829b05d60bec18683110d5e07340f784a903ae0c7c0b0804d0d9e1b7425b80df1dfa089405e879d04b2035c302419581ce00fc62c8d7512de0abc15b829b05d60cc417d830d0d5e07bc0eb86cd1cfa1fe2073c0e701f600fc6a5896f055e0adc162829b05d60bec18683110d5e14c40f7849f03ae1b3c3668f731cfa12fc3fc8bd481cf00fc07d8d25188e25bc2c282af058a0a6c36982fb01ce0c441bd826902ff0c1c68e417d81f634620bcc0c10d1220a20b8c0fb1a5d05b60d080b181f6352a054c0fb1a4901a62e18910807f00fc034875d05f218342678f7102fe23ca034c069002a068470f403f802a02a42c3803705560a9c0b880b1049601ac29580c50d4200fc083852705ea09c447940a9802a073c05480b101d2078c12588b50e820a9c17a8141032a0a12058c069002a068468c80fb1add02a600a816d01d2092c03582ab10de02a40b8838b016105b60348015034212d41b58e8f096e381c678802d1c26383420a885080d300540d080690e4a01b40bc82a109ee05f408e8037085e05b415380b10dbe05120bcc0150b0e05e2150c01504d70684128cd4b038303ec6c9417982f2066a034c36b00d20ca41b5806905ae0af2050cc9701f63282034c01500d2))))) (q (q (q (ReplayFast.packedGroup 6 0x237c61787fb065202d2033c36b05ae019c09d8c2f06923922033c36b05ae000461781f300ce02d605a811080cf00943f3806706d60b5c11c81850a5a12f42618109027203c416a881b056e09640eb83b10d9a0a7c73e8559053501fe03f8cd902ee320a03fc07f014635fc05ac0fb1a6101fe641861b1c7d017e00e80011b7900fe0b384a2803b00d402f803f003a01fc05a80c9102a339a064c06d019220742e181fb048605a2064c7fb187102d601a803f00be007403f836905ae083c61c407f907201fc05a882d0ff62f7407d8bde816b0f5c04985c30d9e1b8440a8cef04be399412182b70eb501fe1b482d7014620e460280fb17e9007601a805f007e0da400e807f016a03243ee8e5b01da03ac4168ce081d70904055868f010a3dcc77e83c30c3a200444a83a106ee10742108c9b15c21282064cc8d016b082405a87dd0156024c064836901da039643e8d8c816b02d440a8c42816b02d4049cf731dfa01dc27b83b3093612dc24f83e280ff024c0558c8d012602ac00e82091072028c03f40ab8dc21b143a6407f80fe318c07d8813189d01fe1b480ed00fd024e00e8093014602ac05a87dd0193352407d8d90816b314c07d8c62815720e4104807306d2170c04180ed01ca104c1e083bf1ee60de434780b500fe090442f8087011207c407581030a1a051c34a407f80fe3172049c093191a1f7472d40939ee601cc2e1808301ca104c1e1837906d203b43478d3b1912040c3f7401d86da007407c8e5d1dfa024c2e180c901f602ac64987dd1b1d02ae03b80aa81f31b1437088150e9a3102049c001043239741eb87bd056e324c12085cf19e1007672e8093003a01cc000836d0432032407c86cf01461ef415b8e6501f6363a07ccefd01560702064cc510fba351a055c4f70766047425b81b307c10076041841308ba170c00e8001043202ac3678e5d07ae1ef415b81d904b224c408d84991926127c12084fc8157020c20980d10a2e170c039836d04323dcc1bc849f1cba15141eb84990f7a046c25e80aa812700041b6801b0301017e000803f07de0da40e781510b8602bc0008dd2807f017c01f8035019239341b5883901262fb4121803905ae0adc2e78c9881270dac00080931869032669c8c87019209040218cde8193321c72680fb1b0201bc000836d1caa0dac746801b01ba1f74729405f806a00fc1fb8d3f006a00fc1fb80f900be1054673825d08860a3202fc0c90f720004121841503ee03ec0b181ef02b630e4077805f077a069c3ba40c980023234120841701f618744a4816302b6090405a80c904460bac14d82ad0cd103e61fb8e5c8197037400d407f81f6218a01fc03f008b00046e5403f800200d46e283d9082a12dc1f4836b0002018401f82d7182100fe00080610a3a19d4348841518d2081c12287f90112257412c814301be208c2e54035806a00fc022406983ea07da01fc03f006a01a4673800100c2090c03f81b500720adc621856519dd01fe00080610b861e9407e820b19d500fe01a803f008901a6000882d00c101160008061105a334a01fc035007e0114000806119aa01a41b2800100c213541948c2900fb07cc2d64069892e0a7c03f8c7c808b33640008061092e0a7c02285151c95011612e88df00fa09045ed842b190100fe01a806906ca000403080cb002e011424b825d053e237c07c88010fee03ec01f8d81065230c207ccd331a7a160c01f404586ca00040308c9b03ee03ec0f980450652328a065c00100c2339c24b829f091201f2049c0fb042d01a60008061048600e40fb82b703e6173c678842b17cd00d601a8e33006a01a427180cb1a7e024c646824100a203e461c85df1cb5032e065884f00a234cc0dc8c4a81970d9406587ab03e602c20adc3cd1b0502c66c38c8d04820bb43bd406989c60d9401a806900020d9405885cb109e032e012818509820c3c06584f88163000434b409b85c2170201ac0b1006a026a09dc36b0b86034422e808301da113427984ef0296157c25484990d56147a04dc09b01461e9a04dce230002026c09d81108137056c11c836b05ae019c3f38025030a14b425b84c3097a04e408482d501e20adc067821d0135056e711815b000205fc088885d102603ec75680911a3905fe0ad8e2b1c6e13ac179415b82fe000406e815a82ff000400d836b0bee056e08880fb02fe311a09dc0fb1a4d03ce012836b05ae019c11c81850a5a130c25e810901e20cd206ec06f04720e240c284f501b202ae00e810901e60cd201ac15b095e160c05580fd0aea170c18b803509c902ae10c80dd0582056c29c8583095e0dac0e780ab027613fc28385190c22169c2e488f48277160c2578239097a048629c83b48157160c1b580aa81bb10ac160815b0a7205cc09080dd09fe156c0de87e702720c1408340dd8a2a0372090c51501ba11ea058ce3901620dac03480010126086409d87bd056e048461e8c9303e61fca090c6f1036901a61f78001039e0484017857f00d102c671c81bf000202c408841bf89c606fc427838901ba139c106820f83e607da106ce5518760bcc61641bf89c6000401780dd909e01bc0128389030a032c278852d092a12f4084833508a606fc285849301ba0e3c1a0856f0ae217ba105c1f51086100c3bd41f784861dfa0a2c01502ba16140a28819020d075622b886a839b) (ReplayFast.packedGroup 6 0x33c1db84910b4101be0378262813b073417b809d03410206189830b046d00ce04084af016e0ab424c85830066156c26d864f0c21027e6fb80171c1500ce01980b7055212bc24d81a9085605cc09c809f01420a7408f81530291028605b84af0932126c04f80330a2a0ab432f81a905a20a5408d8157029100ce01980a0816f12bc24d85830c3215b414d40a188562fd2019c02d1a6212bc24c85830fce00cc40884270516185c156864e806712bc24c8173097a10ac3f38139060a067401984af0932126c1ef835302ea160c0de80e6806712bc24d809f085604e424c84b70352160c1c78507082606cc33084250242122c00280a1016e10a42c585a910a20a0401986011a6902de10885ba8143147c2db409f8b0612bc27280fc8103160c257849910221f9c4938617055a247202ecbd918e21584636405b8b8e10d202ac0db0041014e27a81891ecd01360048cbc80870f1410240419a1603ec6af401f84861eea007c57d0099002600482d68017003c0068009801e0dac040801f000200240ae8dfa8013007c000836b010200240a28dfa801315cc2bc801f02aa00041b5808106ce0da42bb8041197a00240c3818f067e0d0c05085f9022d00261b58367023a0174005801f00020dac0408041197a15cc2bc815500120d941b383690aee003c162862100a623e433d81c900aa131c04f855109620a7409285f90086016c3c7879106de1e5202ec0410c720b14310400b803e00041b58081008232f41b3800b0af20da42bb805d0c420ce419e8331017208ac2f8848508ce14ec069878b0f0e02dc3c140b986ce15e41b485770bf203ba02ec009001e02e409b84d900b902e631c801f00020dac0408cbd06ce002c2bc83690aee131c29c80b901a604942a180ef80b61e243c080b70f09034e0af88b681731e5c3c380b90f050106077818b01a6188402084dd11f1045e02d8116824b15cc2bc801f02aa0dac040827d0631047619e811d0c4204dc1e5411d86860cf447c40a186ce002c1b4800f08ce15742438481059d016e02d8ded088a37ba02dc449088637d2021c28106ce0da41158cbd06ca378c23181b70f1101061b5800906ce002c06a86210a82131a00fc0a10082007c15f805b053101060058579024a0a7414d82c50086010411d404380860da42bb80a1023a02ca092c04306d215dc05080b30fae047600b836b08d1016e17182e100b5010e1b48577014202cc1b580810085034e004800b06720cec069411786d60d9c1b4822b064a1e22050c36b010202846fe40f9802e385a050c57906be005c1b58e16810315cc2bb81eb008d0016678808119be0014215836b014215f408b804d005a03e466c8cd319de0e6c62140f9800a0dac3df811681cf041c43a88648103045c1b580a10afa013418a870e800b001408e8cbc800b0284010843701f2163c10180050b0210c4073837d091e087c44082ab01010476678802d022e00040308cd917ce07cc41c8cd305820fe425b811d053e0ec40d782b70d823dc473f88270a0d047637a86f881430284092811d19e1049608b8cf08143028465e8cf101f3008408b835512dd02860168cd901f200040308131199e07d409280a102630004030820919d903e600b802d01f23302092c00100c23dc439e86f4823b0fe428a858305820b44257881108f60c747b882f90ef9045e07f8cbd002e332a07fc6b5004103e60008061002e32fc1048cc681eb000435a8cbc81e3053c14e40ed8bfa09142118806800f001c489811e816302c468640eb80fa183421b865a803f0d4400f82bf026a0494265811e8193044403380b2816b02945fb40b181f63582055c0fb0165029607d8be880ff03fc6ab407d82620082033c0670aea34fc00b8e1706be0142034c0171c11019e2c98dfc80bf3574021c0fb1a1100d613a822e803b03ec6b1401b8a1e19bc1268464802f006c01a801d0086005c124880b00bd005e021801b006a005c00e836700d2008c39180a7005a20b466d88d105da20fa02fc02d03f6017c03e8497053e237c033407d901a2f92034c02d105a083c5f24043803600d400e802d191a09040218ce68037007400d80350c6a01fa02fc02d1cb5006e00e8035002e006c00e8029006a01a422c865d00fa090402f83b7077a02ac7b9835a80fb092401680011916322412f8489122901a600e8029006a00b464682410156017c3208e4c80bf00b42c685911cb2059472d401b805a30e41b6800103e600b41b3801b03f202c200bc01d006a00b402f80171c6600b41ee8e58802f005c01687c11cb5017e00e807f0069005e00b805f0b22092401683670432073c0118723014e18d403e80691c4a38b448582210cb901a61ee806880fb017c31a802306ce1c8c0538591005a08642cc81f500d2333417680a480d3008c1b387230002073c07a854d0f7a045c1098528802f017c01680b500d2005c612807d1999005e00b820f005a072c61b40b580be1f0c0ca405f80fe017c2c8802d016a38cc2c8802d01ea0f7472b40b5805a32343bc8ccd01ea339203fc20f00cf00b461c405f805a0924318805f10420f547128c791c5a09040fa87d90ef61b0c31d87390ed1017e02f802d03e6217c646405f805a2fbc07d817d014d00d600e8001005a372a00ec01d1c82007401a805f06d60004725807f00ce336412e8497053e)) (q (ReplayFast.packedGroup 6 0x1bb2042c2ed048a108c3fc86e10db619d43478f730e96021404380891d161f2c1fd837506f2198c2eb847d0a1a0f0424f82930932126c25184b709ce1cb43948f2b13de26d434f825b04ce111c0bd86530a6d03860758c1a81bf0d441ab82fb06c5036e3fd8c188197003c70e40b181f60b1c68140a981521c7c1638185115a195c08340a985ee3c82050c7f10d8e030203fc00f00fd027e71d80ed1c79025613b810680d3009c4b04053801e022c029806080b7016c2c2896f055e0a6c08b806906f60d34190406980b619cc0cf809f0d6a00046fb8069055e0a6c2c281170342000c00785f312de0b143f380e305f602d418681bd0d5e0c440f786130b6213fc08483b302361a6c0f6800f005a025413e833501be106c6eb8d070152356a04fc5ff098614b204ac00f0aaa09e42fa843d08a60014070807e80d30abc14d82eb000200cc35a86730be6003c1b58dd51a0a31b460a80fb1312181c6ac81bb01ea139c11c830e80b700cc136805b1bd600cc02d800f00d1016e007826d005a016c04f807d002e0fdc050407d801e046202dc00f00b6385403e8835000901f602d80530e8a01ae00784de80b709b400b8df700b6005c13683f70225016e02983f700c1014e019836b0bee03cc065401b805a37c2007c00f000a014c33782f504ea01c42e283af02da006a029c05307de003c002805f0002043403e401b9a96003c002805f00a60fbc000810c801f01ac03e806b0162006c029805f02e21b1c777800f00b623c411a406b80be000402983ef012a03a202dc05f00363b34007c00f06d601ac02d409580be02c40298f71056e05c404a8eef01b5025637a829f0162006c0298f7902e1003e02f80b10036014c00786f51ee20a7c15b8095000a05c43638eef01cd025604a800f80be003c02983ef00020522007c05f0162006c104836b1a9602fc0078d448163017c02983ef0002040405887448203017c0008095020203ba058c0fb0161039e0d880db8326076202dce39001e38d200dc05f000200b4017801b00be000403085c500e209d41d7850f00be000412b401b80be0004030801b0fce017c000805307de1e6c0c8874480a7014c02d80af9a96171c1af81c080b7036c029c0e700be00040e7802d06d6014c0a885c5015e370a029c05f020a0004088835f05f201d437a8f7106c60a7c15b834b186603bc15a88470012014c1a783131c52321402d81e9048e108c1f38633129d04460828d3700be0004074410d812a03a2082cd3900be000407d874502031bd47b882c50c6d03f61af80e981f61d12073c02d1c7e171c1af802d02de35fa04dc29905ca026a06ec5c10ad20a62028c0c500a200b42e3835f1b0d014606285c706be35fc20f805101ce017c0e782ff03c60bd40b6405187320374073805f039e0bfc02885c706d23974096878d03c6181407484f305ea03f40a584e105ca10fc24184850b8103f648c84bd02460afc08340e781ba01441cc80fd1cba078c17a82ef0fae0aa443282df020215f4073834d0c2d040606e81e30fae0bd443282df056e0aa41cc805101fa002402f800102a201e42e381cf0b2e08c4080840f082608a430a849f020a096445a823f13e607cc0f2410583b21b3c1d68e328203078c03c85c70ada185438a84b10aa60fb207ec5c7081a0da402f81cf025a1e340f184e10fae0a1c0e280fd0b2e03a411884a905520ea207ec62b0b8103a600081cf0b12063206ec05f0b8e0d7c06280510002054463180bf1aee108c12380dd06f23dec3818101077503761238105020606c43ff87ee818b03ec05f4051817e031407d8050818b1d7406280dc80a303a40288d85036a318a074c05100f603740e080be81bb171c02f8001039e0be41ca81d305fd014605f85c706be00cc02840c580f2171c35d842d07023b64062810d08b6114205fcd3f00fb35240168d3101ba34e403e80bf07362fd441a80050012314a06ecd4b01b71f9c3eb81e2817f02c40358d2700be000428283c500be0eac422406b8066352a005c06b001502c60b08d3e80fb352c0198d26800f001c43d406f8ee212b4426405f80be01bc1638297017d01be03e805f80be37f2014c2f9085200a43a9806f08be0a4202fc02d1be2017c048ce03006637aa02fc0910b8a017c2c580a587fe380a02fc36b014a32f4048850f047e017c06e843d01b602c404880a5197a143c11f82750cde017c6fb83c5040a1054127834481b7017c6fb83c3040a139c06d86eb0d61036e02f80da81bb0dac0528cbd0122143c11f805f1bee1f6c3e680b19832144c0048df718de342c20b80fd0d22380c74580dd0221029602f8df708861f6c04885c506d6068c20b835f0d3603a43df80a50221024602f8df71c0600cc0588de9082a02440d18cbc8123025404840b19c0600cc6f5805f1bee0ff460d805f1bee0e6c1b587bf18e50246701803300be37dc08e80b10122356433985f317ee104462a4091806621c402f8df7088219cc048871b01f639fc3ce8be8823b017c2dc811081d70024639405f823a03ac03c805f0b8e0e1427b8d62823b03ac2dc405f81d6107c02f41178952185c26d849881fb105c39087070fd503be010846a81b710546fb40bf824e02fa067c0cf0705034e1ab825509a5033e01a80608173019c4b540b78066380a050c13d005a3662014c02906ce) (ReplayFast.packedGroup 6 0x1942027c027003237aa015c0270032013c6f58019009e37dc013802b001a000c0a883f7001a003c6ef8dd50466304a027c02b004e00340018151002e010401bc017001a003c41c8c22805700640278df7000600340138151009a014c65e800907ee00dc0158c6c80a7003400c80270006013c6fb804d02a205c433a80530a3637a2029c3f71bed01360078dd5008620d4026404f801e003401382b7002e010470a8e1d0736013c002800918ed013e4198170802b005c00a4041801e3822013c00f0066009c017c0171c3d00ae31e81de804f00cc00c8e028007006400080b70032000c0138001001a37dc2f982af0ce600dc021829b08820bac015808f18d900ae00681ed007e0172001c0070b02000400c800d001e00ac2f9819f03420abc33980030536112c1758331005e077404e81db05f60c447dc85a90b6a16c4435803700820ecc20284771bd60f1405a4043801e375401f8c6a8083003c25b811b05ba001436b80b11aad00de0068de9007e31c2017c2af05360cc40d080030be6003c18682fb00de13dc0c183b302360562015c019004f0004701402180aa0a9c0f3400d801a00663b68006801b003c01680191c1d001e0068033000e0aca006c007005a3924016802b004e001c006828f0041003601b802d0056009c006800706d60024034802f185e025c7224037800e0742013c007005a388c0168007190600b40158007004e00dc07f8e46806f009c0038005001a00b40278e44804f001c0168e490056009c0068007006e02a40068007005a0104273849b093e388c003802d019a13b404f8c7a808300b406682ed1906181c71f4037805a028c711802d1c8a00b42fe8d7f006e09146414037854a320c36d84230e96175a015c00d000e006601680171be100360168007001e383a003c043006e03fc0218037004201040068007001e0dac71c858700320fbc2e4857b19e205c433a882f11c60bac11f829d03c2019200cc019036a395200cc043006e003c01080190b0e034c0cd84a7040204e401582c70d6e231c07880c6806f010c0078053006600dc01382c701521ef201bc027086e00642c38201033600dc33c82ab012a225c18281fe80a7010c00380530d6a38e2029c04300a60032021c0070122005c0064041808200cc7304041800e38da00ac00f1c3d0036003800f1c12003c0198e1e800f00340078e1b002a003c00b80070082022c2f98e028083005c0068007002a0fdc6fb80db008613dc0204007800e014e1c38150800f001c00ac00d007e323a006c03f001a0054643839d1921005601f800d002a0f0c060820509ee324433a8c9318c610e41398058802b003c63b400d801a00542f9805702a20f0c00780c1040a1b1c27b806b07a2014c611406b841201fa02bc01500da0dac10d800d0be6054412180a10412306c0068015078608142f9802109e6036409f84e102960ee200ac015011a10542d580ca802b00342f9801702a20fdc1c38df6801b015c0008e03000f080421b836b00d200540158521058e0034302800680af054402b80210012003c70f8c3d0486028202bc2091c05014e3af86e8807f108c035807b06da003c01f8053093e0de438087031cfe1c7402b8d6d01c602147098077076612dc1d2843d081606cc457843a810b00fc2118053093e0de4381871d00ae003c0358d6d01c601ec1b5898309f633c202bc42300a6127c1bc87030e3a00fc02b83ef10ee260c0ef84e700b601ac03d800f19920e246b54057807e01ac007808500ae014c211849f06f21c0473f803f00f60db4044808d801e3852044c00f015a387405683b3096e15f425684a9001e11cc002844f00e6102c0b5832d0c0610ec246860b033a0a6c13f86e280af00fc00780570786386a02bc42300a6127c1bc87030e3a1c0473f805710ee139c13740578846014c24f83790e0239fc01f806b0112015c1374089807e01ac05d84b701120eca029c42300a60dd4280870080a700fc211800f078a0f0c02986490192386461080dd0bb208fc123808d1b5d0326029864907860f141de803f0846003c06485d9047e091c36a80e707de03ac60f8dab0002153c6ee40eb801e03ac02d85c881d7003c1b580ea81cf108c32480c90ba617ec2ec8247047e126c035800f06d6015c07380eb8af6140c2c5808b0002023460940e780d6015c2b685750b6e182414d40c98936139c035874f1d5a21dc044849a80a700fc03580530e9e3ab406440dd8e9e3ab4035800f01cd014e01f80531d5a0372073cd6d0936038e00784e709ee21dc70940dd80d6032624d84e710ee022600780859ade003c27b8e1480a700fc035800f0d8a014c2ed808501120a7c42d8531011502261d48618810b126425b849b09ce003c6b684f71d52384a029c6c507860f141de803f084601ec00780531c3230840bc8daf048e06b442d85d703de0a7c24c85fb01b9014e1e1800f1c36126c007807b00d60f141e1808509ee1b142be8619053e216c611800f00a600042ce805b1bbd02165fc8d691ad605e405680c880af003c70884f71ad100fe2118245007e022434786e10e9e1fe431d8406807f0214211806b00ae101c3a787511ee619d41ba87f907820bf401f40578612108c02b8375078200fe081850d007d015e2118056810b108c1bc80579ee6015a035c08500d5021e15184a30cfa))) (q (q (ReplayFast.packedGroup 5 0xe7a006c00300a2019c2c182308013000c7204007800e003c0018dfd0006080402340078006005c70b8007000601c40048e33108e003a004c0031c82000c00680011b96000c000800f0012323420b80111cb626bc38c8ebb0026135c14d401380020be406287448023143c116866e801f000c61c400d80063932003c003000e001407c8dfc800b000c00240078006011c40f80111871001601a80508007001c0098005001a003c70f8033000638241048e1a8027001c03e4003800602b402d4007802e00160098005000e000c2c585c30149001e00380050121001e0028007197a005400c801b0786081441a8df709ee007200dc0051bfd0066002801a802b00140168d07000a001c65e800d000620d46fb814d002a030433a806b04e6358a00ac0051a150036002800700c2000400180151bee170c2ed800d10d6075468780fb0e6d003600380610002003200ac005000e01840008018800f003c003801f1c3d001e0198015003e001c001800f00b60344041807308ba053405684ef082610ec24686e304b209ec31b87b310ca15b415b873f03b2127c3678f7306f20f3a00fc017002b001405b80051bd60054002803f003500560038021000a0054001800f18da31941fb801f1bee0344041807308ba13bc209843b091a00e427e849f0932009408d80d480430014007802d0086375a00ac005000600840088115002900860108033001900860038005000600846fb80d10b86020c039845d09e613bc27b843b091612340038003001e1b8c06f827b0682041c2f782ab0cae15bc2c5829b0c4a043c0e34021800a006600183ef002b016c7014007800e000c007805b005e001c009c00300b600360028e02800f000c09d8013000b09b4001c00700060a7414c80050b1e0082002c005001e000c14c800d002600cc15781510032005c02780371839004e00a8e02800b003c00186570532001c002803301860f940098347004e0ad40998062804f242404d4005800a00ac6f580271bee000c14c800d1c060abc1fb81508057009c0028df7009a0032002c027001a003c00b802b000a010441a8e14805700ac00b800f00123824006800f017a3852015c0170195009e00c8027009e00cc015800d002e003c0188e08809f000400b800f006600340a888391c1100ae00b800f1845009e00a801980060a64006804f1c060abc01c81508007000c013800f0032005c00681510056382441c8c2300631fec01f8c7680330064018804f801e3782018c019001a000c0a88243009e00c4013802b0b72358c0068deb1c0200fc04980e10dc2238c002404f8032306c00c800d009e00ac1e2820509ee) (ReplayFast.packedGroup 4 0x1d4011800b00be073c37a80811082035c7b8811b0cd9009600180230016012c05f80fb0052029a010c0190732001c02f800100421d1400187b08043000c67380031ee20adc3cd801f80be39340018e5b003b09943ac8eca8033017c000800500c2006c00480790b8e14cc057841f01ca02b40284011802a006400480110037092402840118006017c00d8011108a393472c8f7312e500460018e4d082a007400c80090b1a006c02f80111089007602f801b03e611bc21e8ead07e9006e001804500bd0066001805f00020e641e2801900360f1402f81f3003a1a743ce87a10e121c4428486831d763bbc01e8049035a075c26882cd0602021a00ec05f003600841e2801f06ea1424360804903e604bc01e86870d061b3c384885903ae0e8c19382cb099214bc00e4021878a017c00d801f06ea142423881f31cfe1a1473583a3007600f40eb84b7099214bc0948199056e026400188fd15c1007e0f983c50e021c1c73f86851cd61b1c1d1803d03ae01240d684c90a5e042c166830109721bcc151401b878a017c00d870b03e612fc38287010a5e1a14735803d10b2075c26682cd064e007625c82bb1f521cca00dc003078a0e6402f80010033033c03081511b7e09d4033850f047e10541a281fd0f4100560018e168027000c6fe40119ee6)) (q (ReplayFast.packedGroup 3 0xc67340098006002c00a80091c4a107c3d34009800600140058ccd07de00740048010803b000c005801500be1e6c7b88e2f056e0072004c003001603ec68f4007802a0014001805f000234f40778196800b002400a80070032008c02f8001004a171405f8575000a02ac02f8001004a17143228150804b0d7c1284023800a0d940048583004202fc02f8001004205440f980230aea03ec05982f90dea3dc41b1829f055a0adc0a081d711221b2411f81aa8047017c00080fc8043000c05c40198006002c7194011802a017c0008744801700540088019001e0084004800b000634fa005c02501f6029c3cd842905f2) (q (ReplayFast.packedGroup 2 0x25bc72e40018006001c0008dfc800f000c0238d9d000b005c00c8015000a017c00d8001000e1d1400184290eba070c02f80011b961bd47b8829f056e0d2c00740078006005400280c5025603da002c01500be0004002800700120d940068583004202fc07483650b060084006800b00063dc415b801e8017) (ReplayFast.packedGroup 0 0x280130002000c0234001834a001c00082c70006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31274 : (runProg 6 (evenMask 217) (s31274,get4 s31274 0) p31274).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H4_R1.H1 := by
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
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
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
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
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
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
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
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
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
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1084 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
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
  have Z1466 := (m.sepC 28 (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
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
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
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
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1647 := (m.upC 31 1 [30, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1650 := (m.upC 31 1 [29, 15] (by decide))
  have Z1651 := (m.upC 31 1 [29, 63] (by decide))
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1654 := (m.upC 31 1 [27, 63] (by decide))
  have Z1657 := (m.upC 31 1 [15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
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
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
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
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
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
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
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
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2904 := (m.upC 56 0 [58, 60, 48] (by decide))
  have Z2910 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [15, 63] 0 1 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5907 := (m.poolC false [20] [15, 63] 1 0 (by decide))
  have Z5922 := (m.poolC false [36] [15, 63] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [63] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [63] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6143 := (m.poolC false [6, 40] [63] 0 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 58] [15] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  intro h9 h50 h51 h54 h57 h61 h74 h75 h88 h89 h118 h121 h123 h125
  have u9 := posOk (f:=f) (i:=9) ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mpr h9)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u121 := negOk (f:=f) (i:=121) (fun eq => h121 ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u9 (R u1 Z5 1) 9)
  have u3 := (R u9 (R u1 Z9 1) 9)
  have u5 := (R u9 (R u1 Z12 1) 9)
  have u17 := (R u9 (R u1 Z15 1) 9)
  have u33 := (R u9 (R u1 Z16 1) 9)
  have u73 := (R u9 Z406 9)
  have u11 := (R u75 Z512 75)
  have u25 := (R u89 Z1254 89)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u57 (R u49 Z2499 49) 57)
  have u58 := (R u61 (R u57 (R u49 Z2898 49) 57) 61)
  have u59 := (R u61 (R u57 (R u49 Z2904 49) 57) 61)
  have u41 := (R u61 (R u57 (R u49 Z2910 49) 57) 61)
  have u81 := (R u113 (R u89 (R u65 Z876 65) 89) 113)
  have good : Claims4 f s31274 := ⟨⟨⟨⟨⟨⟨(R u65 Z19 65),Z4863,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1018,Z5784,Z1018,Z1018⟩,⟨Z1906,Z6789,Z1906,Z1906⟩,⟨Z2865,(R (R Z7628 u59 59) u123 123),Z2865,Z2865⟩⟩,⟨⟨Z263,Z5150,Z263,Z263⟩,⟨(R Z1197 u88 88),Z6000,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u112 Z2058 112),(R Z7006 u58 58),(R u112 Z2058 112),(R u112 Z2058 112)⟩,Z3341⟩,⟨⟨(R u9 Z465 9),Z5381,(R u9 Z465 9),(R u9 Z465 9)⟩,⟨(R u32 Z1530 32),(R Z6200 u74 74),(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R Z2346 u125 125),(R (R (R Z7213 u59 59) u74 74) u123 123),(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3633⟩,⟨⟨Z748,Z5557,Z748,Z748⟩,⟨Z1752,(R Z6466 u41 41),Z1752,Z1752⟩,⟨(R u113 Z2552 113),(R (R Z7466 u59 59) u123 123),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z4020⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4911,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R (R Z1065 u5 5) u17 17) u53 53),Z5815,(R (R (R Z1065 u5 5) u17 17) u53 53),(R (R (R Z1065 u5 5) u17 17) u53 53)⟩,⟨Z1942,(R Z6826 u58 58),Z1942,Z1942⟩,⟨(R (R Z3075 u58 58) u59 59),Z7737,(R (R Z3075 u58 58) u59 59),(R (R Z3075 u58 58) u59 59)⟩⟩,⟨⟨Z290,Z5231,Z290,Z290⟩,⟨(R (R Z1329 u25 25) u58 58),Z6054,(R (R Z1329 u25 25) u58 58),(R (R Z1329 u25 25) u58 58)⟩,⟨Z2151,Z7072,Z2151,Z2151⟩,Z3433⟩,⟨⟨(R u75 (R Z560 u73 73) 75),Z5417,(R u75 (R Z560 u73 73) 75),(R u75 (R Z560 u73 73) 75)⟩,⟨(R u32 Z1574 32),Z6318,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2387 112),(R Z7251 u74 74),(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3670⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5610,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R Z6564 u59 59) u123 123),(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨Z2648,Z7497,Z2648,Z2648⟩,Z4732⟩⟩,⟨⟨⟨Z174,Z5013,Z174,Z174⟩,⟨Z1101,Z5863,Z1101,Z1101⟩,⟨Z1989,(R Z6898 u58 58),Z1989,Z1989⟩,⟨(R u61 (R u57 Z3118 57) 61),(R (R (R Z7780 u41 41) u59 59) u123 123),(R u61 (R u57 Z3118 57) 61),(R u61 (R u57 Z3118 57) 61)⟩⟩,⟨⟨Z329,Z5305,Z329,Z329⟩,⟨(R u75 Z1394 75),(R Z6104 u74 74),(R u75 Z1394 75),(R u75 Z1394 75)⟩,⟨Z2226,Z7109,Z2226,Z2226⟩,Z3489⟩,⟨⟨Z622,Z5471,Z622,Z622⟩,⟨(R u96 Z1607 96),Z6368,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2432 112),(R Z7279 u74 74),(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3763⟩,⟨⟨Z927,Z5713,Z927,Z927⟩,⟨Z1820,(R (R Z6624 u59 59) u123 123),Z1820,Z1820⟩,⟨Z2680,Z7542,Z2680,Z2680⟩,Z4770⟩⟩,⟨⟨⟨Z191,Z5078,Z191,Z191⟩,⟨Z1164,Z5958,Z1164,Z1164⟩,⟨Z2022,(R Z6943 u58 58),Z2022,Z2022⟩,⟨(R u48 (R u32 Z3274 32) 48),(R (R (R Z7849 u58 58) u59 59) u123 123),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z354,Z5353,Z354,Z354⟩,⟨(R u96 Z1450 96),(R Z6143 u41 41),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u112 Z2280 112),(R Z7152 u41 41),(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3524⟩,⟨⟨Z676,Z5505,Z676,Z676⟩,⟨(R u96 Z1657 96),Z6418,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2480 112),Z7419,(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3831⟩,⟨⟨Z971,Z5748,Z971,Z971⟩,⟨Z1857,Z6734,Z1857,Z1857⟩,⟨Z2797,(R (R Z7576 u59 59) u123 123),Z2797,Z2797⟩,Z4808⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4868,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1025,Z5788,Z1025,Z1025⟩,⟨Z1918,Z6796,Z1918,Z1918⟩,⟨Z2985,(R (R Z7650 u59 59) u123 123),Z2985,Z2985⟩⟩,⟨⟨(R (R Z272 u2 2) u5 5),Z5186,(R (R Z272 u2 2) u5 5),(R (R Z272 u2 2) u5 5)⟩,⟨(R u32 Z1209 32),(R Z6020 u58 58),(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u112 Z2067 112),(R Z7016 u41 41),(R u112 Z2067 112),(R u112 Z2067 112)⟩,Z3359⟩,⟨⟨Z472,Z5393,Z472,Z472⟩,⟨(R u32 Z1535 32),(R Z6220 u74 74),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2359 48),(R (R Z7220 u41 41) u74 74),(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z3642⟩,⟨⟨Z765,Z5563,Z765,Z765⟩,⟨Z1756,Z6480,Z1756,Z1756⟩,⟨(R Z2574 u118 118),Z7475,(R Z2574 u118 118),(R Z2574 u118 118)⟩,Z4392⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4931,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1071,Z5831,Z1071,Z1071⟩,⟨Z1954,(R Z6849 u41 41),Z1954,Z1954⟩,⟨Z3093,(R Z7745 u58 58),Z3093,Z3093⟩⟩,⟨⟨Z294,Z5266,Z294,Z294⟩,⟨(R u89 Z1337 89),Z6066,(R u89 Z1337 89),(R u89 Z1337 89)⟩,⟨Z2165,Z7082,Z2165,Z2165⟩,Z3451⟩,⟨⟨Z565,Z5424,Z565,Z565⟩,⟨(R u32 Z1578 32),Z6328,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2402 48),(R Z7257 u74 74),(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3712⟩,⟨⟨(R (R Z904 u2 2) u17 17),Z5652,(R (R Z904 u2 2) u17 17),(R (R Z904 u2 2) u17 17)⟩,⟨Z1797,Z6580,Z1797,Z1797⟩,⟨Z2663,(R Z7505 u41 41),Z2663,Z2663⟩,Z4741⟩⟩,⟨⟨⟨Z179,Z5027,Z179,Z179⟩,⟨Z1116,Z5867,Z1116,Z1116⟩,⟨Z1996,(R Z6908 u74 74),Z1996,Z1996⟩,⟨Z3158,(R (R Z7792 u59 59) u123 123),Z3158,Z3158⟩⟩,⟨⟨Z340,Z5312,Z340,Z340⟩,⟨(R u75 Z1403 75),Z6116,(R u75 Z1403 75),(R u75 Z1403 75)⟩,⟨(R u48 Z2243 48),Z7114,(R u48 Z2243 48),(R u48 Z2243 48)⟩,Z3498⟩,⟨⟨(R u9 Z631 9),Z5477,(R u9 Z631 9),(R u9 Z631 9)⟩,⟨(R u32 Z1629 32),(R Z6376 u41 41),(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2461 48),(R (R (R Z7288 u59 59) u74 74) u123 123),(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3799⟩,⟨⟨(R Z932 u81 81),Z5721,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨Z1834,Z6660,Z1834,Z1834⟩,⟨(R (R Z2731 u118 118) u125 125),(R Z7548 u41 41),(R (R Z2731 u118 118) u125 125),(R (R Z2731 u118 118) u125 125)⟩,Z4778⟩⟩,⟨⟨⟨(R u65 Z225 65),Z5093,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1173,Z5970,Z1173,Z1173⟩,⟨Z2026,(R (R Z6957 u59 59) u123 123),Z2026,Z2026⟩,(R u112 (R u96 Z3300 96) 112)⟩,⟨⟨Z377,Z5363,Z377,Z377⟩,⟨(R u96 Z1457 96),(R Z6160 u58 58),(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u61 Z2303 61),Z7159,(R u61 Z2303 61),(R u61 Z2303 61)⟩,Z3564⟩,⟨⟨Z695,Z5511,Z695,Z695⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6428,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u112 Z2484 112),Z7428,(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3859⟩,⟨⟨(R Z985 u81 81),Z5753,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z1866,(R Z6751 u74 74),Z1866,Z1866⟩,⟨Z2817,Z7593,Z2817,Z2817⟩,Z4818⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z4874,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1036 u88 88),Z5795,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1923,(R (R Z6804 u59 59) u123 123),Z1923,Z1923⟩,⟨(R Z2993 u121 121),Z7661,(R Z2993 u121 121),(R Z2993 u121 121)⟩⟩,⟨⟨Z282,Z5198,Z282,Z282⟩,⟨(R u32 Z1219 32),(R Z6034 u74 74),(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u112 Z2074 112),(R (R Z7032 u59 59) u123 123),(R u112 Z2074 112),(R u112 Z2074 112)⟩,Z3380⟩,⟨⟨(R u75 Z545 75),Z5408,(R u75 Z545 75),(R u75 Z545 75)⟩,⟨(R u96 Z1549 96),Z6298,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2363 48),(R Z7228 u74 74),(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3651⟩,⟨⟨Z774,Z5579,Z774,Z774⟩,⟨Z1760,Z6534,Z1760,Z1760⟩,⟨(R u113 Z2613 113),(R (R Z7484 u59 59) u123 123),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z4592⟩⟩,⟨⟨⟨Z141,Z4952,Z141,Z141⟩,⟨Z1083,Z5837,Z1083,Z1083⟩,⟨(R Z1971 u118 118),(R Z6856 u41 41),(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨Z3104,(R (R Z7751 u41 41) u58 58),Z3104,Z3104⟩⟩,⟨⟨Z298,Z5272,Z298,Z298⟩,⟨Z1348,(R Z6074 u41 41),Z1348,Z1348⟩,⟨(R Z2184 u74 74),Z7089,(R Z2184 u74 74),(R Z2184 u74 74)⟩,Z3456⟩,⟨⟨(R Z590 u11 11),Z5430,(R Z590 u11 11),(R Z590 u11 11)⟩,⟨(R u96 Z1599 96),(R (R Z6344 u59 59) u123 123),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2408 48),(R (R (R Z7263 u59 59) u74 74) u123 123),(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3722⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z5679,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨Z1801,(R (R Z6596 u59 59) u123 123),Z1801,Z1801⟩,⟨Z2672,(R (R Z7510 u59 59) u123 123),Z2672,Z2672⟩,Z4752⟩⟩,⟨⟨⟨Z183,Z5056,Z183,Z183⟩,⟨(R Z1142 u88 88),Z5871,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z2010,(R (R Z6914 u58 58) u74 74),Z2010,Z2010⟩,⟨(R (R Z3208 u118 118) u125 125),(R (R Z7806 u59 59) u123 123),(R (R Z3208 u118 118) u125 125),(R (R Z3208 u118 118) u125 125)⟩⟩,⟨⟨Z346,Z5323,Z346,Z346⟩,⟨(R u32 Z1425 32),Z6124,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u48 Z2255 48),Z7133,(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3506⟩,⟨⟨Z659,Z5483,Z659,Z659⟩,⟨(R u96 Z1644 96),(R Z6392 u58 58),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2472 112),Z7405,(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3817⟩,⟨⟨Z941,Z5728,Z941,Z941⟩,⟨Z1846,(R (R Z6696 u59 59) u123 123),Z1846,Z1846⟩,⟨(R u54 Z2754 54),(R (R Z7562 u59 59) u123 123),(R u54 Z2754 54),(R u54 Z2754 54)⟩,Z4790⟩⟩,⟨⟨⟨(R u65 Z232 65),Z5107,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1188,Z5980,Z1188,Z1188⟩,⟨(R u48 Z2032 48),Z6967,(R u48 Z2032 48),(R u48 Z2032 48)⟩,Z3320⟩,⟨⟨Z383,Z5371,Z383,Z383⟩,⟨(R u89 Z1498 89),(R Z6178 u74 74),(R u89 Z1498 89),(R u89 Z1498 89)⟩,⟨Z2328,(R (R (R Z7170 u58 58) u59 59) u123 123),Z2328,Z2328⟩,Z3579⟩,⟨⟨(R Z720 u74 74),Z5538,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R (R Z1733 u33 33) u50 50),(R (R Z6442 u59 59) u123 123),(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u113 Z2507 113),(R Z7446 u41 41),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3863⟩,⟨⟨Z990,Z5764,Z990,Z990⟩,⟨(R (R Z1892 u33 33) u53 53),(R Z6758 u74 74),(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,⟨Z2835,(R (R Z7603 u59 59) u123 123),Z2835,Z2835⟩,Z4822⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z4899,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1042,Z5809,Z1042,Z1042⟩,⟨(R u54 Z1934 54),Z6812,(R u54 Z1934 54),(R u54 Z1934 54)⟩,⟨(R Z2997 u121 121),(R Z7675 u58 58),(R Z2997 u121 121),(R Z2997 u121 121)⟩⟩,⟨⟨Z286,Z5221,Z286,Z286⟩,⟨(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),Z6046,(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121)⟩,⟨(R (R Z2133 u73 73) u121 121),(R Z7045 u74 74),(R (R Z2133 u73 73) u121 121),(R (R Z2133 u73 73) u121 121)⟩,Z3395⟩,⟨⟨(R u75 Z555 75),Z5413,(R u75 Z555 75),(R u75 Z555 75)⟩,⟨(R u96 Z1559 96),Z6310,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2377 112),(R (R Z7235 u58 58) u74 74),(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3661⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5583,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1765,(R Z6542 u41 41),Z1765,Z1765⟩,⟨Z2628,Z7492,Z2628,Z2628⟩,Z4716⟩⟩,⟨⟨⟨Z161,Z4971,Z161,Z161⟩,⟨(R Z1091 u81 81),Z5852,(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨(R Z1975 u118 118),(R (R (R Z6867 u41 41) u59 59) u123 123),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u61 (R u57 Z3111 57) 61),(R (R (R Z7766 u58 58) u59 59) u123 123),(R u61 (R u57 Z3111 57) 61),(R u61 (R u57 Z3111 57) 61)⟩⟩,⟨⟨Z309,Z5277,Z309,Z309⟩,⟨(R (R Z1381 u11 11) u25 25),(R Z6090 u58 58),(R (R Z1381 u11 11) u25 25),(R (R Z1381 u11 11) u25 25)⟩,⟨(R (R (R Z2212 u11 11) u41 41) u59 59),Z7099,(R (R (R Z2212 u11 11) u41 41) u59 59),(R (R (R Z2212 u11 11) u41 41) u59 59)⟩,Z3463⟩,⟨⟨(R Z617 u74 74),Z5459,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R u96 Z1603 96),Z6356,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2428 112),(R (R (R Z7270 u59 59) u74 74) u123 123),(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3759⟩,⟨⟨Z923,Z5702,Z923,Z923⟩,⟨Z1815,Z6608,Z1815,Z1815⟩,⟨Z2676,(R (R Z7529 u59 59) u123 123),Z2676,Z2676⟩,Z4762⟩⟩,⟨⟨⟨Z187,Z5065,Z187,Z187⟩,⟨Z1148,Z5907,Z1148,Z1148⟩,⟨Z2016,Z6936,Z2016,Z2016⟩,⟨(R (R Z3258 u123 123) u125 125),(R (R (R Z7821 u41 41) u59 59) u123 123),(R (R Z3258 u123 123) u125 125),(R (R Z3258 u123 123) u125 125)⟩⟩,⟨⟨Z350,Z5336,Z350,Z350⟩,⟨(R u96 Z1440 96),Z6136,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u112 Z2273 112),(R (R Z7143 u59 59) u123 123),(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3515⟩,⟨⟨(R Z666 u73 73),Z5499,(R Z666 u73 73),(R Z666 u73 73)⟩,⟨(R u96 Z1650 96),Z6410,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2476 112),Z7413,(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3825⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z5744,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z1852,Z6718,Z1852,Z1852⟩,⟨(R u54 (R (R Z2759 u50 50) u53 53) 54),Z7570,(R u54 (R (R Z2759 u50 50) u53 53) 54),(R u54 (R (R Z2759 u50 50) u53 53) 54)⟩,Z4803⟩⟩,⟨⟨⟨(R u65 Z239 65),Z5143,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1193,Z5992,Z1193,Z1193⟩,⟨(R u48 Z2045 48),(R Z6994 u41 41),(R u48 Z2045 48),(R u48 Z2045 48)⟩,Z3333⟩,⟨⟨(R Z405 u88 88),Z5376,(R Z405 u88 88),(R Z405 u88 88)⟩,⟨(R u89 Z1509 89),(R Z6186 u74 74),(R u89 Z1509 89),(R u89 Z1509 89)⟩,⟨(R Z2342 u125 125),(R Z7205 u74 74),(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3618⟩,⟨⟨Z738,Z5547,Z738,Z738⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z6458,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u113 Z2516 113),(R Z7454 u41 41),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3869⟩,⟨⟨Z1005,Z5775,Z1005,Z1005⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),Z6781,(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨Z2839,(R Z7614 u41 41),Z2839,Z2839⟩,Z4848⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z4865,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1019,Z5785,Z1019,Z1019⟩,⟨Z1907,(R Z6790 u58 58),Z1907,Z1907⟩,⟨(R (R Z2890 u88 88) u118 118),(R (R (R Z7630 u58 58) u59 59) u123 123),(R (R Z2890 u88 88) u118 118),(R (R Z2890 u88 88) u118 118)⟩⟩,⟨⟨Z267,Z5164,Z267,Z267⟩,⟨(R Z1198 u88 88),(R Z6002 u41 41),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u112 Z2061 112),(R (R Z7007 u59 59) u123 123),(R u112 Z2061 112),(R u112 Z2061 112)⟩,Z3351⟩,⟨⟨(R u9 Z466 9),Z5386,(R u9 Z466 9),(R u9 Z466 9)⟩,⟨(R u32 Z1531 32),(R Z6202 u74 74),(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R Z2347 u125 125),(R Z7215 u74 74),(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3635⟩,⟨⟨(R Z749 u11 11),Z5558,(R Z749 u11 11),(R Z749 u11 11)⟩,⟨Z1753,(R Z6468 u41 41),Z1753,Z1753⟩,⟨(R u113 Z2556 113),(R Z7468 u41 41),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z4032⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4923,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R (R Z1067 u5 5) u17 17) u53 53),Z5816,(R (R (R Z1067 u5 5) u17 17) u53 53),(R (R (R Z1067 u5 5) u17 17) u53 53)⟩,⟨(R u54 Z1943 54),(R (R Z6827 u59 59) u123 123),(R u54 Z1943 54),(R u54 Z1943 54)⟩,⟨(R Z3077 u59 59),(R (R Z7739 u59 59) u123 123),(R Z3077 u59 59),(R Z3077 u59 59)⟩⟩,⟨⟨Z291,Z5237,Z291,Z291⟩,⟨(R (R Z1330 u25 25) u58 58),Z6056,(R (R Z1330 u25 25) u58 58),(R (R Z1330 u25 25) u58 58)⟩,⟨(R (R Z2159 u41 41) u58 58),(R Z7075 u41 41),(R (R Z2159 u41 41) u58 58),(R (R Z2159 u41 41) u58 58)⟩,Z3434⟩,⟨⟨(R u75 (R Z561 u73 73) 75),Z5420,(R u75 (R Z561 u73 73) 75),(R u75 (R Z561 u73 73) 75)⟩,⟨(R u32 Z1575 32),Z6320,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2388 112),(R Z7253 u74 74),(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3672⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5624,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z6570,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R (R Z2651 u50 50) u51 51),(R Z7498 u58 58),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,Z4735⟩⟩,⟨⟨⟨Z175,Z5014,Z175,Z175⟩,⟨(R u54 Z1102 54),Z5864,(R u54 Z1102 54),(R u54 Z1102 54)⟩,⟨Z1990,(R (R Z6899 u59 59) u123 123),Z1990,Z1990⟩,⟨(R u61 Z3121 61),Z7783,(R u61 Z3121 61),(R u61 Z3121 61)⟩⟩,⟨⟨Z332,Z5306,Z332,Z332⟩,⟨(R u89 Z1397 89),Z6110,(R u89 Z1397 89),(R u89 Z1397 89)⟩,⟨(R u75 Z2228 75),Z7110,(R u75 Z2228 75),(R u75 Z2228 75)⟩,Z3491⟩,⟨⟨(R u9 Z624 9),Z5472,(R u9 Z624 9),(R u9 Z624 9)⟩,⟨(R u96 Z1608 96),Z6370,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2433 112),(R (R Z7280 u58 58) u74 74),(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3764⟩,⟨⟨Z929,Z5714,Z929,Z929⟩,⟨Z1821,(R Z6632 u41 41),Z1821,Z1821⟩,⟨(R u113 Z2719 113),(R Z7543 u58 58),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z4774⟩⟩,⟨⟨⟨Z192,Z5088,Z192,Z192⟩,⟨Z1165,Z5960,Z1165,Z1165⟩,⟨Z2023,(R (R Z6944 u59 59) u123 123),Z2023,Z2023⟩,(R u48 (R u32 Z3280 32) 48)⟩,⟨⟨Z356,Z5359,Z356,Z356⟩,⟨(R u96 Z1451 96),Z6148,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u112 Z2281 112),(R Z7154 u41 41),(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3525⟩,⟨⟨Z692,Z5506,Z692,Z692⟩,⟨(R u96 (R Z1658 u88 88) 96),(R Z6422 u41 41),(R u96 (R Z1658 u88 88) 96),(R u96 (R Z1658 u88 88) 96)⟩,⟨(R u112 Z2481 112),(R (R Z7421 u59 59) u123 123),(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3832⟩,⟨⟨Z972,Z5749,Z972,Z972⟩,⟨Z1858,Z6736,Z1858,Z1858⟩,⟨Z2807,Z7589,Z2807,Z2807⟩,Z4815⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4870,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1029,Z5791,Z1029,Z1029⟩,⟨Z1919,Z6797,Z1919,Z1919⟩,⟨Z2988,Z7652,Z2988,Z2988⟩⟩,⟨⟨Z276,Z5189,Z276,Z276⟩,⟨(R u32 Z1210 32),(R (R Z6024 u59 59) u123 123),(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u112 Z2070 112),(R Z7018 u41 41),(R u112 Z2070 112),(R u112 Z2070 112)⟩,Z3372⟩,⟨⟨Z475,Z5394,Z475,Z475⟩,⟨(R u96 Z1546 96),(R (R Z6224 u58 58) u74 74),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2360 48),(R Z7221 u74 74),(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3644⟩,⟨⟨(R u75 Z767 75),Z5564,(R u75 Z767 75),(R u75 Z767 75)⟩,⟨Z1757,(R Z6484 u58 58),Z1757,Z1757⟩,⟨(R u113 Z2602 113),(R Z7476 u58 58),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z4404⟩⟩,⟨⟨⟨(R u75 (R u65 Z128 65) 75),Z4937,(R u75 (R u65 Z128 65) 75),(R u75 (R u65 Z128 65) 75)⟩,⟨Z1072,Z5832,Z1072,Z1072⟩,⟨Z1955,Z6852,Z1955,Z1955⟩,⟨Z3098,(R (R Z7746 u59 59) u123 123),Z3098,Z3098⟩⟩,⟨⟨Z295,Z5267,Z295,Z295⟩,⟨(R u89 Z1338 89),Z6068,(R u89 Z1338 89),(R u89 Z1338 89)⟩,⟨Z2167,Z7083,Z2167,Z2167⟩,Z3452⟩,⟨⟨Z579,Z5425,Z579,Z579⟩,⟨(R u32 Z1579 32),Z6336,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2403 48),(R (R Z7258 u41 41) u74 74),(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3713⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z5668,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨Z1798,Z6586,Z1798,Z1798⟩,⟨Z2664,Z7506,Z2664,Z2664⟩,Z4743⟩⟩,⟨⟨⟨Z180,Z5028,Z180,Z180⟩,⟨Z1127,Z5868,Z1127,Z1127⟩,⟨Z2004,(R (R Z6910 u41 41) u74 74),Z2004,Z2004⟩,⟨Z3203,(R (R (R Z7794 u58 58) u59 59) u123 123),Z3203,Z3203⟩⟩,⟨⟨Z341,Z5313,Z341,Z341⟩,⟨(R u32 Z1414 32),Z6118,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u48 Z2248 48),(R (R Z7116 u59 59) u123 123),(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3500⟩,⟨⟨Z634,Z5478,Z634,Z634⟩,⟨(R u32 Z1632 32),Z6378,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u48 Z2462 48),(R (R (R (R Z7290 u58 58) u59 59) u74 74) u123 123),(R u48 Z2462 48),(R u48 Z2462 48)⟩,Z3810⟩,⟨⟨(R Z933 u81 81),Z5723,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨Z1843,(R Z6664 u58 58),Z1843,Z1843⟩,⟨(R u54 Z2748 54),(R (R (R Z7550 u41 41) u59 59) u123 123),(R u54 Z2748 54),(R u54 Z2748 54)⟩,Z4779⟩⟩,⟨⟨⟨(R u65 Z226 65),Z5101,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1185,Z5974,Z1185,Z1185⟩,⟨Z2027,Z6959,Z2027,Z2027⟩,(R u112 (R u96 Z3306 96) 112)⟩,⟨⟨Z378,Z5368,Z378,Z378⟩,⟨Z1466,(R (R Z6162 u59 59) u123 123),Z1466,Z1466⟩,⟨Z2310,(R Z7160 u58 58),Z2310,Z2310⟩,Z3566⟩,⟨⟨Z697,Z5531,Z697,Z697⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6434,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u112 Z2485 112),Z7430,(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3860⟩,⟨⟨(R Z986 u81 81),Z5757,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨Z1869,(R Z6754 u74 74),Z1869,Z1869⟩,⟨Z2829,(R (R Z7595 u59 59) u123 123),Z2829,Z2829⟩,Z4819⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z4875,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1037 u88 88),Z5805,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1924,Z6806,Z1924,Z1924⟩,⟨(R Z2994 u121 121),(R Z7664 u58 58),(R Z2994 u121 121),(R Z2994 u121 121)⟩⟩,⟨⟨Z283,Z5208,Z283,Z283⟩,⟨(R u32 Z1221 32),(R Z6036 u74 74),(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u112 Z2076 112),(R (R (R Z7034 u58 58) u59 59) u123 123),(R u112 Z2076 112),(R u112 Z2076 112)⟩,Z3388⟩,⟨⟨(R u75 Z546 75),Z5409,(R u75 Z546 75),(R u75 Z546 75)⟩,⟨(R u96 Z1556 96),Z6300,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2364 48),(R Z7229 u74 74),(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3656⟩,⟨⟨Z777,Z5580,Z777,Z777⟩,⟨Z1761,Z6536,Z1761,Z1761⟩,⟨(R u113 Z2614 113),(R (R (R Z7486 u58 58) u59 59) u123 123),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z4620⟩⟩,⟨⟨⟨Z158,Z4957,Z158,Z158⟩,⟨Z1084,Z5848,Z1084,Z1084⟩,⟨Z1972,(R Z6860 u58 58),Z1972,Z1972⟩,⟨(R u61 (R u57 Z3106 57) 61),(R (R (R Z7752 u41 41) u59 59) u123 123),(R u61 (R u57 Z3106 57) 61),(R u61 (R u57 Z3106 57) 61)⟩⟩,⟨⟨Z299,Z5273,Z299,Z299⟩,⟨Z1351,(R Z6076 u41 41),Z1351,Z1351⟩,⟨(R Z2185 u74 74),Z7091,(R Z2185 u74 74),(R Z2185 u74 74)⟩,Z3458⟩,⟨⟨Z591,Z5453,Z591,Z591⟩,⟨(R u96 Z1600 96),Z6350,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2409 48),(R (R Z7265 u41 41) u74 74),(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3724⟩,⟨⟨Z920,Z5686,Z920,Z920⟩,⟨Z1808,(R Z6602 u41 41),Z1808,Z1808⟩,⟨Z2673,(R Z7524 u41 41),Z2673,Z2673⟩,Z4754⟩⟩,⟨⟨⟨Z184,Z5058,Z184,Z184⟩,⟨(R (R Z1143 u88 88) u118 118),Z5872,(R (R Z1143 u88 88) u118 118),(R (R Z1143 u88 88) u118 118)⟩,⟨Z2013,(R (R (R Z6915 u59 59) u74 74) u123 123),Z2013,Z2013⟩,⟨(R u61 Z3225 61),(R (R Z7813 u59 59) u123 123),(R u61 Z3225 61),(R u61 Z3225 61)⟩⟩,⟨⟨Z347,Z5330,Z347,Z347⟩,⟨(R u32 Z1426 32),Z6130,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u48 Z2259 48),(R (R Z7135 u59 59) u123 123),(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3510⟩,⟨⟨Z660,Z5484,Z660,Z660⟩,⟨(R u96 Z1646 96),(R (R Z6396 u59 59) u123 123),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2473 112),(R Z7408 u58 58),(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3820⟩,⟨⟨(R (R Z957 u3 3) u17 17),Z5730,(R (R Z957 u3 3) u17 17),(R (R Z957 u3 3) u17 17)⟩,⟨Z1847,(R (R (R Z6704 u58 58) u59 59) u123 123),Z1847,Z1847⟩,⟨(R u54 (R (R Z2755 u50 50) u53 53) 54),(R (R (R Z7564 u58 58) u59 59) u123 123),(R u54 (R (R Z2755 u50 50) u53 53) 54),(R u54 (R (R Z2755 u50 50) u53 53) 54)⟩,Z4794⟩⟩,⟨⟨⟨(R u65 Z233 65),Z5109,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1189,Z5982,Z1189,Z1189⟩,⟨(R u48 Z2038 48),(R (R Z6969 u59 59) u123 123),(R u48 Z2038 48),(R u48 Z2038 48)⟩,Z3322⟩,⟨⟨Z386,Z5372,Z386,Z386⟩,⟨Z1500,(R Z6180 u74 74),Z1500,Z1500⟩,⟨Z2332,(R (R Z7195 u41 41) u74 74),Z2332,Z2332⟩,Z3613⟩,⟨⟨Z721,Z5540,Z721,Z721⟩,⟨(R (R Z1734 u2 2) u33 33),(R (R Z6444 u59 59) u123 123),(R (R Z1734 u2 2) u33 33),(R (R Z1734 u2 2) u33 33)⟩,⟨(R u113 Z2509 113),Z7449,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3864⟩,⟨⟨Z992,Z5765,Z992,Z992⟩,⟨(R (R Z1893 u5 5) u33 33),(R (R Z6761 u58 58) u74 74),(R (R Z1893 u5 5) u33 33),(R (R Z1893 u5 5) u33 33)⟩,⟨Z2836,(R Z7605 u41 41),Z2836,Z2836⟩,Z4824⟩⟩⟩,⟨⟨⟨⟨(R Z87 u74 74),Z4900,(R Z87 u74 74),(R Z87 u74 74)⟩,⟨Z1044,Z5812,Z1044,Z1044⟩,⟨(R u54 Z1936 54),(R (R Z6816 u59 59) u123 123),(R u54 Z1936 54),(R u54 Z1936 54)⟩,⟨Z2998,(R (R Z7676 u59 59) u123 123),Z2998,Z2998⟩⟩,⟨⟨Z287,Z5225,Z287,Z287⟩,⟨(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),Z6048,(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121)⟩,⟨(R (R Z2134 u73 73) u121 121),(R (R Z7046 u41 41) u74 74),(R (R Z2134 u73 73) u121 121),(R (R Z2134 u73 73) u121 121)⟩,Z3397⟩,⟨⟨(R u75 Z557 75),Z5414,(R u75 Z557 75),(R u75 Z557 75)⟩,⟨(R u96 Z1560 96),Z6312,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2378 112),(R (R (R Z7236 u59 59) u74 74) u123 123),(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3663⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5585,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1770,Z6548,Z1770,Z1770⟩,⟨Z2645,Z7493,Z2645,Z2645⟩,Z4720⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z4981,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨(R Z1093 u81 81),Z5857,(R Z1093 u81 81),(R Z1093 u81 81)⟩,⟨(R Z1976 u118 118),(R (R Z6879 u59 59) u123 123),(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R u61 (R u57 Z3112 57) 61),Z7770,(R u61 (R u57 Z3112 57) 61),(R u61 (R u57 Z3112 57) 61)⟩⟩,⟨⟨Z310,Z5280,Z310,Z310⟩,⟨(R (R (R Z1383 u11 11) u25 25) u59 59),(R Z6092 u58 58),(R (R (R Z1383 u11 11) u25 25) u59 59),(R (R (R Z1383 u11 11) u25 25) u59 59)⟩,⟨Z2217,(R Z7100 u41 41),Z2217,Z2217⟩,Z3465⟩,⟨⟨Z618,Z5462,Z618,Z618⟩,⟨(R u96 Z1604 96),Z6362,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2429 112),(R (R Z7272 u41 41) u74 74),(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3760⟩,⟨⟨Z924,Z5704,Z924,Z924⟩,⟨Z1817,Z6614,Z1817,Z1817⟩,⟨Z2677,(R Z7532 u41 41),Z2677,Z2677⟩,Z4763⟩⟩,⟨⟨⟨Z188,Z5072,Z188,Z188⟩,⟨Z1159,Z5922,Z1159,Z1159⟩,⟨Z2018,Z6937,Z2018,Z2018⟩,⟨(R (R Z3260 u123 123) u125 125),(R (R (R Z7828 u41 41) u59 59) u123 123),(R (R Z3260 u123 123) u125 125),(R (R Z3260 u123 123) u125 125)⟩⟩,⟨⟨Z351,Z5337,Z351,Z351⟩,⟨(R u96 Z1444 96),Z6138,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u112 Z2274 112),(R Z7145 u41 41),(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3517⟩,⟨⟨(R Z667 u73 73),Z5501,(R Z667 u73 73),(R Z667 u73 73)⟩,⟨(R u96 Z1651 96),Z6412,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2477 112),Z7414,(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3828⟩,⟨⟨Z967,Z5745,Z967,Z967⟩,⟨Z1853,Z6722,Z1853,Z1853⟩,⟨Z2787,(R Z7571 u41 41),Z2787,Z2787⟩,Z4804⟩⟩,⟨⟨⟨Z247,Z5146,Z247,Z247⟩,⟨Z1194,Z5994,Z1194,Z1194⟩,⟨(R u48 Z2047 48),Z7001,(R u48 Z2047 48),(R u48 Z2047 48)⟩,Z3335⟩,⟨⟨(R u9 (R u1 Z411 1) 9),Z5377,(R u9 (R u1 Z411 1) 9),(R u9 (R u1 Z411 1) 9)⟩,⟨(R Z1516 u125 125),(R Z6188 u74 74),(R Z1516 u125 125),(R Z1516 u125 125)⟩,⟨Z2343,(R (R Z7208 u41 41) u74 74),Z2343,Z2343⟩,Z3619⟩,⟨⟨Z739,Z5548,Z739,Z739⟩,⟨Z1749,Z6460,Z1749,Z1749⟩,⟨(R (R u113 (R Z2521 u81 81) 113) u121 121),Z7455,(R (R u113 (R Z2521 u81 81) 113) u121 121),(R (R u113 (R Z2521 u81 81) 113) u121 121)⟩,Z3875⟩,⟨⟨Z1014,Z5776,Z1014,Z1014⟩,⟨Z1899,Z6784,Z1899,Z1899⟩,⟨Z2840,(R (R Z7615 u41 41) u58 58),Z2840,Z2840⟩,Z4859⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z4866,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1023,Z5786,Z1023,Z1023⟩,⟨Z1911,(R (R Z6791 u59 59) u123 123),Z1911,Z1911⟩,⟨(R (R Z2892 u88 88) u118 118),Z7648,(R (R Z2892 u88 88) u118 118),(R (R Z2892 u88 88) u118 118)⟩⟩,⟨⟨(R (R Z268 u2 2) u5 5),Z5167,(R (R Z268 u2 2) u5 5),(R (R Z268 u2 2) u5 5)⟩,⟨(R Z1199 u88 88),Z6008,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u112 Z2064 112),(R Z7013 u58 58),(R u112 Z2064 112),(R u112 Z2064 112)⟩,Z3352⟩,⟨⟨(R u9 Z469 9),Z5388,(R u9 Z469 9),(R u9 Z469 9)⟩,⟨(R u32 Z1532 32),(R (R Z6206 u41 41) u74 74),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2351 48),(R Z7217 u74 74),(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3639⟩,⟨⟨(R u75 Z761 75),Z5561,(R u75 Z761 75),(R u75 Z761 75)⟩,⟨Z1754,Z6472,Z1754,Z1754⟩,⟨(R u113 Z2557 113),(R (R Z7471 u41 41) u58 58),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z4224⟩⟩,⟨⟨⟨(R u75 (R u65 Z125 65) 75),Z4927,(R u75 (R u65 Z125 65) 75),(R u75 (R u65 Z125 65) 75)⟩,⟨(R (R (R Z1068 u5 5) u17 17) u53 53),Z5828,(R (R (R Z1068 u5 5) u17 17) u53 53),(R (R (R Z1068 u5 5) u17 17) u53 53)⟩,⟨Z1946,(R Z6841 u41 41),Z1946,Z1946⟩,⟨(R Z3078 u58 58),(R Z7741 u41 41),(R Z3078 u58 58),(R Z3078 u58 58)⟩⟩,⟨⟨Z292,Z5257,Z292,Z292⟩,⟨(R Z1333 u58 58),Z6062,(R Z1333 u58 58),(R Z1333 u58 58)⟩,⟨(R Z2162 u58 58),(R Z7079 u58 58),(R Z2162 u58 58),(R Z2162 u58 58)⟩,Z3437⟩,⟨⟨(R u75 (R Z562 u73 73) 75),Z5422,(R u75 (R Z562 u73 73) 75),(R u75 (R Z562 u73 73) 75)⟩,⟨(R u32 Z1576 32),(R Z6322 u41 41),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2389 112),(R (R Z7254 u58 58) u74 74),(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3708⟩,⟨⟨Z883,Z5648,Z883,Z883⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z6572,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R (R Z2652 u50 50) u51 51),(R (R Z7499 u59 59) u123 123),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,Z4736⟩⟩,⟨⟨⟨Z177,Z5016,Z177,Z177⟩,⟨(R u54 Z1105 54),Z5865,(R u54 Z1105 54),(R u54 Z1105 54)⟩,⟨Z1993,(R Z6904 u74 74),Z1993,Z1993⟩,⟨(R u61 (R u57 Z3124 57) 61),(R (R Z7785 u59 59) u123 123),(R u61 (R u57 Z3124 57) 61),(R u61 (R u57 Z3124 57) 61)⟩⟩,⟨⟨Z333,Z5309,Z333,Z333⟩,⟨(R u89 (R u75 Z1398 75) 89),Z6112,(R u89 (R u75 Z1398 75) 89),(R u89 (R u75 Z1398 75) 89)⟩,⟨(R u75 Z2230 75),(R Z7111 u41 41),(R u75 Z2230 75),(R u75 Z2230 75)⟩,Z3495⟩,⟨⟨(R u9 Z625 9),Z5473,(R u9 Z625 9),(R u9 Z625 9)⟩,⟨(R u32 Z1627 32),Z6372,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u112 Z2434 112),(R (R (R Z7281 u59 59) u74 74) u123 123),(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3793⟩,⟨⟨(R Z930 u81 81),Z5717,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨Z1822,(R Z6640 u41 41),Z1822,Z1822⟩,⟨(R u113 Z2720 113),(R (R Z7544 u59 59) u123 123),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z4775⟩⟩,⟨⟨⟨Z193,Z5091,Z193,Z193⟩,⟨Z1167,(R Z5962 u74 74),Z1167,Z1167⟩,⟨Z2024,Z6946,Z2024,Z2024⟩,(R u48 (R u32 Z3283 32) 48)⟩,⟨⟨Z359,Z5360,Z359,Z359⟩,⟨(R u96 Z1452 96),Z6154,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u112 Z2285 112),(R (R Z7155 u41 41) u58 58),(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3528⟩,⟨⟨Z693,Z5507,Z693,Z693⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6424 u41 41),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u112 Z2482 112),Z7424,(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3854⟩,⟨⟨(R Z983 u81 81),Z5750,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨Z1860,(R Z6741 u41 41),Z1860,Z1860⟩,⟨(R (R Z2810 u51 51) u53 53),(R Z7590 u41 41),(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩,Z4816⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u73 73) u81 81),Z4871,(R (R (R u65 Z34 65) u73 73) u81 81),(R (R (R u65 Z34 65) u73 73) u81 81)⟩,⟨Z1030,Z5792,Z1030,Z1030⟩,⟨Z1920,(R Z6799 u41 41),Z1920,Z1920⟩,⟨Z2991,(R Z7657 u58 58),Z2991,Z2991⟩⟩,⟨⟨Z277,Z5192,Z277,Z277⟩,⟨(R u32 Z1215 32),Z6030,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u112 Z2071 112),(R (R (R Z7020 u41 41) u59 59) u123 123),(R u112 Z2071 112),(R u112 Z2071 112)⟩,Z3375⟩,⟨⟨Z478,Z5404,Z478,Z478⟩,⟨(R u96 Z1547 96),(R (R (R Z6226 u59 59) u74 74) u123 123),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2361 48),(R Z7223 u74 74),(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3645⟩,⟨⟨(R u75 Z768 75),Z5565,(R u75 Z768 75),(R u75 Z768 75)⟩,⟨Z1758,(R (R Z6486 u59 59) u123 123),Z1758,Z1758⟩,⟨(R u113 Z2604 113),(R (R Z7477 u59 59) u123 123),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z4512⟩⟩,⟨⟨⟨(R u75 (R u65 Z129 65) 75),Z4938,(R u75 (R u65 Z129 65) 75),(R u75 (R u65 Z129 65) 75)⟩,⟨Z1077,Z5833,Z1077,Z1077⟩,⟨Z1957,(R Z6853 u58 58),Z1957,Z1957⟩,⟨(R Z3101 u123 123),(R Z7748 u41 41),(R Z3101 u123 123),(R Z3101 u123 123)⟩⟩,⟨⟨Z296,Z5269,Z296,Z296⟩,⟨(R u89 Z1340 89),Z6070,(R u89 Z1340 89),(R u89 Z1340 89)⟩,⟨Z2168,Z7085,Z2168,Z2168⟩,Z3454⟩,⟨⟨Z585,Z5427,Z585,Z585⟩,⟨(R u32 Z1580 32),(R Z6340 u58 58),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2405 48),(R Z7261 u74 74),(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3715⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z5669,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨Z1799,Z6588,Z1799,Z1799⟩,⟨Z2666,Z7508,Z2666,Z2666⟩,Z4745⟩⟩,⟨⟨⟨Z181,Z5030,Z181,Z181⟩,⟨Z1129,Z5869,Z1129,Z1129⟩,⟨Z2006,(R Z6911 u74 74),Z2006,Z2006⟩,⟨(R (R Z3206 u118 118) u125 125),(R (R (R Z7801 u41 41) u59 59) u123 123),(R (R Z3206 u118 118) u125 125),(R (R Z3206 u118 118) u125 125)⟩⟩,⟨⟨Z342,Z5318,Z342,Z342⟩,⟨(R u32 Z1419 32),Z6120,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u48 Z2249 48),(R Z7130 u41 41),(R u48 Z2249 48),(R u48 Z2249 48)⟩,Z3501⟩,⟨⟨Z654,Z5479,Z654,Z654⟩,⟨(R u32 Z1642 32),Z6380,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2465 48),Z7398,(R u48 Z2465 48),(R u48 Z2465 48)⟩,Z3813⟩,⟨⟨(R Z934 u81 81),Z5724,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1844,(R (R Z6668 u59 59) u123 123),Z1844,Z1844⟩,⟨(R u54 Z2749 54),Z7553,(R u54 Z2749 54),(R u54 Z2749 54)⟩,Z4784⟩⟩,⟨⟨⟨(R u65 Z227 65),Z5105,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1186,Z5976,Z1186,Z1186⟩,⟨Z2028,Z6961,Z2028,Z2028⟩,(R u112 (R u96 Z3309 96) 112)⟩,⟨⟨Z379,Z5369,Z379,Z379⟩,⟨(R u61 Z1486 61),(R (R Z6164 u59 59) u123 123),(R u61 Z1486 61),(R u61 Z1486 61)⟩,⟨(R u61 Z2315 61),(R (R Z7161 u59 59) u123 123),(R u61 Z2315 61),(R u61 Z2315 61)⟩,Z3569⟩,⟨⟨Z706,Z5534,Z706,Z706⟩,⟨Z1712,Z6436,Z1712,Z1712⟩,⟨(R u112 Z2487 112),(R Z7431 u58 58),(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3861⟩,⟨⟨(R Z988 u81 81),Z5759,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1870,(R Z6756 u74 74),Z1870,Z1870⟩,⟨Z2832,Z7597,Z2832,Z2832⟩,Z4820⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z4877,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1040 u88 88),Z5807,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R u54 Z1930 54),Z6808,(R u54 Z1930 54),(R u54 Z1930 54)⟩,⟨(R Z2995 u121 121),(R (R Z7665 u59 59) u123 123),(R Z2995 u121 121),(R Z2995 u121 121)⟩⟩,⟨⟨Z284,Z5211,Z284,Z284⟩,⟨(R u89 Z1281 89),Z6042,(R u89 Z1281 89),(R u89 Z1281 89)⟩,⟨Z2110,(R Z7039 u74 74),Z2110,Z2110⟩,Z3393⟩,⟨⟨(R u75 Z547 75),Z5410,(R u75 Z547 75),(R u75 Z547 75)⟩,⟨(R u96 Z1557 96),Z6302,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2375 112),(R (R Z7231 u41 41) u74 74),(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3658⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5581,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1762,Z6538,Z1762,Z1762⟩,⟨(R u113 Z2617 113),Z7489,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z4624⟩⟩,⟨⟨⟨Z159,Z4960,Z159,Z159⟩,⟨Z1088,Z5849,Z1088,Z1088⟩,⟨(R Z1973 u118 118),(R (R Z6861 u59 59) u123 123),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u61 Z3108 61),(R (R Z7757 u59 59) u123 123),(R u61 Z3108 61),(R u61 Z3108 61)⟩⟩,⟨⟨Z300,Z5274,Z300,Z300⟩,⟨(R Z1359 u74 74),Z6080,(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨(R Z2188 u74 74),(R (R Z7093 u59 59) u123 123),(R Z2188 u74 74),(R Z2188 u74 74)⟩,Z3460⟩,⟨⟨(R u75 Z599 75),Z5455,(R u75 Z599 75),(R u75 Z599 75)⟩,⟨(R u96 Z1601 96),Z6352,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2411 48),(R Z7268 u74 74),(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3756⟩,⟨⟨Z921,Z5692,Z921,Z921⟩,⟨Z1813,(R Z6604 u41 41),Z1813,Z1813⟩,⟨Z2674,Z7525,Z2674,Z2674⟩,Z4758⟩⟩,⟨⟨⟨Z185,Z5059,Z185,Z185⟩,⟨(R (R Z1145 u88 88) u118 118),Z5874,(R (R Z1145 u88 88) u118 118),(R (R Z1145 u88 88) u118 118)⟩,⟨Z2014,Z6933,Z2014,Z2014⟩,⟨(R u61 Z3226 61),(R (R (R Z7815 u58 58) u59 59) u123 123),(R u61 Z3226 61),(R u61 Z3226 61)⟩⟩,⟨⟨Z348,Z5332,Z348,Z348⟩,⟨(R u32 Z1431 32),Z6132,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u48 Z2261 48),(R Z7138 u41 41),(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3512⟩,⟨⟨Z664,Z5486,Z664,Z664⟩,⟨(R u96 Z1647 96),Z6402,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2474 112),(R (R Z7409 u59 59) u123 123),(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3821⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z5731,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z1848,(R Z6714 u74 74),Z1848,Z1848⟩,⟨(R u54 (R (R Z2756 u50 50) u53 53) 54),Z7568,(R u54 (R (R Z2756 u50 50) u53 53) 54),(R u54 (R (R Z2756 u50 50) u53 53) 54)⟩,Z4799⟩⟩,⟨⟨⟨(R u65 Z237 65),Z5117,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1190,Z5984,Z1190,Z1190⟩,⟨(R u48 Z2039 48),(R Z6975 u41 41),(R u48 Z2039 48),(R u48 Z2039 48)⟩,Z3328⟩,⟨⟨(R Z403 u88 88),Z5374,(R Z403 u88 88),(R Z403 u88 88)⟩,⟨(R u89 Z1503 89),(R Z6182 u74 74),(R u89 Z1503 89),(R u89 Z1503 89)⟩,⟨Z2334,(R (R (R Z7200 u59 59) u74 74) u123 123),Z2334,Z2334⟩,Z3615⟩,⟨⟨(R Z723 u74 74),Z5541,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z6454,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u113 Z2511 113),(R Z7450 u58 58),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3866⟩,⟨⟨Z993,Z5767,Z993,Z993⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z6762 u59 59) u74 74) u123 123),(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨Z2837,Z7608,Z2837,Z2837⟩,Z4825⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z4902,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R Z1063 u5 5) u17 17),Z5813,(R (R Z1063 u5 5) u17 17),(R (R Z1063 u5 5) u17 17)⟩,⟨Z1937,Z6819,Z1937,Z1937⟩,⟨Z3052,(R (R Z7683 u59 59) u123 123),Z3052,Z3052⟩⟩,⟨⟨Z288,Z5229,Z288,Z288⟩,⟨(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),Z6050,(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121)⟩,⟨(R (R Z2135 u73 73) u121 121),(R (R Z7050 u58 58) u74 74),(R (R Z2135 u73 73) u121 121),(R (R Z2135 u73 73) u121 121)⟩,Z3399⟩,⟨⟨(R u75 Z558 75),Z5415,(R u75 Z558 75),(R u75 Z558 75)⟩,⟨(R u96 Z1561 96),Z6314,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2385 112),(R Z7249 u74 74),(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3665⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5586,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R (R Z1786 u33 33) u51 51),Z6556,(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨Z2646,(R Z7494 u41 41),Z2646,Z2646⟩,Z4724⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z5001,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨(R Z1094 u81 81),Z5859,(R Z1094 u81 81),(R Z1094 u81 81)⟩,⟨Z1977,(R (R (R Z6881 u58 58) u59 59) u123 123),Z1977,Z1977⟩,⟨(R u61 Z3115 61),Z7772,(R u61 Z3115 61),(R u61 Z3115 61)⟩⟩,⟨⟨Z320,Z5283,Z320,Z320⟩,⟨(R u89 Z1388 89),(R (R Z6096 u59 59) u123 123),(R u89 Z1388 89),(R u89 Z1388 89)⟩,⟨(R u75 Z2219 75),(R (R Z7105 u59 59) u123 123),(R u75 Z2219 75),(R u75 Z2219 75)⟩,Z3467⟩,⟨⟨(R u9 Z619 9),Z5463,(R u9 Z619 9),(R u9 Z619 9)⟩,⟨(R u96 Z1605 96),Z6364,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2430 112),(R (R (R Z7275 u41 41) u58 58) u74 74),(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3761⟩,⟨⟨Z925,Z5706,Z925,Z925⟩,⟨Z1818,Z6616,Z1818,Z1818⟩,⟨Z2678,(R (R Z7537 u59 59) u123 123),Z2678,Z2678⟩,Z4768⟩⟩,⟨⟨⟨Z189,Z5073,Z189,Z189⟩,⟨Z1160,Z5954,Z1160,Z1160⟩,⟨Z2019,Z6940,Z2019,Z2019⟩,⟨(R Z3261 u125 125),(R (R (R (R Z7830 u41 41) u58 58) u59 59) u123 123),(R Z3261 u125 125),(R Z3261 u125 125)⟩⟩,⟨⟨Z352,Z5339,Z352,Z352⟩,⟨(R u96 Z1445 96),Z6140,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u112 Z2275 112),Z7146,(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3519⟩,⟨⟨(R Z669 u73 73),Z5502,(R Z669 u73 73),(R Z669 u73 73)⟩,⟨(R u96 Z1653 96),Z6414,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2478 112),(R Z7416 u41 41),(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3829⟩,⟨⟨Z968,Z5746,Z968,Z968⟩,⟨Z1854,(R Z6731 u74 74),Z1854,Z1854⟩,⟨Z2795,Z7572,Z2795,Z2795⟩,Z4805⟩⟩,⟨⟨⟨Z261,Z5147,Z261,Z261⟩,⟨(R Z1195 u88 88),Z5996,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u48 Z2048 48),(R Z7002 u41 41),(R u48 Z2048 48),(R u48 Z2048 48)⟩,Z3337⟩,⟨⟨(R (R (R (R u9 Z429 9) u11 11) u25 25) u41 41),Z5378,(R (R (R (R u9 Z429 9) u11 11) u25 25) u41 41),(R (R (R (R u9 Z429 9) u11 11) u25 25) u41 41)⟩,⟨(R u32 Z1522 32),(R Z6194 u74 74),(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R Z2344 u125 125),(R Z7211 u74 74),(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3620⟩,⟨⟨(R Z745 u11 11),Z5550,(R Z745 u11 11),(R Z745 u11 11)⟩,⟨Z1750,Z6462,Z1750,Z1750⟩,⟨(R u113 Z2550 113),(R Z7458 u58 58),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3881⟩,⟨⟨Z1015,Z5779,Z1015,Z1015⟩,⟨Z1901,(R Z6786 u41 41),Z1901,Z1901⟩,⟨(R u54 Z2841 54),(R (R (R Z7616 u41 41) u59 59) u123 123),(R u54 Z2841 54),(R u54 Z2841 54)⟩,Z4860⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4867,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1024,Z5787,Z1024,Z1024⟩,⟨Z1912,Z6793,Z1912,Z1912⟩,⟨Z2984,(R Z7649 u58 58),Z2984,Z2984⟩⟩,⟨⟨(R (R Z270 u2 2) u5 5),Z5185,(R (R Z270 u2 2) u5 5),(R (R Z270 u2 2) u5 5)⟩,⟨(R u32 Z1203 32),Z6016,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u112 Z2065 112),(R (R Z7014 u59 59) u123 123),(R u112 Z2065 112),(R u112 Z2065 112)⟩,Z3357⟩,⟨⟨Z471,Z5389,Z471,Z471⟩,⟨(R u32 Z1533 32),(R Z6212 u74 74),(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2352 48),(R Z7218 u74 74),(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3641⟩,⟨⟨(R u75 Z762 75),Z5562,(R u75 Z762 75),(R u75 Z762 75)⟩,⟨Z1755,Z6478,Z1755,Z1755⟩,⟨(R u113 Z2558 113),(R (R (R Z7472 u41 41) u59 59) u123 123),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z4236⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4929,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1070,Z5830,Z1070,Z1070⟩,⟨Z1951,Z6842,Z1951,Z1951⟩,⟨Z3092,Z7744,Z3092,Z3092⟩⟩,⟨⟨Z293,Z5263,Z293,Z293⟩,⟨(R u89 Z1335 89),Z6064,(R u89 Z1335 89),(R u89 Z1335 89)⟩,⟨Z2164,(R (R Z7080 u59 59) u123 123),Z2164,Z2164⟩,Z3439⟩,⟨⟨(R u75 (R Z564 u73 73) 75),Z5423,(R u75 (R Z564 u73 73) 75),(R u75 (R Z564 u73 73) 75)⟩,⟨(R u32 Z1577 32),(R Z6324 u41 41),(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u112 Z2390 112),(R (R (R Z7255 u59 59) u74 74) u123 123),(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3710⟩,⟨⟨Z894,Z5649,Z894,Z894⟩,⟨Z1796,(R Z6574 u41 41),Z1796,Z1796⟩,⟨Z2662,Z7502,Z2662,Z2662⟩,Z4737⟩⟩,⟨⟨⟨Z178,Z5025,Z178,Z178⟩,⟨(R u54 Z1114 54),Z5866,(R u54 Z1114 54),(R u54 Z1114 54)⟩,⟨Z1994,(R Z6907 u74 74),Z1994,Z1994⟩,⟨(R u61 (R Z3129 u53 53) 61),(R Z7791 u58 58),(R u61 (R Z3129 u53 53) 61),(R u61 (R Z3129 u53 53) 61)⟩⟩,⟨⟨Z336,Z5311,Z336,Z336⟩,⟨(R u89 (R u75 Z1400 75) 89),Z6114,(R u89 (R u75 Z1400 75) 89),(R u89 (R u75 Z1400 75) 89)⟩,⟨(R Z2236 u123 123),Z7112,(R Z2236 u123 123),(R Z2236 u123 123)⟩,Z3496⟩,⟨⟨Z628,Z5476,Z628,Z628⟩,⟨(R u32 Z1628 32),(R Z6374 u41 41),(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2457 48),(R (R Z7287 u58 58) u74 74),(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3794⟩,⟨⟨(R Z931 u81 81),Z5720,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨Z1828,(R (R (R Z6648 u41 41) u59 59) u123 123),Z1828,Z1828⟩,⟨(R u113 Z2726 113),(R Z7546 u41 41),(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z4776⟩⟩,⟨⟨⟨(R u65 Z221 65),Z5092,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1168,(R Z5964 u74 74),Z1168,Z1168⟩,⟨Z2025,(R Z6952 u41 41),Z2025,Z2025⟩,(R u48 (R u32 Z3284 32) 48)⟩,⟨⟨Z374,Z5362,Z374,Z374⟩,⟨(R u96 Z1456 96),Z6156,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2295,(R (R (R Z7156 u41 41) u59 59) u123 123),Z2295,Z2295⟩,Z3540⟩,⟨⟨Z694,Z5508,Z694,Z694⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6426,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u112 Z2483 112),Z7425,(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3858⟩,⟨⟨(R Z984 u81 81),Z5751,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z1865,(R (R Z6746 u59 59) u123 123),Z1865,Z1865⟩,⟨(R (R Z2813 u51 51) u53 53),Z7591,(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩,Z4817⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z4872,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1031,Z5794,Z1031,Z1031⟩,⟨Z1922,Z6800,Z1922,Z1922⟩,⟨Z2992,(R (R Z7658 u59 59) u123 123),Z2992,Z2992⟩⟩,⟨⟨Z281,Z5193,Z281,Z281⟩,⟨(R u32 Z1218 32),Z6032,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u112 Z2073 112),(R (R Z7025 u59 59) u123 123),(R u112 Z2073 112),(R u112 Z2073 112)⟩,Z3378⟩,⟨⟨(R u75 Z544 75),Z5405,(R u75 Z544 75),(R u75 Z544 75)⟩,⟨(R u96 Z1548 96),Z6294,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2362 48),(R (R (R Z7225 u59 59) u74 74) u123 123),(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3649⟩,⟨⟨(R u75 Z769 75),Z5577,(R u75 Z769 75),(R u75 Z769 75)⟩,⟨Z1759,(R (R Z6488 u59 59) u123 123),Z1759,Z1759⟩,⟨(R u113 Z2605 113),(R Z7483 u58 58),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z4560⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4942,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1082,Z5834,Z1082,Z1082⟩,⟨Z1959,(R (R Z6854 u59 59) u123 123),Z1959,Z1959⟩,⟨(R Z3103 u123 123),(R Z7750 u41 41),(R Z3103 u123 123),(R Z3103 u123 123)⟩⟩,⟨⟨Z297,Z5270,Z297,Z297⟩,⟨(R u89 Z1342 89),Z6072,(R u89 Z1342 89),(R u89 Z1342 89)⟩,⟨Z2170,(R Z7088 u41 41),Z2170,Z2170⟩,Z3455⟩,⟨⟨(R Z588 u11 11),Z5429,(R Z588 u11 11),(R Z588 u11 11)⟩,⟨(R u32 Z1582 32),(R (R Z6342 u59 59) u123 123),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2406 48),(R (R Z7262 u58 58) u74 74),(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3719⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z5671,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨Z1800,(R Z6592 u58 58),Z1800,Z1800⟩,⟨Z2670,(R Z7509 u58 58),Z2670,Z2670⟩,Z4751⟩⟩,⟨⟨⟨Z182,Z5053,Z182,Z182⟩,⟨Z1138,Z5870,Z1138,Z1138⟩,⟨Z2007,(R Z6913 u74 74),Z2007,Z2007⟩,⟨(R Z3207 u125 125),Z7804,(R Z3207 u125 125),(R Z3207 u125 125)⟩⟩,⟨⟨Z345,Z5322,Z345,Z345⟩,⟨(R u32 Z1420 32),Z6122,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u48 Z2254 48),Z7131,(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3505⟩,⟨⟨Z658,Z5480,Z658,Z658⟩,⟨(R u96 Z1643 96),Z6388,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2471 48),(R Z7404 u41 41),(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3816⟩,⟨⟨Z936,Z5727,Z936,Z936⟩,⟨Z1845,(R Z6692 u58 58),Z1845,Z1845⟩,⟨(R u54 Z2750 54),(R (R Z7555 u59 59) u123 123),(R u54 Z2750 54),(R u54 Z2750 54)⟩,Z4785⟩⟩,⟨⟨⟨(R u65 Z231 65),Z5106,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1187,Z5978,Z1187,Z1187⟩,⟨Z2029,Z6965,Z2029,Z2029⟩,(R u112 (R u96 Z3310 96) 112)⟩,⟨⟨Z380,Z5370,Z380,Z380⟩,⟨(R u89 Z1497 89),(R Z6174 u74 74),(R u89 Z1497 89),(R u89 Z1497 89)⟩,⟨Z2326,(R (R Z7168 u59 59) u123 123),Z2326,Z2326⟩,Z3572⟩,⟨⟨(R Z719 u74 74),Z5537,(R Z719 u74 74),(R Z719 u74 74)⟩,⟨Z1723,(R Z6440 u58 58),Z1723,Z1723⟩,⟨(R u113 Z2506 113),(R (R Z7432 u59 59) u123 123),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3862⟩,⟨⟨Z989,Z5760,Z989,Z989⟩,⟨Z1871,(R (R Z6757 u41 41) u74 74),Z1871,Z1871⟩,⟨Z2834,Z7601,Z2834,Z2834⟩,Z4821⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z4878,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1041 u88 88),Z5808,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1931,(R Z6811 u41 41),Z1931,Z1931⟩,⟨(R Z2996 u121 121),(R (R (R Z7671 u41 41) u59 59) u123 123),(R Z2996 u121 121),(R Z2996 u121 121)⟩⟩,⟨⟨Z285,Z5213,Z285,Z285⟩,⟨(R u89 (R (R Z1301 u73 73) u81 81) 89),Z6044,(R u89 (R (R Z1301 u73 73) u81 81) 89),(R u89 (R (R Z1301 u73 73) u81 81) 89)⟩,⟨(R Z2130 u121 121),(R Z7043 u74 74),(R Z2130 u121 121),(R Z2130 u121 121)⟩,Z3394⟩,⟨⟨(R u75 Z548 75),Z5411,(R u75 Z548 75),(R u75 Z548 75)⟩,⟨(R u96 Z1558 96),Z6304,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2376 112),(R Z7234 u74 74),(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3660⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5582,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1763,Z6540,Z1763,Z1763⟩,⟨(R Z2626 u123 123),Z7491,(R Z2626 u123 123),(R Z2626 u123 123)⟩,Z4632⟩⟩,⟨⟨⟨Z160,Z4969,Z160,Z160⟩,⟨(R Z1089 u81 81),Z5850,(R Z1089 u81 81),(R Z1089 u81 81)⟩,⟨(R Z1974 u118 118),(R Z6863 u41 41),(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R u61 Z3109 61),(R (R Z7764 u59 59) u123 123),(R u61 Z3109 61),(R u61 Z3109 61)⟩⟩,⟨⟨Z308,Z5275,Z308,Z308⟩,⟨Z1360,Z6088,Z1360,Z1360⟩,⟨Z2189,Z7097,Z2189,Z2189⟩,Z3462⟩,⟨⟨(R u75 Z600 75),Z5456,(R u75 Z600 75),(R u75 Z600 75)⟩,⟨(R u96 Z1602 96),Z6354,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨Z2427,(R (R Z7269 u58 58) u74 74),Z2427,Z2427⟩,Z3757⟩,⟨⟨Z922,Z5697,Z922,Z922⟩,⟨Z1814,Z6606,Z1814,Z1814⟩,⟨Z2675,Z7527,Z2675,Z2675⟩,Z4760⟩⟩,⟨⟨⟨Z186,Z5063,Z186,Z186⟩,⟨(R (R Z1147 u88 88) u118 118),(R Z5887 u74 74),(R (R Z1147 u88 88) u118 118),(R (R Z1147 u88 88) u118 118)⟩,⟨Z2015,Z6934,Z2015,Z2015⟩,⟨(R Z3236 u59 59),(R (R Z7820 u41 41) u58 58),(R Z3236 u59 59),(R Z3236 u59 59)⟩⟩,⟨⟨Z349,Z5333,Z349,Z349⟩,⟨(R u32 Z1432 32),Z6134,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u112 Z2269 112),Z7139,(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3514⟩,⟨⟨(R Z665 u73 73),Z5487,(R Z665 u73 73),(R Z665 u73 73)⟩,⟨(R u96 Z1648 96),Z6404,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2475 112),Z7411,(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3824⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z5743,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z1851,Z6716,Z1851,Z1851⟩,⟨(R u54 (R (R Z2757 u50 50) u53 53) 54),Z7569,(R u54 (R (R Z2757 u50 50) u53 53) 54),(R u54 (R (R Z2757 u50 50) u53 53) 54)⟩,Z4802⟩⟩,⟨⟨⟨(R u65 Z238 65),Z5137,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1191,Z5990,Z1191,Z1191⟩,⟨(R u48 Z2044 48),(R (R Z6980 u59 59) u123 123),(R u48 Z2044 48),(R u48 Z2044 48)⟩,Z3331⟩,⟨⟨(R Z404 u88 88),Z5375,(R Z404 u88 88),(R Z404 u88 88)⟩,⟨(R u89 Z1504 89),(R Z6184 u74 74),(R u89 Z1504 89),(R u89 Z1504 89)⟩,⟨Z2339,(R Z7202 u74 74),Z2339,Z2339⟩,Z3616⟩,⟨⟨Z724,Z5543,Z724,Z724⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z6456,(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u113 Z2513 113),(R (R Z7451 u59 59) u123 123),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3868⟩,⟨⟨Z999,Z5773,Z999,Z999⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),Z6780,(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨Z2838,(R (R Z7610 u59 59) u123 123),Z2838,Z2838⟩,Z4828⟩⟩⟩,⟨⟨⟨⟨(R u75 (R u65 Z116 65) 75),Z4903,(R u75 (R u65 Z116 65) 75),(R u75 (R u65 Z116 65) 75)⟩,⟨(R (R Z1064 u17 17) u53 53),Z5814,(R (R Z1064 u17 17) u53 53),(R (R Z1064 u17 17) u53 53)⟩,⟨(R u54 Z1941 54),Z6823,(R u54 Z1941 54),(R u54 Z1941 54)⟩,⟨(R (R Z3074 u58 58) u59 59),(R (R (R Z7685 u58 58) u59 59) u123 123),(R (R Z3074 u58 58) u59 59),(R (R Z3074 u58 58) u59 59)⟩⟩,⟨⟨Z289,Z5230,Z289,Z289⟩,⟨Z1307,Z6052,Z1307,Z1307⟩,⟨Z2136,(R (R (R Z7051 u59 59) u74 74) u123 123),Z2136,Z2136⟩,Z3403⟩,⟨⟨(R u75 (R Z559 u73 73) 75),Z5416,(R u75 (R Z559 u73 73) 75),(R u75 (R Z559 u73 73) 75)⟩,⟨(R u32 Z1573 32),Z6316,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2386 112),(R (R Z7250 u41 41) u74 74),(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3668⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5597,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R (R Z1787 u3 3) u33 33),(R Z6560 u58 58),(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨Z2647,Z7495,Z2647,Z2647⟩,Z4728⟩⟩,⟨⟨⟨Z173,Z5002,Z173,Z173⟩,⟨Z1095,Z5862,Z1095,Z1095⟩,⟨Z1988,Z6887,Z1988,Z1988⟩,⟨(R u61 (R u57 Z3117 57) 61),(R (R Z7774 u59 59) u123 123),(R u61 (R u57 Z3117 57) 61),(R u61 (R u57 Z3117 57) 61)⟩⟩,⟨⟨(R (R Z326 u3 3) u5 5),Z5287,(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨(R u89 (R u75 Z1389 75) 89),(R Z6102 u74 74),(R u89 (R u75 Z1389 75) 89),(R u89 (R u75 Z1389 75) 89)⟩,⟨(R u75 Z2224 75),Z7108,(R u75 Z2224 75),(R u75 Z2224 75)⟩,Z3488⟩,⟨⟨Z621,Z5464,Z621,Z621⟩,⟨(R u96 Z1606 96),Z6366,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2431 112),(R (R (R (R Z7276 u41 41) u59 59) u74 74) u123 123),(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3762⟩,⟨⟨Z926,Z5707,Z926,Z926⟩,⟨Z1819,(R Z6620 u58 58),Z1819,Z1819⟩,⟨Z2679,(R Z7539 u41 41),Z2679,Z2679⟩,Z4769⟩⟩,⟨⟨⟨Z190,Z5074,Z190,Z190⟩,⟨Z1161,Z5956,Z1161,Z1161⟩,⟨Z2021,Z6942,Z2021,Z2021⟩,⟨Z3264,(R (R Z7838 u59 59) u123 123),Z3264,Z3264⟩⟩,⟨⟨Z353,Z5342,Z353,Z353⟩,⟨(R u96 Z1446 96),(R Z6142 u41 41),(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u112 Z2279 112),(R (R Z7150 u59 59) u123 123),(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3521⟩,⟨⟨(R Z670 u73 73),Z5504,(R Z670 u73 73),(R Z670 u73 73)⟩,⟨(R u96 Z1654 96),Z6416,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2479 112),Z7417,(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3830⟩,⟨⟨Z969,Z5747,Z969,Z969⟩,⟨Z1856,Z6733,Z1856,Z1856⟩,⟨Z2796,Z7574,Z2796,Z2796⟩,Z4807⟩⟩,⟨⟨⟨Z262,Z5148,Z262,Z262⟩,⟨(R Z1196 u88 88),Z5998,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u48 Z2050 48),Z7005,(R u48 Z2050 48),(R u48 Z2050 48)⟩,Z3339⟩,⟨⟨(R u9 Z460 9),Z5380,(R u9 Z460 9),(R u9 Z460 9)⟩,⟨(R u32 Z1523 32),(R Z6198 u74 74),(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R Z2345 u125 125),(R (R Z7212 u58 58) u74 74),(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3632⟩,⟨⟨(R Z747 u11 11),Z5555,(R Z747 u11 11),(R Z747 u11 11)⟩,⟨Z1751,Z6464,Z1751,Z1751⟩,⟨(R u113 Z2551 113),(R (R Z7459 u59 59) u123 123),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3884⟩,⟨⟨Z1017,Z5780,Z1017,Z1017⟩,⟨Z1905,Z6787,Z1905,Z1905⟩,⟨(R u54 Z2843 54),(R (R Z7621 u59 59) u123 123),(R u54 Z2843 54),(R u54 Z2843 54)⟩,Z4861⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31274 ok31274)
