import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H2_R1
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
private def s36558 : Store4 := (node (node (node (node (node (node (lf 1138823) (lf 3424599) (lf 9076689890457726533674) (lf 1138823)) (node (lf 1548461) (lf 7527109338470707314718) (lf 1548461) (lf 1548461)) (node (lf 15906480331) (lf 1157552657650221078) (lf 15906480331) (lf 15906480331)) (node (lf 136905372803273) (lf 882790193923571732) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 113809185431687) (lf 954870335063883822) (lf 9076743951245441122378) (lf 113809185431687)) (node (lf 135801968320663) (lf 9372026949020989390894) (lf 135801968320663) (lf 135801968320663)) (node (lf 133605361344659) (lf 141298653085738) (lf 133605361344659) (lf 133605361344659)) (node (lf 9445818463007429755056) (lf 1108015258624950292) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 14563877015) (lf 9371909838938003128336) (lf 14563877015) (lf 14563877015)) (node (lf 12685058221) (lf 9150503904843137646664) (lf 12685058221) (lf 12685058221)) (node (lf 9076798001593970114710) (lf 1157554860163170378) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 136905775554745) (lf 8707809041183276679190) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 270365) (lf 9297969746852769595420) (lf 270365) (lf 270365)) (node (lf 954875284611965122) (lf 1157507577135939598) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 16980353243) (lf 7231871352502177021966) (lf 16980353243) (lf 16980353243)) (node (lf 2105599) (lf 7748398214159633039398) (lf 2105599) (lf 2105599)))) (node (node (node (lf 13355901063) (lf 3482023) (lf 945863679390810162) (lf 13355901063)) (node (lf 11745419407) (lf 8043735266125826129950) (lf 11745419407) (lf 11745419407)) (node (lf 12322848423588720590862) (lf 141297579343898) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 16846250155) (lf 1062940778772611092) (lf 16846250155) (lf 16846250155))) (node (node (lf 10035389090458612408334) (lf 963886881576763476) (lf 10035389090458612408334) (lf 10035389090458612408334)) (node (lf 12416639129) (lf 7896044233139708969014) (lf 12416639129) (lf 12416639129)) (node (lf 64327135043605) (lf 1157562554597195818) (lf 64327135043605) (lf 64327135043605)) (node (lf 139104664576213) (lf 7453232285785140805654) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 120409073885339) (lf 9150296712871999160344) (lf 120409073885339) (lf 120409073885339)) (node (lf 8523341855) (lf 9371927886321861476428) (lf 8523341855) (lf 8523341855)) (node (lf 14564368537) (lf 1157562558757945448) (lf 14564368537) (lf 14564368537)) (node (lf 140204578791643) (lf 8707610884998695272474) (lf 140204578791643) (lf 140204578791643))) (node (node (lf 3624255527) (lf 8043681221830785957916) (lf 3624255527) (lf 3624255527)) (node (lf 963883583311200390) (lf 1098966829294845966) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 8523603999) (lf 9224137726864941989902) (lf 8523603999) (lf 8523603999)) (node (lf 3375385) (lf 7453367402570055188518) (lf 3375385) (lf 3375385)))) (node (node (node (lf 109962438312080) (lf 3539325) (lf 1126010965704917042) (lf 109962438312080)) (node (lf 16174686381) (lf 9371783751342576058408) (lf 16174686381) (lf 16174686381)) (node (lf 8191291231262545068174) (lf 1157559254988521498) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 132507057627309) (lf 111055640870932) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 5704491029) (lf 6862891436130552741904) (lf 5704491029) (lf 5704491029)) (node (lf 67624193450011) (lf 9298276005921082507318) (lf 67624193450011) (lf 67624193450011)) (node (lf 65426915254343) (lf 891820487016497220) (lf 65426915254343) (lf 65426915254343)) (node (lf 69826975031351) (lf 9224137731262988501014) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 10478164998020239958036) (lf 9150666008041444212760) (lf 10478164998020239958036) (lf 10478164998020239958036)) (node (lf 499769) (lf 9298276022413756923988) (lf 499769) (lf 499769)) (node (lf 104576584825608357357961242) (lf 891790796242714638) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 114852675792889672658419804) (lf 1062934181702942746) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 1515689) (lf 9372026939125384740892) (lf 1515689) (lf 1515689)) (node (lf 128107132035269) (lf 107762944606228) (lf 128107132035269) (lf 128107132035269)) (node (lf 729169) (lf 9224254820455253835790) (lf 729169) (lf 729169)) (node (lf 3457321) (lf 8707773021182350671910) (lf 3457321) (lf 3457321)))) (node (node (node (lf 13758603409) (lf 878288799225069596) (lf 8560235113882099269700) (lf 13758603409)) (node (lf 16443220149) (lf 9150503889449974857772) (lf 16443220149) (lf 16443220149)) (node (lf 16174948557) (lf 909818394999078950) (lf 16174948557) (lf 16174948557)) (node (lf 139654084772046) (lf 1062958370958917652) (lf 139654084772046) (lf 139654084772046))) (node (node (lf 100615985488019) (lf 9297933711458680799248) (lf 100615985488019) (lf 100615985488019)) (node (lf 1126003273486385306) (lf 8043744288718243676218) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 135804250415255) (lf 909835987185123398) (lf 135804250415255) (lf 135804250415255)) (node (lf 1117028513516011702) (lf 9076680872263355498518) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 86441664369572614550765582) (lf 8855148809891132719132) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 2105529) (lf 9298276037806919712880) (lf 2105529) (lf 2105529)) (node (lf 9224371956933029675162) (lf 9002686725987477143566) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 115457138711704186634616894) (lf 9224263834251578359834) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 1053944579064422538) (lf 6862999530218191224862) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 120410416439435) (lf 725164212468531222) (lf 120410416439435) (lf 120410416439435)) (node (lf 2105553) (lf 693636807732150292) (lf 2105553) (lf 2105553)) (node (lf 3375425) (lf 1062942977795964970) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 1597579) (lf 3490139) (lf 8707773023381373927466) (lf 1597579)) (node (lf 26941189349415) (lf 8043618172535514284062) (lf 26941189349415) (lf 26941189349415)) (node (lf 130306960629957) (lf 1157559254720086038) (lf 130306960629957) (lf 130306960629957)) (node (lf 136355549880520) (lf 1044919782924828692) (lf 136355549880520) (lf 136355549880520))) (node (node (lf 113811198697607) (lf 963877534855512118) (lf 9224480033421971603530) (lf 113811198697607)) (node (lf 1107986675685179542) (lf 9371765743541136310324) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 8929206032956583854226) (lf 1157533967294447658) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16846348531) (lf 6272586621870053474326) (lf 16846348531) (lf 16846348531))) (node (node (lf 50029859676187) (lf 5829873772398985314328) (lf 50029859676187) (lf 50029859676187)) (node (lf 16980091053) (lf 9298140907827865796680) (lf 16980091053) (lf 16980091053)) (node (lf 5973401625) (lf 1157562556744679498) (lf 5973401625) (lf 5973401625)) (node (lf 9445854496202495295672) (lf 8707908120375079010326) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 1319069) (lf 8043600157037493141532) (lf 1319069) (lf 1319069)) (node (lf 1630279) (lf 1157516373229092878) (lf 1630279) (lf 1630279)) (node (lf 14832803997) (lf 8560036925811680657422) (lf 14832803997) (lf 14832803997)) (node (lf 3416479) (lf 9076563787469136674854) (lf 3416479) (lf 3416479)))) (node (node (node (lf 13490069639) (lf 3408249) (lf 1126007667169984562) (lf 13490069639)) (node (lf 3288719377) (lf 8855419026968287068190) (lf 3288719377) (lf 3288719377)) (node (lf 14027448519) (lf 891801247240732698) (lf 14027448519) (lf 14027448519)) (node (lf 68727060930605) (lf 93461844148244) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 11879456911) (lf 1117024662070427760) (lf 11879456911) (lf 11879456911)) (node (lf 16711622837) (lf 9371846809433940754486) (lf 16711622837) (lf 16711622837)) (node (lf 134704470319301) (lf 141300800766002) (lf 134704470319301) (lf 134704470319301)) (node (lf 139104933028021) (lf 9002758787979561713686) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 120409073868947) (lf 6862999526919656341528) (lf 120409073868947) (lf 120409073868947)) (node (lf 17114325179) (lf 9372062994310682837068) (lf 17114325179) (lf 17114325179)) (node (lf 1794139) (lf 1157560360003092588) (lf 1794139) (lf 1794139)) (node (lf 9372081034555501002938) (lf 765696602404110362) (lf 9372081034555501002938) (lf 9372081034555501002938))) (node (node (lf 100066833784966) (lf 9371864809538799108124) (lf 100066833784966) (lf 100066833784966)) (node (lf 57729796874311) (lf 1157562552718147598) (lf 57729796874311) (lf 57729796874311)) (node (lf 14967070879) (lf 945833992576712718) (lf 14967070879) (lf 14967070879)) (node (lf 3490073) (lf 9002893904764476096550) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1663115) (lf 3441023) (lf 1099005860212703282) (lf 1663115)) (node (lf 31889461510195) (lf 9371864816135868874792) (lf 31889461510195) (lf 31889461510195)) (node (lf 5436465169) (lf 1157562553523453978) (lf 5436465169) (lf 5436465169)) (node (lf 1080994218401956012) (lf 134148203626516) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 30238650343447) (lf 8043483056850111528976) (lf 30238650343447) (lf 30238650343447)) (node (lf 67623924883483) (lf 8043681238323460374586) (lf 67623924883483) (lf 67623924883483)) (node (lf 65426781003847) (lf 945863679390810145) (lf 65426781003847) (lf 65426781003847)) (node (lf 65978684325942) (lf 945838390623223830) (lf 65978684325942) (lf 65978684325942))) (node (node (lf 1302559) (lf 6198817663272125448220) (lf 1302559) (lf 1302559)) (node (lf 96718788214909369626001440) (lf 9371927891819419615318) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 121510733373595) (lf 1098956382188765198) (lf 121510733373595) (lf 121510733373595)) (node (lf 114852675792886373586534460) (lf 7453367395972985421850) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 32438747504683) (lf 6862945487022662680606) (lf 32438747504683) (lf 32438747504683)) (node (lf 15638077641) (lf 111061479538708) (lf 15638077641) (lf 15638077641)) (node (lf 1827037) (lf 9076689875064563744782) (lf 1827037) (lf 1827037)) (node (lf 3457325) (lf 8560235097389424853030) (lf 3457325) (lf 3457325)))) (node (node (node (lf 112160656195722) (lf 878297595452440606) (lf 9224317900536851087428) (lf 112160656195722)) (node (lf 65424767508531) (lf 9371909854331165917228) (lf 65424767508531) (lf 65424767508531)) (node (lf 50033618231379) (lf 1044926379994693665) (lf 50033618231379) (lf 50033618231379)) (node (lf 139653681889454) (lf 945866977925742612) (lf 139653681889454) (lf 139653681889454))) (node (node (lf 118209782145159) (lf 9371765723749927010320) (lf 118209782145159) (lf 118209782145159)) (node (lf 4094124077) (lf 9371909862027747311674) (lf 4094124077) (lf 4094124077)) (node (lf 135804116164807) (lf 1044943972181000225) (lf 135804116164807) (lf 135804116164807)) (node (lf 66528440393833) (lf 8560181045397803286550) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 122606218076303) (lf 6862945485923151052828) (lf 122606218076303) (lf 122606218076303)) (node (lf 9445588753034933305504) (lf 88520216551438) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 6241869909) (lf 6272586617472006963214) (lf 6241869909) (lf 6241869909)) (node (lf 140204578889919) (lf 9076707896060143026202) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 1351112876781576234) (lf 8043591150937750011934) (lf 1351112876781576234) (lf 1351112876781576234)) (node (lf 8634058124478159274122) (lf 747680010172940310) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1925315) (lf 882787994900283412) (lf 1925315) (lf 1925315)) (node (lf 3506497) (lf 7305793452179133595690) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 1171591) (lf 3440993) (lf 9002956957358282653738) (lf 1171591)) (node (lf 11142112670088899641358) (lf 9371783745845017919518) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 8707854109071898132676) (lf 1157562553255018518) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1941739) (lf 1125984577425457172) (lf 1941739) (lf 1941739))) (node (node (lf 7600842263877932630150) (lf 963880284506996808) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 8120639543) (lf 9371864822732938641460) (lf 8120639543) (lf 8120639543)) (node (lf 64327403610195) (lf 1157540564364312618) (lf 64327403610195) (lf 64327403610195)) (node (lf 68727597867093) (lf 8707556839604143472662) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 49481915809819) (lf 7895909108658213191704) (lf 49481915809819) (lf 49481915809819)) (node (lf 4228341807) (lf 9298276015816687157320) (lf 4228341807) (lf 4228341807)) (node (lf 5973286937) (lf 1157559258746617938) (lf 5973286937) (lf 5973286937)) (node (lf 68727731871803) (lf 9224480004834669281302) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 12081004712) (lf 7600896313666168111132) (lf 12081004712) (lf 12081004712)) (node (lf 5235081287) (lf 1157532865903755278) (lf 5235081287) (lf 5235081287)) (node (lf 6376087639) (lf 9224119712466432475150) (lf 6376087639) (lf 6376087639)) (node (lf 3547567) (lf 909818389160411174) (lf 3547567) (lf 3547567)))) (node (node (node (lf 11342651537) (lf 3506553) (lf 1062958370958917682) (lf 11342651537)) (node (lf 3288670225) (lf 9150666011339979096094) (lf 3288670225) (lf 3288670225)) (node (lf 113813078204559) (lf 1157536165243994138) (lf 113813078204559) (lf 113813078204559)) (node (lf 68177238007852) (lf 945849385739436052) (lf 68177238007852) (lf 68177238007852))) (node (node (lf 14161207443) (lf 1144052856904466556) (lf 14161207443) (lf 14161207443)) (node (lf 1531963) (lf 9371900852629469298742) (lf 1531963) (lf 1531963)) (node (lf 990910679573217476) (lf 141302814277682) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 1135043461982863540) (lf 7231889371298733047830) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 8043618172539944263818) (lf 9371765728147973521432) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 12819226783) (lf 9372026966613175435342) (lf 12819226783) (lf 12819226783)) (node (lf 67626341195859) (lf 1157562559563251828) (lf 67626341195859) (lf 67626341195859)) (node (lf 2072701) (lf 8560054946807259938842) (lf 2072701) (lf 2072701))) (node (node (lf 1333096279248805926) (lf 8043744272225569259548) (lf 1333096279248805926) (lf 1333096279248805926)) (node (lf 114912455614661) (lf 141297579147284) (lf 114912455614661) (lf 114912455614661)) (node (lf 17114587343) (lf 1107963581577969678) (lf 17114587343) (lf 17114587343)) (node (lf 3440925) (lf 7748524314949199642662) (lf 3440925) (lf 3440925)))) (node (node (node (lf 11476885643) (lf 878288798419763216) (lf 7748524331441874059332) (lf 11476885643)) (node (lf 1482805) (lf 9372026945722454507560) (lf 1482805) (lf 1482805)) (node (lf 7583965257) (lf 141298384650278) (lf 7583965257) (lf 7583965257)) (node (lf 16175161519) (lf 909834881834975252) (lf 16175161519) (lf 16175161519))) (node (node (lf 387339256781275159) (lf 6862900443329807499280) (lf 387339256781275159) (lf 387339256781275159)) (node (lf 138001394393243) (lf 8855355991966666555450) (lf 138001394393243) (lf 138001394393243)) (node (lf 65427317907479) (lf 1157552660737228868) (lf 65427317907479) (lf 65427317907479)) (node (lf 140204444672215) (lf 1107967979624480790) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 34636696870927) (lf 6715326497336932417564) (lf 34636696870927) (lf 34636696870927)) (node (lf 1564833) (lf 9298276023513268551766) (lf 1564833) (lf 1564833)) (node (lf 122610245066907) (lf 6272568603073497448462) (lf 122610245066907) (lf 122610245066907)) (node (lf 9445872513900345000124) (lf 9076680874462378754074) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 3892690987) (lf 9371720695450234617886) (lf 3892690987) (lf 3892690987)) (node (lf 50033081294923) (lf 129753177489428) (lf 50033081294923) (lf 50033081294923)) (node (lf 1826977) (lf 9076707889463073259534) (lf 1826977) (lf 1826977)) (node (lf 3457327) (lf 9224317884044176670758) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1171471) (lf 927848736225869854) (lf 9076861041537218084932) (lf 1171471)) (node (lf 65424633258023) (lf 9298276000423524368428) (lf 65424633258023) (lf 65424633258023)) (node (lf 6040502355) (lf 1062940778772611105) (lf 6040502355) (lf 6040502355)) (node (lf 62129722499121) (lf 1107996566926999572) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 7896026202252887867526) (lf 9371783738148436525072) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 8389107765) (lf 9371927876426256826426) (lf 8389107765) (lf 8389107765)) (node (lf 122609976533143) (lf 1157554859894734918) (lf 122609976533143) (lf 122609976533143)) (node (lf 66528440295481) (lf 9224263832052555104278) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 122608365592727) (lf 9297933718055750565916) (lf 122608365592727) (lf 122608365592727)) (node (lf 1728707) (lf 141301337702433) (lf 1728707) (lf 1728707)) (node (lf 6241820749) (lf 7453178238191565750286) (lf 6241820749) (lf 6241820749)) (node (lf 17114783935) (lf 9002956948562189631514) (lf 17114783935) (lf 17114783935))) (node (node (lf 11879686315) (lf 6863008537417445982238) (lf 11879686315) (lf 11879686315)) (node (lf 59928551710789) (lf 141297310908438) (lf 59928551710789) (lf 59928551710789)) (node (lf 66528037642313) (lf 1044917583901540372) (lf 66528037642313) (lf 66528037642313)) (node (lf 3457353) (lf 8707746001783609655338) (lf 3457353) (lf 3457353))))) (node (node (node (node (lf 10134610055) (lf 3539297) (lf 9076861027243566923818) (lf 10134610055)) (node (lf 11745452199) (lf 9371864810638310735902) (lf 11745452199) (lf 11745452199)) (node (lf 52232104534087) (lf 1157516374034399258) (lf 52232104534087) (lf 52232104534087)) (node (lf 2056427) (lf 891803990382395412) (lf 2056427) (lf 2056427))) (node (node (lf 1187857) (lf 981896882039767116) (lf 1187857) (lf 1187857)) (node (lf 8120639529) (lf 9150566944242804670516) (lf 8120639529) (lf 8120639529)) (node (lf 64327135158293) (lf 1098971778372239402) (lf 64327135158293) (lf 64327135158293)) (node (lf 68177774944340) (lf 6272640665065582018582) (lf 68177774944340) (lf 68177774944340))) (node (node (lf 102814874558611) (lf 6862900447727854010392) (lf 102814874558611) (lf 102814874558611)) (node (lf 4228309023) (lf 8855401037858544992332) (lf 4228309023) (lf 4228309023)) (node (lf 16711885015) (lf 1157554862176436328) (lf 16711885015) (lf 16711885015)) (node (lf 69277487677498) (lf 7305658335394219212826) (lf 69277487677498) (lf 69277487677498))) (node (node (lf 1368103) (lf 8855274910680699322396) (lf 1368103) (lf 1368103)) (node (lf 113812943986823) (lf 945833995731091470) (lf 113812943986823) (lf 113812943986823)) (node (lf 8523604055) (lf 7453250295785603809294) (lf 8523604055) (lf 8523604055)) (node (lf 3440913) (lf 1098969576328544294) (lf 3440913) (lf 3440913)))) (node (node (node (lf 92369178460294) (lf 3416479) (lf 945866977925742642) (lf 92369178460294)) (node (lf 11879702697) (lf 9372080983420424912926) (lf 11879702697) (lf 11879702697)) (node (lf 14966972615) (lf 1157552657918656538) (lf 14966972615) (lf 14966972615)) (node (lf 139104127639757) (lf 1107978974740693012) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 29139004497941) (lf 9371630615761105649680) (lf 29139004497941) (lf 29139004497941)) (node (lf 34638576115755) (lf 8855419040162426601526) (lf 34638576115755) (lf 34638576115755)) (node (lf 1098999269854716100) (lf 137449758998578) (lf 1098999269854716100) (lf 1098999269854716100)) (node (lf 2023543) (lf 8560054944608236683286) (lf 2023543) (lf 2023543))) (node (node (lf 33537051025429) (lf 9298077831044803428376) (lf 33537051025429) (lf 33537051025429)) (node (lf 516157) (lf 9371927890719907987540) (lf 516157) (lf 516157)) (node (lf 67626072694859) (lf 747675606019375118) (lf 67626072694859) (lf 67626072694859)) (node (lf 68727732019293) (lf 891797393312727066) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 1384615) (lf 9298140883638609985564) (lf 1384615) (lf 1384615)) (node (lf 128107132035271) (lf 93469293232148) (lf 128107132035271) (lf 128107132035271)) (node (lf 778329) (lf 7748515294555805351950) (lf 778329) (lf 778329)) (node (lf 3473695) (lf 9076689888258703278118) (lf 3473695) (lf 3473695)))) (node (node (node (lf 13758505099) (lf 878300893584719896) (lf 7748542345840383574084) (lf 13758505099)) (node (lf 11363716799950966136882) (lf 9371765739143089799212) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 14027448521) (lf 891803990382395425) (lf 14027448521) (lf 14027448521)) (node (lf 17114685647) (lf 1107993268392067092) (lf 17114685647) (lf 17114685647))) (node (node (lf 100615582834835) (lf 9371657637358869921808) (lf 100615582834835) (lf 100615582834835)) (node (lf 855787295844155546) (lf 9298086856935755857978) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 119311441748167) (lf 1157559257807093828) (lf 119311441748167) (lf 119311441748167)) (node (lf 135805995245751) (lf 7748515298953851863062) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 52228882882575) (lf 7600770212876601507868) (lf 52228882882575) (lf 52228882882575)) (node (lf 1548449) (lf 9372026973210245202010) (lf 1548449) (lf 1548449)) (node (lf 138003407855771) (lf 7453160223793056235534) (lf 138003407855771) (lf 138003407855771)) (node (lf 69827243728991) (lf 8560181047596826542106) (lf 69827243728991) (lf 69827243728991))) (node (node (lf 837765199746654346) (lf 8855220868584682405918) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 6040436811) (lf 135250735710228) (lf 6040436811) (lf 6040436811)) (node (lf 1810593) (lf 9002956941965119864846) (lf 1810593) (lf 1810593)) (node (lf 3506485) (lf 882798990016790570) (lf 3506485) (lf 3506485)))) (node (node (node (lf 43433863667727) (lf 1135014319085289502) (lf 9076707920249398837318) (lf 43433863667727)) (node (lf 93696104730989123407757334) (lf 8043618181331607306286) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 120410819158163) (lf 1107976778603741222) (lf 120410819158163) (lf 120410819158163)) (node (lf 111225898279994892218925104) (lf 1126015363751493652) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 84628054252200188107210772) (lf 9371864802941729341456) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 12685107381) (lf 9298276008120105762874) (lf 12685107381) (lf 12685107381)) (node (lf 8191327264458147414166) (lf 1157562556476244038) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 113643749955258445145505848) (lf 9002920917566147346454) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 8191210140627843104910) (lf 8043564128240474112028) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 5704851525) (lf 141303753916449) (lf 5704851525) (lf 5704851525)) (node (lf 6241755165) (lf 9076491716680959082510) (lf 6241755165) (lf 6241755165)) (node (lf 1056895) (lf 765703199473877030) (lf 1056895) (lf 1056895))) (node (node (lf 12684992683) (lf 9150404802561591132190) (lf 12684992683) (lf 12684992683)) (node (lf 14027432139) (lf 1157533965952270358) (lf 14027432139) (lf 14027432139)) (node (lf 65978214719560) (lf 1125982378402168852) (lf 65978214719560) (lf 65978214719560)) (node (lf 3490125) (lf 7453376411968333201450) (lf 3490125) (lf 3490125)))))) (node (node (node (node (node (lf 1204359) (lf 3539287) (lf 9224263843047671382058) (lf 1204359)) (node (lf 15906349229) (lf 7600896314765679738910) (lf 15906349229) (lf 15906349229)) (node (lf 130306155323589) (lf 1062938032812687382) (lf 130306155323589) (lf 130306155323589)) (node (lf 136905372803241) (lf 891797393312530452) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 113810124972175) (lf 963877534318641198) (lf 9224317903835385970762) (lf 113810124972175)) (node (lf 855785096552431766) (lf 9372080992216517935150) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 8929206034056162730178) (lf 882798996258062378) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16577896691) (lf 1126029657402867732) (lf 16577896691) (lf 16577896691))) (node (node (lf 972878685320454294) (lf 9298239956233342550032) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 12685058205) (lf 9298077857433082495048) (lf 12685058205) (lf 12685058205)) (node (lf 5973401685) (lf 1157559258209747018) (lf 5973401685) (lf 5973401685)) (node (lf 9445854497302812360888) (lf 9002956946363166375958) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 270361) (lf 9371756723147742019612) (lf 270361) (lf 270361)) (node (lf 112163609419970) (lf 725164211931660302) (lf 112163609419970) (lf 112163609419970)) (node (lf 14832853149) (lf 7305658328797149446158) (lf 14832853149) (lf 14832853149)) (node (lf 2105597) (lf 8560054953404329705510) (lf 2105597) (lf 2105597)))) (node (node (node (lf 13356032135) (lf 3506545) (lf 1062957271447273522) (lf 13356032135)) (node (lf 12819226767) (lf 9371900839435329765406) (lf 12819226767) (lf 12819226767)) (node (lf 114912858300615) (lf 882794047985975322) (lf 114912858300615) (lf 114912858300615)) (node (lf 15772246187) (lf 1098969576328445972) (lf 15772246187) (lf 15772246187))) (node (node (lf 1225023082331373585) (lf 981901280086278228) (lf 1225023082331373585) (lf 1225023082331373585)) (node (lf 16711622839) (lf 8043618185729653817398) (lf 16711622839) (lf 16711622839)) (node (lf 119311307530437) (lf 107762944606258) (lf 119311307530437) (lf 119311307530437)) (node (lf 139104664576181) (lf 7748380190965030502422) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 102815008776339) (lf 9297870665461944008728) (lf 102815008776339) (lf 102815008776339)) (node (lf 12819325111) (lf 9150666036628746534988) (lf 12819325111) (lf 12819325111)) (node (lf 16711885001) (lf 1099008062255956076) (lf 16711885001) (lf 16711885001)) (node (lf 138004481663163) (lf 9002758790178584969242) (lf 138004481663163) (lf 138004481663163))) (node (node (lf 100617059377319) (lf 9371846795140289593372) (lf 100617059377319) (lf 100617059377319)) (node (lf 1646665) (lf 1157559254183215118) (lf 1646665) (lf 1646665)) (node (lf 14967070935) (lf 882783596854001678) (lf 14967070935) (lf 14967070935)) (node (lf 3408153) (lf 7748515307749944885286) (lf 3408153) (lf 3408153)))) (node (node (node (lf 1171595) (lf 3359103) (lf 1044950569250865202) (lf 1171595)) (node (lf 16174686377) (lf 7527172394363048755240) (lf 16174686377) (lf 16174686377)) (node (lf 5436465229) (lf 1107974029354909722) (lf 5436465229) (lf 5436465229)) (node (lf 139104127393965) (lf 115454224252948) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 46732801187861) (lf 7526974222785304559632) (lf 46732801187861) (lf 46732801187861)) (node (lf 32439015923739) (lf 9372062982216054931510) (lf 32439015923739) (lf 32439015923739)) (node (lf 65426915254295) (lf 1157533969039278148) (lf 65426915254295) (lf 65426915254295)) (node (lf 69277286588502) (lf 882787994900512790) (lf 69277286588502) (lf 69277286588502))) (node (node (lf 14832345243) (lf 9298239960631389061144) (lf 14832345243) (lf 14832345243)) (node (lf 499761) (lf 9372081013107238862932) (lf 499761) (lf 499761)) (node (lf 104576584825608357357895706) (lf 909805195020632078) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 114852675792889672658419772) (lf 1107970178647736346) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 15637881001) (lf 9298275991627431346204) (lf 15637881001) (lf 15637881001)) (node (lf 14027399365) (lf 141300398063636) (lf 14027399365) (lf 14027399365)) (node (lf 1056857) (lf 7453376396575170412558) (lf 1056857) (lf 1056857)) (node (lf 3506473) (lf 9002920926362240368678) (lf 3506473) (lf 3506473)))) (node (node (node (lf 13758734481) (lf 878304192388087836) (lf 8707809066472044118084) (lf 13758734481)) (node (lf 134153036562613) (lf 9371864818334892130348) (lf 134153036562613) (lf 134153036562613)) (node (lf 16174948553) (lf 1157536166049300518) (lf 16174948553) (lf 16174948553)) (node (lf 139654084772014) (lf 1098987168514752532) (lf 139654084772014) (lf 139654084772014))) (node (node (lf 118208171532435) (lf 9371720687753653223440) (lf 118208171532435) (lf 118208171532435)) (node (lf 1126004372998013082) (lf 8855401027962940342330) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 122609976631495) (lf 1157536168196784198) (lf 122609976631495) (lf 122609976631495)) (node (lf 1144050661371592886) (lf 9224254824853300346902) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 87421577519247) (lf 9150296715071022415900) (lf 87421577519247) (lf 87421577519247)) (node (lf 1450145) (lf 9372063014101892137072) (lf 1450145) (lf 1450145)) (node (lf 9224371956933029609626) (lf 9076473702282449567758) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 14093889002893577273406) (lf 7748542322750639390746) (lf 14093889002893577273406) (lf 14093889002893577273406))) (node (node (lf 1417261) (lf 7527082316872943042590) (lf 1417261) (lf 1417261)) (node (lf 8043708269824413548682) (lf 1157509776696098838) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1712289) (lf 747680004065902612) (lf 1712289) (lf 1712289)) (node (lf 3408193) (lf 1098971775351799850) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 1597587) (lf 3539291) (lf 9002920928561263624234) (lf 1597587)) (node (lf 26941189349391) (lf 8855274911780210950174) (lf 26941189349391) (lf 26941189349391)) (node (lf 14832738501) (lf 1107974029086474262) (lf 14832738501) (lf 14832738501)) (node (lf 136355549880488) (lf 1062934181702746132) (lf 136355549880488) (lf 136355549880488))) (node (node (lf 113811198828687) (lf 1144021519950659638) (lf 113811198828687) (lf 113811198828687)) (node (lf 9076653869361651826838) (lf 7822257255745224917044) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 8929206034056095482002) (lf 909820594022334506) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16577880275) (lf 693636809342795798) (lf 16577880275) (lf 16577880275))) (node (node (lf 50031738724379) (lf 6715317487938654404632) (lf 50031738724379) (lf 50031738724379)) (node (lf 16980091037) (lf 9371927884122838220872) (lf 16980091037) (lf 16980091037)) (node (lf 8120901717) (lf 1157552661676752978) (lf 8120901717) (lf 8120901717)) (node (lf 2056315) (lf 9003074039953478221846) (lf 2056315) (lf 2056315))) (node (node (lf 1319065) (lf 9371765730346996776988) (lf 1319065) (lf 1319065)) (node (lf 47834058006599) (lf 765700456868823054) (lf 47834058006599) (lf 47834058006599)) (node (lf 16980353229) (lf 8707610878401625505806) (lf 16980353229) (lf 16980353229)) (node (lf 3449251) (lf 9224137740059081523238) (lf 3449251) (lf 3449251)))) (node (node (node (lf 11342651527) (lf 3424633) (lf 909835981346619442) (lf 11342651527)) (node (lf 3288703017) (lf 9150566932148176764958) (lf 3288703017) (lf 3288703017)) (node (lf 14027448463) (lf 891797397272313882) (lf 14027448463) (lf 14027448463)) (node (lf 62129722466349) (lf 882798990016725012) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 1450129) (lf 1135039060579942512) (lf 1450129) (lf 1450129)) (node (lf 12416524441) (lf 7896125297933001785398) (lf 12416524441) (lf 12416524441)) (node (lf 134704738771141) (lf 115454224252961) (lf 134704738771141) (lf 134704738771141)) (node (lf 136905641074869) (lf 9076545764274534137878) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 6862900449933387776138) (lf 7822230218754297856024) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 12819292335) (lf 9372081008709192351820) (lf 12819292335) (lf 12819292335)) (node (lf 51133398278219) (lf 1126029660020228204) (lf 51133398278219) (lf 51133398278219)) (node (lf 9372081034554964132026) (lf 7231889373497756303386) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 100067236438150) (lf 8043708243428550230044) (lf 100067236438150) (lf 100067236438150)) (node (lf 57730333745221) (lf 88520752545812) (lf 57730333745221) (lf 57730333745221)) (node (lf 14967038159) (lf 1044913185855258638) (lf 14967038159) (lf 14967038159)) (node (lf 3522841) (lf 9076680881059448520742) (lf 3522841) (lf 3522841)))) (node (node (node (lf 10403045515) (lf 3473791) (lf 1126029657402867762) (lf 10403045515)) (node (lf 3624304691) (lf 9298140890235679752232) (lf 3624304691) (lf 3624304691)) (node (lf 5436448841) (lf 765703206922960934) (lf 5436448841) (lf 5436448841)) (node (lf 1135037413930401964) (lf 135247849472020) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 47830836387863) (lf 9297861653864642740240) (lf 47830836387863) (lf 47830836387863)) (node (lf 94905178124558541550665754) (lf 9371846811632964010042) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 47834326425623) (lf 945863684692525124) (lf 47834326425623) (lf 47834326425623)) (node (lf 69277219209270) (lf 1044917583901769750) (lf 69277219209270) (lf 69277219209270))) (node (node (lf 17044242358287) (lf 6346391615862070296604) (lf 17044242358287) (lf 17044242358287)) (node (lf 1564861) (lf 9150666042126304673878) (lf 1564861) (lf 1564861)) (node (lf 138003542139035) (lf 1107963581577723918) (lf 138003542139035) (lf 138003542139035)) (node (lf 139105067245805) (lf 7748515301152875118618) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 31888924573739) (lf 8043537107742221467678) (lf 31888924573739) (lf 31888924573739)) (node (lf 15638143177) (lf 115459526115348) (lf 15638143177) (lf 15638143177)) (node (lf 1827033) (lf 9224263827654508593166) (lf 1827033) (lf 1827033)) (node (lf 3506477) (lf 8707809049979369701414) (lf 3506477) (lf 3506477)))) (node (node (node (lf 112161729937546) (lf 878300893987373086) (lf 9003056050843736145988) (lf 112161729937546)) (node (lf 34638307680295) (lf 8855419034664868462636) (lf 34638307680295) (lf 34638307680295)) (node (lf 49483795300435) (lf 1044926383820439590) (lf 49483795300435) (lf 49483795300435)) (node (lf 1974385) (lf 1044946171204288532) (lf 1974385) (lf 1974385))) (node (node (lf 6715326495144419672198) (lf 7527109330774125920272) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 4094124061) (lf 8855419042361449857082) (lf 4094124061) (lf 4094124061)) (node (lf 118211661586583) (lf 1044943973859000390) (lf 118211661586583) (lf 118211661586583)) (node (lf 66528440393817) (lf 8707754997987748134934) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 122608365592731) (lf 8043537106642709839900) (lf 122608365592731) (lf 122608365592731)) (node (lf 1614019) (lf 88521021857818) (lf 1614019) (lf 1614019)) (node (lf 6241869901) (lf 693632411296284686) (lf 6241869901) (lf 6241869901)) (node (lf 17114816735) (lf 9224281848650087874586) (lf 17114816735) (lf 17114816735))) (node (node (lf 11068532865974057410602) (lf 8855247890182446678046) (lf 11068532865974057410602) (lf 11068532865974057410602)) (node (lf 1679437) (lf 1157516373765963798) (lf 1679437) (lf 1679437)) (node (lf 1990851) (lf 891795194289242132) (lf 1990851) (lf 1990851)) (node (lf 3522881) (lf 7453367404769078444074) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 1237127) (lf 3473761) (lf 9076743933653255077930) (lf 1237127)) (node (lf 11879702699) (lf 8043681222930297585694) (lf 11879702699) (lf 11879702699)) (node (lf 1695823) (lf 747682203089248282) (lf 1695823) (lf 1695823)) (node (lf 16846266603) (lf 765703198936973332) (lf 16846266603) (lf 16846266603))) (node (node (lf 7600842271574581174410) (lf 981894683016511560) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 3825639449) (lf 8855392017465150701620) (lf 3825639449) (lf 3825639449)) (node (lf 51132995625029) (lf 1157552658992398378) (lf 51132995625029) (lf 51132995625029)) (node (lf 68727597867061) (lf 9002704744784033169430) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 87421711769747) (lf 8043483061248158040088) (lf 87421711769747) (lf 87421711769747)) (node (lf 4228341791) (lf 9372081006510169096264) (lf 4228341791) (lf 4228341791)) (node (lf 8120901657) (lf 1157560358258262098) (lf 8120901657) (lf 8120901657)) (node (lf 69827243499579) (lf 6272640667264605274138) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 1409192) (lf 7822257242551085383708) (lf 1409192) (lf 1409192)) (node (lf 5771952199) (lf 909815644944941070) (lf 5771952199) (lf 5771952199)) (node (lf 6376087631) (lf 765690005334343694) (lf 6376087631) (lf 6376087631)) (node (lf 3383707) (lf 945847186716246054) (lf 3383707) (lf 3383707)))) (node (node (node (lf 13490135185) (lf 3539321) (lf 1098987168514752562) (lf 13490135185)) (node (lf 7583703081) (lf 9298239963929923944478) (lf 7583703081) (lf 7583703081)) (node (lf 14966972619) (lf 945844442769276954) (lf 14966972619) (lf 14966972619)) (node (lf 61579966644268) (lf 1044928579017981972) (lf 61579966644268) (lf 61579966644268))) (node (node (lf 14161240211) (lf 5756068777307456864272) (lf 14161240211) (lf 14161240211)) (node (lf 33539064487979) (lf 8855401025763917086774) (lf 33539064487979) (lf 33539064487979)) (node (lf 1098999269854716114) (lf 141303082745906) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 1117027414004367540) (lf 7305676347593705472022) (lf 1117027414004367540) (lf 1117027414004367540))) (node (node (lf 8043618171440365453450) (lf 7822257240352062128152) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 17114325167) (lf 9372081009808703979598) (lf 17114325167) (lf 17114325167)) (node (lf 67626341195851) (lf 1157562559697469558) (lf 67626341195851) (lf 67626341195851)) (node (lf 68727732084845) (lf 8707628899397204787226) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 1333122668064800809) (lf 8855401011470265925660) (lf 1333122668064800809) (lf 1333122668064800809)) (node (lf 119310502125765) (lf 91270269943828) (lf 119310502125765) (lf 119310502125765)) (node (lf 14966972575) (lf 1125977980355887118) (lf 14966972575) (lf 14966972575)) (node (lf 3473693) (lf 8560181054193896308774) (lf 3473693) (lf 3473693)))) (node (node (node (lf 13624369291) (lf 963877532305375248) (lf 8560181070686570725444) (lf 13624369291)) (node (lf 64325255864371) (lf 9372080988917983051816) (lf 64325255864371) (lf 64325255864371)) (node (lf 5436416017) (lf 882796790993436705) (lf 5436416017) (lf 5436416017)) (node (lf 17114734799) (lf 945863679390810132) (lf 17114734799) (lf 17114734799))) (node (node (lf 47282624069655) (lf 8043492064049366286352) (lf 47282624069655) (lf 47282624069655)) (node (lf 138001528610987) (lf 9150503897146556252218) (lf 138001528610987) (lf 138001528610987)) (node (lf 65426780905495) (lf 1062957275004371012) (lf 65426780905495) (lf 65426780905495)) (node (lf 140204444672183) (lf 1125982378402398230) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 52228882915343) (lf 6862900449926877265948) (lf 52228882915343) (lf 52228882915343)) (node (lf 2105535) (lf 9372081014206750490710) (lf 2105535) (lf 2105535)) (node (lf 138003676356763) (lf 675618012786769934) (lf 138003676356763) (lf 138003676356763)) (node (lf 9445872513899808129212) (lf 9224254827052323602458) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 102816082665643) (lf 6641611579735509680158) (lf 102816082665643) (lf 102816082665643)) (node (lf 49483258363979) (lf 141303082745876) (lf 49483258363979) (lf 49483258363979)) (node (lf 1810649) (lf 9224281842053018107918) (lf 1810649) (lf 1810649)) (node (lf 3375413) (lf 8707908129171172032550) (lf 3375413) (lf 3375413)))) (node (node (node (lf 25840603766799) (lf 963877533244899358) (lf 9224434994127162933316) (lf 25840603766799)) (node (lf 65424633258007) (lf 9372062976718496792620) (lf 65424633258007) (lf 65424633258007)) (node (lf 120410953392339) (lf 1062940780182470694) (lf 120410953392339) (lf 120410953392339)) (node (lf 13577380161132188991536) (lf 1126010965704917012) (lf 13577380161132188991536) (lf 13577380161132188991536))) (node (node (lf 7896026205551489900678) (lf 8043699229632225706000) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 4094009373) (lf 9150666026733141884986) (lf 4094009373) (lf 4094009373)) (node (lf 135804653068439) (lf 1098987171535028294) (lf 135804653068439) (lf 135804653068439)) (node (lf 66528305946681) (lf 7748542320551616135190) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 7010483411371519295630) (lf 9371720694350722990108) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 1613893) (lf 141302814277665) (lf 1613893) (lf 1613893)) (node (lf 8389369941) (lf 7748326143371455447054) (lf 8389369941) (lf 8389369941)) (node (lf 140204310257855) (lf 8707908122574102265882) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 12684992683) (lf 7896026205547059920926) (lf 12684992683) (lf 12684992683)) (node (lf 59929625469003) (lf 882794047717539862) (lf 59929625469003) (lf 59929625469003)) (node (lf 66528037642281) (lf 1062931982679457812) (lf 66528037642281) (lf 66528037642281)) (node (lf 3490121) (lf 9002893906963499352106) (lf 3490121) (lf 3490121))))) (node (node (node (node (lf 11208351879) (lf 3408241) (lf 9224434979833511772202) (lf 11208351879)) (node (lf 12819226795) (lf 8043708244528061857822) (lf 12819226795) (lf 12819226795)) (node (lf 43435743043599) (lf 765700457674129434) (lf 43435743043599) (lf 43435743043599)) (node (lf 1925323) (lf 909818389160312852) (lf 1925323) (lf 1925323))) (node (node (lf 1225005489071464462) (lf 1144026468625399884) (lf 1225005489071464462) (lf 1225005489071464462)) (node (lf 8120639513) (lf 9372026952319524274228) (lf 8120639513) (lf 8120639513)) (node (lf 64327672045637) (lf 1157559256062263338) (lf 64327672045637) (lf 64327672045637)) (node (lf 68177774944308) (lf 747680004871340054) (lf 68177774944308) (lf 68177774944308))) (node (node (lf 120407060603027) (lf 7822131139562495524888) (lf 120407060603027) (lf 120407060603027)) (node (lf 8523341879) (lf 9298122895628379537484) (lf 8523341879) (lf 8523341879)) (node (lf 14564384921) (lf 1157559260223012968) (lf 14564384921) (lf 14564384921)) (node (lf 140204713140467) (lf 7453232287984164061210) (lf 140204713140467) (lf 140204713140467))) (node (node (lf 29689901285415) (lf 9150422815860589019164) (lf 29689901285415) (lf 29689901285415)) (node (lf 963883583378350274) (lf 1157552657113350158) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 6376054815) (lf 7748398200965493506062) (lf 6376054815) (lf 6376054815)) (node (lf 3457297) (lf 1107976775717503014) (lf 3457297) (lf 3457297)))) (node (node (node (lf 109961364504710) (lf 3441021) (lf 1044946171204288562) (lf 109961364504710)) (node (lf 11879702673) (lf 9371765736944066543656) (lf 11879702673) (lf 11879702673)) (node (lf 122609439662223) (lf 1062938033081122842) (lf 122609439662223) (lf 122609439662223)) (node (lf 139104127639725) (lf 1125993373518610452) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 46731190542357) (lf 5829873768000938803216) (lf 46731190542357) (lf 46731190542357)) (node (lf 34638576115739) (lf 9150666024534118629430) (lf 34638576115739) (lf 34638576115739)) (node (lf 1761367) (lf 141304022384690) (lf 1761367) (lf 1761367)) (node (lf 69827109511255) (lf 8707628897198181531670) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 51129237069845) (lf 9371864807339775852568) (lf 51129237069845) (lf 51129237069845)) (node (lf 516153) (lf 9150666041026793046100) (lf 516153) (lf 516153)) (node (lf 50033349713947) (lf 765690004797292558) (lf 50033349713947) (lf 50033349713947)) (node (lf 68727732019261) (lf 909811792090644506) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 15637749927) (lf 9371927859933582409756) (lf 15637749927) (lf 15637749927)) (node (lf 14027399367) (lf 141298653020180) (lf 14027399367) (lf 14027399367)) (node (lf 778321) (lf 8560172033800502018062) (lf 778321) (lf 778321)) (node (lf 3490079) (lf 9224263840848648126502) (lf 3490079) (lf 3490079)))) (node (node (node (lf 13758603403) (lf 954870333587488792) (lf 9002920942854914785348) (lf 13758603403)) (node (lf 93091568025198314593337364) (lf 8043618180232095678508) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 16174948559) (lf 891803996489564198) (lf 16174948559) (lf 16174948559)) (node (lf 17114685615) (lf 1126007667169984532) (lf 17114685615) (lf 17114685615))) (node (node (lf 118207768879251) (lf 6862963493724590800912) (lf 118207768879251) (lf 118207768879251)) (node (lf 1126004373065261226) (lf 9371873833230728282170) (lf 1126004373065261226) (lf 1126004373065261226)) (node (lf 135804250415315) (lf 1107993271278157892) (lf 135804250415315) (lf 135804250415315)) (node (lf 140204310192311) (lf 8560172038198548529174) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 52231030431767) (lf 7822131141761518780444) (lf 52231030431767) (lf 52231030431767)) (node (lf 2105533) (lf 9298276025712291807322) (lf 2105533) (lf 2105533)) (node (lf 138003407790235) (lf 7748308128972945932302) (lf 138003407790235) (lf 138003407790235)) (node (lf 69827243728959) (lf 8707755000186771390490) (lf 69827243728959) (lf 69827243728959))) (node (node (lf 1053944579064430763) (lf 9150368773764572102686) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 120410416455883) (lf 141303753916436) (lf 120410416455883) (lf 120410416455883)) (node (lf 1777873) (lf 9076743918260092289038) (lf 1777873) (lf 1777873)) (node (lf 3359031) (lf 891806189405749290) (lf 3359031) (lf 3359031)))) (node (node (node (lf 42884040622095) (lf 954870334661230632) (lf 9224281872839343685702) (lf 42884040622095)) (node (lf 135802102669463) (lf 9297996778346138517550) (lf 135802102669463) (lf 135802102669463)) (node (lf 133605361377491) (lf 1157560355305472038) (lf 133605361377491) (lf 133605361377491)) (node (lf 16175177961) (lf 1062977062656868372) (lf 16175177961) (lf 16175177961))) (node (node (lf 10330573028833030774806) (lf 9298086833846011674640) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 12685107373) (lf 9372062984415078187066) (lf 12685107373) (lf 12685107373)) (node (lf 9076798002144061571222) (lf 1157540566511796298) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 113643749955257345633878072) (lf 9076707893861119770646) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 8191210140627843072142) (lf 6862999529118679597084) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 5704884293) (lf 141304022384673) (lf 5704884293) (lf 5704884293)) (node (lf 8389369885) (lf 9224065669270903930894) (lf 8389369885) (lf 8389369885)) (node (lf 1056893) (lf 7231889380094826070054) (lf 1056893) (lf 1056893))) (node (node (lf 15906218155) (lf 9297978755151535980574) (lf 15906218155) (lf 15906218155)) (node (lf 121509793849541) (lf 909815645481811990) (lf 121509793849541) (lf 121509793849541)) (node (lf 65978214719528) (lf 747682203089190932) (lf 65978214719528) (lf 65978214719528)) (node (lf 3457359) (lf 7748524317148222898218) (lf 3457359) (lf 3457359)))))) (node (node (node (node (node (lf 1597575) (lf 3359067) (lf 7748542331546732412970) (lf 1597575)) (node (lf 1941677) (lf 7822257243650597011486) (lf 1941677) (lf 1941677)) (node (lf 14027432133) (lf 1157554856673509398) (lf 14027432133) (lf 14027432133)) (node (lf 132506789159081) (lf 909811792090447892) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 113811198713999) (lf 981891932828155950) (lf 9224434997425697816650) (lf 113811198713999)) (node (lf 1107989974287311014) (lf 7822239241346715402292) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 8043744303020015894674) (lf 1157532867782803498) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16846332147) (lf 1126035154961088532) (lf 16846332147) (lf 16846332147))) (node (node (lf 1269787) (lf 9372026932528314974224) (lf 1269787) (lf 1269787)) (node (lf 16980091061) (lf 9371864833728054919240) (lf 16980091061) (lf 16980091061)) (node (lf 5973401673) (lf 1157560357721391178) (lf 5973401673) (lf 5973401673)) (node (lf 9445854497302812229816) (lf 9076743922658138800150) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 270353) (lf 6863008536317934354460) (lf 270353) (lf 270353)) (node (lf 116561655931074) (lf 747675606019481614) (lf 116561655931074) (lf 116561655931074)) (node (lf 14832804045) (lf 7453232281387094294542) (lf 14832804045) (lf 14832804045)) (node (lf 2105593) (lf 8707628905994274553894) (lf 2105593) (lf 2105593)))) (node (node (node (lf 10268844167) (lf 3539313) (lf 1098986069003108402) (lf 10268844167)) (node (lf 7010555477762724118670) (lf 8043744273325080887326) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 14027448523) (lf 1157532866709061658) (lf 14027448523) (lf 14027448523)) (node (lf 1941613) (lf 1107976775717404692) (lf 1941613) (lf 1941613))) (node (node (lf 1187983) (lf 1117009268907638868) (lf 1187983) (lf 1187983)) (node (lf 12416622761) (lf 9150422830154240180278) (lf 12416622761) (lf 12416622761)) (node (lf 134704738771155) (lf 141300398063666) (lf 134704738771155) (lf 134704738771155)) (node (lf 134706483601589) (lf 8560036930209727168534) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 120407194820755) (lf 9371657641756916432920) (lf 120407194820755) (lf 120407194820755)) (node (lf 12819325103) (lf 9372026965513663807564) (lf 12819325103) (lf 12819325103)) (node (lf 14564270233) (lf 1157559260491448428) (lf 14564270233) (lf 14564270233)) (node (lf 9372081034555501134042) (lf 9076545766473557393434) (lf 9372081034555501134042) (lf 9372081034555501134042))) (node (node (lf 96218610196615) (lf 8043699236229295472668) (lf 96218610196615) (lf 96218610196615)) (node (lf 48933166964805) (lf 1107974028549603342) (lf 48933166964805) (lf 48933166964805)) (node (lf 14967070927) (lf 891790796242960398) (lf 14967070927) (lf 14967070927)) (node (lf 3424537) (lf 8560172046994641551398) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1269899) (lf 3383707) (lf 1098993765584617522) (lf 1269899)) (node (lf 16174686353) (lf 9371846801737359360040) (lf 16174686353) (lf 16174686353)) (node (lf 5436465225) (lf 1157560354500165658) (lf 5436465225) (lf 5436465225)) (node (lf 1135039063399416012) (lf 127550328553492) (lf 1135039063399416012) (lf 1135039063399416012))) (node (node (lf 5704687637) (lf 7822122127965194256400) (lf 5704687637) (lf 5704687637)) (node (lf 67623924949035) (lf 9372080996614564446262) (lf 67623924949035) (lf 67623924949035)) (node (lf 65427317907539) (lf 909834887673495620) (lf 65427317907539) (lf 65427317907539)) (node (lf 69277286588470) (lf 891795194289471510) (lf 69277286588470) (lf 69277286588470))) (node (node (lf 121508719730843) (lf 9372026936926361485336) (lf 121508719730843) (lf 121508719730843)) (node (lf 466993) (lf 8855419057754612645974) (lf 466993) (lf 466993)) (node (lf 121510733439179) (lf 945833992576466958) (lf 121510733439179) (lf 121510733439179)) (node (lf 114852675792889672658288700) (lf 1125984577425653786) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1908905) (lf 9372062967922403770396) (lf 1908905) (lf 1908905)) (node (lf 14564270277) (lf 108862456250388) (lf 14564270277) (lf 14564270277)) (node (lf 1056849) (lf 7748524301755060109326) (lf 1056849) (lf 1056849)) (node (lf 3522857) (lf 9076707902657212792870) (lf 3522857) (lf 3522857)))) (node (node (node (lf 13758734493) (lf 954870333855924252) (lf 9002956971651933814852) (lf 13758734493)) (node (lf 1499191) (lf 9371873825534146887724) (lf 1499191) (lf 1499191)) (node (lf 14027399313) (lf 945847192018108454) (lf 14027399313) (lf 14027399313)) (node (lf 131957100495022) (lf 1107994367903711252) (lf 131957100495022) (lf 131957100495022))) (node (node (lf 118209782145171) (lf 7822230214356251344912) (lf 118209782145171) (lf 118209782145171)) (node (lf 1548349) (lf 9150548933142830039098) (lf 1548349) (lf 1548349)) (node (lf 135804653068499) (lf 945864784204152902) (lf 135804653068499) (lf 135804653068499)) (node (lf 1144050111280234678) (lf 7453376400973216923670) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 105014032031895) (lf 9297870667660967264284) (lf 105014032031895) (lf 105014032031895)) (node (lf 2105521) (lf 9372081028500401651824) (lf 2105521) (lf 2105521)) (node (lf 9224362949183415074970) (lf 9224047654872394416142) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 14093889002893308837950) (lf 8707773014585280905242) (lf 14093889002893308837950) (lf 14093889002893308837950))) (node (node (lf 59926672416811) (lf 7600869293167915466782) (lf 59926672416811) (lf 59926672416811)) (node (lf 8634004080183119200394) (lf 747680004065992726) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 9445732885817342951584) (lf 765694402843820052) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3440961) (lf 1107978974740758570) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 106662426919046) (lf 3375457) (lf 9076707904856236048426) (lf 106662426919046)) (node (lf 34637770743847) (lf 9150422816960100646942) (lf 34637770743847) (lf 34637770743847)) (node (lf 15906480325) (lf 1157560354231730198) (lf 15906480325) (lf 15906480325)) (node (lf 136355079848104) (lf 1098962979258581012) (lf 136355079848104) (lf 136355079848104))) (node (node (lf 6420178585566483398790) (lf 954870335869190202) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 1107989974220062870) (lf 8043618184630142189620) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1744981) (lf 1157536166317735978) (lf 1744981) (lf 1744981)) (node (lf 16846315731) (lf 7231817313704694988822) (lf 16846315731) (lf 16846315731))) (node (node (lf 50031738740763) (lf 6862891440528599253016) (lf 50031738740763) (lf 50031738740763)) (node (lf 1564735) (lf 9298239987019668127816) (lf 1564735) (lf 1564735)) (node (lf 5973385241) (lf 1157554860700041298) (lf 5973385241) (lf 5973385241)) (node (lf 69827377979483) (lf 9076861016248450646038) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 1319057) (lf 7379535384781250838556) (lf 1319057) (lf 1319057)) (node (lf 47284235075655) (lf 1157518572252381198) (lf 47284235075655) (lf 47284235075655)) (node (lf 14832738461) (lf 9002758783581515202574) (lf 14832738461) (lf 14832738461)) (node (lf 3482023) (lf 882796790993535014) (lf 3482023) (lf 3482023)))) (node (node (node (lf 13490135175) (lf 3449251) (lf 945864778902454322) (lf 13490135175)) (node (lf 3288702993) (lf 9298140884738121613342) (lf 3288702993) (lf 3288702993)) (node (lf 122609439695047) (lf 1157533966220705818) (lf 122609439695047) (lf 122609439695047)) (node (lf 68726792233005) (lf 891806189405683732) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 1712273) (lf 1144046259834699888) (lf 1712273) (lf 1712273)) (node (lf 16711622825) (lf 9150503894947532996662) (lf 16711622825) (lf 16711622825)) (node (lf 134705007206597) (lf 115459526115378) (lf 134705007206597) (lf 134705007206597)) (node (lf 139104664330421) (lf 9224119716864478986262) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 8043492070650799079562) (lf 7896026202248525037592) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 12819292319) (lf 9298140911126400680014) (lf 12819292319) (lf 12819292319)) (node (lf 67626206978075) (lf 1157562559026380908) (lf 67626206978075) (lf 67626206978075)) (node (lf 9298289549712696230074) (lf 7305676349792728727578) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 1384489) (lf 8043735265026314502172) (lf 1384489) (lf 1384489)) (node (lf 12101532535098593321030) (lf 141297310679060) (lf 12101532535098593321030) (lf 12101532535098593321030)) (node (lf 17114587351) (lf 1062927584633176078) (lf 17114587351) (lf 17114587351)) (node (lf 3375389) (lf 9224254833649393369126) (lf 3375389) (lf 3375389)))) (node (node (node (lf 11476787339) (lf 3506559) (lf 1126035154961088562) (lf 11476787339)) (node (lf 3892740147) (lf 9371927866530652176424) (lf 3892740147) (lf 3892740147)) (node (lf 7583965261) (lf 1157518573862993958) (lf 7583965261) (lf 7583965261)) (node (lf 1135039063399170220) (lf 137447141163028) (lf 1135039063399170220) (lf 1135039063399170220))) (node (node (lf 47832447000599) (lf 9371648630159615164432) (lf 47832447000599) (lf 47832447000599)) (node (lf 103916399583387) (lf 7822338323837052616762) (lf 103916399583387) (lf 103916399583387)) (node (lf 65426781003799) (lf 945863682545041476) (lf 65426781003799) (lf 65426781003799)) (node (lf 140204444672243) (lf 1062931982679687190) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 34636696870935) (lf 6420178592157042720796) (lf 34636696870935) (lf 34636696870935)) (node (lf 1564857) (lf 9298239994716249522262) (lf 1564857) (lf 1564857)) (node (lf 122610245066955) (lf 1125977980355641358) (lf 122610245066955) (lf 122610245066955)) (node (lf 139105067245789) (lf 8707745992987516633114) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 3087368235) (lf 6862963501421172195358) (lf 3087368235) (lf 3087368235)) (node (lf 8560262142083443769540) (lf 141301337702420) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1827025) (lf 7748542316153569624078) (lf 1827025) (lf 1827025)) (node (lf 3522861) (lf 9002956955159259398182) (lf 3522861) (lf 3522861)))) (node (node (node (lf 112161730035850) (lf 878304192522305566) (lf 9076843027138708570180) (lf 112161730035850)) (node (lf 65425170161715) (lf 9150666019036560490540) (lf 65425170161715) (lf 65425170161715)) (node (lf 5772050515) (lf 1044926381672955942) (lf 5772050515) (lf 5772050515)) (node (lf 62129722695761) (lf 1062960569982205972) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 7895918115861830975622) (lf 8043618164838932889616) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 8389107771) (lf 9150566947541339553850) (lf 8389107771) (lf 8389107771)) (node (lf 135804116164759) (lf 1157552660871446598) (lf 135804116164759) (lf 135804116164759)) (node (lf 66528440393785) (lf 9002902903167637831702) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 105014031999119) (lf 6862963500321660567580) (lf 105014031999119) (lf 105014031999119)) (node (lf 1630403) (lf 141300398063649) (lf 1630403) (lf 1630403)) (node (lf 8389369947) (lf 7231817309306648477710) (lf 8389369947) (lf 8389369947)) (node (lf 17114816703) (lf 8560235090792355086362) (lf 17114816703) (lf 17114816703))) (node (node (lf 1351139265865949226) (lf 9150395795362336374814) (lf 1351139265865949226) (lf 1351139265865949226)) (node (lf 59928820162635) (lf 765700457405693974) (lf 59928820162635) (lf 59928820162635)) (node (lf 16242262210) (lf 909809593067159572) (lf 16242262210) (lf 16242262210)) (node (lf 3547567) (lf 7748515309948968140842) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1368199) (lf 3490145) (lf 8707908131370195288106) (lf 1368199)) (node (lf 11879702695) (lf 9371846796239801221150) (lf 11879702695) (lf 11879702695)) (node (lf 44535523139655) (lf 747686059164614682) (lf 44535523139655) (lf 44535523139655)) (node (lf 15906726091) (lf 91262820859924) (lf 15906726091) (lf 15906726091))) (node (node (lf 7600842271574581174406) (lf 954875284275494988) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 8120639541) (lf 9150539922645040398388) (lf 8120639541) (lf 8120639541)) (node (lf 64327135158341) (lf 1062942981353209898) (lf 64327135158341) (lf 64327135158341)) (node (lf 66528305913909) (lf 9076491721079005593622) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 102815008792731) (lf 9371648634557661675544) (lf 102815008792731) (lf 102815008792731)) (node (lf 8523341883) (lf 9298113888429124780108) (lf 8523341883) (lf 8523341883)) (node (lf 14564384981) (lf 1126015366369067090) (lf 14564384981) (lf 14564384981)) (node (lf 69277555056698) (lf 747682203894595610) (lf 69277555056698) (lf 69277555056698))) (node (node (lf 1474728) (lf 7896044218846057807900) (lf 1474728) (lf 1474728)) (node (lf 5772001351) (lf 1157536164438687758) (lf 5772001351) (lf 5772001351)) (node (lf 8523604059) (lf 7231889366900686536718) (lf 8523604059) (lf 8523604059)) (node (lf 3375377) (lf 1044926379994791974) (lf 3375377) (lf 3375377)))) (node (node (node (lf 13490266257) (lf 3375485) (lf 1107994367903711282) (lf 13490266257)) (node (lf 7583703057) (lf 9372026940224896368670) (lf 7583703057) (lf 7583703057)) (node (lf 122609439694991) (lf 1157540563290570778) (lf 122609439694991) (lf 122609439694991)) (node (lf 68177036410924) (lf 1062942977795899412) (lf 68177036410924) (lf 68177036410924))) (node (node (lf 115459056910483) (lf 6346364587667236257808) (lf 115459056910483) (lf 115459056910483)) (node (lf 33539064487963) (lf 9298122883533751631926) (lf 33539064487963) (lf 33539064487963)) (node (lf 1098997070630109380) (lf 141303619682354) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 1135041812513849524) (lf 7453250300183650320406) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 8043618172539877081226) (lf 8043618169236979400728) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 17114325151) (lf 9150566961834990714964) (lf 17114325151) (lf 17114325151)) (node (lf 52232909840411) (lf 675618010907705358) (lf 52232909840411) (lf 52232909840411)) (node (lf 68727732084829) (lf 9076563780872066908186) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 11879653543) (lf 8855419025868775440412) (lf 11879653543) (lf 11879653543)) (node (lf 128106595147973) (lf 91268122460180) (lf 128106595147973) (lf 128106595147973)) (node (lf 17114587295) (lf 7305793436785970806798) (lf 17114587295) (lf 17114587295)) (node (lf 3490077) (lf 8707755006783841157158) (lf 3490077) (lf 3490077)))) (node (node (node (lf 13624500363) (lf 981891930814890000) (lf 9002902928456405270596) (lf 13624500363)) (node (lf 64325524299827) (lf 7822230229749414133804) (lf 64325524299827) (lf 64325524299827)) (node (lf 7583965201) (lf 882796797234806822) (lf 7583965201) (lf 7583965201)) (node (lf 17114734767) (lf 1044942872669356052) (lf 17114734767) (lf 17114734767))) (node (node (lf 47282624118807) (lf 9150296708473952649232) (lf 47282624118807) (lf 47282624118807)) (node (lf 138001528610971) (lf 9371864826031473524794) (lf 138001528610971) (lf 138001528610971)) (node (lf 103366625961301253300994070) (lf 1157554859760517188) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 136905775308983) (lf 7305793441184017317910) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 52231030431771) (lf 7379409283991684235292) (lf 52231030431771) (lf 52231030431771)) (node (lf 1548473) (lf 9150666044325327929434) (lf 1548473) (lf 1548473)) (node (lf 138003407855819) (lf 7231799294908138962958) (lf 138003407855819) (lf 138003407855819)) (node (lf 9445872510601273245884) (lf 7453376403172240179226) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 129205167038635) (lf 6862972508620426952734) (lf 129205167038635) (lf 129205167038635)) (node (lf 5235114059) (lf 134151224066068) (lf 5235114059) (lf 5235114059)) (node (lf 1810641) (lf 8560235084195285319694) (lf 1810641) (lf 1810641)) (node (lf 3391797) (lf 9003056034351061729318) (lf 3391797) (lf 3391797)))) (node (node (node (lf 43432789811215) (lf 981891931754414110) (lf 9224480030123436720196) (lf 43432789811215)) (node (lf 65424633159703) (lf 9372080991117006307372) (lf 65424633159703) (lf 65424633159703)) (node (lf 118211795902611) (lf 1157554857747251238) (lf 118211795902611) (lf 118211795902611)) (node (lf 13577380161132188794928) (lf 1062964968028782612) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 7896026205551422750854) (lf 9150503874056812068880) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 8389107757) (lf 9298239979323086733370) (lf 8389107757) (lf 8389107757)) (node (lf 135804116066455) (lf 1157559257941311558) (lf 135804116066455) (lf 135804116066455)) (node (lf 113643749955258445950943288) (lf 8560199059796312801302) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 8191075032088930599054) (lf 6715398554930970476572) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 46734412161093) (lf 141303082745889) (lf 46734412161093) (lf 46734412161093)) (node (lf 6241820701) (lf 8559982882616152113166) (lf 6241820701) (lf 6241820701)) (node (lf 9445881521099733975230) (lf 9003056027753991962650) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 1417387) (lf 8043600158137004769310) (lf 1417387) (lf 1417387)) (node (lf 12249124504285802504266) (lf 1157532866440626198) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 62129453998121) (lf 1098960780235292692) (lf 62129453998121) (lf 62129453998121)) (node (lf 3539273) (lf 9076680883258471776298) (lf 3539273) (lf 3539273))))) (node (node (node (node (lf 13355835527) (lf 3441009) (lf 891820483057057842) (lf 13355835527)) (node (lf 11745452175) (lf 9150512888952648220702) (lf 11745452175) (lf 11745452175)) (node (lf 52232104534031) (lf 1157518573057687578) (lf 52232104534031) (lf 52232104534031)) (node (lf 1925291) (lf 945847186716147732) (lf 1925291) (lf 1925291))) (node (node (lf 1225023081257508878) (lf 963883583041880142) (lf 1225023081257508878) (lf 1225023081257508878)) (node (lf 12416639157) (lf 9298276004821570879540) (lf 12416639157) (lf 12416639157)) (node (lf 51132995510293) (lf 1157560355573907498) (lf 51132995510293) (lf 51132995510293)) (node (lf 65978550091828) (lf 7231871356900223533078) (lf 65978550091828) (lf 65978550091828))) (node (node (lf 102814874558603) (lf 8043492068447412797464) (lf 102814874558603) (lf 102814874558603)) (node (lf 4228243487) (lf 8855419052257054507084) (lf 4228243487) (lf 4228243487)) (node (lf 14564368585) (lf 1157560359734657128) (lf 14564368585) (lf 14564368585)) (node (lf 140204713140459) (lf 7748380193164053757978) (lf 140204713140459) (lf 140204713140459))) (node (node (lf 3087335463) (lf 9297996768450533867548) (lf 3087335463) (lf 3087335463)) (node (lf 927851487757353094) (lf 1062938032275816462) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 8523604047) (lf 9002776797980024717326) (lf 8523604047) (lf 8523604047)) (node (lf 3490065) (lf 1125991174495420454) (lf 3490065) (lf 3490065)))) (node (node (node (lf 109962438246534) (lf 3473789) (lf 1098989367538040882) (lf 109962438246534)) (node (lf 16174686383) (lf 8043618178033072422952) (lf 16174686383) (lf 16174686383)) (node (lf 13893165199) (lf 1157554856941944858) (lf 13893165199) (lf 13893165199)) (node (lf 139104396091597) (lf 107756703334420) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 3556974613) (lf 6346382602065745772560) (lf 3556974613) (lf 3556974613)) (node (lf 67624193450035) (lf 9298239977124063477814) (lf 67624193450035) (lf 67624193450035)) (node (lf 65426915254355) (lf 891820483057057825) (lf 65426915254355) (lf 65426915254355)) (node (lf 69827109511223) (lf 9002776802378071228438) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 85837127663781805736280084) (lf 9298122867041077215256) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 516145) (lf 9298239993616737894484) (lf 516145) (lf 516145)) (node (lf 67626072694811) (lf 78068681179150) (lf 67626072694811) (lf 67626072694811)) (node (lf 68727329366109) (lf 945840589646479386) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1450153) (lf 9150666010240467468316) (lf 1450153) (lf 1450153)) (node (lf 14564270279) (lf 10804936724) (lf 14564270279) (lf 14564270279)) (node (lf 761945) (lf 9002893891570336563214) (lf 761945) (lf 761945)) (node (lf 3522847) (lf 7748542329347709157414) (lf 3522847) (lf 3522847)))) (node (node (node (lf 13758734475) (lf 963877532842246168) (lf 9076707919149887209540) (lf 13758734475)) (node (lf 11363716799950966136852) (lf 7527172396562072010796) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 14027448465) (lf 891803994342080550) (lf 14027448465) (lf 14027448465)) (node (lf 15772278959) (lf 909835981346619412) (lf 15772278959) (lf 15772278959))) (node (node (lf 118208171548823) (lf 7895981161854204739600) (lf 118208171548823) (lf 118208171548823)) (node (lf 1126004373065261210) (lf 8043735281518988918842) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 135804250415303) (lf 1157560357318737988) (lf 135804250415303) (lf 135804250415303)) (node (lf 1144050661371822294) (lf 8707745990788493377558) (lf 1144050661371822294) (lf 1144050661371822294))) (node (node (lf 86441664369572614550798358) (lf 7895918118056491204636) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 1515697) (lf 9372063002007264231514) (lf 1515697) (lf 1515697)) (node (lf 9224371956933029675210) (lf 8559964868217642598414) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 14093889002893577470046) (lf 9002902905366661087258) (lf 14093889002893577470046) (lf 14093889002893577470046))) (node (node (lf 1053937981860438154) (lf 9297942726354516951070) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 129207314784459) (lf 137449758998548) (lf 129207314784459) (lf 129207314784459)) (node (lf 2105561) (lf 9224317870850037137422) (lf 2105561) (lf 2105561)) (node (lf 3522871) (lf 909820588183666730) (lf 3522871) (lf 3522871)))) (node (node (node (lf 42884040736783) (lf 954870334929666092) (lf 8560235114981610897478) (lf 42884040736783)) (node (lf 105015642742935) (lf 9371783754641110941742) (lf 105015642742935) (lf 105015642742935)) (node (lf 120410953375891) (lf 1157562554328760358) (lf 120410953375891) (lf 120410953375891)) (node (lf 16175145169) (lf 1099005860212703252) (lf 16175145169) (lf 16175145169))) (node (node (lf 10330573028833030774804) (lf 9371900831738748370960) (lf 10330573028833030774804) (lf 10330573028833030774804)) (node (lf 12685107357) (lf 9372080998813587701818) (lf 12685107357) (lf 12685107357)) (node (lf 9076770979996205891734) (lf 1044946175029739594) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 136905775554793) (lf 9224281846451064619030) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1318945) (lf 7822230220953321111580) (lf 1318945) (lf 1318945)) (node (lf 46184589230149) (lf 137449759055994) (lf 46184589230149) (lf 46184589230149)) (node (lf 14832853205) (lf 6272640660667535507470) (lf 14832853205) (lf 14832853205)) (node (lf 1056889) (lf 7305676356389798494246) (lf 1056889) (lf 1056889))) (node (node (lf 1450157) (lf 9371765731446508404766) (lf 1450157) (lf 1450157)) (node (lf 13758980293) (lf 1157536164975558678) (lf 13758980293) (lf 13758980293)) (node (lf 61579698176040) (lf 765696601867108372) (lf 61579698176040) (lf 61579698176040)) (node (lf 3359063) (lf 8707755008982864412714) (lf 3359063) (lf 3359063)))))) (node (node (node (node (node (lf 1204363) (lf 3391835) (lf 8560199070791429079082) (lf 1204363)) (node (lf 1433647) (lf 7896044219945569435678) (lf 1433647) (lf 1433647)) (node (lf 15906513101) (lf 1098966829831716886) (lf 15906513101) (lf 15906513101)) (node (lf 136904835670185) (lf 945840589646282772) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 113810124955783) (lf 963877534721294388) (lf 9224471026222716846154) (lf 113810124955783)) (node (lf 1107989974287310998) (lf 7896026217641687826484) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 8929188018558074372242) (lf 891806195512819754) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16443662547) (lf 6125012669280108625942) (lf 16443662547) (lf 16443662547))) (node (node (lf 32437673631771) (lf 9372080975723843518480) (lf 32437673631771) (lf 32437673631771)) (node (lf 12684992669) (lf 9298122893429356281928) (lf 12684992669) (lf 12684992669)) (node (lf 8120901719) (lf 1126010968322555978) (lf 8120901719) (lf 8120901719)) (node (lf 9445854497302006923448) (lf 9224317875248083648534) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 1319071) (lf 7896026204447548293148) (lf 1319071) (lf 1319071)) (node (lf 116561924366530) (lf 747675612126429198) (lf 116561924366530) (lf 116561924366530)) (node (lf 16980353237) (lf 7748380186566983991310) (lf 16980353237) (lf 16980353237)) (node (lf 2105585) (lf 9002776811174164250662) (lf 2105585) (lf 2105585)))) (node (node (node (lf 11342585991) (lf 3375481) (lf 1107993268392067122) (lf 11342585991)) (node (lf 3288719405) (lf 9298122870339612098590) (lf 3288719405) (lf 3288719405)) (node (lf 114912858300559) (lf 891797393312587802) (lf 114912858300559) (lf 114912858300559)) (node (lf 68727060930637) (lf 1125991174495322132) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 14026940559) (lf 981902379597906006) (lf 14026940559) (lf 14026940559)) (node (lf 12416622745) (lf 9371783759039157452854) (lf 12416622745) (lf 12416622745)) (node (lf 121510330785989) (lf 141300532297778) (lf 121510330785989) (lf 121510330785989)) (node (lf 139104933028053) (lf 8707610882799672016918) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 120409073901723) (lf 9371720692151699734552) (lf 120409073901723) (lf 120409073901723)) (node (lf 12819325087) (lf 9298276018015710412876) (lf 12819325087) (lf 12819325087)) (node (lf 16711884953) (lf 1108015261510713452) (lf 16711884953) (lf 16711884953)) (node (lf 9372081034555501134010) (lf 9224119719063502241818) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 95668787273862) (lf 9298077833243826683932) (lf 95668787273862) (lf 95668787273862)) (node (lf 57729259987013) (lf 1125988427059118094) (lf 57729259987013) (lf 57729259987013)) (node (lf 17114587355) (lf 909805195020877838) (lf 17114587355) (lf 17114587355)) (node (lf 3473689) (lf 8707745999584586399782) (lf 3473689) (lf 3473689)))) (node (node (node (lf 1400971) (lf 3408255) (lf 1126015363751493682) (lf 1400971)) (node (lf 32439284441139) (lf 9150503887250951602216) (lf 32439284441139) (lf 32439284441139)) (node (lf 7583965263) (lf 1125988427864424474) (lf 7583965263) (lf 7583965263)) (node (lf 1135039063399415980) (lf 129749620244500) (lf 1135039063399415980) (lf 1135039063399415980))) (node (node (lf 1237015) (lf 7895909104260166680592) (lf 1237015) (lf 1237015)) (node (lf 67623924949019) (lf 7527172404258653405242) (lf 67623924949019) (lf 67623924949019)) (node (lf 52232641470487) (lf 1157536168062566468) (lf 52232641470487) (lf 52232641470487)) (node (lf 567519531733008438) (lf 909809593067388950) (lf 567519531733008438) (lf 567519531733008438))) (node (node (lf 990895282853224602) (lf 9372080980121890029592) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 1056825) (lf 9298140915524447191126) (lf 1056825) (lf 1056825)) (node (lf 138003542139091) (lf 1062927584632930318) (lf 138003542139091) (lf 138003542139091)) (node (lf 114852675792889672121417788) (lf 7305793443383040573466) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1400875) (lf 9372080982320913285148) (lf 1400875) (lf 1400875)) (node (lf 15638012101) (lf 141300532297748) (lf 15638012101) (lf 15638012101)) (node (lf 106390194915959185433296928) (lf 9002902898769591320590) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3391789) (lf 9224281855247157641254) (lf 3391789) (lf 3391789)))) (node (node (node (lf 94568470151306) (lf 981891931620196380) (lf 9076743947946906239044) (lf 94568470151306)) (node (lf 31339772796967) (lf 9371900847131911159852) (lf 31339772796967) (lf 31339772796967)) (node (lf 1728595) (lf 1157540564095877158) (lf 1728595) (lf 1728595)) (node (lf 139654084542638) (lf 1126008766681628692) (lf 139654084542638) (lf 139654084542638))) (node (node (lf 118209782210711) (lf 7896026197850478526480) (lf 118209782210711) (lf 118209782210711)) (node (lf 4094124085) (lf 9298122885732774887482) (lf 4094124085) (lf 4094124085)) (node (lf 122609976631447) (lf 1157540566243360838) (lf 122609976631447) (lf 122609976631447)) (node (lf 2039929) (lf 7748524306153106620438) (lf 2039929) (lf 2039929))) (node (node (lf 105014032031887) (lf 9371657643955939688476) (lf 105014032031887) (lf 105014032031887)) (node (lf 2105505) (lf 9372081032898448162936) (lf 2105505) (lf 2105505)) (node (lf 9224371956382669815962) (lf 6125012664882062114830) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 17114816759) (lf 9002920919765170602010) (lf 17114816759) (lf 17114816759))) (node (node (lf 59927477723179) (lf 7822230222052832739358) (lf 59927477723179) (lf 59927477723179)) (node (lf 8634058123378647646346) (lf 747686058896179222) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 1990891) (lf 82466727706644) (lf 1990891) (lf 1990891)) (node (lf 3473729) (lf 1125993373518676010) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 565269) (lf 3408225) (lf 9224281857446180896810) (lf 565269)) (node (lf 25841409253391) (lf 9297996769550045495326) (lf 25841409253391) (lf 25841409253391)) (node (lf 15906611405) (lf 1125988427595989014) (lf 15906611405) (lf 15906611405)) (node (lf 1117024664621220008) (lf 1107970178647539732) (lf 1117024664621220008) (lf 1117024664621220008))) (node (node (lf 7600770206283894702214) (lf 981891933633462330) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 3825655833) (lf 7527172400960118521908) (lf 3825655833) (lf 3825655833)) (node (lf 48933972369477) (lf 945849391041364010) (lf 48933972369477) (lf 48933972369477)) (node (lf 2007157) (lf 7453178242589612261398) (lf 2007157) (lf 2007157))) (node (node (lf 49481915793435) (lf 7822122132363240767512) (lf 49481915793435) (lf 49481915793435)) (node (lf 4228341815) (lf 9372026963314640552008) (lf 4228341815) (lf 4228341815)) (node (lf 8120901705) (lf 1098993768604794962) (lf 8120901705) (lf 8120901705)) (node (lf 69827377979451) (lf 9224434968838395494422) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 12148121769) (lf 7527109337371195686940) (lf 12148121769) (lf 12148121769)) (node (lf 47284235075655) (lf 882794047180668942) (lf 47284235075655) (lf 47284235075655)) (node (lf 16980353181) (lf 9076545759876487626766) (lf 16980353181) (lf 16980353181)) (node (lf 3514795) (lf 891803990382493734) (lf 3514795) (lf 3514795)))) (node (node (node (lf 13490266247) (lf 3473785) (lf 1044943972181000242) (lf 13490266247)) (node (lf 7583703085) (lf 9371927861033094037534) (lf 7583703085) (lf 7583703085)) (node (lf 13893198023) (lf 909815645750247450) (lf 13893198023) (lf 13893198023)) (node (lf 68177238007884) (lf 909820588183601172) (lf 68177238007884) (lf 68177238007884))) (node (node (lf 10403111059) (lf 1135043458626453624) (lf 10403111059) (lf 10403111059)) (node (lf 16711622809) (lf 9371864823832450269238) (lf 16711622809) (lf 16711622809)) (node (lf 9003002018649834406084) (lf 141301337702450) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1135043461982863572) (lf 765694403380854806) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 8043618172539944263826) (lf 9297978751853001097240) (lf 8043618172539944263826) (lf 8043618172539944263826)) (node (lf 17114325175) (lf 9371927887421373104206) (lf 17114325175) (lf 17114325175)) (node (lf 52232909905995) (lf 1157560360539963508) (lf 52232909905995) (lf 52232909905995)) (node (lf 9372076526007534436538) (lf 7453250302382673575962) (lf 9372076526007534436538) (lf 9372076526007534436538))) (node (node (lf 57727649128487) (lf 9371900838335818137628) (lf 57727649128487) (lf 57727649128487)) (node (lf 12101532535098593321028) (lf 88521021014036) (lf 12101532535098593321028) (lf 12101532535098593321028)) (node (lf 14967038111) (lf 1098956382189010958) (lf 14967038111) (lf 14967038111)) (node (lf 3391773) (lf 7453376409769309945894) (lf 3391773) (lf 3391773)))) (node (node (node (lf 13624270987) (lf 3539327) (lf 7453376426261984362564) (lf 13624270987)) (node (lf 3892756531) (lf 9298239969427482083368) (lf 3892756531) (lf 3892756531)) (node (lf 5436448785) (lf 91270270042150) (lf 5436448785) (lf 5436448785)) (node (lf 17114734827) (lf 891820483057057812) (lf 17114734827) (lf 17114734827))) (node (node (lf 47832447049751) (lf 6641539514444890226704) (lf 47832447049751) (lf 47832447049751)) (node (lf 138001394393259) (lf 8043699252721969889338) (lf 138001394393259) (lf 138001394393259)) (node (lf 65427317907527) (lf 1157540566109143108) (lf 65427317907527) (lf 65427317907527)) (node (lf 136905775538359) (lf 1098960780235522070) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 52228882915351) (lf 6641539521041959993372) (lf 52228882915351) (lf 52228882915351)) (node (lf 1564849) (lf 9372026971011221946454) (lf 1564849) (lf 1564849)) (node (lf 138003676356819) (lf 6124994650483552600078) (lf 138003676356819) (lf 138003676356819)) (node (lf 139105067245757) (lf 9002893898167406329882) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 3892674603) (lf 8043555122140730982430) (lf 3892674603) (lf 3892674603)) (node (lf 1663051) (lf 141302814277652) (lf 1663051) (lf 1663051)) (node (lf 2105567) (lf 8707773007988211138574) (lf 2105567) (lf 2105567)) (node (lf 3359023) (lf 9076743931454231822374) (lf 3359023) (lf 3359023)))) (node (node (node (lf 112161730035856) (lf 918841536971112478) (lf 9003074065242245660740) (lf 112161730035856)) (node (lf 30239992635415) (lf 9372026947921477763116) (lf 30239992635415) (lf 30239992635415)) (node (lf 6040485971) (lf 1157552658723962918) (lf 6040485971) (lf 6040485971)) (node (lf 62129722695729) (lf 1098989367538040852) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 7896026205551489900690) (lf 9297996761853464100880) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 4094074909) (lf 9298140900131284402234) (lf 4094074909) (lf 4094074909)) (node (lf 135804653068487) (lf 1062958374515998790) (lf 135804653068487) (lf 135804653068487)) (node (lf 66528440295513) (lf 9076689879462610255894) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 122606218043535) (lf 8043555121041219354652) (lf 122606218043535) (lf 122606218043535)) (node (lf 1663171) (lf 141300800765985) (lf 1663171) (lf 1663171)) (node (lf 6241869853) (lf 7305604285601620901902) (lf 6241869853) (lf 6241869853)) (node (lf 17114783967) (lf 8707809043382299934746) (lf 17114783967) (lf 17114783967))) (node (node (lf 1351139265865973805) (lf 9297969747952281223198) (lf 1351139265865973805) (lf 1351139265865973805)) (node (lf 51132458688581) (lf 1157518572789252118) (lf 51132458688581) (lf 51132458688581)) (node (lf 1908841) (lf 945838390622994452) (lf 1908841) (lf 1908841)) (node (lf 3424585) (lf 8560172049193664806954) (lf 3424585) (lf 3424585))))) (node (node (node (node (lf 1630343) (lf 3514795) (lf 9076843012845057409066) (lf 1630343)) (node (lf 11879702671) (lf 8043699237328807100446) (lf 11879702671) (lf 11879702671)) (node (lf 44535523139599) (lf 747682209196195866) (lf 44535523139599) (lf 44535523139599)) (node (lf 15906726059) (lf 882796790993436692) (lf 15906726059) (lf 15906726059))) (node (node (lf 7600842271574514024582) (lf 963882483530252364) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 3825541145) (lf 8855419039062914973748) (lf 3825541145) (lf 3825541145)) (node (lf 46734814781461) (lf 1157554858015686698) (lf 46734814781461) (lf 46734814781461)) (node (lf 68727329169461) (lf 9224065673668950442006) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 120407194837147) (lf 6420178589958019465240) (lf 120407194837147) (lf 120407194837147)) (node (lf 4228309039) (lf 9371900864724097204300) (lf 4228309039) (lf 4228309039)) (node (lf 14564384969) (lf 1157562557281550418) (lf 14564384969) (lf 14564384969)) (node (lf 68177976049722) (lf 7231871359099246788634) (lf 68177976049722) (lf 68177976049722))) (node (node (lf 1474732) (lf 8043618171436002656284) (lf 1474732) (lf 1474732)) (node (lf 118211393167559) (lf 945833992576573454) (lf 118211393167559) (lf 118211393167559)) (node (lf 6376087583) (lf 7305676343195658960910) (lf 6376087583) (lf 6376087583)) (node (lf 3408145) (lf 1062940778772709414) (lf 3408145) (lf 3408145)))) (node (node (node (lf 13490266265) (lf 3391869) (lf 1126008766681628722) (lf 13490266265)) (node (lf 11879702701) (lf 9298275992726942973982) (lf 11879702701) (lf 11879702701)) (node (lf 13893197967) (lf 1044923634571608090) (lf 13893197967) (lf 13893197967)) (node (lf 132507057873101) (lf 1098971775351734292) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 1946361877) (lf 7526956208386795044880) (lf 1946361877) (lf 1946361877)) (node (lf 67624059232283) (lf 9371909859828724056118) (lf 67624059232283) (lf 67624059232283)) (node (lf 1098999269653364932) (lf 141303753916466) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 1135043461982617780) (lf 7748398205363540017174) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 1286173) (lf 9150503878454858579992) (lf 1286173) (lf 1286173)) (node (lf 9371806279240076607646) (lf 9298140914424935563348) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 67626341195803) (lf 693632409685622798) (lf 67626341195803) (lf 67626341195803)) (node (lf 68727732084797) (lf 882790193923768346) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 12416524455) (lf 9150566931048665137180) (lf 12416524455) (lf 12416524455)) (node (lf 13490512069) (lf 141298384551956) (lf 13490512069) (lf 13490512069)) (node (lf 778333) (lf 7453367389375915655182) (lf 778333) (lf 778333)) (node (lf 3359007) (lf 9002902911963730853926) (lf 3359007) (lf 3359007)))) (node (node (node (lf 11611021451) (lf 878297595049787416) (lf 9224263857341322543172) (lf 11611021451)) (node (lf 64324987412501) (lf 9150404810258172526636) (lf 64324987412501) (lf 64324987412501)) (node (lf 14027448525) (lf 882796795087323174) (lf 14027448525) (lf 14027448525)) (node (lf 16174932143) (lf 1062957271447273492) (lf 16174932143) (lf 16174932143))) (node (node (lf 87421443301523) (lf 9297870661063897497616) (lf 87421443301523) (lf 87421443301523)) (node (lf 138001260044443) (lf 8043708259921224646714) (lf 138001260044443) (lf 138001260044443)) (node (lf 103367511432038939215151126) (lf 1098986072023400516) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 140204310421719) (lf 7453367393773962166294) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 34636696838159) (lf 7526983236581629083676) (lf 34636696838159) (lf 34636696838159)) (node (lf 1548465) (lf 9298239996915272777818) (lf 1548465) (lf 1548465)) (node (lf 120410684874907) (lf 7305586271203111387150) (lf 120410684874907) (lf 120410684874907)) (node (lf 2089087) (lf 7748524308352129875994) (lf 2089087) (lf 2089087))) (node (node (lf 102816082649227) (lf 8043564129339985739806) (lf 102816082649227) (lf 102816082649227)) (node (lf 6040420427) (lf 141303619682324) (lf 6040420427) (lf 6040420427)) (node (lf 2105565) (lf 8707809036785230168078) (lf 2105565) (lf 2105565)) (node (lf 3424565) (lf 9003074048749571244070) (lf 3424565) (lf 3424565)))) (node (node (node (lf 43433863553039) (lf 1080971123556745246) (lf 7748542346939895201862) (lf 43433863553039)) (node (lf 93696104730989123407855638) (lf 9371765740242601426990) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 133605361361107) (lf 1157559255793827878) (lf 133605361361107) (lf 133605361361107)) (node (lf 13577380161131920359472) (lf 1108000964973576212) (lf 13577380161131920359472) (lf 13577380161131920359472))) (node (node (lf 1253401) (lf 9298077826646756917264) (lf 1253401) (lf 1253401)) (node (lf 8389107741) (lf 9372026955618059157562) (lf 8389107741) (lf 8389107741)) (node (lf 9076798002144061571270) (lf 1157560357452955718) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 113643749955258445950812216) (lf 8707773012386257649686) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 8191210140627843104918) (lf 6862972507520915324956) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 5167980613) (lf 134151224172660) (lf 5167980613) (lf 5167980613)) (node (lf 8389369933) (lf 9002704740385986658318) (lf 8389369933) (lf 8389369933)) (node (lf 2105473) (lf 9224434971037418749978) (lf 2105473) (lf 2105473))) (node (node (lf 15906218155) (lf 8855256897381701435422) (lf 15906218155) (lf 15906218155)) (node (lf 12249124504285802504260) (lf 891801246972297238) (lf 12249124504285802504260) (lf 12249124504285802504260)) (node (lf 66527500509225) (lf 1107967979624251412) (lf 66527500509225) (lf 66527500509225)) (node (lf 3391821) (lf 9224254835848416624682) (lf 3391821) (lf 3391821))))) (node (node (node (node (lf 11208417415) (lf 3457393) (lf 909834881834975282) (lf 11208417415)) (node (lf 12819226791) (lf 9298086841542593069086) (lf 12819226791) (lf 12819226791)) (node (lf 52232104501263) (lf 88521021210650) (lf 52232104501263) (lf 52232104501263)) (node (lf 16846250187) (lf 1044926379994693652) (lf 16846250187) (lf 16846250187))) (node (node (lf 10035389090458612408334) (lf 981897981551394894) (lf 10035389090458612408334) (lf 10035389090458612408334)) (node (lf 12416639145) (lf 9372080995515052818484) (lf 12416639145) (lf 12416639145)) (node (lf 64327672045589) (lf 1125993376136511530) (lf 64327672045589) (lf 64327672045589)) (node (lf 68177573347380) (lf 7305658333195195957270) (lf 68177573347380) (lf 68177573347380))) (node (node (lf 120407060603019) (lf 8855148807692109463576) (lf 120407060603019) (lf 120407060603019)) (node (lf 8523341871) (lf 9150566957436944203852) (lf 8523341871) (lf 8523341871)) (node (lf 16711885013) (lf 1126027460996972648) (lf 16711885013) (lf 16711885013)) (node (lf 140204578857147) (lf 8560036932408750424090) (lf 140204578857147) (lf 140204578857147))) (node (node (lf 3624206375) (lf 9371783744745506291740) (lf 3624206375) (lf 3624206375)) (node (lf 963880284776317062) (lf 1157554856136638478) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 6375989279) (lf 9076563774274997141518) (lf 6375989279) (lf 6375989279)) (node (lf 3522833) (lf 7305793449980110340134) (lf 3522833) (lf 3522833)))) (node (node (node (lf 109962438312070) (lf 3506557) (lf 1107996566926999602) (lf 109962438312070)) (node (lf 11879686313) (lf 9297996775047603634216) (lf 11879686313) (lf 11879686313)) (node (lf 14966972559) (lf 1098966830100152346) (lf 14966972559) (lf 14966972559)) (node (lf 139104396091565) (lf 108856349179924) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 46732801155093) (lf 6715317483540607893520) (lf 46732801155093) (lf 46732801155093)) (node (lf 34638576050203) (lf 9372026953419035902006) (lf 34638576050203) (lf 34638576050203)) (node (lf 48934106587159) (lf 891820489163980868) (lf 48934106587159) (lf 48934106587159)) (node (lf 66528440148023) (lf 9076563778673043652630) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 10478164998020239958042) (lf 9371927857734559154200) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 1056831) (lf 9372026969911710318676) (lf 1056831) (lf 1056831)) (node (lf 67626072629275) (lf 882783596853755918) (lf 67626072629275) (lf 67626072629275)) (node (lf 68727329366077) (lf 1044919782925025306) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 15637815465) (lf 9298239962830412316700) (lf 15637815465) (lf 15637815465)) (node (lf 15638012103) (lf 17247387668) (lf 15638012103) (lf 15638012103)) (node (lf 761937) (lf 9076680867865308987406) (lf 761937) (lf 761937)) (node (lf 3424553) (lf 8560199068592405823526) (lf 3424553) (lf 3424553)))) (node (node (node (lf 11611119761) (lf 981891931351760920) (lf 9224281871739832057924) (lf 11611119761)) (node (lf 16443187381) (lf 9371846803936382615596) (lf 16443187381) (lf 16443187381)) (node (lf 14027432137) (lf 1157533967026012198) (lf 14027432137) (lf 14027432137)) (node (lf 17114456239) (lf 945864778902454292) (lf 17114456239) (lf 17114456239))) (node (node (lf 118209782161559) (lf 8043555114444149587984) (lf 118209782161559) (lf 118209782161559)) (node (lf 9224227824150619963546) (lf 8855392020763685584954) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 119311441649815) (lf 1157562556342026308) (lf 119311441649815) (lf 119311441649815)) (node (lf 1144050661371822262) (lf 9002893895968383074326) (lf 1144050661371822262) (lf 1144050661371822262))) (node (node (lf 86441664369572614550798350) (lf 8043492070646436053020) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 1515681) (lf 9372081016405773746266) (lf 1515681) (lf 1515681)) (node (lf 8191345281055680184474) (lf 8707538820807587446798) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 14093889002893577470014) (lf 9076689881661633511450) (lf 14093889002893577470014) (lf 14093889002893577470014))) (node (node (lf 1053944578930204810) (lf 6715425577628246376478) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 129207314800843) (lf 141304022384660) (lf 129207314800843) (lf 129207314800843)) (node (lf 1777825) (lf 9224470993237368012814) (lf 1777825) (lf 1777825)) (node (lf 3359035) (lf 945849385739501610) (lf 3359035) (lf 3359035)))) (node (node (node (lf 96216999387271) (lf 878301994572759086) (lf 9002956972751445442630) (lf 96216999387271)) (node (lf 135802505322647) (lf 9371864819434403758126) (lf 135802505322647) (lf 135802505322647)) (node (lf 133605092909203) (lf 93469293297706) (lf 133605092909203) (lf 133605092909203)) (node (lf 16174948529) (lf 1126027458379579412) (lf 16174948529) (lf 16174948529))) (node (node (lf 12416393367) (lf 8043744265628499492880) (lf 12416393367) (lf 12416393367)) (node (lf 16980091067) (lf 8855355999663247949896) (lf 16980091067) (lf 16980091067)) (node (lf 9076798002144061472918) (lf 1157552661139882058) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 136905775554777) (lf 8560235088593331830806) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 270367) (lf 8043591149838238384156) (lf 270367) (lf 270367)) (node (lf 117111747322053) (lf 88520215658510) (lf 117111747322053) (lf 117111747322053)) (node (lf 14832853197) (lf 747675606824828942) (lf 14832853197) (lf 14832853197)) (node (lf 1056881) (lf 7453250308979743342630) (lf 1056881) (lf 1056881))) (node (node (lf 15906250925) (lf 7379535385880762466334) (lf 15906250925) (lf 15906250925)) (node (lf 130306960629963) (lf 1157540563022135318) (lf 130306960629963) (lf 130306960629963)) (node (lf 65977744687144) (lf 84665750994964) (lf 65977744687144) (lf 65977744687144)) (node (lf 3408215) (lf 9002902914162754109482) (lf 3408215) (lf 3408215)))))))
set_option maxRecDepth 524288 in
private def p36558 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x346a862c7870f06184432387810f0a2b0c562888b06b60d4c8cf85ed0d1a063c5448693218a46ac8d650c58c2243128d8c18f1511467e34391b494ef18443c0878515861e1c55f87830be628ec8d88a770d0e46d43234a778f021e145618783158a1e1c55f85f314761844323818f15121a4c8d885f1155200bc86281b918ee29dc8cf91ab154d46c63c386110f0646c43238645081a1e043c38abf0f0a2b0c2f98a3b031e46ca8dbc7910f5546ce3c0878515861e0c5628a890d2634442ee85d7095e3364558849717ad46c63c386110f06191c8d991b0a36b1e143c1818f0d6146c62ee85d709621e043c28ac30f0e2afc2f98a3b0f0646c28d9c7870f06184432286470f022afc3c28ac30be22aa42f98a3b06fe46c60c786b6a35f2f6c3748bcea35b0b6c55351ab9a62326c1628cb4a353441c41451a78bba0d9c1b08013020529de3c0888b18ee469453b80b3001929de63b878106ca0d4c028804b19362e8c112820f14ed46961ad8353194a0b728cfc68d233d2c7e3c38785163e189c5aa51a3809604d28b4c7870f0a1e048b48660a3430b1456e519f8f061e043928559194946761b2835300460074112519b858a32ca8ccc26f0341465e1b28353003e0064112519589d60e828c9c0b3009600328c8c1e30399463e301870892e3463c17682e912e1463e4b682f5133946363be85070b22171a1d0c36d074145562e7878122a9462e1a985cf02f1462608e81190019461e022806aa30b0c0c8c1c189028d46062e38761227a20328bfc30322fb062408d8146a2ef06248bb517b86e213e28bbc58322ed457e14a877d05ce1c4c8af42fd83120bf41918368a2970cac8a551798d0a17b28bbc5a50bc904c628e84b2825f04c4003812ea2b30dac22c85a522e245642f283db0a3a0e1a340c78708c61a028bac5cf0ba20da28b9c7870d0145c62be857f070d45be1ed8440a2db1874331516b8fc60d228b4c5e70db9459e107819ca2b311648ac85e4a2cb08041b45163831e019a8b0c36b0709457e3b0913fa27e0d228aec1430bc9456e2668273125945661d98440a2af0db41cc800ca2ab110430d8662a2a709bc7125151808a019a8a7c6890db945363c88818a297068c14151498f1620aa8a3c5c70f5e20e4407514590721f1a40ac78f102a171a8a1c5c7101a1e4c4218764a283172c22047f9902e1fe289fc7e1227b2114421513b87b6157a89cc8390fa944de2918706a26b0b1c7ec51338c26192a898c6070e1144be30f8410a25b0dfc25747d7828209743d8882d0fad44ae34485eca25318842f6512785f2065a0b9c18702e5449630985eca247106c1c8512186d6443263fcbb3176e0da2626cc8118fe0da2625cc4b189a0da288fc32305b14476011800ca2372ee45dd8368a233061c1938172a22f0dac2f651158c4617b2889c61d0bd944461b7862307d1131e26384bf0b8d443e30d85ec8fbf21143ef510d8c3217b2885c7670dc91d963bc8764a2131dec2bd834902821f8c883c8390f5d44163bf867722070d2440f88210fcd44062e38805108a203287fc04703ea019a3fec8450ff943f610781cca17b1a2c85e50fb841e074287cc011011d439e20983d8a1871e1c3c290e6994b18640cc87870f0a1e0c3c085d70b9e329434487250e4e42f433086dd0dbe0ac42af841309760994217824f072a329a652c6190f0e1e046528660a177106c1ec4ca5994a18643c18781082642ec3958725056217ac342868d218642d46898c4519ee10bc68290f78a760f6287ac24d04a2065a861d0f1216a17742eb8d1d07220e8c1d390c319b943ce867819ca1e31e1c3c290eb8c1243a61d18390a177104c652819906a60d8414287870f0a14a4874836f0aaa10bc1ed90bb21d60e441d190ef0c123472877c3a3074e0e0c66e50ed8d0a1aba875c2710f0e1e140cf8395072206b426483a321ba183c68550bb8c32339c67b8271216a1e0c3c082b10e4e1a1485d8cf4a1d318642eb85cf21ca157a86ec7870f0a17d42fb8aba994b18643c187810bae173c65b8ca50d0a1c9487190dd0abe0dc42f650dd8826155421790dd195d439e2fa85f71695329630c8ca5195e43961b890df8d1a17b2652ccb70c321e0c3c090e321be1c942f58ca4a1bf119c2eb85cf21be157a871c61921c31e1c3c08660a1bf104c21790dd994e436e2648394994b18643c387830f020d6c1a9872b05b21984331841303ae329486d90d907b232a286dc3fd07cd329665a8cb7194a1254237846d21b212ec26484cd00aa0f9c6538bf107d600841be83a3073d4366654853b1841435e2598ab0a1ab125423750d386de0ff41c350d186c20d6c13150c58f0e1e0c86250cf835a064a866c4bb08e1432e33685f8a193004c00650c78d260932862c1f70c8d430e2598384a1830ed430450bb8f0a1e0c12590bb08dd42fe161824ea17b1e143c0836106a61b7436f84ed050542ee34a8697158142e605f8bd6a16f09bc60650b584e2093a859c257049942c60528011215f010c04850ad87d60f5a854c043215142ae1f883d6a153007400650a78f0a1e0427486dca14b010c851c0a5012142860d6819aa13f09d40cf509d8032003284dc5e92133010c84bc01100194256021800ca12713ac2455091814a00ea847c7870f020864331508d88a208cc2fa8676a11717842ee83970799) (ReplayFast.packedGroup 6 0x1ac435b868709611f561178629103502663c0878316561e1c592803511f2061411a845501461e5c3c487c701322a440c78a630c52207204cc781006e24ec01a88f90f0a2ca43c18b2b0d26026212cc1810fad045e022814681331e143c08b29052a1e0c59582f10f0e2c9411a81850132226c3bb85d706ce0d841ad83530a26423c05c89a9028e011403581f50fc61e243ea883704b2045c1a487e50f1620ac37b86b9005e46240068ad5015e091c14385c0822f1e043c18b2b0eee29fc50c8115022e2b5459082bd0ada1d1253fc78111360d841a98313063a0c6456a8a7f0b8246240d2919705051f8e3c2878116520a543c18b2b05e21e1c5928235030a226c3bb87e3069200bc8c4800d15aa044c1898a18a11f1e143c08b290a260a543c18b2b05e21e1c5928455046a06143bb85cf06ce0d4c12e87d50f121e5c3d187e3013e03e41a48071018e055c0bd8a18962f18748474ac38f0e1e143054abf8f0e1e140dd860a955f141c37d4aa98d0e342c3c0889b179e1a941c38b17092e3342553c7870f0a1e0c35885e70c892a263d788390f4529de3c6881e94b300340c78057007928ee3c38785233d27f60e2860e93171bec1d7882f130720843f84931840a191a474c0bf0176260a445c027001919ce44583ae8b831e043c38abf0ce62aa42288785158617c43c18ac50b8229643148777045e206e33c881b0f121f1c40ec2f503dd17063c08787157e1e145618673155217c42e08783158a27f43498a89103a2abc3138d190f0e1e148d8488b86e612e240ec7810f0a2b0c44589310536060c3398aa90a1e1e1c55f845100ca018c4c588e9046a20743cb87990f361e243c5878d0f5e1e943f3881314ee03ea4fec781111627f4498488b8f021e1c55f8783158a28ec2e091ad1a4a189c55791c3154e222c2ee85d706ce0d842598103234e472605891caa3871e043c38abf0f0a2b0c3398aa90be217043c18ac514b218a468c91b5838a064a51dc7870f0a19cc3048a3aa363063c30749fd8f021e1c55f8785158619cc55485f10a1e11443bb829b0df620ac3c589fd03061e644c5805f11d208d405149fd8f021e1c55f8785158619cc55485f10a1e1e0c5628777236a27f431388e900c62aba51dc68f0f021e1c55f8785158619cc55485f10a1e17043c18ac51a3218a43138a59155e018c03288e9131628ec4fe4ab1815e4322553c7810ce6222c1c28781156219cc8e285c10f021e0c5628787157e19cc55491c3155e1e1456185f11a3218a452c806300ca23a44c58aa714770a6414a91b1147547163c387850c11470e313837519a94706057800ca1af0dfc25c49fd8f061e0456282f70af61e1c55f8455046a06143c28ac30eee0d9c4fe4aa78f061e0456282f70af61e1c55f8455046a06143c28ac30eee0d9c348850b13fb1bec414882b0f121e2c3d78799102204fc04f85c7020a054c038918b13f919ce3c08787157e1e1456186730be628ec3c18ac50eee471401b8035126223a40c18455154e2abc31380a30f3a1e3c4118674954f1e043c38abf0f0a2b0c33985f3147600d44748037126200bc8e491c5154d2ade029800c954f1e043c38abf08aa1e145618513030617043c18ac511161ddc2eb836706b6028c3cb87990f361e243c5878d0f5e1f1c41b87a50fce204c07d8a771316019402d814714b2003405981190c520bd40f590d719662a9c162874294ef031c3c18781158a1ddc2e7836706a615ec17b85c7027e0d240ad810502ee27f2339c5c10f021e145618787157e1e0c562888b0bc217742eb836706c219cc314862714b22abc8e68a7723861044024806300ca23a44c58185046a15ec17b881d0f2e1e243d7813f238212c42838513156e24c423a90c9020547363c0878523922b0a8e5c05d0019471e0c7860a94ef1e043c28ac31562142c3c18ac50d221ddc37d882b0f161e643c38abf0ce6189c557862914b2471440ec06311d2061453b46738f021e145618787157e1e0c5628777238a19cc40e878b105647248e38ab10d22142c37d51c78f021e1456191c90f0e2afc8e28673103a1e2c3df91c70a2624c401b81b31475472614c829b147600dc49851c78b8234641e387810f0e2afc8e28673103a1e2c415878515861ddc2ee85d70df61a3c25c46738f021e1c55f87770ce547161198235147600d447451c38b821e043c38abf0f062b141bf8aaf0c4e0f1c68c51c1820a1e043c28ac30f0e2afc3c18ac50eee17742eb836706b612e40a3868f13161bec8da882b0c52189c3c58a59155e1e6403188e9237f08d453bc4550145170630887810f0a2b0c3c387830bba175c32285c114ee142c2878ab115520dfc25851bd8a7e33ea8ddc23508aa19e28dcc2f10e9129de2e087870f06184432286470f02435c53b8065131529de53b86250f021e145618787157e1e0c56287770af60bdc3a491b5106e0d1414c829b0f1228ec498881b0cf200dc2288aa8a1af1e043c28ac30f062b142ee85d70d1e1a4486b51b585ee15ec37d8749235720a4862c839106d17068d687810f0e2afc8628a3b04661e14561829914ee18943bb91ab0df6170433c91b3903a1e2c3df81b2a35b1e0c3c0878515862b141b0835b0d1e1a4c1318a88a3571e043c38abf04661e0c30886450c8e29dc312877710561e2c40e867908aa018c474519f8c12)) (q (ReplayFast.packedGroup 6 0x7a62eb836706b6044c0a341af818e045c0cc87810f0a1e1c5b180d9128a0a6c289878316ca1ddc2eb836706b60d4c0d781470d1e270437b857b05ee209c41487930f121f6c41b82790e8a0c3c38582dd15ed045e03f87870f0222b43c28b63022e07a400680af03da28d407080e30b822d3c37186bf188a31ec65b8ca5234a34cc1638af683db1e043c3811701b22514063878516c60a6c289818303da1e243d180fa83db1e0c3c0878716ca0d6c08b807f115a07a400680af0bae0d9c0a389c105ee15ec06c8945035e1a3c05881830eee173c3d78837027e1d14084870b0ac22d620f4c7870f061e041b3836506a6011c021804505ea08948c58a81146a01cc482805900ae02643268a19192e07b463a41af8f061e043c38b650f0a2d8c2ee85d706ce0d841ad80b1015e098c259814715362cfc474869317ad045e03f87810f0e03644a288ad06c20d6c0d781e905ea003444d82630f0e1e143c187810bba173c1b08353022e0a0c35785c1019a2d3c23a8b0509f5226e3c387850f061e0454d89a90f061e043c38b650f0a2d8c349889a93531ac408bc7870f0217742e7836106a61a0c343828b09f6045a3e3c0cd169d0ea659f89a915350bd63c187810f0e2d942eb85cf06b60d4c0238043008a01245c48ca505be158c5d48af70e222d620f4c1af0f021e1c06c89450b9e0d9c1b0835300e205ec8ee8a34835f294452281af00fe0ea430e87870f0219842098b81040e1e145b180d9128a0a6c289818301f61e8c3c487c7038e1e1c3c0878316ca07d453782f503d208b403d4a5180fe06bc1d4878f8f0e1e048b6478b887a199a1d4cbeb17de07b45c087810f0e22b421e839d0cc2184430d83b717fa30142f085d717ea10441f8809883db1e1c3c0836506a601c41078225150106be5f587870f020d941a98a45170206bc11291e717dd06be3c087850f0e2d8c06c89450536144c0c1878316ca1ddc1b0835b01f61ea43c78831035e17bc8ef86fa835f1e043c2878716c603644a2829b0a26060c07d87a50f1620443d187890f8e1ebc2e7835306ce29140bd8a3517022fe45f58c01038e1e043c2878716c603644a2851303061e0c5b2877703ea29bc17a81e903da08b40d78a19120a294404c803500c22c3c4e083a90af604fc0a985c6948b2fac522820700fe03640528039166306b40ce4a458f021e1c54080710f021e143c38b6301b2251414d85130306029407d89050f4a08a43c58799013501fe3c0878701b225145988a4500fe02043334a458f021e143c38b630b9e0d9c1b0835300260054014802702f629143078a3523ba30028f3c20f15012cc63c38781002a0d941a98011120a2cc40178b0f08a6479c112801722a9479e3c0878701b225140c1878316ca071c0fa8a6f05ea08b40f480a30f8e20e43cb51558f0e1e042f091550ccd478e33391e18f0e1e041b28353034a089430e866096631e043c3890514a208c406c89450f0a2d8c14d85130306173c1b3836106a600440098017002a01040bd8a351662028c3cc878b0f4a03ec8eec0c905061702598c7810f0e1e142f085dd0b9e113c2248099166211041fe860b07991f760c180fd01460a463d2882d0f31045e5a780cd0b8103668d391db022e031c3c387810f062d943c28b630eee035c8ee80db01b202bc51a89c1169e170437185070d7e0a4418c8c45196e041c8638af70dee469441982790f221f7208bd1db018e1e1c3c088ad06ce0d6c1a9800d008e010c0228049022e462c4e08a3523c2479c2e080df169e166c8f187830f021e1c5b282f70af606043bb835b06a604fc3d687b50f261e3c3db883f02ba1d14189870b05be2bda8f3c7830f021e1c5b282f70af606043bb85d70b9e0c648f3813f0f5a1ed43c9878f0f6e20fc0ae87450b2e1c2c2b18b58a3cf1e043c3835b06a6478a8f2c8450fb5478e08382d915ed47863c087870f062d943c28b6306c20d6c8efc68f0d26098c54d51dd8bae0d9c1ad91db015e051a08bc5d706ce0d6c08b51db86ce0d842ee8102a3b306040848597228f451c09f51d7902e1ea28eac7870f02088433151d385ee05028e8c7870f0211342218b30a3731a4c8dc489b996a31dc1b0835311363022548c78f03061ea407e489b8506226a522c7870f0229142f88a90948b1e1c3c08a45161d473e8d6880ca39b171c8e1c7a5105a20423c6c78d0f3546c63c8880aa35b21143db519f81fa2a240a050b984ca1b2a85bc2c7049d423e0dc819496531e143c086830dba2c9625d846c96433014659836106a60a1c69482730b812c163c287810dbd2b56022918a9553015c0064a6399e234342648d2894331e1c3c187811432298c5b24a918bee294253fccdd07e23412522c5f3148929d63c287830f022d9c35f8b5294c718ac53a4a198f0e1e0450c4a49996e42dc63d4a198c4e18b453749a98d2642e249dc2810dc523e61e38382913709bc2e0481d8f221e7a3eac14b1735026604c819301321e143c3860b0f0a1e045948787164a026452485f303ea1f546588c930f020d6c1a98d2105b60b1456a47d58f0a1e045948787164a026452485f3103a1f54554889b2219207686887d490371c9c3f1c2b1039d1f560ca80998f02226c3c28b290f062cac3c38b250eee026458284510be21f54531818f15220e0c349919f0faf1e143c185dd0bae) (q (ReplayFast.packedGroup 6 0x1a0c14d85130dee1abc41384b1108a0dcc3db87a502ba2c4c06583b71159131e1b387830f021e145b380570b9e0d841a991a7128e0054009801102f628e42638b130be2300406482831589131e00980170f061e043c28b6700ae17842ee85cf079a00bc41b8a5309f217cc50c42bb8f061e043c28b670576469c4a3829b000600044e3868f00ae1ddc1b385cf06a6005c009801102f628e42638b130be21e945e78c0117360dcc05d80cb02961bd45a18b53187211cc09644c78bc2177426383cc857713443c0878305762a7c4e381810d1e1e145b388b100ae1ddc1b083530fae0a6c28987d50be217cc5898a53006a241c11a845501461e543ce879b108a205c41087cf10621e9c37b80fb0d72031c4c5800d03da28e406580c916a62b14845828b03462ccc0cc8a8300ea0c74108498b800e458a3eac7830f021e145b387d70a260a6c26889c703021a3c458877706ce173c1a98bcf0dea1bec05d88311686205c3d480fb018e1f5400680b308f205dc61c8b5f021228e23eac7830f0207b4022804314721f5461c47d789a21e0c3c089c703021a3c3c28b6700ae1ddc1b385e10bba0d844a381030fae0f340198037120e294c11a84550be60a6405186f50f3a13ac40b8b5310622aba3ebc7810f0613443c28b6700ae2c4c2f88715979e003c66846f58f061e042ee85d7096228d45a144d18f021e0c4e381810d1e1e145b380570eee0dcc2688b1308a217c428787a5075e0d1414c829b0fde294c4a3882d00621e64051890689a31e043c189c7098f1e0c3c0878516ce131c14c829b14a600dc4a344c7876e20dc34787830f021e145b380570eee17742e786f5128e144c26385f314a600d4483823508aa1f5c37b86b909ee2d4c2688b2b06fe2d0c05d8bcd0e2a2f1a268c1810af2028c3cf879b0fda208440c87a70b8e134407d47d780ae115411a81810fad131e3c187810f0a2d9c37a89470a260edc41b81810d1e015c3bb85dd0b9e2f3c68586fb017620ac4188b43105a205c1bf88110f522cac07d844d0af2031c26388ad89f22d4a37ac3b7106e060434787830f021e145b380570eee00cc01b890714a608d422a85f31a1633b438a86f50faf20ac416879901451c563c187810bba173c35c84c909ee2d4a15dc7830f02271c347878516ce015c3bb8251052a1f5c1b982bb128e1e9438a8b128f4b11442f8850f13151c5601b819485771e143c182510d621a0c34287d7106e1adc177878116ce0a540c080570eee144c05c8bcf177e2f7c2f88b1306fe2cac5538579115a2f4c063866f01f21ea43d28817105a1fa43d88349027a0aec38a4a35979e334424b8d0a943333b46858c0109962d4a4e0c7830f021e145b385dd0b9e0d841a984fb050e2d4c2e086bf019e30324a2c57b23a625143a449a986da0edc1c1499f8d062ca424686ae928b20fc3dac8170f6923a634185ec915b015c3c187810bba173c1b3836106a613ec5908103050e189c2e08a7516a6251c0668c0c87530ea44dd899f021a259a414c0e300190ea61d48a1102122bc23e0c36d01621a1c84947938f261f0416382c919011f0665082c319751ebe10386668f231e443de4793983a31241628c208f13440c33c464d80ae1e143c08afb0be629021d4c10b020e28ba070c2c9039d03661db803a80ff0bdc2bd874523561bda02bc7830f021e1c5b2878516c603644a281830a260a6c02b8a9b075219341d487810f0e038451a807f01b225140c188ad0bae0d9c1ad8147020a01148c48789001a2bdc41a811b06261e4c5ac87b70b2e05723c4c7830f021e1c5b2878516c6015c54d869305e201fc4568777008a46240068af702362d642b687110e890ea63c187810f0e2d943c28b6300ae2a6c34980e1146a01fc06c89450536144c456877706c20d4c06380cb01922d3c2e082870d721b6437b88290f121ebc44d89c10f82011400680b30d620ea244dc1830af602e48e947c18bae0d9c1ad8146836346bc5eb40578f0e1e1444d860b00ad045e0d887a710421f0202bc057113601fc06c803921a220dc44d87810f0e22b40c9805f00c6270404c83870d4a1e0c3c0878716ca0bdc2bd80e1146a045c03f878516c603644a28513115a1ddc2eb85cf034e17b430d86190cba15748e891d916b1015e44d88e90f021e1c08b807f0f0a2d8c06c89450536144c3c18b65115a17842ee85d7079a00e40d390d10326015c02f800d138215ec17b890501762cfc35284b10bda11d432e83a0920b060c8cf48e980fe036401f489b8372045a41bc7850f0612a43f2c6870d5d1f6e05787c7808a0032072c0e500191e8e1a480fb0fca06be41687a481c307b403f87870f0222b41b08353035e1e8c14380e100191e8e0f6807f0f021e1c456800d0f021e1c1a985cf06ce06bc08b828102ee041435c878516c603644a2829b0a26060c3c18b650eee07a405989c1075215ec17b868f027e46a437b41af8f021e1c06c89450f0a06bc36f86830d160ea63c187810f0e2d943c28b630bba175c1b0835b04c612cc1d441af8b8207b403f87810f0e22b40d7800c8c9b27042bd80b923a62a2407c42f58fca0d220d7c7810f0a1e1c5b185dd0b9e0d9c1a981af0d7e2d3c07184fb016605da0f6c36700862b520d7c7810f0e03644a285dd0b9e06bc05780b3181a13ec3e341af8b9e0d9c1a981af02ed) (ReplayFast.packedGroup 6 0x1b0438c49c189760e524c5cb61149e17dc586494798ea34a41388cb291631c4c3888024915b20ac597870f165920ae3c1878115ae2b6c3868ad8903f0fc461247f587d60f523f9c07500ee275a3f8c53f07ad1e863bc87a1108a210c3b147d7830202ec14b80fc8fab08b43ee46a18d4217b23e2c5ad09ed1ef622b916e8f6f117c2bf85e48cef1dfc33b47a98d5a161c3a8479f8f060aa435487048f370bdc3a3450b81be0a8405444c78a2e16ac22c85e4893b184433443f786ea112c1fb447980320232221c17f088601e41b3c5c7239e058215dc18105d6042c09e415f82ba15048d887bc828f0604179814082370a6c28985c7238603e2054c51b020500b600880a9037a00f2012c025008601c43c187811162015c1b385d706b60044052800d120e00b40c2823508aa02844e38795028e46240f4811b108a041457e8a3916be1edc189859702bd07b600c87da805f1a24393402d805a0aec3c187810bba175c1b0835b09722d0c01780c30f5100be3c187810576177401685d709722d0c3c28b6706c20d6c3e28bd6805b00b41e391c5005b009403882bb0f061e043c28b6700ae0d841ad802f1686142c0f685f10be62c4c5298035006e00b44838947030a1154050829b0f3620843d380fd017e1ea20f6c7810f0600bc5a1878516ce0aec3ea8d1a805f07b424e802500e20aec3c187810f0a2d9c45880570bba175c2f885f31626294c1bf802f006a00b4595800d120e11340c280a10f3e1fb440c84b308ea11e45a98b5f0ad6463224ec043004907b615d8d1b0f061e041b0835b179e098c6588257153d06c63c38785218100ae023800c804b00ac15d87830f021e145b388b100ae0d841ad8025120e06c458985f114761f5c1c1806304c6065a0d8c2bb0f061e043c28b6700ae0edc1df80350fae294c2f98d1a804b015c22a8235030a00ac1c487830f021e145b380a30f3e1e6c3f6882110321fd43d38025162617c428783ac804b00ac01282bb0f061e043c28b6700ae1ddc1b385dd0bae173c1a983b7077e12e45a1850b03621f5c5d18d1b19b217cc24e8a530b8e00dc4a381ed0536131c07d47d78f061e043c28b67057617742eb84b916861f561b0835b0f8906c65eb8bc3036212543d58bcc8f8b1a543d447ab8d16429a3d4c263153d1e961fe86f5809201a2223c51308aa08d40c285f101460ebc3cf87ed0fe900ae01287830f021e145b388b100ae0d9c2f085dd0bae173c1ad8353005617bc2f885f31626294c01683cd006e00d44a3890703060a6c289845501461f743cd88210f4e03ec063817b1472032c5a984f9088e051c24fc0b30f8d111e3c18781138e02ec05c8b43153e0dfc0c7806e805700ac3c08783088e07145294447835a2b0a20fc0bb0aea2412015c02b005a015c3c187810eee17842ee85cf079a107c33b8447089a2ccc59583fd0881107e015802d0f061e043c28b67103e209441087ed0f8a107c4a3803714a6126e14c81b2883f1e9c4178b7319da1e0c3c0878516ce1ddc2ee85cf0536144c37c80fb0d72134c06386f4805b015c3c18781046608d45298035120d00ae15d87830f021e145b380570eee2c4c228850f0056251c8e28d1b179e00b41d787f3102e208c33b908d046a294c0188906805b0aec3c187810bba175c1b984a10fad00ae3c2878713fa1e0c3c0878516ce1ddc14d8b130a1e00ac063818301f61ea440b88310df21ae402b84510f561fb43fa83ad103222c41b385e10b9e0d4c5cd802d0b8e126c20f84cf14722ccc5a980e302f2110402990c889372e6c3c187810bc217742e7859f0b36165c0a98b3316a62d7c61c84410aae13da016c0570f061e0458984510f0a2d9c28780c703060a6c07d87ab0fda1fd41d783730eee1ea440b88310df60aec2ee85d709361f5a015c7830f022c4c15d83670b9e0d4c0bd8a3923b6251c8e28d1b173630040ac849e804b0aec3c187810f0a2d9c02b877706ce17742e78353005a2c4c22885f10a1e005c009817b14721e9468d8b9b19da30040ac849f128e0094015890714a608d414c8677103e208441787d50df1127e0bf87830f021e145b3850f00ae17c422882bb0eee17742eb85cf0536032c5a984ff0d721be4415882f106220b4410881710221fc43d485c7075e03f424f83730faf12e45a147d58d72134c37a47a5a38a00b63ea839900ae1e043c18029120e115411a81850f0a2d9c3bb83670bba173c1a98013005e00b40bd8a53128e28e42f982990a2619dc40f8821105e1e9c37c80fb0d721e923eac7830f022ccc02b84470f021e0c0148907046a06143c28b670eee0d9c2e78353002600bc0bd8a53147217cc03a86770142208c3cec8170f39027e11a8455013d131e0bd815914710aee15d84c70bde1e0c3c080570eee1f544a38033120e061411a845501461e7440b88230ced1f5615d85ef0d1e1e0c3c0878516ce015c3bb81830536144c37d882b105a1e643ea91bf120d1f563c282bb098e1e1c01a860a8f4b032c37ac4ff16a507b63c08783128e22c41b385dd0bae0d6c3ed8147138e02ec5a184b1016213ac00681ed01d9134634186dc898f1e1415d87870c110aee263835b0bae0d9c15d8147008a041434787830f021e145b388b100ae1ddc2ee85cf06c200348c480b303d2046c0578afd14722d7c08189c1062605fc2cb89470d72)))) (q (q (ReplayFast.packedGroup 6 0x453436387570ebe1cbc395884d109e1a143988fd504a61244853881503ca19c4318514d84a2123437386951faa1a14359514b80420db43ed51318eae1b0a884c52921cd42f629d8470965f106c1ca4b138cea29dc4084af78d9611c43ab85290e5d2ba62ce87a082bf05fc0af4a81862a457a3eac4530fa901fe3bd807e8237060c08d49458302251212cc2ef04b1211614f914a90730604884441f8a1a107a416d0bd15ed20860728b2e9033014c589481781ca2ba23ebc50d0fad15c6540805687ef15c41fb479b8ef61e6a409c77d23711fb63c2918e8ec71e1489846fb8efa1bea37cc77d0df104fe0c0813e827b060409e4141830205023b0c7790ec11d7e3bc87628ebb1de43ae41858ef21d7a04dc185013502760c2809c8def1df437b47438ef61d0a051c185014519e63bf867881fb060c07e40f9830603e207dc18301f51d163bd87448e931dec3a447418ef61d023a3c77b0e8d19d63bf86748f9b1fb43e64809902e20223ddc8170f751fee41087fa8fa320843e847c990421f22400c82d10011fbe41687ee900f20e440347f790721fda402c8451009171e40c85c69023204c2e3480f9022171a406c80f0b8d1fa640685c686931fa41a447e78fce0d2289bc36b212905760bf815c81430614050416182fe0582456c62111592d2630f8b488f7b16943de47a98f061ea2888c785226d02a60c580a8813f061404f42bb8ade0aea881c77f237543c60109194a1d70dac8b8438386d60e0a1f2c36f07c905ee0c3817a82ef061c0bb438786d60e1a243c371090d12161b8848489070dc4241438186d60e021cfc36d073d0e761b6839c89130dc4244448b86e2122a1f4c36f07d1040e0c5810287c70dbc1f143e786de0f9a3aac7830ea91c263c287088e0f1e1438347058f0a1c12381c7850e0505d60c3817482f3061c0bc47758f021dd23a9c7830ea51d463c187509713011c5c448f986d623e2285c18b0a1543462c1917ea19301548884c8981ca32221cdc36d0cca0e6c33583a30bf11efe41687bea18319ac20986648fd70d242e3914d0fd5317e36584710eae14a462f48438eae14a4297872f0ec60ac442181cf108a079c3f0c7e10691429e1a487ed0fd5424e0b1808ea11b10f400e83a0a11707240d04c81808602940354c5f8c321cac398863118a319ac3314c25815e058c8d14c21814a023a4e3c24f138e11c2520c04b1481300634385ec8f9f21143e74bf980a247025facd05099233ea5e7c4cb07292f1e0588286978714a41ec4b898c2e07ec0ef48ad994a0b5c017c7830f0200ba415c82b11621e0c3c088ac9703013404b40e980261f6a072cb1701d242f40724b498f061e042ad86890e4903960728b1701d22bdc05785e10f021e1c30e86610b9e198c10e8b48832309440c84b7384ae2f7a57bc7850f0217742e7836106a60a0c27c86e281d31e043c3861d0cc6087458b80e918be31ec07285e10cc2173c220805508262bdc059836f168643245f54b65874e0df257bcc5f15ee0e525afc69716a12d4e10390f281d3039458b87810f0e18743308663040e03a405785cf043a17845a4c441167f01541b790c881d329240d040e58bc21e043c3861d0cc2173c331821d088201541b78413162e1e143c185d706b60d4c59f8b49217a23a45af8c511832319c63b80e50d120b7463e856116a503963c2878106c20d4c36f86dd050603a40724b5f8f0a1e0c2eb85cf194a46942b090f119f2329c6168cf519ce2d4e163853d15da431c5774b49967e1e043c3861d0cc2104c58b8785169243ac62f4b49967e1e043c3861d0cc6081c330841321e22d225a7c2c721652cfe2f087810f0e187433085cf0cc608742208055162e1e143c18b4f217a2cfc6338b530d121b743928b5989762b0a5a9d0bd18a2319c60c8c6f06de1e143c185e10bba175c2e7835b06a60b7463e8561058e14f41f38ac515da2bbc2f890c7159231dc1e6837f0d061aba5a7c5e10f021e1c30e86610b9e198c10e844108262c5c1b08353050a2cfc62f8c7b18de2d3c5a9868d21b6319a5a9cc1918a21e143c1878106b60d4c16e8c7d058e436c633868718ee1ba457d8aa515f21b043868ae508f62bb25a7c36f0bd92d2667b89fd194d2d1e598803c967f1e043c3861d0cc6178433085cf043a110402a8b3e9687134c1ca4a89951231f259fd1a5166707d40ef4b2f9912324c1d38c84965b005c0064b2b802a0032590c6e90d912c4e2ab83e8961f1e0c3c085550e492ba65748c9c95cf33e45738d3295ef2bdc63d4b0599da34742648d0a95fb0d6c1a98ca505bd2bde62f84c918cd2ba664884c919112b9e2648d1695b731f413a8c1095b32b648de8c3495b314f429c8c30949b1e143c0805716ba17cc5264ad58bae173c2b180b30ab92b163c3878300ae2d5c3878aea958714a42384ab399b22abe1d3839094331e0c3c08a1911622ba43868ae6954f30e467f8a9f8a7e0f6250cc7830f0228645704a9b8a7a11c2544ccbb04de304253ac01914e92a0e10381a095031e1c3c28b4b0d7a2aca529c4b10d5d1ebe20987ae9493294c5f58a4904e631424c5c7870f0a1e0c4c54a75815e058c07a4a6f84ca093a529ca4904e209d45f84a5184ca0682527c70d07b12916137824e948300640b18096947734bc689883719b928665a3870f169127f613881a0938f) (ReplayFast.packedGroup 6 0xf52609d08f037209840d381a906560da2248d0b907050eb630c849118da0eb46098fd5217a088462c8f58a0a73f54824c2071eeb33a40e64f3f891a11b2636c4910c320eb463684c9217a3f541108c5898db0ae47ac43ad89220eb46364ceb853e0a1a636cc6d19d3078c62ec1b903250eb660b80af048e0eb25b1c53b07ad260e168917e8ddf1a1430c872f0e5a1db43a78368888b097c0db8194875b132425e84c519d633a4829906b07aa0f5c295846906fa111440889830759124624886ef1e7e104c1d084bb18b91bbe2489049099a1bba248c49104d2085425d839f07421a04209918d07aa463c35c862b1eea099435f86c1035606a432f81b70e062d8a8c7d18f1eeb104c87b8f751c12465612b824aa31b13348c6518f84ca06ac10381cca31b12ec1d0841322960f541f583f113523b6a8bfc2d506d141ae1f8824720a54126134846d209212647224491a17a09a42488f75089a382238dc71b0bd9124610a84670d7212448a5906a892309a4209849107a941ae30c83a1073a145c34084fb0ed61982248c3eb07e226a4835844d09213cfe1ec853b1e7d085610a81b5034d45be2058386832306e40c850cb865a05ea860d16121730e8c1c9502f84a21aca7ebc6c30bf61d5c335862b18d219827eac1ab034e099436587570cd2198c790c45b18e53ba620986cb0eae19a2639c24322e531c63ab90b898a31b142fd875718a131b60e781cd0562081c62f82650355317685e8f3e98b30e5420d8d74982f13242668ee8982713248174be5a17a0f645c3c4bb08260e82574c53b1087439c1ce46efa2963b2a319c1cd07aa18cc10390c08d8f0c243aa449187e23952226c49908d9110e342874d0e59105e0e68633040e19ac3324247808a0dac006423386d645e20f3c6c703ce08cc12390bd1e410ae6161918a848f3e5c236824707ae14a41ea84130e16110c7da841b1b16105c7538273049e092c36586c901a60ae437786f1017e2ba407e4443891a18641b682691fae1ba424a918d22fe3e9a123c3eb08da11c424683d1048e3f5c1348fb5071e0e8c1d383811f4d09a630c836d22f1091e24c8e20846718646388c730976132425e84cd098a3ed4753836d004245e41d0839f1fae104c1d186e90bfe17e41ec83d5089a08cc2958b1283cf1b1c12381e704d242f478a426d892a11b2134c4c9099a09a41eb853b1d0e2f9478c4269899209a478c853b1fa909a6266861906da2f9462c8b8683cf091c22190bd08da079c79184991bf5079e1238443217a11b4238852f0a56124478c848d182e304c30c868518ba0f5420a8c6d04d21b9c37786f10d5e1acc2e3873104a218d412581e704da429a134c70b0d921b0c1368269108531b633781e50c6531761f883d11d4a3c5a248c48d182e304c30c870b06da45e479186e90922125436486c31e2e09b41c2875f0746213486588148887186426484bd099a1314221836d17ca45e47438ea90a761ba463683d688873c6462e853b05860f5c1ec811103a20fcc18e844297cb12ec30c836d004245e41cf83a10746104c1ec83d50a7611a47e98f2295ef20544264247848e45bc57b8be51f1e11b4246839306f20e8c8b08f8c98b31ba46364be5a2de091c57b861906da45e45f283d508263e64374918d07462fa600b839c97cb0fac1f8846d091a0e1c7c64b87a2f23e6257bc70b08da11c424685290a5e14ac5c3919507aa2bdc37484910d921b0c139826d0ef21d7c74f8be5109a105440a4af788e211b42468529170e46541ea84130a5614bc30c919f082a2bdc754827318b12bde342918b08e214a415882b305722bdc396872f04e609a4398875717d22f948c7519f9d3e3edc1398685049e0ac457b519587d60fc41e883871f3e2d0c74e4b87891a18641b69179170e0f542098c5904e63aa43748495231a3a748bfc3a30709316630c824f0d960ac43ab872b0cc21cc4335862e970f0fac1f883871d3a3ea45c2c2731641091e8b7824722963e3c8bf83d707aa14a4209841b1afe105e5208c25040e0ac40e842478c3245bc8a5917f23160f54238852905620acc15c8c25082e1ba436486c3048e1d5c34d87310e55105e238852b0a5e14a420b841b082a2e1c5c28d8d0d0a465220bc4710a5614bc2948c5d18b23edc6c18685082e4656396872f15ee1cc43ab8269231f18bc361866f0dde1faa8bfc47107a20e548bf518d8d8617e43ab866b0cc145be26684c922de3e3c8a58e9aa2df45bc8c5c24d039e462612881e3032d45be30c84cd09920ac48b78e9f06da45e475486e9231231b61f583f11d3a0e1c1c1848d074631b28b7c4c9229645ba8c4c3d70a5211a434c869d0e62091c39587570d8945fe1f88f9f22e30dac074516f81d238641b5914d801e3e7a7eac3d708de0fac1f8848d070e3e7a7e9c6e918db1a6431385f898d3104c1ea46c79f2a45c436390bd1e3d1b1e7e986c722e211b4238852f18da31a4385824f04da09a40e7824d03ca079c8a690a70d86213c3af4ea5871e36261ea83a307d60e0a363cfd322e211c4295852f0a5211b41588fd51f661b1c1398ea5184a2cbc6c44fd5a2e218641b691791faa45bc2365171897613242668fb31d4a00841d08413229643dc78f516f8932387a8b6c6970499458e062824aa2bf0edc00b803a8d8f0acc15c82b10c3231b4634870b0496)) (q (ReplayFast.packedGroup 6 0xf5c1ec83f307e20fb465e8cc108411ffe7ac8f468ff7012c3fd8ec507260e546558413012e29040a487ff1d960e9c7614ec58ff6012c7e991ab0826025c520814919561ffc7624fd3995640723fdc1050ff63d668d58eed882642923fdc4cd09921fec904901c9aeb35bc6da8c738a7642aa403c3b90c4a06440f3820f040e31cc60b8393072a106440383a71b4632ae138908b2375201e3858dbb100e09b48604c73841e132460bcdb5001e3502403c2711b551ffe26691ce8ffb13241c9471f899213343ed8d5687731864103862507721c7c209866524660e0c2309173048a42ba38fcf5d07aa0fac1c3848d0e3e11b430c836b22f213248c48f588e3f18641b5917903da11b47768c16877318641038625079e0ee41c183eb07aa18cc209840503c6199426fcc7303250ee630c92330cca198c22c91d281bb03741dc91f70c32081c26f820f0e3e1ae46dc9021237a482c7a544df8a0e1c7c7d143b98772037226ac45b07390ee6103850723ee1354107850706da18642f691f709aa0ee426f871f87e246ac319841303c619941ce86050325137e13486190d721ff41d0866921c20e7425d85170eae1dac38f90bd09f61b2c1388ca31b46137c79b47fd86da104c21e83d9243e14ec6b644d586da186413486b909aa0fc48d583d7082614ec1d08669073a487428b876b0fb613ea283c1bb034d13567d48f8d05723c5c0229221001903766ba80dc873744fc3af40dd840e189435c861904d213540cc820f0a0e03748f88dd51bb246ac3748413073619a425d91308a0f189491883eb070648cc332843d1baa3f4c6ec44d584d2186431284d523ea0fc48d58413073a0e843328669074612ec335875706fa1b0c7ea862f0d223f3226ac2690c320e24312870b0d7248c41f583f307da0e0c91986650cc6104c3ab876d07b248540d381ab1faa06dc1328591050e1b14063877d0a0e13543ff87fd100e1fa42a082b9195548567e68fd31f9147d67d19061242a41926bac6250322079c107820723ea189435c82691aea037491b83f12356104c1ce83d7074614ec1be84951aed037630c843d073a0e8433286690a2e1a043b58243048a13ec01c80dd012948de6b68be58a762f9291ac4bb074135d61348619246218941f583832466199421e8f5d1ae948ce34082430482064a6bacd751fa635da8fac20f040e1ae48fa923307e246ac209839d001e0e8c1be849504d246f46a45233840e0db435c8269243e46f630c843d14820e748de83a0a43f36f43ed8d55243e34fa8fac2070c3247d4918c62507aa18cc20981e3073a19940c982430d0148967d88619244a48be9148f9ea44b0dac11981ed244a3eda916c3f124463e7a0e1c1c32457097c0ca5229801e3862913c36b04663edc7ae8f190fb6489674f921f1c31488e1f588f8a44302bc70b8e9d243f1334226521d9e2e3c8c24a837d08da486e1d184bb073d486625d86caa42f0db400652158dd23142909c68d06e24432908c20703a11cae214872aa41f0c143aa520d85461c121dcc42907720e728fcc41b1b1146e600a91f898a3069c0d581ad04ca3142860c1a1033e083436586c90a1e1d7c14c91b8851b120c25d90c085130a341a682889b1336241c8520b858642d21d2c3a509820e4a903d2070341482615890b4a40f081c774520584e6093a901c4bb0725480613990bea3ff12a48b051fd894e0e1a8fdc4a722dd151e2a3854f0bc947de1da91f6a3f30edc8fbc39d08260f548fac3eb135147ce13a82711aa547c67d1820f1b7147be2548386a3db1a3424551eb8c3245e28f4c251049531c61eb81cd039e18d4294820705621cc40d58c710e51479e30c8232a3bf2b0c39451dd9e9e1264700515d825a06248ae51d9878e45828e9c76b08814746246846ea39f09d406a51c5876e45828e1c29b0fd51cae1d8839c8e531cac2f3872889bf137c612854b0bc9422e138908aa38309d40d051bf8f760d228dec6690a2e1dac27d51bb8fc6317a845d08b049d3ba67748394a3731bec8a48848a363083c0d047fb9e8e36d476a8c2522122902210c4210ff620428d7c46d06f20e4a85cd0b91e7e45828d5c3f107a946a68b083830a2a16142f251a5891a4582867c6c90bee067a835c3a7072541561f583d1070e123423550539e7e0e127aec53b18db0f5c237841787d612341c343ad83c6433c20b4191875a18640c8905297ef0634033441787d618ac1c183a30bf9064630c84c918da2fdc835918920aa0f5c1ea853b08d2104c7ae84170dd2078c0c8869ca0ab0fc482a8f470a7611bc24c8e4ea313132430c918d0dd23f4c1eb83d508d2104c34e9189082d3f4e1f58387070612341d18fd2a31b3d7415c9032a0d7085430c8233088a41ac1f883d70a7630a46168c12a0d73d1c15c901c97ef31b426684c9097618645fb8eed20d60f542098ce9082d41ae1f890550dd24074727849923193bb626684c906d641ac1eb84691dd9467e374869c9ddb1f6c7768deb1d8a463e374918d84ae1a72835c36b07d60e1c1c1848d07463f4c3ed8eec97ef085430c91790016111483583d707aa14a420990e122fe062c0c380ed17ed45fe4c186eea0d718642228233042a0fc46618cbf182531b626684bb04d20e7c1d083a308260f641ea853b08d20fac1f88fd318da0edc7a74c6d9352452c76f4c598836) (q (ReplayFast.packedGroup 6 0x488e4988d010be21c2c1d187850f06175c2e79161091a1a6468188370aba2d6c458838307d618d40f1819704a2093465451d19262340438687331a0620dc67d91d122c148863c1878124411ee63c687b8a4432f0c392521f8d1617b2498c611126148762eb85cf08e6157290dcb291a2d48563c287830d061abc2468b291921455e2668b209857337c0078bde949b06b46154a3f8dd2340a326ca3f0c99292e8ab90e08c9b19344588a4c947f1e1c3c28783149622c43868af515f217cc51f4a4b8f062b1490485f314961c3c51e52098f0a1e0c5ad870f15d9481e3c2878116ba22c457d51f786b60d4c16d51f587223222498c7870f0624c28f8c6110bd92c2e3c1878115922c2c3878b0897eb2fd4671507da0fa19d25a4c7870f020d941a98225086e1982017c35b06a600ba582c7850f0212ec8a78b04805f00bc5a482d88d871ba43614b0f8d1a2c3a8e9c14b00f9473e3c38781085e19828dec49508d546ee00b839ea327185c2f6518d8c2e07ec02381dca3130db40228b2ca2cb4314406513f94ee1eca898cfd31951440690d85fea18314e423850b99162073a36cc6d920fd429602882d703c1428e16290b4a11713d4371507f86c20d4c143507d94ee212a82ac52905621ca27eac1b91fa933de3748cf6a0a7184c8bc505199fe338c1d38cc6a08733e466f83a71a413f5e30a804908020f927eac015034d3f4e162824e9f93004401e4f6d85461c1a7acc57d0ac53d5e01181aa9dff0cc40bc4b91971e2e442f24eed8d1a15640598488999b081c0e48ccc9dd33e3476ac00f1c293b2e0078de29d8b06ec28381a9032a0a7419582869d4b064c6eac1e3039d3626862916a9aeb083c10a4d5b84e2067a666ca6f035531c625d848d090d2f1e0e683d70a520ac435c82070392069c0d5863518e206dc39884bb0e5247b41978bc69993078c0cb825107d618b4660c387091a1a7a65ec559016647b262fc35706ba098a016d2130059127e1b8849e984f0dc48c944198c32437a14cc2f904c50376180823706d100b620c829901ba00b40dc8b999f4608260078e1c805b00b410444218e5e1c9c2c0920e853300b45cc80dd005a309c0e882990842078c0c98619046606e40f18193035a3f247e692150dd20f547eb838b0bfd10862108f57058640b214cc1e3032609a40dc829898a330d461983688533485414c4c27805a073206ec02d042a00b406e8b99839a078c8da419b84e2066a3ffc4950d3d18ce138824a899f1ba434d44c1801e407220cc02d04291056230917285330f542098249876e0e7210acb31041346440c941e78bb2178c0c4818d082201a20c8c4951c450376312819103cd00b606e802d042a0822106c521020508261038b990ffe08341078209184e18643858249038a18640c981e30c660fc4810424984e2482c774819f0832130426781ad0826105433487570d8a1df414c8195032609440f182490c660acc1f983f119921faa615c2510329309e3ff8d890826304c8528da8982709c43fdc19f035a1fea3ffc5071826361c3ff8f591f451ffe283861906d63e4c15c8f1d0ffe134c1398ee89827106c8d591f91f452e6610385071f62083c6e28b991eb241425ccd02d241610847ab4b97838a0652403c4c921711fee8f48194842b081c0168619042a13243fe83950746104c33487570d861b9c0e2860c8e3f3c5c262c00f1bf50ee66c083a5801e34e210ac0dd005a085410383a5077213146ba8eed23560f6429d8f46898b3b1460b44bd9daa003c6f543b98a0e48b46c183d7244a14ec78c43a5842a081c283820f245d085630c820706d608542648ea508264154332863303c6064c3029052842b3d7430c8233040e141c913820d041e082410a8c2b184e3ce48c68271049e092c15881c90566094c62f8633069212f426283f307da205210ac36b042a4294209922307a9085638f8dc7089a3502016c0dd040e0ee43fd8619074a201c10a820f194a00b47768db9001e3512016d1ab07aa2d0c1c88ccb1b723b641f580a50746010c23c803d00d600b40b681c122c908566ad8cc100e2106c8aa91ab19963e8c8fa8215088a304a403c20720a246ac2098d5b18a10e9608282070e16201c65e820f074a3bb420cd1ab07aa0f641ca8ccd19920fcc1f6859109823b2a1d2cdd51b722e645cb83f123560e9c1be83a507ae106420a85691d9744042a04cbd997a33046adc1b9034d33067d18f591b0d32f630c8071083642ec8aa91ab0a52332c7d191f5042a11148bf4807840e41f482883f123560f5c2098529100e31467d8820f214a3712403cce719ca186410a8c51034e1ba40db917f20fd1fee3fd836b01ba0ee41038807198247e41038cbd1b12104c8528d73241636a2660c61922f2330462886e91ee20ae48224cc19eda0ae48214cbd9e3a0ae47c9480786d6081c83e8f57100e3ec4905902c900f186462891790dd241fa3fdc0dd07721864103862508421fec2698b431faa104c20d880704ea481a655c1e30325201e8528d868ff70dac10387fb100e1ffc1078d89082632ac02590a299571f6c6ad48078c320dac62891790dd21f6c78147ff8fb63a8a3fdc7db1dfd108630c836b0fb63b9c72f902d04e6092c12b823320fd0ee61dc86250322079c1078207100e1fec21090bd0ffe3bb41ca4421899212f426287ff0a76) (ReplayFast.packedGroup 6 0xe7c25d811519f61a343d584730d5e28fc68241158f0a1e0c23591bd091a43b468140df874624c43c387850f0617842eb85cf0e1608bc02b83ef01be1c3c38687390e761ccc08a8121024e104458e855d03020f5c3f28d0283031e1c2f085d7126210442e78b1d0aba015c3c2878108ee487436e8b190d760f5c6824127a2c20604093848d06e620dc0ea84bb08d60f5c67d41d580ae1e1c3c28781168a1aec268846f1475060638585d70b9e157441b812787ae340a090c05712621e1c3c285e10bae173c5aa8af316462b542b18121024e104408289bd1462091c8b083210b4204fc90e87ad234e2d2c8d689410196057208ac3ef01be1ccc11780570e1a1c3c38583a30f0e1e141f5862d022a2d545798a6d0706175c2e7855d0f0a1e1c454835b06a606042f681d383aa0b6a0c0c7870f0a11dc34383f71675045606f83ef0c5a08bc02b870d0e161e1c2eb85cf06b60d4c08a81050ac62b1453582df03a61e3a08ac3a3045e0fac06f838300ae04542ce818100ae293c663418187de17bc1d1822f07d6037c1c18057022a1d6453f87330f0a1e0c2ee85d707e2414468187ab0d06294a08ac3ef07460fac06f83830a0a17dc287844b0e721ddc4068115220e06022fbcb6d07e22dba282c81f186106062eb870b0b9e0e8c11783ef00ae037c38687390e7606042ae87330bde1e143c1850507e2414468186870d5e005c90e839e8a0b175c2e7855d00ae1e1c3c287830f02336434386af027e487436e89b30d7629fa0c0c787027e26d208ac3ef01be1ce4287877708961fa48d6881507d61ccc11780570e1a1c2c1d187870bba175c2e781810a0a15745628383022a29fc514875b0d7605745a280c709f5141606f83ef07d608bc02b870d07461e1c2ee85cf06c20d4c1b880b30a0a047408a812114520c840ae8383018e29fc35e86bb15722d14145911d09fd14161f583ef01be1ccc11780570e1a1c3c38583a30f0e1e143c18ac5070629fc35d8ae308f648743578adf07ef0dd466c41819062213402b86b90dee0cec3b240df87de08bc02b870b07461e1c3c287830eee175c2e78b610a1e0fdc2ae8b571162165456c8af5020a18bc31883eb089615ac1c180df0d7206044df81150a0a28ca0c0c18105e6451a2fad107027d14163bb817f0642450a06fc7870f06175c38585cf0aba2d5c2b58ad9020a015c2ca878516c21ddc2ee8a7f0eb61af435d8abd169a13ec06380df01ce250c519818302ba1e442e343f78f061e143c3822f16c222ac1d183ef0bde0fdc28285ed0d0e18bc1f5838314fe1ba468183f119b114162f3861d0f061e1c117870b06b60d4c28282db15e914163c18787045e22ac2f6870b0bae173c4588b5715aa158c8c483a30a0a262a299c011184d14162f085cf2136127c228d155088247821fbc7830f0e22ac38583a30f0a1e042f085dd0bae173c3d5868b0dba17b41fb8af511622d5c56a921d0c5e458459e837520a2330c85d909b17210fde3d580e523ed0fbe11783a30f0e1e0c1f7898b035a0fdc5ab88b115ea1c2c1ad8353115e0b6a1fbc7830f0a1e1c11783ef16c2015c38589310bae173c2ae83f71a521ba435d8d25169a1a1c90e86ae87ef175c2e7855d074624c43c287810f561a2c67886dd074e48748b08cd487df24c4680822f00ae1c3c38683ab192e0fbc2fb88ae87df0394498870b0f0e1e142eb85cf06c20d4c5aa8af30aba2b542b181270f5634a46599205180a2c5c01084eb050a03d21d5c70f0f0e1e04527841307ed08be28283a30bea0fbc52c8931163e325c5ba84510eee29cc1f58577138a08bc33a882314e233c41c18cd50756205400b8533108529c61d18931074e29c258fc5f10c521ccc3138b1f0e1e1c3457c870b06b60d4c16d870b12621e142f085d70b9e2b4c9048411106e157258fc70b126217842eb85cf06b60d4c04c841115f220dc16d855d240d2be64e28c9a94b322bc313861d18d24382457c9310f1e2c5c103819d18e90fbe28285f10bea1c2c1d189310f0a1e0c2f085d70b9e22bc52c81e307de18ac593841122c2123457c855d16b614e453986991922344430e85ed0d4a065a57cc48d0bc2175c49887830f0a2c9c20888370d3229cc64d878f162e081c0ce8c7694e71e1c3c083d507ae104c45883f7a422199a1f7c7850f0617c44578505074624c43c08af907de34a43d5868b19e217b436e83a719aa458423a838321360fac62c8b9e87df0e8c2f8850515f2296411787850f061e045b38451126217842eb87590cea208c1f78b270822458441b848d0d3234921f7c7f912622dd43bb83f70d32349441b8cd507560fbc40a4a718706335252cc7850f0629c452c8a7295f31c2c49887850f06175c2e78d0d0aba14e45ad4a73926207d44e28c9694b318d41f583f107061e0c3c28a7103ea32144e2d0b90f5f1e1c3c081cd0f5e0f62298c4130ccd14162f8870b074617bc49887850f0617842eb835b06a634042829051198e10441b68017073e14c4593862b06ea29c45a0921d16b622c457c81f505b514c64988d010e161e143c186290e66189c5308d0301321c3458f8ad5243a296435b4505926234045b785f108a21c2c1d187850f021ddc2eb85cf244618a439c873b0e66189c8e88d0314e6026441b916119f61574246806516ba271429e8531027e11b488385051019))))) (q (q (q (ReplayFast.packedGroup 6 0x206e64887830bae173c2af8c1d0a762c221f7c9310bc2175c2088c8507e217e2145c0850bde24c43c387830bc217742eb828b07de20dc20883cd0bf21d6e315862d161917e63c3878315fe18a458143ef8f0a1e0c042808905160fbc357848d0f0217e436e84bb16520e4c67345f981120a2c1f787850f0617e435745fb899211b22fcc3ef091a03943c387810bae173c1ad83530bf2104c33390e1040e18642ae82db03a217ec4588a730eb318ac56245fb9a2e2b9c23645f98bf2186491045f98b9e177427b80e50f0e1e0c1ad835305b60f54315862d07b22d3457a88b115cd0fbe3c387830f0217742e785e70d061a1434384f70cc2198c209820707aa0f640e8862b0c5a22c45738b4c85171e1c3c0828b0bce07341038662851702241458371106e17b40e682070f0e1e0430c89c50cce0604634428b8f0a1e0c357848d011202143c38781138a07340e787af040e0ac429486670e52104c67c83d5071e06041f78ae683ab063c5214089810a24c468080890826075468290e10c3234241458d030e660e36374869b149a17fa145c08519c6075468289311a020394646808908260a2c3c387810cce17e487086191a12081c3c287830bae173c357848d071a0094313862906fa02640e58cc706fe0ac445888370aba2c2a1c6c2071a0a338c1c680e5191a24c46808ce30f0a1e0c2f085d7072607440e68bf50e1e18ac41b8411164d17e602b85f9071b1aec1c9428b8f0e1e0414541d58112104c67180850f0e1e040ea828b8bce19820eac7850f02480c36e4089810a022206fc6bb071902261c88ce2810b1e1c3c085e10b9e0e8c08a80df0c32198c3308207082611048ea8085011207545a38c6283ab488407285dd0b9e0d941b0835b06a61a34344863109ee205c6268c9d1896430c0cd41278c62322206fc11501be0e8c2f78d0920861d6c8b0848d01ca328467c87870f020f54209838b0836199c2368ba9040e345c00881d1093e1e4a08ac12701be17ec3d58d33126234b408a83a306c20d4c40f881b21e207541458adb0eb1207e1d18023073a206e06f81270746206a0eac7870f0207523adc9310eb634b240dc413126234b468483d50eb70fac1c181808d6f008c1cf45fb81be049c68b89311a5a342408a83a30d6e09943ad8a8900463d5c0d4839d040e2c5c0d68413194217ec1ea862b03991d6e4988d2d1a1200841cf839d0976104c236848d22c206041ea46b79976092c35b8c1100420e7c25d84f50d9234ca35bc2510f0a1e0c3ad8d310d6e1ac4246868308da1334699475b96e632ea093c3a30f0e1e0430c86630eb646741cf84bb0242438420982070e76049c3f28c8d235646e464247e58c620fdc67d475b845e1a2439d812706da04541d1836106a62c5c1428759149200845fc8ca51832319c5748c628eb31e1c3c2878315822aec31481f514ad1cee346822f86da4432093c3a3126234040938023073a104c58b8c97045e081c318c7830f02074482a83d88c5f09cc36443f78f061e041fb81d08a0b14a4394422f9262049c01183a3073e12ec3c1878103560994659822f1a1a093c1fbc2b123bd08be1b083530f5613ac143412792620d841a98c75194a048431088ad214a32cc6948947050a081c86e819a82431e1c3c086190a0a198208ac0df074624c4117836d02420454696812707ed0456090822f01be0e8c08a862f07ef14145f44115824208bc1b681150a5217c402b83f701be08bc1d1862f9a122fa420983d50bef0fac4d481808a1f07d40c943f78f061e0489487290d0a1a2415882d707ee329463d4127926234b409391288a170c843af45058f0e1e041b28353087a1864112866288d71ae43b042df8d1213ea090c3a3045e008c1cf81210372142c0d4422f822a14a43c1878105be11ac344822e82430054090446b85be17bc06f83a30f0a1e04684904319f20dac8b0848d07060fac235868b0bda1b7423a8c5921362ea2235ccf91a2e0f541c5846c87df20dc90d42df8be2015c06f83a30bde0b7c8218d3322c21ba435d848d1a6220dc2368d1685bf045429485f100ae1e1c3c187810e520ac416f85e70bd61a141f783f71a0a43bc33083eb18d10fde37486bd049e32d21f7ccf719e90b7e3c181150a521e04117c6190e4904860dc803e822b037c49881151a0234b4093812101ca0db4894412187461e1c3c0812107b2104c0eac39d233a199a093c9310d0a1a2469286e91a5104864988cf1215a29c208ac5f100ae143c06f83a30f0e1e0c3bb85e10bba175c2e781210c5e18c41f5844b070617dc0c0812703ca04541f883f307b2104c2ce85c7103a2fa466190bb01462e440528902822b17bc1d183eb07061e1c3c18b5720a2331c1ba8b3d002e0e7c25d8473022a33ea090c0df074617bc09083eb0c5a0e0c0c0812703aa08bc3d78cc7002e0e7c25d8115083233ea117c7af20a107563c187810bd217ac40d412781be06042f7882106da049a0c0cd0907e2337a093c18107e2321489486850d12049c66c4181991a44a434286891a06049e3748a7e82430f5c06f8d090be20e8c49885e10bae04842089161091a049c681883708de33ea093c48d0f0a1e0434786e90d26341434486dd0976049c2358cfa824f1e1c1b0835b08e6098c54b412181be34242f883a30bde1e1c3c28783163a0e0c8288cc7002e) (ReplayFast.packedGroup 6 0x324c2988d210fca0742305c2c903a10e661cc819901ca1e1c3c085e10b9e0d941a98441044a199a298c5310bc2173c22090e28a630224072845119260e6465284510096022404087830f0214c40068c270bd217ac6858b0515861c92298c78b1262022468c8399194a066404080af105a00b468e43998f0a1e1c1cc85310112182c637482b92623464040878b07e244dc668460b811217842e7844123aa186469082210102182a3f2c2c51961182e0d5826501ca324c7e98cb08a6302242288c6f0c161f9429890e3011203946908ad523ee20aa3f2c931011234643c591ab19a1182e0448ced0f161e1c3c0841b0cce08845cd453186d6022467680810f1644dc3e38b9b1872106c54f90e10c323482228c7850f0e0e660e2860a834b1e143c0893a81031e1c3c2836506c20d6c1a98081034a005c07280891896324c00d8a4a834b1e1c3c28781034a182c3048451003a0e648f144518f0e1e140d2860b035a066404080e508a200645f7909f105a3272228c7850f0e069430585e10b9e11420d2c081002e03940448c928103005c0d28081010f081c8c840818fca1e1c3c085310cce021c040835b034a078c3c580030002175c0e787af07aa0ac429483eb2346460c03445318f0e1e0429847e5802a071c3f241a5802228fc01181a50325292e30581a5834a455251fc017038e00443f2c36506a608948aa478b8f161f940448abf19fd1f963c387810fca198c30c8d090f16008c0d58265162e44c464647e58f162c5c64682070fca08bc51f47e58f162c5c64682070f0e1e042f386610826292c6828a4d0d1a33ec65487e5099a2ff40e882c3229630c2526ca3f1919292e3c58b17191a081c4a18a3f995222bc68449438d1208ba3c5ca3f0f16250c21e820718c6292c6828a4d21e247045fe4a4d947e1e2c4a1821d0242342421e801d07420db41038c630f0e1e142ee85d70b9e157427d819d035a182c67f864d03da2bf2525ca3f0f16250c21e90e10bce081c63187850f02290e52886de947f1e2c1038c630f0e1e140448cff1662182a50cc04b21251e2e3c387850f021e2c671808919fe18241d186671317104c1c8478b92861e1c3c0878a8dc71e143c0836106a60a0c371494398c62e544a18c8d1316342465489c5858a43ea4c5c61912860d941a982250f0e1e04331494392861e1c3c0861d1316198a4dec4f50509262e0728ca918c6081c528898a93670144525498b931627f4682498b8f0a1e0484549439952318c5fe826f0f0e1e0430e8a830cc5250657781071371240e3998716915f0b140e848ad89d6122a455cc3d093e34320c0c931030234b2454c62914a9210e3c28783164e18a4530481fa292203a40dc62707a91d6e246837c8bf345f400644d180920f9a248c0570c4e00921f7c0530aae0f9a1d6ca0713e2033448c438f8e1a2842145c05503bd0856024800c83ab01241fe83e4824f1cfc3f54089810a1e1c3c080e501120a2c1f781d5071e049c26886610c3208541f583ad0922448c5d444918f0e1e04333836506a608948918b8d19d2271210ac7810f0e198430c8667040e039410a8c59171a12445d442158f021e1c33086190cce081c07282210bf2124410a8c7c8bf30d941b0835b06a632846258733033a06b4655863489a30754044828b0bc2173c20984410fea0eb602185d706b60e1c1c18011014a01a40988c272305049e0ea83ef011217842e78c8909a20fac1d684130882010c09380a519f201ac0f189c4875b32243c387810cc218641d68cf889a3322404487870f021344330861914e633e2268cc690111049e3c387810c32198c1038126875b0eb44e2449187ae22c40e841e983d244da1c7c08905160e3c044828b03aa0fac0728c9b19ea1e0c3c091f91746010c052806b03c62be40e787af20aa34c21c7c0e519361e1c3c083d5082629cc33086191a61075604483ef051602142f789310f0a17842ee85d708220f341c784bb03aa33641f8809916021aec6978c6922d107562f085d7126210442ee85ef079a03940ea83f109a232143c187810f5e14a40e782b111621ca40c0438f810a0fbc2f085d7126210442ee85ef079a0a2c04480e5092207541f88cc3190a0e3c268c7870f061d6a1c7c7af07a20e3a0eac7870f0a1e0c57f8b03160217e434985f314ba07545474491872633d21f7c931051634940428cb307de2f4c25d80e51262325c3c287830f02095c125824d04ca0ac416282c30dc634b461e8a630ab21ca21f7c931072633c2145c08912620a2c67883ef106e206c24889310f0a1e0425d84d114c5124649888371a1a1e143c1849106fe11c435785390d0a34b240dc28b07de20dc8b0848d126234345948a6308d90fbe498828b19aa003c5e9428b8112039404285ef12621e1c3c287830bc217742eb828b07de207c2088c85079a0fc457f8b0114ba17cc521818f0d621a1c40d481f991220dc421881707250fbe14585ef0f0a1e0c2f085dd0b9e0fbc1e6883710361abc1bf884309ee205c40f86290c562c6a421c0e52429207e3c387850f061e0436e8817169a18b458c481b81ca17742eb85cf06b60d4c341868509ee205c650855d05b628621f7c28b0112039404283ef106e32ac0d685fd01ca0fbc1b586291036207c3ed81ed232e455240fc0e5192232243c185dd0b9e2fbc27c84cb160d)) (q (ReplayFast.packedGroup 6 0x48c0598065137226740bf8b7b1a42345c2ca86b90eb219bc54082631301016e02d82f703d1016e06385cf06a605dc0bd804b010a016c0ad41e9818e173c1a9817702f6012c042815b82ae031c2e7835302ee0d841ad81130166019468b817f0eb2098c0ad417f9976345c06385dd0b9e0d841a9828709f634cc13984cd130d056e2ee85d7096634c4348869312f90566266846c81070034032c7830f020494091872880b715ec09b80c70b9e0d4c0bb8105010a04fc3d987b50f1a20fc3a2868f0d221a4c06385cf06a605dc0bd804b0242022404089310f0e17842eb836106b6016c036841100ce020c1ce837f04c622a4549405b818e173c1a9817702f6016c032415781120db4040800c80cb031c2e7835302ee05ec02580a500d1016e03887870bba175c1b0835b00c60194059805b04c612cc04f8a9280cb17842eb89310822020489b405b8bba175c1b0835b0166098c25988e480b3031c2e78353004a476c02d817b02ee019417b805880cb24c42f085d702420264038841106e6015c0128629010a02241b680810f161e0c3c0877702b2019448a81570eb6060c2898125024602cc22a8447013e26ec3948531103a345c29785c682b31e040f4897280b3048404c810500e2009402b80850112020409b857b027e1ecc3da878d107e027c3a2868f0d2205640318083246a01620acc7810bba175c47e849f0965055e8e5897280b7048404c8057004a18a404287810eee0eac02d815b124a2454493817f05ee15ec09f80630f661ed488388b90f1a20fc11a8455013e1d140ab815906921bcc406415b80b60eac49885e10bae048404c841100ae009431480850f021ddc0c1829b0a26056c1c6815702b21b643ad82f70af604fc3da9107069219c4406475b92e6018c46646d982b2144c0c185e10bae24c4090809908220dcc01280570f021ddc11a8455088e14c4326c8110b831e3405145318af615cc4d1837f135d0e361b989d112ce018c17b857b11b204fc22387b5142a20fc1bf87450d22288a0adc05b0756048404c8057004a18a43c0815b13a2259c03182f70af6236409f809f0f1a1eca0adc5130536060c090809900ae009406387770192032c2e0805900c60e3411a8455013e1e643c6914902b61b2c37b415b8e7e1cf43f3815b10210e36289829b004a02243c08901119a1b6417b857b027e41fc3d886b90f56452437b838d0d2211b202cc5d70242026402b80250c520214044836d01021e042ee897314d20bdc2bd813f0f661ed43c6883f013e1d14471868f0d220164533800d08ea12ca02dc5e10bae24c4090809908220dcc02b80250c52031c04480810f0a1e0c3c0805b00ca01844e8892711c6032406584470b8229a452f86d9072e0dfc3578a65011e299c03a869117450eae2eb835b020a460c2f085d71262048404c8411010a02241d588370a621934374873b1a61193629880890f1604142f085d71262048404c84110362015c0128629092202141b680811a4232943468c6f2252324c5e381ce8a6302243d580850e7634ca1d5c105004a02142eb85cf0abe19341d586910a621e2c2f085d71262048404c8411011202043c08ae90a760dfc59c464d8f16048424880c7011202042ee85cf0d7213ec318cc6907410eae2eb81050b9e157c01280850f161e041d5853b0a63344c1c686891a2d0eae4dd893f00ff0a6c289807e871b0224042822f1a2d048649880851a5a0224090873b1a19048649880851a5a022409082691a490486498838d1a520214696808901021e2c1d584bb099a0e841cf8c0508260e8c0908abf1a321ba458b8c970c62081c0d381ad0bfd0486040808909760e7c49880851a5a31d465280af024218644d943ab926211345e9438d810a24c469689430111092629c83d28133124404c4085810a02243c38785077e1822042c08912620eac29887ab010a325c58b878f18ea081c4a381a0810b022429887ab04920214233878b0f0a1e0c1c6864d147634bc1f886870eb61aba326c38d075614c412480850f161e143c187af193620dc34386af0c9a32123d7c08906da2c5c3c7861d040e17b43438c7713fa32d2326c48d0c570fc41be45fd801e446a1c6c3ab011214c43d58249010a1ccc2fe838d193917f639985310492021404487ab0f161e1c3c0836106a62c5c30e866108260a142fe83d507d626a453f45fd804a1e143c186e915822c44360839716a114c61d5878b126214c464b862b0bf914c61d5878b0c9a324429c808901021e2c237848d07a60fac1f8838719090f4e29883d28c9b18ac32647598f0a1e0c4cf464d8bfa1e2a315c0890f1614e456c914b162e1e3c5ff8caf18ce081c8cc45fd8f0e1e0430e90e70cc10eae124878b075614e40e38529116214fc042870b0102073c8fb864d035a17f43ac862b14e51d6649888aa88a324c468683f1199d0eae38580810bae173c1d58563093e15721d5c78b07ae1e2c49883ab08a234343c5808901021c561ec8531882643341d0445187321ebc15887588757071c38580810f061e048fb8ac5093e1e4c5788aef0c4e1e2c498919b07561c5a1ccc1cf0c5a1c5a124c39908261c54040824901110e663c5808107b22a9c29c849f1a1502263c387e5040e1e0404484510cce104c3c585311a420e641ea83d9154e20ac29c80b31a151f9604480e508a2) (q (ReplayFast.packedGroup 6 0x189c16b850507a5016e044836d22521a1422387830f0217742eb85cf06c20d6c057855f230612cc13187290562016c03f8bcd195e42cc688407f86c20d6c131878b0f0a14ec86c8bb11882126412b8a9480b71e1459a89b715321a5c02d406181120db43c587850f0617742eb85cf06c20d6c030844722521a1403f80af0abe460c259826316b6270c5a08a9d01862ec429d8bcc80ff02241b691290d12009402c87850f060d841a9811d181a0a1c5a886c1158101863c18785004a019403f8061146d01fe2e78353022901963c187810bae173c1ad8353016202bc06c406180b22fbc08c83210b4201643c58121010a0204082815d0f762134016876080b3016403087850f060224063807f00ca05fc5a8406180fe0194090806100b2031c04487870f0a189c5a5817f82fe08ba0adc5a10642460203fc15b00c101960308121010a02242fb812100c2124403f86c10986133435c80810b321e2c1f983ed00b2031c04287850eee0d841a981e908a22dc440a884d00ca0a1c28589f880ff12ec042808900fe12fc1d587ab03d234ca1d5cd1705be344a03fc085097601fc0908061092216643c583f307da1ddc40a884d0eb901fe5bd82df16f1018603f81e900c10b7e3c28781229d07a639d808880c30204063807f126217842eb8061082202242ee85cf128613ec1db839e836302241b687830f02175c2e7835b06a6047406c847d03d105fe2ee85cf0d1a0b7a08ec5dd0b9e111c16f912880cb173c1a9817b02ee019489b4061811226a4030411580ca05da030c07f00c20454642878b02420224040802d1286337208ac07f02421e2c8718413235501fe02c812112621e1c3c285e10bae01fc2088b23108607d402c85e10bae24c403f8411022a04843c2808519be1e0c593809901122dec8fb8ad305da0c5408e83bf1a4104763c285e10bae24c420887871646048404c80850f161ddc337866d023a212c427878d214e028c47a80350066291c14b8936823b1d7c2ce91aa822b021404487870f0a182458081151a4101fe04480810f1601fc634839c80ff0edc044406180b2031c044836d0f0a0d841a991290d120a1c5568b171491016e0618bd680b3016c02c8061023a0eac0bf807f03ae046203fc0c700b2016c030811d075605fc3c581210112020423f81050bf200b44a185dd06c2031c081805900b6018408e83ab02fe02143c185cf06a613ec0d8828717b601fc18d85f50db219c449e80c9144d1b664ae80c9122119c604282f70af604fc3d6913d030917d618d8599019e03343b089231212211c17b857b0be901fe030805b00b202143c1807f0b321b6433889fb019624ba36cc9510196242a338c08505ee15ec09f87ad227a1d7203fcab5130e24b4226807e8bf317741b081030b9e0d4c6488bbb0bf213ec1438c9d0d761af44c3892d017611b22fccc910f0a1e0434492150dba326c2b8c4bb089911fe02c805b00c204741d5811902ff02140ab91f715aa04bc624817f010a345c3c58089010215c425d847e8ae342f43c5447f8742104c87b417f810a02243d58d330d7a0214059817e8757047402d8059018e0484042808906da020449887850f0617842eb836106a600341d587ab093e0a1c2238d3318921aec35e85f708fe15c4357883708ea10445554571810a32ec3c58bdf06c20d6c698826304ae42cc1eb810d13bd11fe65d8bdf06c20d6c343847f1a62098c12b8a86888f1a3489443ab81120db41d584470a631a2489444478756020408e808906da0034030805b018e021456a8d17088e04bc5ef8cbb05621d648598d308a5f44f43af4447810a1e2c624853b219a2c5c37143ab818e0d841a982870112020406385cf0bba13ec1d0841300b21e2c09080850f060eac68b8d33099a1af455a881b0ae10eae58b811d0c420eac16b8b328757022404080c70b9e177427d83a108261e2c6528c1921ee319a1c6c9a5142e041c5674125810a04945ef41e98f061e041ad835305b21ca20ebc0b30ab204b20d8c78b02420204689802d19210606044836d0f061e042eb85cf00a244a4346855f0e52075c3c7411d80b602143c3878106ca0d4c0228043008e04646248ba91942052c08e81810cce081c7ba82248303021408c8ca102421e2c3c38783082619740c08c7d041e277440d89d88303021404081ab04ca05fe65d8793049d047e4a589cf0216273208ec7870f02198c8708207082601f208cc0890f061e042eb85cf06b60d4c117868d01b30b642af872880c3175c1ad806101b2046408f918282331e0c3c085d706b61ca408e918281b30184044836d01021e0c3c080d90e5200342eb835b0232460a06cc08906da02042eb835b0bf101862ee8361018e040c0428bdf0112020449885e10bae0494208806101b1056e09080850bee0222092c0850112003c4d48cde810701d41ea405b818e02241b680810b9e0d4c0bd81770096016c089800c80b7016c04480c70b9e0d4c0bd85dd06c2040c1db80812121016e041805b018e173c1a9817702f6012c04289310f0617842ee85d706c210440ab80b300ca040c5ef84b1030224e405d8b148107016c06385cf06a605dc0bd804b010a02241b6808112621e0c2f085d7024a10444d380830301049602d87870f0626fc06385cf06a605dc0bd804b00b20484042808906c20d6c0d88157024a) (ReplayFast.packedGroup 6 0x7fc02b420183fa080402b4681809e10c41f244d58d0213548b9427d803e09f40d54781899611b23bbc401040a01aa3b1c1b9002a141c3acc19518ba06a4195829d004905e619a85b502f1148e0fa8670870b148c28f83848e771ca439786850ea90a2e02a86230bf2065c0c981df05f20a2a379c5b1065e1dd2377c6610cd208f48b946e38b46016428b851507091b661c383e7070614742d2857d08b20162367c39d0742130e2d184c28c5b07d428785f50c5a065a360c7330d3d1a8e8b287448d2f14e4237467183be07740c981970bf20be4338462d85f218b234ac61d03b90a2e311828b03ba19c6192862d8472015a2fcc1c1032517de0e081948beb07d428782a5032d17960dc85dc8bc3006c11081aa8bbb064c18081948baf07cc87f8303032d173e36f86e50a321c222a3c53907b114160f082fb03b9131e30e81de8987145c06c44918046124225fcf6d0d9e17b2167c2cf03bd12460d381e103ba0c8c14f823e88ff078411f81dc8517188c145423f847e0bec02b447d831a062c00a81b9007111de16d812a88a30c1431e87a9070d111e2d7817487ef005c1db89a922c20e7c1ce840b08ae14541f9c5ab00b10fb63b386dc8757198c3348f21034d0e5602180a519020da60348365860e460a1b0d20d0d9e44921adc5190e0d0d4e05884ed0d16121a156c2ad0ec50bf62bd90c5220e45143a3813f059207aa14ac2950d261bda171c5ad065e1b6c3ba42e18612190c3a942df8a4e040a117c7530c3245e43aa41e9804213d41d040f38d460c142f686190ea503be077800301e5072e206838281bb01f45c380d4804b009406e41b1804a45fa0d2c0250ddd060601291a882ff00948ae4157804a151a092c0251305036601287b681330094263407f804a4562032c02522ed016e01282fc80b300942f24057804a0da2017c2e106960b8a012c05b00ca0164012861f005e438c20991cf00ae329c86d8cb680af016401287830f02187c3c38663040e016c032802f00ae074415887290ab6473c16183f7188a13246164065804a016c02c861f161e015c3c387830f0232bc331820703a20ac416187290ab630d2030c14b04e627ca02bc05700c2322202bc059004a187c032852906b60d4c3c187810e520ac406c868519360d841b28c4d161e324402b8c9d0bba173c1c484c909ee1e143c1824d08da1a545af4065804a016430f8b0f1922015c030881708e1015e02c80250c3e00ba012c05901b2179c8e790e108260264644839500b6026406c8025193a1a2c64885e700b2473c64487870f02198c5a484bb099606945f7402580b203642f390e10132473c64484130d72009440b8394804b03642f38059239e026464490e100b6019403f80571162104c3c287830d0e326c3c987330aae00945ad86bb0729026602c80d90bce016c3c387810cc641245a4406580fe015c02d89312336325a02bc05b06b60d4c16d807f024a026402b805901b2179c02d87870f02198c5a4820721c2473c3c18af50e1a2bac1ed8ad10c5a072c0ab8abf00ca20820abc05901b2179c8708413239e47d2092c0d90bce1e1c3c08663040e016c4988124813303642f3805b0f0e1e04331820712620264092c1d1192d026602c80d90bce016c3c387810cc62d24674809900ca016406c85e700fe049426885290e2d04962ee85e100b203642f3805b0f0e1e043318b49157e473c1e6801518ba06e4090c0630079026604c807f00b203642f3805b0f0e1e043318b49157e081c8708437239e17842ee835b06a61c34313873300ca0f3409282db02421ef40e588211591048602d80d900b2179c3c387810cc62d24090908e824b03642f38059239e43842098cf51566346a090c5dd0bc2016406c85e700b61e1c3c0866316922afc8e783cd0f0a0d6c1a986870d4a0b6c5668ac715a617c451a406580b203642f3805b0f0e1e043318b490bba175c032838709a211dc0dc81950d4a12ca04cc05901b2179c02d87870f02198c5a48abf004a026431483fd0bba178406c85e700b2473c1e687870f02198c103805b06b60d4c16d8acb0396208208ec3eb08260f9208cc529219104564a08a2c81cb04244ce40d980b20dbc887408994f629f43868a78810b0b14126407f9856018467c805900fe0e0c1d1861b1316438203fcc2b00cb0ff402c406180b2186c8e7805880b7016431191cf01c901663c5805b010a02242f085d71262019420883eb00b230448a5806107a9019602d812480c331242098f5d21e2345a02dc05b02ae0604022811880b702241b687830f02175c2e7805b00c202c405780650abe329489487290d0a0ac405880af00fe2efc6578cb521b2020624c846e80ff175c05880af0b9e157c3c58b170bba175c259878318ce31dc60c8bb70a7612648638b3680c30164044836d010217742eb836106b60d4c5f88061093e01fc5ff8bad17de44a43448685162e0a1c60484b304c6292424c82571509018602c878b0242020465281b117d60b7c6068b17005a2fba02dc06100b601640328bef0f0a1e041b0835b06a62fc403f81b117c60b6416f82c3181a0a1c57d8ae50d822a9203fc0590f160484040849f17fe2eb40168c0d05be1d6425d844d1811016e02c878b024202241b680810f0e1e143c1878106c20d4c22391290d12016c5ff8287162e29245f58abb194a)))) (q (q (ReplayFast.packedGroup 6 0x5f435c80cd0bde1be44138833227a429c114823512f226d432a81850751033635c80891a561dec0c4818d119205f42f1836322e6347c4da82350be618a4853896b12de20cc14a818f12fd0276176877b0e62061c0c4895f0626063446485030112177c1af817d0bc60d8c04e8729075203348b987070e1226d435c868f046a0614423884f218a429c3a282930ae625fc067c6ab135903360448189030e257c0c6818b019a033c3038038819f06340c5803a819b00440098ba70296303a04ec7310bbe17441af8351013a1dd438286190d0a1cb204ec1870312257c281808903161b4c368898901de03243b38c0e811317440c3818906a2062c38580890eea027436686d30da203bc13b84d70592140c066810710ce26c44c480cf0a6d03360c3818b01de21d44fa8a25019a14de8898bec89af061c0c580ef0bb20d643858753031a05f40c485e306c628244768aef132e24d45708aa30ef615ec17b80cf0a12166c147831918061ccc60386fd22e62bac11a84550fd509de38585d106a21dd435c85d906b21d4c0c3817d031614b429e853701be0cfc072877b04ee042439c83ad140e1424407880109ad09de0c3818912a626144ca80c9051e142426b8803236e03ea06fc187031209da04ec0890bb20d643858753030e062404e80df04ef0434085871112c9037e38585d106a21dd435c818d0312243413b80df0e720424460845508922664329899081bf0cfc289829b0bb20d64385875301ca1dec29b852d031a05f40c485e306c6037c40a85ef106245cc37b87370fd620bc08488c1046a2662417c18d030e234411a8a0a84ef17641ac870b0ea6039419f85d106a21dd435c882f04ed24360c38189141a04244cd40e5830e0624072482f831a062439c8109063a23044bb84550caa266239cc18d030e234422a84491416194c501433f830e06240c5890d0212246213bc33d06760cfc29b852d030e05f40c485e306c6144c06f88150bde20c441191730dee1ccc33a8a0b0212266204ec70b0ba20d4404487750d7217641ac8753031a061c0be85e306c6062c04e9173103e1ce450488ed15de24d45768aeb0ef60bdc14d8513046a115413b881d214e054404f4739831a061c0be82b70582140c0838a2b145a234c39c8a28903f06340be81890316265c4dc89b71192244c4da82b705821ce63bd829b0a2608d422a90a704ef20cc41286f70e6619d204ec70b0ba20d4404487750d7217641ac8753030e06242f7809d058e0adc160873904ee20464db8107145509de28186b9031a05f40c4877d0536144c37c8827105e20cc8f28a77214e204406f881f020e167c2cd814f119226ac4d882770452197c36d8974903f06340c388d30a0208a4514865513ad20460c681871022041c4698501089228a43298a1a902306340c488c90a0211244da865313551ce616485d906b21c2c3a9818703121aec43389b90e6a1ce46918c950ecb187447446bb820e15ec5164503830e06240c5891d020e244a06fc77d0536144c40f86f8813b06340c3817d0312062c50488ed15de265c49a8aed0ef615ec14d85130df220bc4188a770a022bac3298ad70b3e112440a40898bb20d643858753031a061c0be81890bc60d8c0c583a90ef224544888a0911da2bbc4cb89350b4215ec06f8235046208a45758a3d011245cc30186050cae2bb45648ad70a26114c03a88110f1a027206fc189132e17641ac870b0ea62bbc2bd82f7030e28242d08321031624d40c688ed0ef205f42f183630a060d24853884f10661d9435c892d15d645cc2f780df15da180456484530a221faa06fc189132e17641ac870b0ea62bbc2bd8187141216840c58935031a23b43bc817d0d76144c57088150df6114c22487331592037c56b839719dd24b60be90a7104a062c49a818d11da177c1af84550a021fac2f785130e0e2bb2281c18714121684190818b126a063447687790bbe0d7c0be8297051e0a6c1498a3d15462bb4546892715d61154496870711ca1ae436a8add0eca2b842818af6925b17bc30386771592208c2888814924f178c1b1860322e52496050878d0fcd09e63f091e504f10586064828f237e058248ac18703121c4c38781149223061c0c4870d01cb0394507490b899211322c1c58323050d962c183649203168c27c48fda3d61dd2073c0e711eb16bc0bb48e585521aac38444ab895612b402c48a98c3a22a2471c39f08b20e8246cc6890c261cba466c3e708ae0fa245cc6130d0a1d2c3964451840a0254206864908a2192a458c3b723751b8e2bf916108be1b8a455c36f016620642ab83e38bce122a1f0c3fd07c50f7e1ef83db07c21b62454c21d03c1210e24b846e906f186c1f4482d831a0624034482b86be061c1a8818b004203ac4de80ec90431d9c330481b899a11c240bc0eb01de008427b47e58032023a3dec1870316007c057828101d51eee26584708f6f0e8c0d6860c8f6306340c390f88f5f06340c3801d0862023a31ac7330c691eae209808e8f530a9414e81a8812b08140cb40938126000404a4465807e00e428b846500b1140611a84550ced0a4614d851301f60a4405044fd8a02172c27e479386e20db41b785ab0882176c27b478f86da0dbc22c84408f170dac1b7858b0e9610423c3c5b502f51e1600980f48f0714f423742038a3a14541cf41ff8406) (ReplayFast.packedGroup 6 0x5f4289815103120d642ec856d133a1d4c38e831c82b703e404e818d0312042446084550efe218c2cb833f02fa196c32f899100ea0c740ad890d0a6e1b444c28995019214241b3415b8a26056a18ec18910c60d642ec856d0ad226744c983198d421d520adc18d0312230422a82350efe05f40a8c5c7103a028207cc18d0312027408488c110c60cfc0c3833d064205440a6831d06320ea44bb89850caa14dc4cc890d08aa0a4204ec1870312027450480f915d6056c0d9c321063a0ea432a8a7882b7062404e8997030e282444780f915d605544a082f70af6062c49a815b15da144c14d81b3031a23b4044817d0a160ea42d0875f109a213c40a90a7089208a42bbcad70cae29e2285c18d11da061c504817d0caa194c53c8ad70452167c22487ea855b1684285415586b2176411740f98316027449a815b15da144c14d81b30312265c0c688ed030e28240be83590bb208d422a818512821d4c3aa80f9013e04e43ee40f9911e061c5048189064203341d4409f82aa115411a87eb069204ec3ce91d7013e052c07c4155846a05520c2c23505360bdc0c2815582aa054c1a4879d013d061617b857b08aa08d4289829b0fd6171c0a8881d013d056e0d9809d111e062c49a8189132e06344768187141202242ef835f02fa0d642ec859d030a0a5c1478293147a2a8c54689270a6e2bac1d484550b4215dc3aa8705055a250435c8ac90af614440ad4577831624d40c48997030e28240be868f0d561aa456e89410aea143435141b3813a223c0c38a09011206241ac85d90ef21dec5be83a90aee25020c2c09d104e16740c2818b126a06244cb8187141202242ef835f02fa0d248b582f523ae43143df8803147a1f5c56e873d0e1217bc0d94803813a209c2ce8185031a23b40448927100611545754827911e061c504818906420c641d48537154516760c4809d132e061c50483590bb20bbc17b8a8d0b3a2502401c18b126a06244cb818d11da061c50485df02fa0d248b591d7218a200456482ad0e7a2b742ba850d01761fac0a780f890031e7413b473d8d1e1a9c4a0857b0e8906160c688ed046208d451e892715d50276044818d030e05f40c48503013a041c175887511a606142dc85c30b7a143428485110a2628845128a131456068c36883a90ae61cdc8538231046a272c26b8a288e6f177c0c382970526272c4f486ab055915ce2ef835f030e213c42087610d721c1434786a70ae51b462ef85d106be0d4436886d391fa1c120d1c18710ea0624187831513ea14dc1d44185830e0274083818d11a621d41758503011205f40c48185139608c414b81a307521b4c514877f08aa1cdc18789f50a6e28ac2f980a30f321efc24d4737852e08c437cc3490def1e7405146d3831a061c469817d0ca6195450d809313ae11243f9831116d224920d1c503052e06340c3810711a608c4175817d0ef20c548538349109e1e7405185bb0ebd06160c3809d020e063446988750a0602240be818906b217640c281a306760a3c14d829313ea28ac4f489271452115429b83a90b361ae436a8a250b321d8442688150d76167635487548b37061c083818d11a60bac2ef835f0f3e1c1c90686bb145a17bc3478745107a29dc28045378bbe17441a886d311fa48320d1c09d020e061c43a8089031214dc188830f062a0afc4eb89f50752068c32a8a290b3628b432f859d0ca30d7c1a882848b3b1d9c6958c9f0c4e43241eb8d068b370d642ec87530aef1d5438e91788a6f02740838185031a061c469808902fa06241ac85d90a6e08a411a89d71452194426b86570caa284c50d83a90e76114c2ce87530ebe1aec57b4537813a041c0c2818d030e234c17580890bbe05f4853834910821e7413b8a130aee27a429b8a2b055a1a3c35486bb0ae71d145164537813a041c0c3857713d2140c0c688d302fa061417582f5035e0d243ce82771426135c51490a710820d642ec85370eaa1ab42b98a208aef05f404e8107030a0bac17a81af0a0602e407e4573817603f229bc09d05d6041c044818703121aec516879b0e8a1a4c31489e9031e047a26bc5e306c618148b9427788a6028a0c2c1870efe1df45148927145502762ec8359031202744dc87530eaa061438e818910ce45e20c2c189013a26e42ec83590ea61d5434286190e5d03362e883510e3a23a447e409d830e06244af8313031a2324281873105da02744db829b0a26033439481850bde09dc114823512f219544da42778a260a6c3bd818906be05f41ac90a710661bec347869304c625fa0c2c29b0a2603343bd8189031a23240be85e306c645cc4da823508aa429c1a4879d220a21040c483630bc645cc4da87310112061c2ec85f1134206143a187470dd21a442bb8d27135a0e34344837f225e1cb20c2c18906c6178c8b989b50be226840c688c908aa144c3bd818712be05f4313838d030a171c0a9809e830b177c0c485e30bb215cc4d6837f08220f34024842f106d03363bd8189031a23240c3895f011217440be85e306c60d4469580cd0eea0ea42d081850bde45cc4da8235073506160c3818912be16843bd818d119205f40c289b5046a115485387eb10661cf437d4185830e06244af85a10ef60634464817d0ebe2124426884f2292429c37d82290e7a25e440a8657089226aa066c77b031206344648089030e)) (q (ReplayFast.packedGroup 6 0x2874349826313c901de07c8089030e062409781270a16104c0c6818704ee19540498b83052a235c03b89dc852b06340c383590bb21d5414a807710a2055214ac86923d5056e049815a84ef17641ac818714661d5443b818b123e03ce07989eb01722eba093c7310e52104c0448187031204bc2ef835f031a1d9c30c8c430e5a1a1460f8705024e2e0c049865504423054328827113ed049e0c38189025e022461f835f030e0d64093822f0caa276c349826313a508be1af818706b228c4349826313d5049e1af818d030e0d6403b88d50d26098c46740f98112061c0c4812f031a254c4af8861117603e44b0815512ca1c4462387290caa194c11740f98312061c044812f01f2049c4b2422f929a024c4ac815b80ee2e0a093c5d906b21d4c30c87550312061c430818b121203cc350894f12b602fc5d740f98cd6061c0c4895f12a604bc0448c3b0bbe0d7c39887110c52311c4a587290ece18643968c430d0a1c1461f89630d261ba44a7809da38e30da044c5df06be06340c3817d03120d642ec818b0112027407c810d0216242445d812712c21dfc11a845502b608bc1d4850b062a1d4c3af8965108e212c89e856d05da431453b87e90e8a19dc289868f0bde1c244b1422f82b6062404e80f9021a06340c3810b1176049c4b084550efe21840be83590bb208bc13b8501104620542b6856912ca256c3a987550e3a1a8213bc09d01f20434085822f02b606240c681871176049c4b084550efe02242ef835f02fa0d642ec85ef04ee1ae43b387531a5625942b682ed0c522034407811f218a45243a2868f0e12258c2f982951292063c4a742778312061c43085d106b217641a887750c3209dc2b6856912ca0c644ad4277845e06240c681871176115411a877f02fa1932117c189030e21840c589090a12144c4ae86d112c5056e0c4809d01f2042c086818710c20d642ec815b05da0b9c4b2894f01e61d520adc0f9013a04340858187031216541d4859312b2197c4a6831103162424430859112ba1b444b1829b031a22ec093896108aa08d43bf817d0df1049e04e80f9021604340c38189024e16542c983a90ca62562093c09d01f20434085815b024e061c0c488610bc60d8c8b9815512ca0bb42b6877b0bde06340c5808902fa2054407883f0f861fbc3a2822f12aa0ebc1b9827712c6249c02042778d1e061c0c485df0bb21a4425c895a845f061c0c485e306c645cc2f7818d117609dc26b8963129208c424d415b830e062c0c489090a22144c4aa827712c5049e07c8187013a0434085818910c205544b282ed0ef6063445d818b121202240be85bb0892114c4ac89550ca6195c13b83a9129a258c18a822905360e6a07cc09d011206340c3817d03120d642ec833f01f221b44a988d10636056c486829b024e16ec22a84491416280c3298657045e0ea44ea80e5063e08a417b839a824f027419f815b121a144c18d8187031203e44a9856f031a2344044817d024e0ea42ca88150b8e21343af833d06cd049e18d809d067e056c4868513030e062407c89530ade05f409385c7103a0634468853514060e5c32a89d5045201dc0504397830e03e418d809d067e056c48685130312254c2b7817d024e171c0c6839711a114d618d809d067e056c4868513030e062407c89530ade05f409385c7031a23443298397905e0d9e40e80a2824f02740ad890d030e03e443685d106a2164429a8593140e280c3298a0b024e19641b382f10eea1b5c2f642f18ece0bc21b3c187072e10bc4ff85f119f90bc62ef85d106b2176427b84ff0d1a02c439683190911049e07c8187013a164c50186530bde03e4417818714160634468850110461e74093415b8636061c07c886d013a06241b382f102b616442ca8a070da20ea218dc18701f221b4044818906b217643bc877b16fa0ea450780cd819a1d52178c18701f206244a9886d013a0cfc2ef835f0a1a14242888a05140e27fc36883a904ee20bc2ce87070e12239436a86a713c227c407282f101720a4c18d88388b3b09dc417818714160d9c0c688d10bde028c3ce88230ced09de2f1836304ed0d9e0c3818d11a2178c1b1845508a6282c4ff82778c0245ca0adc09d030e062407c89530ade0634468817d0bc60d8c2e3881d02b6282c8b989270c0227244ff823104ed056e0c380f9031a234411a8127830e063405188d081f306340c4809d021223040ad899908aa08d40c3812707521de407c8597067e02242ef835f02fa0d642ec875f1096213453b86770bde142c3a980e50ada2054289890d06ce1c22285c3590bb2186439d43678d1e211c862884d02fa06242b68745102a0bc4286897b0d56264a0adc1870312049c1d4877901f2063404e810910c6165c19f80890bc60d8c0c591730bde05543af80e50e522124426884f0ada34ac8a4815b121a249c18ec6010081056e0c68189118205f414d85130df6205439f8449214e2644114865712ed049e07c818d0312027408488c110c6165c04485df06be061c0be815b13321954329864f02aa25dc4c88093063a0394114807308922e745d3877b0ece47ac5d287051742243437586ed024d056e0c4809d0212218c19f80890bbe17441af818706a2062c0ad8367121a14dc368898501de032460787670da50d9e0c68189021223044bb807308aa08d43bf8597067e) (q (ReplayFast.packedGroup 6 0x308c0078bae80ef061c0c4812f031a0d642ec8089010601dc0f1806f027e061c0c4812f011201dc0f1818d187603e460d8067009230bc00080f280ef01dc0ad813c80ef01dc1f580f906b20d8c0448187031204bc61d882d009230bc1f88c23070e00240418c1b0ba20d7c0c685d906a20f4415d870b0a721d4c628815f09521dd461f80cd0e6617b432c88fa857702240c38189025e311c0adc0f90112061c0c4812f00ee30ec1f5882d009230bc0008c1b01e7142c3b3802d188501de0418089030e0624097818d031601dc47588b711e603cc461815b188d01de1ac80830112061c0c4812f031a176403b813f8ea6311c09e813f02bf057c388870d11e1057e4778713120d04fe0af813d0112061c0c4812f188e17641ac8753010603e460d8c3b0ba20d443ba80cd027d057e2f185d906de0dac20840cd831a1a0c066413f810602240c38189025e03e460d8c3b031a04fc066cc3f0e660334477413f86be0d642f185d906c60d442f6861b185e104429c8c5109521abc3688482827b02240c38189025e311c04180f91836063447680cd858a307a03bc13d00ba01dc28580cd0c3e0fa430f8083031a21540448187031204bc1af83590bb20d8c1a88767085e310c61482f122f223fc3aa84c90e5a1a3462840cd80ee061c0c4812f01120f5c617407781f2061c0c4812f0112306c0e780770b2e1c2c0418089030e062409785df0ba20d7c0c6835103160c4c06688b30ade0bac09f87ad235a1f7c402815d0596150406384670a161d9c62184fb050e456a066c0770b2e1c2c1ac80830112061c0c4812f0bb2057c617861f0e7603342b782eb027e150c40287ac819b30bc1b783130b2e1c2c1af818d03120d44066854310161e440ae80c70196032446388bf0db60a1a066c18d03120d642ec856d019a232a0afc35906c6020c0448187031204bc1af818d0bc617641a883cf0822056c0af856d0ad214ac46588c518a212a43aa415f82b601dc18985970e16020c044818906be06341a882bb02be150406380cb0192202446388bf109a0a1c35c86db0eba1d6a15dc4670106061c0c4812f011230ec07c8c1b00ee177c2e8835f06a2062c2858767188600b400182bb17c2007c14288168577177c2e8818d0312031c06584fb118d056e03b83130b2e1c2c04180890bbe17441af818d06a215bc175813f0f5a46b4402815d0a82031c06580c908ce142c3b384fb050e239a09ec0830112061c0c4812f00ee177c2e8818d031622d446d88df117a0c4c2cb813d0ade0bac09f870b0f5a46b4402815d0a82031c065846711ba142c3b384fa827b06341ac85d90ea6311c38888e0810702240c38189025e03e403b808307d6306c0c6818900de078c0348043170601cc0e64083830e0624097808900ee063404181e3027a019a041c089030e0624097807702b630bc0418b83008631a43d8415b830e0624097808901f205540ad805d183611f460a829521fa2e0a14ac189031a1e942ef85e303161ebc0089091007209de0e283cc82ab06340c4815482b702240c38189025e01dc416813d808601245c18083185d03ce0c683590bb21c2c388875311ed027629c83d680ef03cc0ad8077013a1c742ec8359027a1d520aac04900cd04f61b79178813b061c0c4812f011203cc0ad8077013a306c07cc18d031243fa04ecc3b0bb20d643aa8c2f0ece310c07c83eb013a20b207cc71d030e178c8bc878b10dd0276000802c80ef03e404e82eb02b61d5c0798077030e0624097808918762dac2ef835f02fa062c3b3861918861cb434686850e0a30fc09e8c370dd219bc3368a2b124215bc36286c3061e0a3c2c885090fd504f661f82eb0cd606340c3818b0bde18241178155145624844f688d50ade02e4280913f027908be1af835904c505560c681870316055451688d7124627bc28080b910461ed415d41558bbe061c2ec86270d261a444f1912d13cd02760ad80f300ee19ac0c38189025e022461d85df06be1d9c30c8c4302aa283c39686290d0a27343828c3f141a1a4c374809d13c105560c3886d02a9056e28580f2824f049c388870f145d049e1c78a0881e7061c0c4812f0112311c61d81270e6630fc2e8835101e608bc504886d13aa1c340ad8a10845f17440c383510e221c3c43a89d7145e056e3ba865b11d103ce0c38189025e02246238c3b024e1ccc61f85d1031a0d4411787110e1e21d44698a2f01e61dd40ad8a1a845f061c0c4812f0112311c61d81270e6630fc2e8818d06a2282443688d10e1a03cc5088a030eea056e32c88e8824f061c0c4812f0112311c2ec83590ea601dc07c8b6b145a283c2b7871305d628e4093815b057a307a0adc187031a235c11a817d06921ed409f41278316061c4918879051e0a6c4fd8537146d03ce103818d030e104c0ad40778112061c0c4812f031a0d642ec80770ea6311c0798127145a283c46b871314721954329822f02b62772093c1870bb20d6403b8753011206240978c4701e630ec2e883510e6630fc13b8a0910da1c340938a1084ef17440c383510e221c3c43a8a2f024f1dd432788e881e7282c5148711146501de285807701f202240c38189025e0d642ec818b024e08bc48f8877146603cc3aa422f830e194c4388155143d049e30c8767030e062409785df06be0d64398872d0d0a1c1461f822f0ca6) (ReplayFast.packedGroup 6 0x62418a83a90622275c15f818d11a60bac03b862502fa19541c78455027a047c3218a170af2051c411879d0ff2205405083f5083a197c50d4147831a061c4698455027d04f622a81eb0dee1f2a09dc18d030e020c04f810700ee06243bf877b071e28b431e863f00dd049e0c681870106027c08388d3045208d44eb838f0caa06340c38083013e041c4698235071e01dc0c4822d023e18fc08a8729024e2e2464f82c3197104be0c38083013e041c43a82eb0a0605f40c483590bb204bc2dc85bd0a1214342898511144a28841658a130da21cdc1d490a70ae61c2c48a86a70ea104be0c38083013e041c43a850300ee18940c4812f051e0a6c14989f5059627a429b83a90272045435d89150f3620fc41a913d0276166451286d50636166c1c7413b831a061c041809f020e234c0be881508aa1d841c786b9063504e603b85df06b217643cf86a911b21d42097c083013e0bac281817d0fce429c8b583490f9229dc42091d7025e04e409e87eb027603f209ec083013e041c0c3818d11a60bac03b86250b6e19d41c7813d022a1d1c09386530caa1fcc50d413d830e020c04f810705d601dc31281890c7e07bc08f413982fa027c175916b025e1f9c3c6818d030e020c08380a111a504be0c681870106027c08388d305d601dc3128189089e11541c6838f0c7a190408a82fd023d027e041807706be06340c3817d03120d440c5888f141224d44768139068a0c74165877d0a2604f445c831907520c842d0809f15d618440a38ad70cae29e4474822900e61f9c0b087d1025e08440cc8284828f05f4041818714120634476818b126a0c74165877d0a260d1409c818900ee04f444788b906320ea4190809f15d616840a38625089201d4492822d14b618fc08a857b102a20fc3a4413d831624d418e82cb0a261df41a28139031a23b40c38a09111e020c03b817d03120d642ec813d15d6061404f8aef06421d440d9c2bd075104f60c38a09010606240d9813c868f1a24892413d863a0b2c3be8345028e04e40c680770c4a05f40c4813d214e1504420806f0c7a04542bd8748827b062c49a831d0596144c3be81470272063447681871412020c03b862502fa0624116822914b629e409e86410caa045456783a90af61d2422785a122c90c761a2814702720634476818b010601dc31285df06be05f4413834716ee1c242f784d715d61fb418e43478106209c1a2814702720634476818b126a061c504888f00ee18940be818911720c641d48779068e2bac11a809f214e16f4286884115ba1d243538aee868f01dc4478366868b051c09c818b126a01dc312834705360a4c1658a8d068a1aa4355811515ba02ec4a24345831624d414d82cb051e04bc14b8a3d068a223c03b85df06be0d642ec87ed06c22bac3a885350229051e0c58935111e01dc2ef83590bb21a3c2ce8aef0ea2051c147829b025e0d8416541478d1e062c49a850b031a23b42bb8a5b045a04e40c58935010605f425785c30b7a144c0a382cb0f6a209c1a444af80ee0d642ec868f0b3a2bbc3a88613031a23b42bb8a5b031624d444780830bbe061c0c487d5159217cc2bc8575071a2b741bf90df095d17ce0c58935027224122cec5f305961a4456e859d031a23b42bb8a5b045a1a3c09c80770c4a177c2ec84b906fe07bc56488010f9517ce347818d11da15dc52d822d0a6a2bac3bd8139031624d404185df06be05f438488270fda180451e8ac9052e20041a4459d831a15dc0c4806e8aef1a3c0c688ed0bbe0d7c09e81150a8208c411a8a3d15d61fb41658693031e2a322a0c13d022a06344768187141201dc29a8aeb0c822b3c22785410f1a028403980750aed150609e8115031624d41af83590f66226c1318a8c8a6b1dec0c688ed031624d40c38a09010601dc31285df06be05f40c2845505961c242f7852fa20614ae37b8822827b04e40c5893500ee18fc3218aeb159e15e409e87b30282142e11780b9151904f60c688ed08aa08d403b8625027904e6041807706820d0c17982ef02720bdc52d8a8d15de18fc575818d11da11540c5893500ee18942ef80a30fba1e74286851310462b7416586790bde2392280c749089e459226bc23508aa1e2224dc63d12210f46227880d0fee0fd21d7c187010601dc45c8397017e042419f86a7140a02ec1e840bf81060e5c19f807711721a3c31281870312218c18c83a9075e1a9c354899312f602fc1e8cbdd0a7e02245e443af830e06244a983210b2e0394488856d075e1d021cbc07711721a3c0418625030e0624085810d10c20c641d487130b2a0c541cb896505da1d0c1d7c52f10690e5e0c3818b0312242435386a912b6253c05f8bdc84b7061c0c4808300ee22e443383190752257c18985030d1e05f415b8915058e1a9c35489ad12fe0a4c05f916b2272096a1c7c187031226d40838a2886cf0c3c18dc5df06be1c1c33d8076863317441a88775061f184447442cb81060b2c57641158106061c0c4811485e3177c1af83590bb202ec05c826309662a2a165c18703122042097c083030e062455189f102122612041c187031204bc03b8083031a0624206820500dd0af6309871a8577013445441db8c2e07dc0ed415f8d1613a4245415b886e20da09fc2350ce904f653b867481e708d422a8b12819b144c8e140898c2a012420083e68107)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x195408d40cd813e061c0c489530ade063446880bf01060cfc14d877d00ee18940be80cd0752033c08d844f08aa11245008a0b1406190431e8657023e03944ea82f30e8e0c7c6c4411b8106027c0c381890752033c2ca89530ade02fc19f85130efa01dc31285df0ba20d7c0be83590bb20d440c58815107e1e6c07287510c262364397868d05e2046c063828709f60eb2067c3590bb21c2c3a88910819b027c0c3818912a615bc05f8083067e144c3be80cd030e0634468817d0e721932066c187013e01dc31285bb0b26280c3298a0b030e0634468852b027d02fe04f808300ee18942ef835f031a061c05f81090216234450680cf019a1c243f685ef141620bc09e40cd813e020c05f8109030e042c506886d0ade01dc31281890d1e22e418c83af075203942ca891105ee1d2441a913d019a0cf43af40cd8d1e02fc041809f021604240c38a0d075e039417b856f00ee18943a4883f019e061c436818d11a2177c1af880113fe181c06640cf813e020c05f8109030e042c506886d031624642b780770c4a06244e480cf0d1e22e418c83af0752039448882f70e9220ec0d787d7140a1aac4f080b917b9033e041809f017e042c0c38109031a23441188a0d00ee18942ef835f0e12033c0518187031a23441af85df0e12033c2f7818b123208c42ec87990f3a06bc3f788230fae19e45028a0b0c0227fc2888672819f11542298a0b0c0227fa05fc09f010601dc09c80bf019e053c19f818d031223044b48231052e0d7c2ef87090bde189433d81471331053e1af85df013e02fc38485ef010601dc0c38189021a25240a7867b12c1053e0c3818b0312020c04f810d1212063445d8231052e01dc3128147a366440a067c083013e04e41af85df017e1c242f780770c4a033c0a7818d031223040a38998829f0d7c2ef809f017e1c242f7808300ee18940c681870312043445d8961028f08d409ec4550a5d04e60c38189121a04344b140cf813e177c1af8189019e266c05f87ec819f027c04185df06be061c0c4810d12c60e5c3f640cd861e1c1a04fc077013e033c06641158296054c8e680fa819f06240c688c9045a08144b740cd830e062404f895f0316244c0c688c9132e020c0668115029601cc03a89791356197c067834105ce25fc09c82cb0a2603ec0c4809f022a061c4af818d119201cc4bc80751356197c4cb8083075204f40a983130f41033e0c381890106027c066811512be0634464807312f201d44d5865f07521de409e81530296265c189818b1226177c1af817d02760b2c06787e105ea44f40d7876101f61ae428687050d4e26b209ec189013e061c4af81150106052c06689970626062c489886700ee05f41ac85d90e160adc3a8831907521de412d82cb0277144c14d87a2825f06bc07d4115819a04ec0c4809f132e020c0c3895f0626062c489818d1192219c03b817d06b2176408a870b056e1d4418c83a90ef2096c0974115819a04ec0c4809f132e061c4af8313031a232403b85df06be05f4050879d022a04f41658705019e1e7c45c897f16fa0b9c1a4413d8312063404f88c90276061c4af818b12260d7c1a88291018e03241438988822b06240c6809f119204ec0508795227a1e744cb818712be0c4c0c5891301061ae408a82cb05220324065814f131226c43b086db075104560668189013e265c0c3895f0626219c03b817d019e04541a482e905ce25bc4bf863b027a04e208ac189013e219c0418077030e1de40d98b7c819f062c0c4809f1226219c1478293131225fc29b8138819b04ec0c4809f132e020c0c3895f0626063446480cd0b6e033c0a383a902c202843ca8115227a11aa08ac0cd019e062404f8997022a0bb43bd818712be0c4c0c5891300ee18942ef835f02fa1e5c3ce90c506921d0c14d868f0e0a0b2a0b0c09f0312061c4af818d119201d44d5807312f2020c0a383a9019a033c09d899700ee189432b82ad20fa0e3a0a3c189030e027c4af818d119205844d5814700e6197c4bc4147813e062408a80cd030e16dc4cb82ed0ef604ec4af83130316244c0c688c910ce05f40a341618312027c08a80cd030e16dc4cb82ed0ef604ec4af83130316244c0c688c910ce05f403a814782c2262429b812f85960a6c49240cf822a061c0c4809f12be0634464899710ce020c03b85d106a21c2c164870f0e6a04bc1d489ab0eea01d430888e91742326410e8092819b062404f8997022a0bb43bd813b030e257c189818b122606344648867010605f4067870f075204bc4d580750b3e058406689890a6e0b2a097c70b0ba20d440c381890106045404f89970e1e0ea43ba86b910ce04bc32c881f027b1b342f640cf8312027c4cb82ed0ef604ec0c3895f0626062c4898867010601dc31285df06be05f43a38835107e210489e90a7051e0a6c1498989059625fc29b83a90b421d8440a86b90a1a033c382413b8312027c4cb818712be0c4c0c58913031a2324433808300ee18942ef817d0b8a16fc227845508920e341c789ab0c8218dc31e811512e204bc3a38841214e0a5c147829b12d626241658603097d04be041818703121c3c093c6530751027e04180770c4a061c04f8503020e049c09d812f06760b040d182cb0a2604f408a86bb0f3620ec0d780b701f904f6041809f0a06041c093813b025e068c1658513030e) (ReplayFast.packedGroup 6 0x168c2bf85608627000c1df803e85fb06245fb42fba1a201b217bc407015a01aa17ac3330dbd0bce0d58ceb034d0bc6139824a85db0fa446683f285d717242e584b885d317542ed84b885cf1d9c39242e19b2e3f4c6e542df8b5205d2167c2190a090b2e161824c858308640d342bf885e0fa436783e4857b0da403542b78dce1a720f5c57d0b0a0f9a0c1c1eb030637620f5c49503d50abe024842507f20f92156c0b11a690a6e2098ac307d10a4e00b83bf073d0a4627a828f80420e7a143c4b70ba612d212dc4cb20d508d613284bb029d08c61f8837d23560e2c8d7422d8ac201da0f7c2c7049907ae2508d448307125424b8d488277060c09d417f808a05fa0e9c36b0dc506ce192862c835f12447ab41a58db20f920d1c0770349020e17d8082830b1864895417d8c3220820b0c0b11159054e02483e082a301243bb414f8d12442a0a6c68907d9051e1b88818819b007c06640e7865a039a09fc51f11c904f602787ae82730cd43c3412f88fa1d8a093c36b0709047e15782de8237162c170411586de4452085c5290976122a084c00d007602bc07dc2ab020503ce18485870ea5039631082ce81bf159c2e48564819f134c1c940cd850206aa05fc2a704c502860c1829322d5027e102819281071c8c0e94077830e062403b86250106027c050810b021a033c1d480df017e16dc2dd859312b203344b282ed0e8e20f453b8189031a061c45d8653027e2582066c1870312020c06783a9013e0284086810b00ee218415e83590bb2033206fc1870312042c086886106b2176438580df019b0c643a840bf830e062404180cf075202fc04f80a10216062c08689090a26063445d877d00ee18940be80e506720c444a680fb019a25943a3883f102a115432a8960819b01dc05f877d0106027c050810b021a061c0c581891212144c0728339019e0ea407d80cd0f9a0afc19e818d117618940be81eb01e6047a07dc187031221841ac85d90ada15ac2b4896512ae256c31c82bd0d421d42072c1870312020c05f809f0142042c0c5810d1212144c0c688bb0efa01dc31280e5104a03ec08f82e9045a03342df856d0ad625944ab863d0cea2582066c8410c4a061c0be81890b8e1d1c066896481f706240c68187117605f407d85c7089e11544ab864112c103ee0c381890211039605f8083013e028408581870316062408689090536063445d877d00ee05f407d811f01ca04262b6856b12ca190c4ab40e5810606240c3809f014204340be80bf0efa042c0c688bb0316242414d80fb023e144c03b862501ca2594079c63f01e6258207dc2e9045a429a072c0bf0106027c050810b030e062c0c4810d12120a6c289818d11761df403b862502fa0bb43a390a7107e08d4116881512c2047c227864112ad033e05f8083013e028408581870316062408689090536144c0c688bb0efa01dc312817d0e26165418a80cf12ca15b41768747107e210440a90a7089e1154116895712c2190408f40cf81420c5404f85950e2602fc041810b030e062c0c4810d12120a6c0c688bb0efa01dc0be80cf0ad6255c31e864312c2047c11a82e90735033e03b8083013e0284085810d019a0c542ca8713017e061c0c5818912120a6c289877d06be05f41a887e90b8e44f48db87610d721af44a880fb018e0a1a066c189031a061c45d844f08aa255c31e89608143027c0c38189010601dc05088b9019a04244368319075216540c688d10ade1a3c05f833f0a261df4312817d019e0fac22783d1102a14fc29d883f1a2a1d04037868701ca18ec2f640cf813e020c0668109030e062403b80a1117221b418c83a90b2a15bc05f833f0536144c3be8a01019e190431b811f05e6241405c89e1083e17b43528a04819f061c0c688d102fa282c41784550c9903360c38189010601dc05088b910c60c641d4809f12a6165c0c688c10d1e02fc19f829b0a261df4312817d019a033c4cc8115068608b44b686410c7e263c28080e4822b06240be833f031a23040c389530b2e033c4cc8321022a113c08d849b131d033e11a8455022903360c4808300ee028445c809f067e15b42b4852d01ca264c356897b017a2f72050c0770106027c09380cd021206242b5898f0ad2264c0c688c1019e266422a8235017e0cfc14d85130c4a02840a580fb0b821e9a050c18d0312230422a82350bbe1764050879d1046440c2f884b906fe2632093c18d0312027c04180cd02122304067899908aa08d42cb80bf067e0a6c289877d02fa0452067c189013e020c06681090b2e02fc19f85130efa01dc0be813d024e25a406785c7102a207441f8139025e25b209cc13d0312189431f80e51026063c4bd412f831a0624460822d0145033e04f8083019a04240c4818d118202fc19f829b0efa01dc0c3844f0892263c4c8864112da194c11683a90642033c08d412780ee020c04f8109027a06340c488c10b2e02fc19f829b0a261df40c3817d0272113c224898f132218f4072812f0e1a049a097c10903120634460817d067e165c09e8139089e263c31e80e50c8225c4118862502361d1c0a6812f107504f60c4856d0ad6039431e898e827308c408ac11502a1046e0c68189118218940be85bf089e263c320863d12e2039485388410e8d03360c3818d11a2020c03b8189019a20bc1168229023e27543208a01089e)) (q (ReplayFast.packedGroup 6 0x3c4a06ec0dd0576003c33a8003046e0fc400185c5092a388c13480030492389a33ac66f0cd519ce23385608cdf000c11bc47d046d19ae0078e1a8c8718647e341af843218740d743158d06190a15dc0dd08ce066415d85bd062a003c00180070cde02bc5d782be862b186c2de810508ce002c00180070bda003c335842f062919be0058003000e1952335c65f0006001c344866b241619b65de82be8cd7000c0038bd9057d197e001800717720afa32bced3015e3d1232ac42f0c360afc1d085ed06a20d8c2e885df027a089427d86d70cd116f631185bc8c871bf43594641840e06721e9c14300d90aee06e80030c860aec007852f07e20f4c057864104923842320c0af07e2002c0018655092a38348bc86210ad600b41ea8e0f082607a21e9c64305760374007852f07e2066432b84951bea09a400183d30a72190232bc64305760374007852f07e2195600185c48577190c06e80030576003c32a8467020a037c720800b0cae39cc29e82c7216a39c40f4843d1a8611bc24a8e6f0d0617b430e865d005e38bc1078a788caf003c6f64655801e390400580070c32061473890b5058618a471746518016061481f464381ba000c32183f1001e033432a800b030a09a43288e4a8cab092472646518ca23922321c00f019a39021ddc0030876001c1de83ba8c6f18dc321465383ea065a18ac3150741194624a81588c771bf436e42bb87e20aea2bdc1c5077e15ec18945c1819a14222dfc1c50a1d03ce37e81970d6603cc358457b823e183211bc5e51faa06e462e81a9032a08dc19587a900ad0a4628381bb0eb1048e12b86c081cf18848bc40dd801e037407381b90245039e07385090c9a390a073c0e70006001c5e582be81cf15ec72083f107ae14fc005800301ce39e4148802d1ced15ee15c80e7800e2f2c3218e3081bb039c06e447b8c3616fa073c00b0006001c217861b106e0e8423d85ec81bb003c31d80b3000603742e08dfe81bb18ec05980e70ca234f40dc857b02960372328c0030b8306e42e046438c3a148a31dc0b10166002c31d83f10c8614246ff864d819a150a321c3d70a7e1064320ce4d1c4e18fe0668df88c7737b472080cd1c35048e0018195032606a40d385c10f520cac09146398a4618de0fa82fc86b709840cb4123995a0092071c0e30245033613787fa81171ad435782a906b500de01b80cd011607a42d98efe857f186c15f45c1832a17040d44631858e42d2316ce9504de3c92303c7310c0d18a685a82710562092c0f08251040e42840ca46278c3e437a303c2510d690a460c28e78811707a401b808b0199087627a908c82771df409d40e38006038a0f9cf8101623a6201bc28109ea00dc14840e3887a087484680e3170103960f980e4806f06a401b80ee8be307d426e45a184ea392a203cda9016635aa091c1230b410c6e203831a877702941c28069077617c2301c4a11c61037600181a9034e099406e443b89de10ec1d046018ab602222f9c5af011d17c60a180588213042401e45ef86121c9a218c003000e10c22e3c0350739037610380dc8b8b11b425d8630857714ec1e9412380060aec10e843d02462e0226eca8303b90ef626e83bd073d170e19582248b3f1ba4266862e88631a04218813d0b3d170613291e88b7f000c003847d057d16f6001800701f20afa1d6c0030759039e0018007211a08842f0843d01ce025a2ddc0030b730b0c1d78ccd03a116de16390028b43000c003843d0576423410e8097064e23d22cfc6cf07d11676007857a8b37174c2ed84110729166676780b12089165e76380b12071164e76380af1e750a8e15187088b1b3b0c0578f368a17142c05980b11d1515ee72180b11bcd0b4e16981e0818303040874577816602bc76c44b7896e3c222bacde5016238c22b9cde90162394a2b7cde3016238722b6cec1029e3afa2b5cde5015e37f225ac4b51bc5144628880b11d2515a675e80b12021159e75880b11fd915967a580b11d19158608280b48a8738740598dfa8a83106c87b423187e20f5c8d78469046108463e782108a6f39d40588df28a6b39d40598e0a8a1b143405980b11d21142629a85090162378229ac10501661422297ce05015e37b2296c41b235514ae0078e048a4b003c6fe45119e0602bc7b8450d9e0202bc7b7450b9d9202bc79e45099bde02bc70345058b6605da281c413138114063b3872e89af14f425fc2c71205124624b8490896f02bc7b94241848245ca25ac0af1bf512be24c8780893720142a14491892a38da235c2c52165115628e85212121114e12b82ca889f134c13980d48893003c71b4425841e466220fc063007110760078e4286d3104c1b443f99fee3d4c161902887eb081c8e0429f83560a7c0d343f3814a00e21f6c0a500cd0f8639987fe87a3379c0578dfe875f0b0c0e743ad94de06a21d4cdf5015e38321cdc2c5039d0e5e70580af1be50e3e6f880af1c110e361e28380870b0294001909101f703ec01e433b867600e21b0c007014a0d842d4808e86fb08ec02b43618006001c1b04369840e42c21b3c495092e398a1b0c0a5069342c40478345866205da1a0c53b01010cfe2658392867b08640d5433b8206149401e43398a2a12c2190c5c90ba613e218fc06700d616348c1431d80ae45d42ef84f88637103c02c431989d60e7a18ac3e907ca) (q (ReplayFast.packedGroup 6 0x9322decb31032916ee77280af1ea9165677580af1eb512d60ca8197036e080221dc20518b90ffe1cb856b08760ffc0578baa859f380c0578dea84b30964167800f1c990b3e15c82ce8893003c73342cf84b20b3c0078e3a859f041412c800f059e10ec31182591d0631cc73942cf800e2f742914259859e096429e800b001e435454d82b51c9213247208e4b075b186c47441bb83760eb212cc66f04b21124163853d096a125c3c144b5938e12d471244d7812a4062224c2b90b8e11240f7825104ae065c26b82051c690b3e167849381b20d9e0078e3e859f0b3c00783670b760364716436781b20b3c249800f06ce386429b80d900160c3c3418e610bda186c6398e5c86cf03641b38782896b1a0c25a846e8ac31a0c37e86ae859f003c08280d9059e38fc29e80d900160b1c70c90b51cca1d941b3846e8a6f42d473242cf8c3a000c00382cf0432078416e81aa896b123424dc24d0c0e1c5a16ec32305b9124e16382c91fb510ee30b800707fe07dc21d4379899611b41bc833e856b14ec15a846e88030c8419c437b800e2f1429140d988ce036215ac37b07ad036615a80d10c52036217dc5d507290bde0078e2e81130224200820505f6025215ac66f056a0bdc06380d10016000c0038655091f003c720447b801e38a215ac2f701a2003c15a80db1c890ad63378e1501b2002c3668e4d030a0ad4725827522ae392217bc00f01a2000c00382f70cda390217bc0d107a2000c5f2426781a2036606e800f1c8d034600782f7018e158406e80d101b2099c29a40d981b2033417b4431a3d2025206cc0d901a210c417b80d10cde48047c04431800608dc2a140d981a2036473b42f781ba034429b862901a215d406882f6885b3bec0578f688627002c8f542b58016414a159c6931bf109763a586b481a303442de8312821b09c48d840d1886203340078431018e036406e84b505664804068810d0cde036c216410d9f0a193480a40d1899a09cc0ac859f240a18bc125848f056a1bc4238825d021a1f6454880d085670c4c159847b1c250ace21884b506260f3c15980db08f6387a159c4cd04e605642cf920504963f4c317849305661bc423886cb04ba165424d87d2896b0c4c06c847b1c4910c600784b50d7a0c4c21882b90cbd10c613880dd072e15ac30a843123621a8235ec00f0626036425a86bd0c2a10c471c86751a961b1616190fa8d7b03740078e80896b003c3378e13057212d2356cef7015e3d922e3c0070c6d0c4e18980cd0b8d0c4e00785c70cde037418980d901ba384c7128e210d5a036c70f46ad84e6002c2cf8fd31c46414c7134629800e0ffc0fb82fc8b8f003c2e3457b9e4a02bc75543139c422ecc1ff40db8af60a4c0e280db0625171e06c866f01ba000c00385c70d5a2f947388e1b216a18a416386170c424212356c0070cea0e5c25a86170c51171e00186ad17ca000c0038675085e15ac3198d7504a21a840cb819503c60734103843d0b8e0242356c52f0ce30ae4717464d80063b122a4c55f00ed10ee1a8835905ba077a06cc00f01b110b663583ff1f05099e5e583fe81b3099c063856101b1108e0a5811087ff185c33840d981b2099c00182370c990f4e163901a81b3099c06380d901690eee0038205013e00d403540d984ce1ab421d800307760ef406c818d02a10eee133843b07760ffc001800b0bda1ab41dd83bd0d12108c2098429087210b41e985470cde1af42128e1a87a7001c5ee8059063608141e9442d9a86151c6a6442380062c941d043ff84ce1ab4005843b0bda1a0c001849503062f5433882370922109471143bb8d5a002c2f686830d12031c36283ff08de14e45e483ba87ff125436740d98006001c1ff839d07420fa41f284ef01b10ffe211842d00b20ffc2a483e68d9f2f541dd46cd800614e438a46bd81ba38bc35e8e6c8877099c30886ac8777000c21d83bd06360eea362c003046e033471346ad81ba000c11b80cd1c410b2e0d6809e84cf0374003800f04ce14dc10282fd059619c42ba82f785721422165c00f01ba099c308853684cf099c00585ed0d121a0c00786ad05ee096416546bd979219c2165c00b0bda1a2406e8bdd1d0619c404a8e3b04a20b2a17bc00f0016099c2f686890d0603741b98003072e0ef435e80af050e384417b80df0d891af606e83970d7a0bde0038fd7040a0bdc044840100ca01b2356c42f0d5a12543c186d3006e389a356c003046e388a217c003046e12d2133c00f01ba1b3c368842f04ce07a4209800f04b23a0c30a86cc84cf03743568259858e14f4007824f21aa11bc1338493021e096412646ad9e1e185c15c8ec0885f1b4400786cf0daa07a401b8413085e1ab236ac00f0ac21b3a369c003046e3ab2368c00b03091b3e06e8611072d1b3687b8e728d8b02bc7028baf075214e43388495005e46846fe4671800e07dc33846bd8d7a003c361c52f075214e486a46bd801e37e235dc589096108b61a885d906b20b741164037800602bc01b46b18a763f1a356c00f1c4e386c29e83d88c5b09cc31646a784de09cc7e746a580060fca351ce77016237da350cd35015e34da349c0af1c211a4630d8fc28ceb383c0578df685771b9c81740dd801e0aec06e847b0ce91a0630f83e88cf30ae470a467785723a6233ac003000e2ecc15f45c5801e0f42124ce99015e) (ReplayFast.packedGroup 6 0xf842a444818dbe193c30444799796003c66540378046061c0c5803709ea03b20ebc47d03ae002400380450dda1be4886431d8d1a44920f3c1ad033d075e0c681870e12075c23c85fd0cba104c38a81890b7a439437d8477178604b20ebc1e70e1212042de861903ae439423b41d797ce313c1af83510506316c0c6818703120d641b181d7063a31940a78c7904e6093c158812b00061eac5e745bd8dda075c38244818e1200443848715031a061c0c4835906a2023c2098481178601dc09682d889030d7c1ac8709031a061c046808f0cba002c2f68481040e1c148bc82630b791c56384818d030e1c54103801101191c568c88c8a8e1b02bc09647098e1a2e4c3848c610e1f083c8c8470d8e1a1c2438787138a520f5a387c1e30fc601da386c3eb10591c260f3818d0312322c6438b8b00d21bde1f58c588a9302c437d44199906336c0168cd283cf079c376836d083211da0f3c5490dee06340c5820522be079a382c5d106b217641a882db0aba01da2a4c04503ad11de2e883590bb20d442a441d7830e06241ac83510166075c23b46f7800e17442ec80450ded1bee2e883590bb20d4405785488df31bb42e885d90d1a1bde2af817e8ddb17442ec85630dd90b5e2e8818703121764096812b05ae15722a4c2d90a911bc600f85df0ba2061c0c5836d00160dc432480ed050213da375c1f500b917f60c681870fc907ee2f185d903f61042173c68905cd13761b784dc80bb078c02e820508fa0dcc0f382950bfa003c37545fd86be0d641b183510bf91bb603b835906a20b6a375c35f06b20d8c1a88b7f21fa31fa0bfc5df0ba2061c1ac85e306a201dc0bf82d889030d641a880b309020b6403b46e380061c5236dc5850965049e09387068db30e1c1e646d7831e1ad22c3c5150b0e016236ac01301d51b4e1b78ab6805300a424f46cf82c60a0a1bec32b06f908ee11d86668d87163c3aa41d9808e07d40ec46bd837a064a2c4c3030b111ac63a5861311721c9c2d3857d0abd1aae2648271219e1ff213ec21f04f906a6140801f0351038e02680e300191a862be85a700b1086e6b98dcd0a7e3772109c21b042519ee33d853b0a7a417a33dd0690a7e4162324c01f01d50f7e1ef8fd11e3a14fc7de43df87be14f429c8f1a87bf1ac479342ed83d60bb21edc3db07be3d641c343db8afe0f6c2b1450583223e8c7d484991c2d064628281911c39141625084971f9913ee27e84fb0a2e0e72048c08d0a0a02422c4c5892305191634380030986121a184c67b0c92191418485870ea119b634384a9090d0bb628a82ec85cf186417343398afa11cc19c46398afa14542d180588987130c8b04627801e3dea301c6ab0c19130e1c384c3091115de1638f8a8acb0ff41c14537892a180a219c36f0c4d0d162bb8564852b012414a41d383a60e1a157c61b055d0ad60528fc88513005411b421586de0852030c379051210bc0304289856a0d14144866a87d30db485442f7801e384a144c64d08620a2400782f718e638d217bc28905ee0d16030836d01b2012459642e1802e0294021908d087a023c85885af06890afe02482be851301841b680d90a6d09668f4819682eb0154336406180c209640ba82b51ff200542dc417584b205d406c80471655096603080cd056a3eba0bac5e9001218e2030c04901b201841b78b2a80c309641b78105018e036423382e102ea3df416190991b060f8427e82891f721334139806122322a820bac04901b20964170861f020a031c23386a10d7a109436184fd05124004266806102ea0b7c21983e88d870f8417046bd8c9a365a350c36f212d0b8612c836f01b20b8426ec04f212d0b861708d831efa3eec0a582c30a7a0442170c26f05c21094337900284b3036412c836f00aa2caa109c21300ad0966311805504b209bc26e469384861352249c685092519d617183aa8ce31d2c39244dd83ea1372337c26f216d1376311805509b910c613784308cdb188c31c465f86de195630f91788c6f011c31b464d84de42fa30ac6210b8f011c31c45c586da14de00b802a8a47005c5f2449386da4492217c023046d0f8630f836f22550f46294883682331d2c89940d982320f8406c85c483773bbc0578f5e8233003c06c83e1085e0f8406c81190da2304c33a40d9801e06ec08c80d900160e3c0c28e4a86f70ad47204089800e02220ddc49301b3003c08c80d90c42187c15a867081b30464005917901b20dec26481bb20d609b473e41bb87a203641bd84c90b8e148c161826d0376388a291c0031c262ee414843d181b20dec2e381190016482c2fd849522f238da1bdc1190b8e002c15c81851c71036608c80d900060f44732837b0c42187c30985231c590dee06c80030c2a03641bd8e2d05860f4429b437b81b20dea291c5231cb90f8600780d90c9a0f82291c02d1cc10f463688118856747a435a425998b6148a08cc25902320f4400782b288933ab40578f2687ff3d840578ef087a30de406c84490233096406c800f02320f441f0c3791c7d0466326811907530b148c5411984b2003c06c82cf0ad60e3c33a861d02310e3e26491ae8233096400780d9059e0ffc2b5800b07c20e3c1d3839108261d9412c800f0ad60ea4361811921a90f8600581c511d206541d4825107c1193600780d906f2000c0668615846e3862303c5bd04a2)))) (q (q (ReplayFast.packedGroup 6 0x5045da910701410d462148058863b10341c3431b8a5204ca18cc5371fda126471542fd89223fca176c01902c603b216dc58f0616460a16bc6890c32140215fc3c107050a5634384a900010a461b8831c81b7005c1b691b5038a036c55483bf002e00f2145c41b0a8d00060008486850b1164231817c80030004261428180020df2109c0010425091e0008586847f0004176423380021912117c00107b5080600086a083ff000431c41fb800212d20ebc0010635074e0008290835f00040d741b380020afa0d8c001095506960008200831b00040ff418b800211920c4c00103a5061e000847e8303000411f417f80020fda0adc0010365055e000828a82ab00040d240258002009209ec001036104a60008180824b00040ab40f98002049204cc001013101fe000807e80b3000402c40578002015a077c04f02b501de1db8318806f1a342414001831a062487f80010f4a075c17e800722a21be489086ec800300dc11780010dd6055201bc5d90bc608bc000817f008e011400386f90dd600dc20891250dd90006117800103f60bf407c8043027a2e3a000c18d031243fc000852900ee0ac464180491baa0bf2000c129199608bc0c68189030e2e3c0008c2301de07ec8a84187845e010c17e829503f50006000814b027b2f04038818d030e06241b18351031643fc23e8c83044a3154107894d016e245a094c22f027a04a411981fb01f300040c6818922a20bf4611804301f107ee0fd81d68253178c2ec822f027a104423385d10abe011409482d703ae0bf2094c18d031204a48a88b8903ad08ce2338246827b04f41198b8e848f06240c3895f031624742ef85d9178212c405d8a20827b000409e87bb197d08ce0c6818921fe012417e81e3190611f487e8c54845f08bc0c6818900de01a402381d6845f06340c486f4845b125c23640f982962e3a077c0b301f1017610c8694806f002417e4001831a062487f818d031200dc02e804903ae01bc5fd80450dda00240008bed1756003c5f9840d180606140168c0a80bb00dc0c6818900ba0bf40778bf281f3061c0c480f882ff06340c490ff00b903e62ab8053025903be3d281d681071a24370405583ee064a01bc0f900aa152401b817e80ab00dc03b818703120d641a882d900aa1c3201bc037015e03bc0eb808281df155c2ad82da806f00dc0c6818901de11dc02487a5194601760c6818905fa017403440ef806e02c423e80ef189d079e138919480ab0d641a8805300aa0b6201bc35f006e02c40c581870daa0d4400980ed09da11f4142411586e20612083c68d2241030e05880bd803244da041c18d0312454201bc083017a343c2ef835f031a06241ac85d90966098c5e58257006e43fc3824037810600dc0618c65015e03be0c681870316004c36a803904ca079a061c7bd01de08b2041c0c3000a000c0008037017a061c0c48351020e04ac096822f032e020c89580f905b5041e0028106818700dc061800b015e041a061c037030e062c075828104ca045406185fd176504560c3818b022a02bc12386fb002608ca123c247030a00da119c0ed097608ca123c0bd06d6335c0078bd4822b045401b83e10459045605e8477006e08b45ea8115001e335a08ac36b0a6103be0c3818b0de20a042de8648806f00dc1c4847d01dd02f601b83890bbe17440c3818b017a02bc20c8115000a06140c38189017a02bc08a8001025a17442ec82db0aba001431188e8822b02f434180af048e0b6c37d811505ad091e05e80af0cba061c0c580af01da12ec123823288f30dac0c24107830a08b205ec22d006e0e242ef85d1030e062c05e81070833124c40b4107845a0f8407c847681df177c2e8835f030e0d440c584f7050a03ba05ec00b0cbe039c2a44037820e00dc05780bd04d208b2083c037015e11e406c800b017a041c65f4037806e0dbc20c80bd08f2061c0c5801301da12ec11986550459124e2ef85d106be061c1a8818b09ee0a1400f80ec806f00dc20c8479030e062c24984bb002603b2249cce1046642f46144419806e177c2e881870316000437d80ed09ee091e0048184806f02f41b68021105600dc12392170df6124c2b88655198a039c20c4571817a20ac23c8021030e062c01b80ed0976485c37d8493001e1bec5ec8bd100922f240168bb9217a01445d74233830e0624119424786da091c0834233958604b2083c233045902f623c80bd178a041c23e882a820f06340c580d922be2f0205ec0bd020e095c8a58cf2820f02bc23c81870316041c679802101d609941254107815e061c0c480c3000204ac158824c8187061c0c5857101d902f61ac835f04c617642ef84b308f206240c580bd187e095c24c897d016e24aa05ec5d90bbe12cc23c818d030e06241ac835103161c2412b8cf3017a02e4061891b020e43fc16c8932817b095c2ec85df096606240c58715017a243a38ac5d90bbe12cc24b91c519ad1c261ac835f04c617642ef84b3031a062c38484970932335c8af8cf28e13061c0c4897d13ce041c126447988f23392382cc3303120d641a8818b191e0b641618929151602ec4bd46fb845a014416d447988f2062c0c6915e85b708b40c3818906b20d4438282db00a604aa119c23301ce187c23b422d8ba208b232ec013030e062c36a8265050231942fec18d0316079c01c45bd8a62) (ReplayFast.packedGroup 6 0x3f8482582c91e810a8e36e82a30dc90efe34583bf0a9a12221f7c32b0ccd01ae024806a87c702cc1f183ee884f109c21a438d89460e3237dc125006d1be600c8a188dd7128c2a245b782361bac3a94415882a3f6c2db8f2c882b105437c82c9206d105679c82c51ec10d5e25486870905091620a824506ad0a660cb85f90531117e22f83cc8df30b1c16190028def004c01f43658a2a0d9237ac0990ac917ce2d585f28de71a1c045858b23dd0f6e25491ef23f60f6c8b046f1880a0e0a1c0c4a707010ec61d891608ddf0f0c02c43b5876a47fa376c4251fd50f9602783e48dd70c140cb46db87860e0a204c40923f9139e3468059024a139c24546d98272069a361c1ad213d1a4e2178fac8cbf081c30546058c0a1a4a2a2c54d0a890fe61fc865f05920b1479b465fa26a3caa0d9c01703650d5e20a824106ae0c7a0fdc00f1ea106de7ec8da3041e3e320dac1b5036e07740fd4307814a0c1a15bc2b70db9195e8b086db0705164e32f86571e7a14e42c946b18326078c1cd46a189922cba34acfad0a723e8a327c413040e2902304c32f0db90806345848709160dc4474863b0dfa1294327820107921822171c2e30de60e8233fc36d22f519de01886d483f307e402384c6804b0a9c01246758a2e13e21e8c41307a101a685680688a3b0ff44d441eb800e434c2b281d503d6147421ac43500b1136e25284db09050ece1d984d9073d19c616489028cbf197c823853f2071197e29d853d20810e0620583808a23144405780b31e050c2e18586c28cbb00b481141ff84de07fa2a2c54500b119563749101164119261d38b6518e20e4a316c6b10231128634784a0893b18b424e406f88ee01ba071c01d01c50c2630883088c5b031c31646478a3a435a1d6c36f075908be2d2822e81130dbc04445cd88c2173231dc6830c750bb605782ec80ef005c03b435d8afe0d721dec01707790c5637e86830d5e0c1418a429f8dc216b436f41ff84e63eaa0f0c5b503fd069e37286df064216d42d781818a32016202ec003000e0cf410c805d0c3a069c14f818103c103ae198832b01d5191622d866889f7146428d86df01d613ea159c08f087e0aca250c5bd0932128481045fd892e17ea2c4c76709f502e605c85891f72132c7e74589899a134c7d8449d9d0e09c474a44038786100c1c140658856019216cc32508ca0b62159c42b00b1097619983250e4d090e13982b28233097408c818f013d077613080568233414c3a586850d5e0974154819306e2002408c86130e96191c342824303ba098402b876d0e4e163c07c82d90b120c9424e45898afe169489d45278a4e047c3c285a900b114861e291610a4200ea261c68b091501be0e5840d012a081404f83c3078a1b6401a858900dd010647c91d9078e46d45cb81c500c601040abc2a70419054631e81512132353c7658e9d02ae3a840bf8e9f0dee18f40a88ecb1d3a05fc74f90991a9e055c750841b21d20e0a0abcecb06a23a720a8c63902fe05448698ea102ae05fc74f815122c2434c750838707d631646a783c522de0f0c02c84c31d0e10fc2fe44c39d4605fc0a890d31d420e1c1bec3eb16c5055e001849f000e055c0bf815082af3a6c7438387238a0fac74f8c591a9e029433b81f509850546001848d02a23a640fa861502ae3ab475086971bc63a8c24f84a91d0e3aa45a78e9a82a33a7c003815106fa3a820a8c48d02a23a8c32285fb1d550546001849f02a10eee0e5840d0775191631e8697030a3ab20a8ce8705723a6a044c049013e0224445815082b72e240ad918c8c7b0dac31ccecb1d39185e0d883868bff004402180a5012117f602580a500220f14047816900b1178e00f81d28bbf0dc42edc68b23e1176600382948baf175c6fa8edf092e3c0a2ebc5d71bde128476c45d7893212546f445cd8b1617322e8c5a50cd1173631e841086330bbc6f342fd86320bf480845bd9c86392424a8e3c8b6b17342ed84f884bb1a1412e458f8d0a184c3384365894e0162035c06906ca01aa2c3c7310c321a243b382e70e4e14a4158916d08dd0f9621383e4887315441e0433f867e0e8c8d2878086a301241be42ab88720d4211ec2a7055606520bec61902fa19a411e85c28ae3052c29f81108ab70e9c891454986460cb409543ab843e0eac19781aa8a6f07d4023805c8a0307d40ec82b121e9130e2eb831e85b701bc325918705b512d6520850314e912ce7828ef3005a3c02255c5db2281124e0a484bb01e91246274847f8916080e243815d8742238c2d2857d04060162051c0a30f7205721aec5a508ae01620c3c23906ba0d3c310818688fb0dfc1ca4477881a23e2232c34b06ae08921dfc68b0912121c2a284db00b1077e37485fe83bb17a40ee405580a2185c0fb805503bb077c0ee81970bf208e41df44638ece18640be86ef0cfe10520bdc12d02f604ca22cc1e30c6910a610c86750679106633483a10eae48620bbc33502ed0b7617c82dc87ef1d9c30c866286bf0bbc1af8de287c3145c02c41818646060211dc245047505ee193817a82ef16d40bb43db88be0162183c04319020c1c03443c18d16139424543bf85f20c9402b41af80a206ba1bec61b06c70ff40aa4233895208ca1afc27322a50d663b5872485df09bc1388df6828316ac2d6866881733a7c75584c91d45028617780b90af2)) (q (ReplayFast.packedGroup 6 0x38ea155c42f06da0084058800d04321a6c8a580471e2e0ae47bd4219885e0db401080b1001a003c8a580471bf619e470941f787f2086479b902903ee2a7a10cc2190d8a42d47fa42199ea63d448518f2a83ef104c87841db86da076c10c8d531aca358c00b842f1a9e09c41558d5505ba07da155c00f055a3f4c0158d50843305fc0ed8017085e0ee424f82191b62368c6d98d6b04ea14fc855819f059636b210cc017093e09bc10c8dc1216e35b210cc00f1a6e42dc6a641db8432076c2178e9b05563b0c00783b71aea3aba0edc219085e05440bf8017093e119c1b6839d1e223b8474a800f058e14fc35190ab005643ec0ed439d84e20b041ce810d1d810e7685186311d110cf6138825884330cf4217839d05560864826902904ea003c1db91b11fcd086600b849f0432409c7a1800f076e3f94107860a843309d41d9863704310ece00b849f001e0ecc1dbc04702b6129472343b384ea46c40cf8f29035a14fc211809f21560f4a1ceced505563e3219ec0cd02fe0cf4349800f085e389a19ec33d085e0e067d5800f1c490cf600b846706da09cc85b849f085e3c5c007854300563f4c78942ab802e0edc1d9839d07020aaa0fbc1f71ac10b060fa8258843346c47ec41f7a32a34d20d7c3eb0fe1008e1608023035d076e26b8251049a127c1638f34835f07dc10c833d035e076a34dc0771f19191e35f869a8bcf104c54f417d8ece05f2079c68301e512861b984a0853b036414e45b78d121c5a240c5e70901100e05884028b17162c2db44918d1612421f1c55707c50fee1fd83868b130dc460044738b0a191a0f0c47303c113ee2e584fa8a4f0604293445f803a186484686690282162222ac4cd079b458c236434d8006115217dc59b070a024622f82fb0799021e052833b069a0d540488087063d038e1b680e28d6f029419d404b8096191222ac45507091a960c290268b7b3fac06e9008894316f42508497208919f60c28eee8cdb0fa48164203835a080a322c36b212d14ae3b386fd0a5517be2548eec89b70dac558439b8c321a243b385ef073504a672e81291ca110260c28db088071a3420184090002128c26d462d8c321d9c32283f68c1f13a445845c58b8a3502227c14b089d18162e28e5e8bcb1bf452145a784fe053a169c45b0881084e10982d300ad0e6e3b386890c320b5c39385810ea905361cd814c8a57053436f835d89760d721bec37d1351140e1b68b2c89df1a14316407f80fe1592275c1851af10f966b088e91ac507ae1fe83e503d5139e39782d90ccd138e0098214809b013484e44db8162139a26cc4d3164110a626590c0876b006c89b42dd876a0b72171c68d02c10b0601184290c3a0b0419e82190d6e18141718662885318742144487835a1a92228c36b11d1105e3b38619033e06741328207029e140c33443b18d16174c2e5856309b50e7e2d382a282b30f1c0ac415fa13235ea0aec4e90d16057c243801702b90e6e373869886bb0994271420189da02c4100409d813a105c34b42dd87620d7215ac4c921810a760688f3c851f13ac39d428da13235aa101c3a30569058601084eb02c202c410141db83b60b740cb411b8c221142078c0f11c0a0a3c7b5811b1ece126414e8f650e661a7c12b8f3a82370a3c7b5828d02360dac3b28f2f073e065c0f1839b1e750e7e12880851e750a7608d828d025201ba147c28d08f2046a13dc6350e660fac6604129876e005c09441598dee040432b4129873e1cac277812882370a340788f69100e3d548e2848d0236056474741898d86065208dc28d01e23da44038f55076e046c25d828e82370a340788f69100e3d5479f91c481e303c41448f1a81e33cec39b8f3b01e2046c132827f04f6069412c411b9ec603c41a980b10312130c14e811b0d161e142d487171eb10a76146829d0081046e79d80f1051a3d8c34581890cda08cc25491ff23de02c41e283c31d1e1bec137825902361abc36b811f083d0ade37e87230c750a7679d80f11ec638140c480b10cda3d9c12b8353091a130c3459117056e169c3908f5881e33cec0c48f631ed20a3426c8015037217940ca825101e20bc474740f1816219b413180bf053a03c226cc28d1e763da40c48f631e3609c426c8e8f04b21ca47b38687095247fc8f78243078a0f0c37d811a89b33cec7b48f1b04e23d8c1b880b10026003484c80470e3a35c2146ce05001e3d220c4c2890c1e3cec0c487291ecd06262958f4909b23d547b1868709520624146460f9e363d8c79d827104de3da42768e8e89c70e4c3db819e87930f2433e860e89b314ac7a488b10a563d2439a8f6309d613a41d88e8f1ed23d9c79d82730e510d76119835723de0ecc1ae83a0876313a427184d909521bcc1d880588e771a1c058802104061f0239acf3b0e6a3c6c39cc02303a51cd67b187350e6f0334747473589d60a4a394d1951c091c8e370832f03860a0a38ed1b11e5d1c6e275908c894b0db406e8b2c877f12941df46ef878a1bba36dc6db06c91c5e3b3814d0a3e0a8a1a4c08f10520d2207dc0fb00751c561388dbe8e1b09c41378efa8303168c0c043e18b460f82384d03f084a40322d0c169011d0c660b1808c85df0bbc2d083188e0b116c331454d8586127221ac5390a7e3cf211fc68b091208fc26143d3886a15341e98f328a9b0b141618f76886b) (q (ReplayFast.packedGroup 6 0x35d4146402b86da005c3e3836d002e0034071802b1e5101460bf800d00a2041406c8274820b0034071801706da1f1c2178f1481a314e40824051801a008c2178f92801b05fc071800d01e20144011918901a202bc0a4c0cd1dad0146071800d01e2005c1b680510f8d039e24c918e80a3008c06882dc801b05fc028836d0046034400b87c701ce014400680e31aea008c06883e90253003c69b40e780a2039c0718051002e008c068836d00561492028c00d00a205240cd812883d3083c303419b83d2005c1b680e90f8e1b340cd41e9804641a4162802306da03a45228ed882530144006836d0c6e04a20cdc0cd1dc50526028800d00460db40a4819b01b641840f4818520d907a6138810d1b7607b476d84551ca9066e0a48051001a0db40c2801706da35d4066819b1b7e07b4770419b86da09c43198251032a06b40cd820703d207b413486551b7907a6011828f1aa90526028800d0c2a0db4094c0e9019a3ac2028c00d01c6008c7a5863700a20fe47a98a451d1a08ec0f484130a8d01461b681850c6e3cac00b8f51005a3d347a88271004642d415884ef02510036006805101cf005c1b6802301a21f1a028c0e3085e1c7a006c42f01c63c5c006894300461a547d1801706da1b8c3e3400d885e3eac0118fa301c63c5c00b836d001a3dec06d8fa501ce014434a881b01d23a72073ce171f5214148c74051805a414c7d3400d9f56008c7d1801706da014400680af1d3a133413981492182039c7d6421b892e1a5a094cf4f232a3802071c17f0252038c0c44129858204a400b836d00460b8a094c3470582038c156836d0a62417c16380230cf60e240948b4f20b61a0c10d42ad81c60b041a382ad20b64174138836d01ce42dc82f42ad81c60d1c82e827105590d1e16080e3002e008c1b682dd05c7034401542e184ae386a160c2e105720b02170c0e305723faa16ec42f1f410b0600780e31c5d0a3e21e845e843742d482e8a45049e1c6476b82650eae0a3a071c17f002e2f9407141058d4a40a2071c21b01c60414846843d002e008c1b683890cda001c17080a509e20d2215dc007014a081404a8c8100ce103c8c240e38436038c84684bb21790a3e27a86e481c7086c21780e3043b008c06883e881c7008c07181051f463fb416190b520ce0874170421b802e2f9410d4275885e3e3210dc21b00464084011841c8437148c1b6802304ea10bc147821b068e025412882bb03de377215dc36d012a09441a382bb004635d4007815b1c610aee01181ef1fa1086e08280230576375c855894304350aee15d86c5004603441c4800f0c0a38c215dc02304110a3e13a842f0046034415c828f0ff609c431b9012851f005c011836d00563e0213ac42f00463e8c011827520ce008c4a1867b20d20f64337841303d23b6213ac0231b72043413882c11fd908ee85a8f5082e7099453a402380461c6c0b94145828a04ca0c4ce4102f3003c80f41499f52465470b40d584e6092c15d862e81270b141618e96803b09d484684bb087a00740bc861101aa1b2c8e081490eae081c0498667047613520bcc27507ea10620b9c023003a309c170416188f63f6206ec00f1fe901de0078e38808f05e40b9832d0dc9008e0d9804700ee008c6e8860f008e01dc0118dd10d1613a41b681612326037400b847e82c301dc0238da71b32484c6e982c5008e01dc6d380231ba21a2c0b08d59051229146c2402380ee011c6d386b9031235641478615004636146e9802101620db400680510c6203c2011c73900450a3e02380771b4e06246ac82891b0a366417190a31ba5062603b80471b4e10bc0c48d84808f05fc023415d9c5e095c80540478c6e01dc023921305ba119c147868b02c23ad477e820f115e165c0ae428fa4260a3c16e8077201a422410788af207d011e03b82dd06da0a3c1ce861d008e0e863459112808f031c81f870d008d0e7614782dd00ee0db41ce87090d1647c4247826f02ba46c42de428f8c6e0a3a156d1951ca10a3e03b82dd24260edc247807705ba484c1d0828f00ee09c48d883b2851f1a3c14782ad21463ad21dbd01f20be428c7f543a185ba0e8430e8275008d062613a824b04a206221d0c07707420b721d9d00b232a38ba1d0c275236203347ee439d8dda407a16ec07705123e8403b866a859719ac7d042ad83663bf4147908681bb36dc06e8dce855702b407d42938de2016210ccd55001e34d20fbc53f0ce1076e713800f1f5901de9098076808f011c2f8407788ce01dc274868b02c2183c00b8491074202cc209842f03ee076c6e08a9f1ad9076e00780dd1a7a076c6a641f780ee13a4345801707420db42f686590dca0a4c1de82a30dba1c040b0860f0922104c217828306460cac13280b308ce07dc15582191f1a06840ec81b685573eb40ec81a1041e3fda10cca9f068a3c5c21282c11e5507de217868b09d2005c1d08413092202cc0b0800f01ba07dc7268a9f1bfd07de059846703b6177c74141db953e37846fd84310a6901de1b681db0162008400681f700ee10bc8a58219008e36fc6d183f9216a360210cc1db03ee02c41c4800f043234f46a685c51a96428c69d41f786da076c01080b1001a01dc15582ad2296011c0fb42ad86da0084058800d001e452c02382ad1aea38a2156c00f055a1b1470890a31c1d0ab66fe8e390c62) (ReplayFast.packedGroup 6 0x8c1b8808681c3057c1b88d7501c207841b480cd0572100c0f384ea83c30dc40598559008a03a477684a303c1057e1b88d7501c209dc07483690162057a1b4c2b91aed057e15c815f08d634da13bc2771bbe10746b04277819a35942358d3481c347ec1e0402986e200a413b8095013e08140e082630606009c15d829101c10aee15d909881c30da46ba80e086d3368c1fc90fa804f127c013915084ef00a401183711aea0f8c043c043213214cc2cd80b1070a0da404385d504ed0f8e6d180e1801e34f2014c02301c20814037840d039600a48c340e1a3f6008c1f180e123f614940038003016602c42418369005a10f2292c6e31aea03843468371213200042a58621087a128c0c281251b6247b401686e90976004c8f986c8890702c405980e106e214943768ed108e636c4107841b23a511ce05880b30006001c34691fb014a0e5429080fb0566049423986ef0b5e120a376c11501c1101e272848283c347b4346802306e2061430c84ff03c216b4185872487c7111c1e0c0c3008614cc1b440e1823635d48fd84670782001c05980b106d203843104369872a021c1f581ad07aa0da40ce40e19b5a36cc07084068783046c37183712132152c3108d3d1b5a36cc39983e31b621a2c1e046e386e201048da88f9002647221e0d1fb00020f04251829289b337a470081ed1a7d03863f88cc901c10bbe72582ef09b2379a36dc1c5081d05660ac80408da718640d185d10abd1b3e84c8d448d9b003c7f546cb9fe638ac1a08f2a8d87003c7f446bf801e3fb2098c3dd21d604c41c146bd9aea350a35bca751a851a6e02180a50022088c34d46ab844642c2351c3e91a891a6e0468167063d1a6600790688d2b0dac8fc8f5d067e17b469d46938746195a33dd00b201e1b048044679a0061b047fe43c1873e0f02338c057031a1af2149c6ef052519be192866c8a9f0b2429f83990fe113d610284f4824b47ec2a781250dde1bc21b2c6db080a0d92336c057034a1af232cc09d1c8503160f780c50f0519568fc8d3a8c93027471d45f1802617c231dd19104b118ce0c28f5e8807350c69a84790026100c6a5802d1a8d0c5613783148c63061477d462f9aea34f2310cd751b5d187629c80808bdb17b46f2460fa0de11ac83946079dc23b7c0f38de88c0b41a4832846b1ca517c605786d28ac7186c2c443398b96145c2b18356855b0b9c3b3857d06720ab425845ed83da37f22f2c0cd1bc90dee1bd8dfe8b8b35d46d8453d9aba14f46af45c18572067c6ba82711af116f61b8921e8b2f40a4811890320490e7e2e585a3073d163615c85c08b0f3b8c4e28d548aff12343c141d789e6075c3254561a23e0c8c367812c8a9742646d5453d87e2192229acfdd019a3ad2298c425216114960c28f4286ef106c1ea8377224511a60d2819287170e2c8d543a7874e11a48354523833e09940a784bb20d509061fb862d048111a631584692155147e7fa8fed0d563fba166c22302da02320bec6190d0a06643b386fd059a18ec36f8207028205f43168440884335d438a87fa87371d9c344861908420e6c0cb44f583ae01b2278c1852069135626a8da689df01241b144ed819a304c77744e9819a135a270c4e11aea304c6e444e19826400226bc36b1ff63fe47ae8f2d03da3aca1b1c61f06c513566ba8fdc899f3f747ef86a11fc913366e688071ba1130e6bc88071ae512b638790f2894b4014403900c8927366c4038d9e8923067c0ce8265040e0cda247c2b91aea35ba23fc47b08fb0334759447b88be3f6a230c0e901e1117e6c991f91fb911566ba8da6888f35d46d2443d9aea36b2212c2070446085c02b8b310bb9108e757833f1fb510761628a4482b307140ac4419a112420c403907a84f706b40ca819304a2078c13d43558e1e065a0a2c3550289103e00886b682c702bc0b141eb84e6115203fc1eb00fd0fce00883f280a30f3c028423f80a608fa133c02304cd00761e7801c87f7129c1fd40878022021a122c4610489011e2238046846b42ec29482d705622cbc11a824e859b1a143b385e483f30b340fc414d88da161c25d814c87eb036427143e78d160dc488943e38dd2133c062869887a702cc00043d189520afa109c62104250efe345810a877b1fd48f743b785a20b5a085c41b165e042c1ec42db8366003201ac03505b50ece25490d284770ff42ab83e323f61bd40a94111858e14f454d824f047604420eac01f0fb501fe00381d507fa01fc1f3439d9b8a03646da416382c604aa0a2c54b01f205121a6c34706990d261c38347895a11f218ac4cb07990b8e0338303063d0b762bf855c8537132c14d8bce8583098435a405b826a016c0964015802a085213ac0b104e904c60988386857f45bc2b083150ea50ab628f86dc853b101415f423f8166155c11f404f86e202c4027428f82021384176428d86de013e027909c84eb13b426141e183c213fc2d7812c84770994249419b9316054a082c05309b5038e24c812281b7132c5e783d108e1034630d8049055e08fc1df854480ab1234869402b836245ba006c023001a007481c802b01b205fc80f401d82fe014400680e3004600ac00e80d90839007602a80db0b1a008c810836d1aea368c00e80d10dc50156011810501b2099c14e80551fbd041631b8fd88057005c1b6802b0f8e0db4028800d01c6))))) (q (q (q (ReplayFast.packedGroup 6 0x29c012861b06a216f407040c3819a030c3fd40e1819a1fec6ba80c3857209c41a284dd1b7d029e0078025014e01ac8129021010235d429480ef1b45029e012806b1aea368c07785290aae15541fc859680d70d440124027894608ec1fd83fd084e054c37580a700d5009601380c31c5e009436640d786e20382061c025004e035c17e80c31c5638dc71886971c7600347168149013e17ec0d681c51c72148c71941499c6a09b41c5862a8187003c013802501ae052404a809f018610c4152826306060be47f68eb11fe602043658529008a02bc0994149801e009c01280d70186033417e8ff11fe63ac47f680e32166020412b86cb18263fdc15885290d3e3fd439880e90d1217a439640d781860094013846706e2008c06b8e2b1c5a04a410285df067a38e2094ce3507e2316469d9099019a15d206bc0d7018600940138129001e3fca094d195019a09c4007802308ce3fd47f48567077e3652083c3030251035e06180cd004e00941b884672132003c2b340c3804a009c0b04037801e3f62012c035004e00947ee815d1c5e00dc802900b093219ec8ca844d0d3a099413884bb0dce020c8064037804e00947ee900b1c5e057401a9195216614d413882b1201a0d4c246839b0cf5009600e836b004e009406b80c3006e3fec23f8f5d01d23cb201bc025006e009c06b80c301ff0dac06691f91b3635447ae80e91ad1035e32a8e2c8187009401b8035004e030c7ff80cd232a095c759827120020d4c13a848d0946049433c40c3820e009401b836b004e47e40a48da11b3a03a412b81ef1ad100de013847a804b009c0128e291c5a033434a8de5018638c2012c043004e009438580ff006e06bc00880a50c8a148432b80cd0ff60e8c132827107220e4c20984bb2162023c2b6820701ad06be01384e882e712ec3738082806f009402191fb0186004405285330a4203ec1ca81250dde0dfc2f9803681ff009401380ff1fbe0dac2118f5d03da3ca207fc04308e61912012c0ff02e6009c02180cd09ae004405285210cae0e8c1c884132162023c1038331033a06b40ca8193004a0fca0b9c0c30293046c01380cd1d7a3b0475d8c1304ae3afc36081ef0d1612341e98e8881ff009c7f18fe70c3a3f7c8fd85331e5206bc1ca40bf830a372203dc1c5172e177405f83f2804f009c03d80ff0d7a003c6ba8db68227033415c8d7501e203a46ac40ff80f6009c07f8113019a0ae407881491cd239bc6f68e5104da12ec0b987fa82930ae407880a500220034021814906321be4103841303060626007904e83070e44101819c8293003c0a44113804e01ec0c440ff80f6009c29980f105720622070c0b100fb006484a407b80f600d604f8205023610340e58613006901ee013807b00fa028c1b5804321320dac15c80cd01e214bc35684db18263bcc77c80e30c623bf203ec07b004e01f405140cf816603c2051c2b9019a35d407891711ab101f629982b901e101ee006836b004e390481e902b00f640e426a880701020cfc02190991d8e136c328859280f7009c26a86e323f60034815836b0186010c00880a5213214cc7638521070a0e8c0678393056640fc25d81770d160a8a032c20f21fa46c487d90bb165e106c62c912322ce09bc13582c30b2201ec03e844b0456028a013c0e100ca009c04a809f054a098c17c830501fe0c0c1028d7502260034094848f1a8237141ce8dc70102011418d4113812a027c1528263060a03fc18181ad040a04a46ad8d7523160b140c18dbf082e3702032c0e1004e044c0068d75019a0ae4032918b056212f4147830b182d0d060078db4861702940b1428f9c06003c7a3406580ca35d48c58c1305620b141478183801e060c6a48d451a9a05346a5428f9b7e0e6c6e040658086029403241bb840e0c62032c1bb0572462c60982b1058a058c0328e071c1608c4700406582c6003c032839b03f5058e61291090df1019683a8f53051e309437c806502c506ee066918b058a06ec185800f1bde08c46f9430b8bae3b7c76c814d0c0d06ee6fc800f1dc5044e006802701c20dac6ba80cd0572462c16281130376123c0748d5683770dac008909907fe165401681850375044e1b58d7523160b1415c80cd1826044c10c827701d206142614277830a358a10ccd7b01d23592089c36b0022029484c85210d26044a0f3ce011bd2452c72741e183da37e2070c0e1012a027c10282a504c60c0c18280ff0252057e6ba83e28253010c1f640ff840a046c206913281c3009c070800d1aea0f8c02181291aea0f8c008819909820784005815f001e40848119025089a02042578341005a12ec2948ec31e6e409c1768a7505ce30941db80ff061615820f0c15f001e1974352415f801e4084812861d205104a67218e471c7e08c471e40e1804e038400686210c5e0dac6ba81291b5236944858408825335d46d48daf1a7a18746d940e186d6009c00680112132029429086570746044c81880e1005a13c2089c0a50022010c1c884132162023c0438207016a035e0ce80d7090d0386819902d206e187471f4087814a004402190b1011e081c08981cd03c64542014c4291bcd009e1b88029010e025404f8205035a07041318303004e0aec1b885db0b81021e014837101c2021c0af80e91aea0ae40948d6c810f00a4070808682bf35d40668218810f) (ReplayFast.packedGroup 6 0x54e1fb824109bd015e8588463042e088c1838056823b049c01b804f0122003c609802106e206140708dbf06aa0984336834f023a1b147a84127806e013c09381478c32008422880a706d647e406682b9182609dc07484c2824f00d4010829523de12a48fd85d90bde02c4122840522c20f1437786fb0b5616b430c819908a2199c10381a10a9a074201bc04f028e185401b804f024e051c8da82050042070c30a91eb026200140be800f204600b4813414980421a142954147a3ce0082093c1270982049c02786151fb6111c0538020824f049c0278615006e049c0af802101c2049c0218091014a0044212800f216240842098bcf21ee3b0c18c8f36824f013c30a812708be18541b58149030a051c6ba88071b6105260108615033200d4342823323de12a48fd85d9093e09148b083c50dde18641de81250ed6104c27341278042013c053c011014a148402180b523de12a48fd83db080a1bec2d782b2809f029c0358127009e029c0a4800f20ad05261d486c2824f029c035804f0292029c012812702a6400c04e8ffa82a7054c6ba8dca82a70b1404e81e91b89049e01080e1006a1a1c8f784a923f60fac2c591610d5e1bbc09384e50e260d5a0a4c0a700d6054c02780a70d8603348c584bd05620c2c20a404f814e01ac027411f816603a429e8d54809f052408f804f02aa05bc35f800f051636520aac00f014e052408f83a900ca3702027c11f0292029c0aa800f1b2a00843438467009e042a0aac371023e052405383a9001e370410781e923320fe40748586823f0524053802f01fe0dac6ba83a91bba0cfc7ae8218805f00d401080e10d0e0a5411991ef095247ec37180b30162162c8b086ef005e0b04357866d023e049c3b984e506ae0b7c24881ad083e064a0a4c021027a05540b0814902df003c7fb41498d7e14e401080e102920f620b0c0b500410556010813d014e054c1d48699001e00440528043004203840aa83151dc505760708095040a098434d866c82ab0ae421283191ea5054e01080b5027b029402180e106e21a1c29981090576071404891ef0952162c16086d7063d03ee15f848d0d2d029e31b80fb206e04f4816853918da086c053413d81f63f6c81b8021027a36941078153052a003c053413d81c204240e2813c82a702cc3058f38827b1a1c1b890370086426429980a50122035c1dd834d1e7247bc8fd853f0b1601a4160918281f718dc07d410981ae103a07dc00f021102461b880d70a66029400882bb0b36024407d41098042066408481c3004a3f648da81e3026206dc0e64131a36a069402186db014a0044166412181ae1b6a012c0250081042608490291fb20484810802101c2151c0a4815e82430dc4084902902423cdc29f813d057604c209ed0bb1b4504c61b8909901ae0bea090cfd9033214cc0db84ad1b450426090836b004204c40a380b502aa03a40ae8d75099d02d602180a50c8a004429080b500570044052852100860dac09e8109078600ac3774147804203847ef8d75028e0f546d48149882614c2098c121004211440a4813102a605746ba828b1fcd05767ae8d6a82630dac01080e9026205560aa833f1d5d05566ba8db30852354a098c04501c20dac0528011026204f4290810907d60f0c30b4153814a426c0088521016b02d40a983490705054e0218405081601640b782b2829300840708fdf208e051c6ba83d71b5204c421a414780420fac1c18387078606c48fc8da9068e04f602280a5002210fc2d0413186d603a402284510d060294207801107aa104c857808f0cb621140d34121806a008414a8687046617648f784a923f6127c1de80b1048a162c8b0841308360b0435786b506720aa41ed87070cda13943b9835706c2364c6b58db30cbe199a072c18d06b619c2071c685222600240e180e301ca084a08ec559027903be2c586b481c707c40c3819281c3070491540a7803a4072010c02103ea143c14c81ad0c820762035c1f516a61402013c6530bea07e41314025878e07148da88f900260482010c0250366008401380251c5238b41a88e2b00d638c41fa85e480d70d44715861b1c6e022471a8049086638ec03580a708262abc1c88e3306ea11648da40a78c36051c41b8dfd0a5212fa035c6c104a22e5c7198aaf023a2d92027c0cd0acd009e0078025004e13bc010843305fa0dbc7f68fe9030a17ec7fa402780420094013808906a2013c0078ff71fe63fc40718fec809f009c0078021004a0d4430d8ff3232a42cc13883f9047e3fd2013c02500420d4401b4021804a022401280a700d6009c02780c3019a35d410a80e11a82008469a40e1843a0a346f5404f804e01ac0538025019a0ae41a881e6804f009403580a7004e03346ba804f018703642c6404f89ba138c69a402780d6029c012802706de033415c8d7502621362013c0cd057235d40138d3f047634da013c027009e37a2035c0a700d638f40618e3f04ce0fa431740c3804a38f46ba8d3d01861284721878101b20a346f340c39aea34f40278e4900f6391430d85bd05dd029e00780e1014e00940a484ef06de061406687fb1aea0ae4061827101de36fa098c04907fa15940aa83a30262066a0a4c0e1014e00941a880cd1aea0ae4302860f01de37040718dbc81df0dbc077852908de47740f685d6804f009c86940e188ce)) (q (ReplayFast.packedGroup 6 0xa4008802b1cae39ec73086371c6a2abc83580cd1aea0ae420984bb1be6351c7058a4105da29d41508424805700a40358011003200a4015802f1c5638b41d38e32805f03346ba82b923160ac4017828f1a820c2c6f5402f8752304c1188e5901ea396a015c011003200840158e531cbe0fc429683d51a8a104c07085308057004400c802906e200ac71581291c5900ae0088019005235d40488d4100421a1c1b880cd1aea0ae408f8d36803300a40358019005200440108269005619240158f5d075238448a5863e8057008c7188d750b1a1a8a00cc029002200ac371863706d6008400c8e2d23d60ea4733401980420dac00c91eb100e00840178e3901f638ea017c80706d600847ae8d7507523a1470882bf091a1e040f08d4c8033008401b836b1c6235d46a291eb0086088c73c841d1bde02f400c816d0a12179c04b402b805200ac035801106d600bc02b836b1c5a35d47ae80cd1a820b3c84c405780220dac01780111eba47e404583a9028e015a045c0cd06d617b407f40578022008405a8d4c805f38c46ba858d0d9d00ae31b8021011604f401740298022391c014800d002238f471f802b0462390a015c0111c7e38f41f880210056070c0e2810918b234f2015c0111c7e38f429680911a7900a600880a300ae004471f802b0dc6390c26480290c6e38a2014ce3f06d6008431790bd1bfe47ac0f680291c9900ae0088e3f00ae00ac35c80210116031202bc0111c96015c051c0231c86008404e82691c99015e0088e3f00421a0c1b581851c9a015c15f86fd053a00dc1e881b11c860a7c13f802880af0044010836b030a393402b86588057201c7214011801a004401580350312029c015820501460cf404a825102b6004401080f9017e4224042810c817f028c01582050042004412c8265017e025412f82610cda1a0c30887710dbe1b9437f86a903ad02fe01080f90862056c05f8eb481f300d406e40bf812a094421880851df9029e015820501460cf401a8011024e177c01540a3805600d4051402b802200ac0c48021014e07145cb91d9078e180a015c637005603e405f810d8022401480684a50bf6125c7f540bf802200ac05f80f90042029c01b8c1321020ae43fd80cd1aea03c421682650e1a37440228a75096a05b425d8325158604d207cc0bf1826004401580a70dc6049a05fc011005640fc05f9039100e17ec24b901e817f004405386e302f1029e008802b0c6e029c81590791ff2043485a80cd0572370c1588ee501e216ec61280d7017a14a483b8843209d029e008802b017e047407c8113004218dc2528d75014e133208ec011017e00ac07c811d0225049e007905c823b0084008802b017e18dc07c8419094a271405a84cc81f340ec81c903f0992201c835901e817f18dc008802b017e03e4089c00f1826417207cc01102f202fe04580110056008406280a3182602fc80640c58d0e47bc254858b22c2038488886ae809f0cac17a402b8022013c010802b23ce0622015c011009e40ac01086371ff241ec4e28fd3057203346e1826501e23b9406b802b14ea41dc82784bb0459013e0108683009e00dc37e87710dbe0d7436e404f8c6e004402780c50d9903d63b3861900421a0c3fd841704ca06b436f8193032a48ac23486a904ba0902062c011009e008405180e1019a1fec6ba82b904ca03c40078db71dae109425a40bf802200841b8813d0225028e0088178809f008431b801106d6479c0278fdd201e14d4074805701e20314802404f804200440278057016a028a02cc0e1034a0d6c336405781c2479c341829523de12a48fd85d90166162c20282c10762091402c866d0ede13941ab86e5045e0fba027c0210022013c05a8454809f00848f3813d08a900de0e181a508d2065c0df81dc8023008402786850c2a448401b86c30042013c00880370d0a448490981c30c2a04c40be800f1fda36543508ff4806f0044010804f23d6001400586850c32484c0e180370c2a06648da81c5172e04c40f181fd034a05f43b683af039e0ac40d187270e9a1aa430683c907960f8402c85530b521b4c10385c3034203d424e401180ae00440278615017e1b0a06ec6190d0a1d2c08c8095013e0814909864b0b0a098412f81bd096219b42e5876d0b1e1c9c07c855e817f015c0088037019a462c6ba82b9097a0ac4147830b0681015e02780370022008430a80570c32114405f84e909c102fe010804f0c32114401b8011014e123c8b884ec80af008414a80b10c2a11f40108295016217bc119803500ae00b4775864d1eb5015e01085ef06d618cc16190fb014e02fa008c037009e004402b812700421a1430a811d0e96046410282ad067a037208ec615029e047400782351b29053e30a800f00420384212851f0c5a054a093d213009d04766098ff5203214b46cf4057809e004404580210c2a1864053845100ad022e01080e1033200d434291ef095247ec2ec85ef080a458412283c50dde049437d85ab0b5a1394045874f0cda0d3c0708615014e199c16c81a280af47e42494011806e013c093811d0022003c03287fb231636e46098265056236fc0a78b5905ad00460108043014a00440ae8057001e0554831907104e2482c0f5863b1e9a06ec76e4155805a033415c918b1dc207ec158816280af00840ae80e100ae104c2158183040e) (q (ReplayFast.packedGroup 6 0x10441fc8375113100ee0088371051200f4047802f001617ac1b680090bd20dbc01d878506560cbc19181010cc6116c22085a5021a221443a807310a904062f48668807700f400281090202145c01d41098f2600441b88289005e002c2f5836d001217a41b787c509ee168c084810d01d60502086c72f026a0f7a084c89f10ea01d442a408f801602940b680f90f0a023c28d86d4807b0014004803d014a0b34083c1a50cda041c0cb403d807a0dc42f5800906de042408b805908d20694336810f038a065c181810d073e0b7403641178bd60db42f4836f04fe1dc437286690cc60504169410f834a449c336410d821200f400883710512002c004836f021e01640d2866d032e0c0c086410f8bd617a413f87710dca0cdc3348165021d042601e801106e20a2401785e90b8e002c2f5800906de1194075866d069e0ccc198804f04fe1b942798117026a043c1ef8661113e21d408480750dfa21540568677013e45ca08bc371001600241b780df0aba050c095403d8bd617a43b3811701d600f439741178ece0db42f4836f01ba18b433482d705ce110417f81410b4e19b2075c5e90b8e0a24232866e807b00f406ec36d0bd20dbc3b3862d0cd21694220403d8a520dbc1b882890bd2171c008800500160dac2f5836d08ca1d9c3368727009e09fc07585810dca149c25d80ad050a00f40e285cf01ba11c4010410d82660432089c32f02261e1408087c482270cd419786d480ef0db4004836f00ed043e1b6800906de13cc03bc4410baa117422b82bc80b70dc4144800b0bd60db4004805b0f0a1b9431e8103017201da04dc37106da13f405c8853111208a404d831704221e52086c3df021101ae1b8836b06da01aa084c37106d6141414388a2811f0dc4002800b06da002404787850b5613da07fc88710d6032c42c40fd86e200142f5836d001202942ff808d01f205dc0d340ab8512001407e8225015608e419d40fd86e2002c2f5836d00120cac3b88331009e1b9409a8519120103ee15382a507e503e6002800906560cb404640f3852e241407e8343022d00be1dc802f1b0e03e46c880f3013a361207cd1e7005703cc029802b001a360a079c3b9036600bc6c380f31b22360c19f8d4f0be2359c02ac0550f0503ce27783b8805734e40178d871b0a242c30e8d8f08f23642014c02b005103362468122818b0044144802e80a700441448d8c805f35fc01380231b0603346c780c500a6155c079802f1a9d03ce5a18413106d03160668d8f242636446b382c7240a353c0588027167e0ae46be4027804e35f407a80c51b19009e0798d67004e03d61d280f31ace02cc14a8d8081e735fc9098d91058e34e407990b31b1903ce3438d391b0a484c6c882c70a7e003c6c084a9093503960e286b0819b484c6c880cd1afe02cc6b382c71a72003c6c080e521660ecc6c640e5a426364406680b31ace1a2c1b88d850bbe444c6c5854f1af903361dc83e7052a36346be80c59a72484c6c8846b1afd030e1618576817f123408c8504816b00447be40a79f0203647bd40a386a23dea04bc21f0a0e0eaa045c445036a11a203ec68d091247b4175824680d70a1c035407791122174064887280d713f428280b9114101a615783fd09a20e342a24065801e389a02bc2f71ef5010e363920f032d00de7898e9900c23dea010cfbd1f623f2c7d1852d1b0d006605280430a7e0b240348137021d004600881b30042304c008817500ae006403b8021002200641a880648043015c010801102ea01ac7148fdb1fbe00dc7ec84970bf60eb47f24065802205d403e80578032022c035805700ca00446ba861b00220dbc010868f019a1fec1388ddb07ea0f92045c06b00ae0064032808b0b8a35d46d485fd1a79022e1b3806480fb304c7fa40658032015c032801106a21082035c0110ac60082032c057006e057a02bc0110042016421b86aa806f0d44008402f8162138a015c58f065222e2014c0e101c9006601083ad002300440148e41003200840ad809501f238bc12880851ce500a60068019040a46d400c809504a200d40ad8011004203e4014815d005600bc71680851ccd00be0178e7f0ab63532017c02f08362abc0428e32805f021469d402b9c560ea472d40298022008400c80f9013e06b401a815b1c7e39147148e3d1c9a00a4721825b0a8e06741bd815f0c9e379a014c0110032056c714809f035a00841b88029213e35d46f380d71a7900a61878e4a803300a400880191c82008401b8c130ff639c413286830dfa1b7c31b87691c5e39cc0798251010900a6006801100323904014806b1c5d00a600880191c8239ac72e80291ca21fec13280cd1bda41ac25d82b91aea1adc078402980220064720806b002200647208e2f019a0ae46ba8ded0a5e02f46a14019802200a40158019001a398401786371c6900be01081c3026201946a34019801a00ac0148011003200bc0358e2c805f00840e191b503c604c487e8d408033008401581c3003200a4008802f00fa015c2968637026234ea03ec021038601f41188d750262351203ec0210752396c8f58005005a052472c402f80560064014801108ce0dc401780570b7e04a202bc6371c5500be1b8802f018603346ba82b9213234d40748d36805f0dc401091eb06e2119c72d82c5148a37a42b9807d21f634fa015c00d0032) (ReplayFast.packedGroup 6 0x2cc01984751e2a013c02083bb1f2e07dc7ce8003005a16dc7cd403381663c541c3916107d600cc1e281250fe23e72019c38707d645840598f15004e0c748fd80430dde1fc47ce868d0c320d62013d1ef076600dc25d80270952008c14a80b322c20e8c1f58011051200cc3f883931e3100de2548357070e00dc033806b802201a6144802080cf12a41c3835707d61c4a031c30105f2131a030c0110041009e1448011242612a40138f9c806f0f742c44027a2c20f0c1e291ef07d60a5405885d90466434c1ed803723f6009c34380231d3e3eec37d84bb09ca03547dc402780c21bec04c85af1842316401340618046316409e802e80bf3e0478e8fd105920e6202dc0111f1d00f6027803c80b302cc2a881692345013e02d803b0042008c7db8059009d016e02c8f2306d63f340bf8fb7067e03a475440598c6e3e1c15c8f98809f3c8c059804b008f47e4017403d9c46003c7d4403b879e1a4403440218cd63e8401d8fbd004200d47e0403b807619ac7d0803d00663f0a01ecfbf1c363e4412b80e70102465424c844d0d3a1a7c1268fc504ca12ec373871101063f1a01dc2cb006611dc7e0802102b100e60e28ea4806700cc31b8f7e806700dc7de8f91001a00cc7d74037804247bc2068fc08067001419f82b908c23a82018c00501d100860188fc50d163e440108fc70c4a386c01980371f861b04859848d058e033c00040378c4a00847c880311f8a1a2c70d80331f8e0a5405981ef01e100ce12882571f8612a407791ee80633e44010862500623f0c34384a9052a47bc058858b04863a82018c0231f5e00847e38031091a0b8436040318e6645841c383a307d618d40f1819704a20e4c323824a804318547bf8021016603c415c8f90804347ec346870b0c4a0a5400080430946049424583650b5a190c3924009a13200161b5800506e20a240088009038208f42fc80e10bee00e402f8063050e1414154886510b6225443d88a50af2144c05b80f280130db42f4836f007600dc01e800902720cc408085b3008d00260088371051200f4017836d0076008405c84fd006e0544005836b001221cc0a5804f113a01e403a888310a603ac1958889019221740198031112206540c9815700be018c450812b112e0dd478b404f807600f41b6800506de12ac02784410f1e0aaa027c36d06de00f425583710076008427e8289002202e4439803702a2002c2f580090bd216942d888a7021a0c8c44480c90206217201ec0370446029401b80f900e20db401d83710512004401080b909fa026c4414021806e00ec00280090042029401e808d02ce03f201ec021044600da010c03706e20a24008803b02a217a42e3800b0bd60db4004836f005e008407583330662013c19580ab0dca16d41908519030219fc397810d0b56223c43a889f082a052c20d80f080430044144803700760544010803d0ee20db42f4836f0202011e3828440807b0dc400585eb06da00242f4836f0b961dcc0818857007a011c19688690196220c480810d1109011e1b885eb06da1b6419b403d864e0c8c43480c910fd00861b683710bd200ec01b85eb00420c8c19486df0dca14640a084f880430044144802f06d617a42e3803b02a2015c1058037069617ac02c803d0042172c3b9810300b605ac023405b8b9200441b78371001617ac00485e900b6460c030852902190186008802f06e20dbc03080dd01bd018643a886710be052c05d8dfa80b7002c00485e90ba204d2010c37105120dac008803b02a200dc017836f06da17a42e380570416016401e85050696008402d80612306160c2e983210886040c1ef885f10ea032c453406186e2002c004836f028604d406e855c80b70dc42f5836d21961b62010c03700760dc400585eb06da002401085490db204aa010c01100760dc4144836b02a200dc017836f06da17a42e380570416016401e8505000a17ac00480210d661abc02d85b5064202a4220818b031e01b42e686648043004401786ff09ea008477480611f423e7c2a08f1680b30c341b8800b06d617ac00485e906de0834143805900b61bfc35d84b10b9215f4221858502f6011c37e813f07be03fc433885f01422262030c0610989016e2f586090dc101661b8836b06da100201ec36b06e20a24008803b02a200dc5cc836f06da0dac1b885e900b200f47cf405986da48a41b8836d0bd20dbc01ec4cb114216d43b886690282110201bc03b0bd2171c00883710512002c1b585eb06da002402c81a50cda043c083819708ca0c0c03582870a0a0a0c440888d10fa1b640e4812b1ef200dc7c0403b8bd2171c008837105120dac00480c7007a00ec02c8469034a19b40878107038a065c172846506061c0c143850500ce2204446887d114a00c418882270276216a01dc03d0bd2023c01d816502e20cc419a80770cd100ee01e837100160db4089805b007600441b88289007a023c2f485c7000a002c1b585eb06da002403987850cee1b5427d8193006613dc031805f0b92168c09684b1015a03ac33440ad86e2002c1b585eb001217a41b7872f021a223c451889911260dd41fc4073869617a4140866880b700ec056803d011e0d3c2f485c700220dc4144800500160dac2f5836d00120dbc255879308821e1407685c90b4a16c41918031006612c402d872f021a027c449888f1146)))) (q (q (ReplayFast.packedGroup 6 0x11e013803d008601cc31b80948087003c021807b0042011c00280c70082009c01e868d0166001406380030c2a47ec0528f83072a148402c8385052604947c4837f080d01ee30a8f7a8087003c0398021000a002c021807b01c201f4017841b168606147d5407d80460484048407b88a600f2021c0210086001201ac0270069017e02e8073001e0ae402f81751ef5017e013805f1ef6009c2778095007501ce059871f004e00f412b80050166017c7898073004202140218f2680e7009c01e80b300e613bc789846b1e4d018e059800705c500ce016828900663de476a8f8d004e017e00386530bea018c13140339c2a0014063800f1f1a00cc04c802080bb02cc011805d1f1e14dc7ed9213082a023a02ec02300be386403d805d1c5901ee01180b30572380a02fc28900be02cc011806f85723c6202fc023001e01bc02e8f9f004e00f412b80230016017c1d08fb880df008c1448f7c80bf0bc4002402d8512004470e8f93005a01f202ac683000a031c15b402d800a002c01691e700aa099402f8fd10d4e1d941d48f8080bf000c0d5821f011501561448055005a479c7e98fd0805b00b41448035a16600f2016c02d006a0a247e882c500ab18dc7c04035800a002c0018185046e1a9a016d195051200f2002c011005a00d41448005016201f42b7402d800a02c40088035015e0a2478e8f93005a0ae40f9402d80e6004431b8289000a02c401a80af004205fc0378fcb03e600b41ef805f07ad00b61448005016200d4057817f00de3f2c1448035000a02c40058003005a06147e740518a3a008201ac0110512014401a80110c6e0a2406c8f7b00aa01ec7ae802080f70a240088175006a036405140738c4601fa02ac011051200d431b8248806b01cc00880d905120014057803506a23c5a01ac2b900220a2400280af016200a478a803500aa3e7201ac011051200140588035005101ce144801100e600841448005015e004478a80b11eba00a2039c07300220a2401082890022020406c8005015e3c5c04e84491bf6002c1898185007a15ec35080e71ace01ec78f40818022036414482c30a763d7470b80c108dd01ce00880830512036404080731f5d020e144808101b200447cf800706c6434c2bf8fba81030a2400280af00223c6201ac00706c5001601a808d0106001415c809b1d61001601a801101063a740468e8d010218a40028eb11dc60b14047c1b91d49020604180351d1a37a404683450166000c0408ed71dba026c75883a9011e3b8c76f85d7005a465412b844d0d3a3b841328172811f00d4041808d07520c4c7714083811e004401a8082811b00d476180d90b3900d6040809b011a119c013803501263b1c757850b0b3207dc9098ed28127004404680270046119c04d808101263a6475a85691bca3acc8ca91f904ca17840624093811a02cc01384670572144428490b32426024a01ac08d08ce026c01a8ecd0a1a0ae475d408d8022026c01a8081000602dc046809709663ada04bc0a1011a02dc04d80810006025c75a80211df6074c77a82b90a5e039c8f38ef8812f028404680b7006a000c04b8ea71e1a074c7ae84b7072e039c8f38f0a812f028404680b70136000c04b8e991d7e074c75c8f5d0ad6039c8f38ebc812f023405b8003005a3aac04b8d630102002c8fc800d0cf9025e01a80030c32088404b82f28143023405b809b006a02040018ec71d9a3abc0168ed0811b0204050809b011a02a475b408d816e026c04080ad011a3ad41d48efc811b027478880b901561a840468d648173020400640ad815a3a8205bc0810da20a247508ea3015b027475640ab9dce027477840a987523c1a050cec71d920274769409b802201740a840818102026630d807e812b030c859408181020a240088e9c81030204047c0d9001e1422046d08f037203ec20740818102023415c81751d61023600880838c72020433982b9001e14dc2ba40818ce61674761407d801e3e8a028c0510366008203cc4cb153501de03b8079011217ec7d38c5318ae11b42658e9d02ea3dec2f88f17058609341d781d1049e094c12a81e5062e09e203cc07700421a5c7d685fb029a3eaa03bc01100eb0b6c7cf40739eba3e7a038c0b30d16000405984390946129c1494005887600440024067979e3a72014cf9301b23e32002c07300ea00a4038800500ce0822002c03d092a17ec0078e25000a061203ac559041200d42ac80bf0a5211ba039c03500e600d4038861300ee22e403a8eed017e3e8c018878102a101de16882d5040a17e43384075850e0ba434680b300fa1cb2039c559017e14a42378fa280e301c4300800c80e310ec03840679dda32f428a80b3006a0114102809500ce17e462f84b9028a098a038c035245d019e3098588809b106c017402b84e64652009c0111bc6013401580110026385c296802f01ae004470b8e1d056a13241d3846d1c4e387c282802d01c6384a026c0111c2900ae1b5802b1c3a1324350802f217a019a015c36b0022009c05891f9005601340f68e13057237ea033c1ed1bf501662698b84809f47e40104043818e071c0088037004e00440278371030a0ae48fc918b00560ac4021849d232a37ea021c0231dda32f402c84a309fd00de02180270162008c7c780bd006d010e7bc803300463e3c0138009006f47e40154033804e) (ReplayFast.packedGroup 6 0x8c00b800b0022006c001802f06a2013a001c0250042005c005833f004e0dac00f81d5005203c47ee8003201d009600b800b004211e440384ef2019008600b800b004247e404e91e71b41008600b800b23f2364c0298d3b01ce465412b84990c3a11346cf82650d3a05cc6d0401b86d6006c00880170016009402180211eba3c4a012c04b0055005e1b58025002e00ca012c42f00223c4c7ae851d00c1008e0128fef004600b60bf800a8047008c19f8eb880470044011801f06d607540148f311eba401a012c12f004a00447bd402b867e3a62013c3511d69004e3c0800b85120004015801100423ec470c800f1f3e004c04e91e70015004e00080111f6200ac0108e19001e3e7c0138fb3007a3e3c00980e71f71009e0088027025e48ba013c0010022009c0978fb0804f009c008812f1eba3c6401f80311d3d00ae1e78027802201a414492290069008e31b8f82802700041b5809d001b06140034001801a000400480390512004401780230042004c01e80271c2e3e3412b804d010a0112013c023001a0a24004801100aa00ba011c023008200aa011c28900223b5430d8289002200047c680230b1200f2011c2890022000470b803904ae0214016400d80460a24008922f00030094004801105120d44010802f23f2003414480470022009c01e8351004200dc0118fb51c3201c47d9825700023ee2023c00900220a241a88021006e00e4017802323f201ba01cc2890012004401780230c6e3df470980390042003c8fc8f7a8073004431b828906a2189a000c0570022458400083a30d1a077c13d800a801b0a4431b8023001a10ec02d80111f760ea47be400d8876003401c808900c2011c06b802a808f00440178377002218dc148800b07523dea006c011087600340448020801b004421d800d00770024017400d80761a1c1488011087600e47c6841b21762cbc62c8aaf0a5212ec1f58f950612003201dc0110876022402c40398522046a01bc637006d00b6219800a80570a24008802b0866002c028802d00760b1401c8373001e387c8358aaf057212ec20988ab0e3d00ee31b82f6805b00ac0448433001618dc0168f7b1c263e14013803b019a434a016c02b005a10cc00582c506a2385c8598fd3007a011c0ff40518056008c70c8023001e00d61a88f9e805700d40288023002200b470c800f1f3e009c01e807100563ee201ac0510046004402f8f190586386400780351f3d017e0288637004602d2028c011005a014431b8009004200bc02c868b1f12134c5974059801200bc026802080a300441d4921300150116346800a805b01440228289002200b4030823b05723a1a028c011051218e2022c637005a3ad400880151d3100b614480111d960a240088e9d008a00b48fc82b900a200ba022c02d0c6e3ac431b80111d3247e40228d5080af12348cf405180863a1a016c0230c6e3acc1d492131de1004e01680510bc60dc402891eb0022009c31b800b00263e340728f7a802701841b8868700a247c4008802d018e008c00782011c3238840098e2480a300b4028805900c2035c06280110046003c02b8e1880b30164016405180a2004401680270c6e017c80f80211fd603c400f85b880bf009c008802d0d0e008c06b80c500b201347cf405984fa022a028c031005b0a24028806b005a0044299805901e9015e2ad8e1e805b00440138023051248ba00dc01b00590146004828900a200440118e1900460044013914c80a30044013863700a20a2402b40518022017c0628069051200440138051058618e42278571001604541c0405f851200440138ee880b7008c02d405d813a002a02cc687009901561bb802080a3009c38f40038006044200ac00300290136001810a8097000c146404780060342022c0030769010e001804a8083000c271403380061f1a000c003000100b600190948013000c004400d80061212005c1db0006001c0118fbb005a00340104007805a00847e881db00163eec003837d1e4d002e0ed802d00423f448fc800b005d00b603283511f5900a60018214803300440a8400da3f20024017400b80060fa405e8fbb067e3ab2003c045000b140c001c003001a06cc001c003000a00b400882891f6500160088003051200147dd80030022006406c8f9f013a0d4401040058006004400c80d905123e7c0148005001606148f3803d0b3e3ee2001c2890006006406c803300820014265800708e201e45e785290a763eb420986810041010602080210032001400380da8083001400c84cb01b2119c0198f17179e2cbc209802f0c6e021c053402d805a001401fc0c7008100b6008801901b200b403a801901b200b40088e170052001426583cd007e0e2400c8467005a00a406c8005018e002c13281ff11d21a0c37e8055053e19d4240403f8032036401680110052119c01e850500ed000e014800504de067c0d680050032132c014826f00060e4c06983a301ee00fa016c00303a500a600c802d08ce004414480288067001419f8018805b0064016801100660a240288f8e80670a24008801d1f1d00b619f80048033004414480330032150c31b82b91c250066019802d00ba01cc02f80210086011c1618019004e073c0f181970bf2098c181800700c601b405283eb18b200ba00cc00f1f5a2a7c00c804c808f003c02386371ef5)) (q (ReplayFast.packedGroup 3 0x40088fa30836150478b803100cd0016002800f002a00040308011000e187c02481b30082002c14d8018801f004416d800900160ddc0174005802a005c030801100361e0c024800f1bf617c400280131bc5006e000801700c2004424b81910006004470a82b91fa637ec2f883ad06bd005e0018011002a086c1d48e14802b00040088208800718dc0048011002e000c16d800b071e0dcc1bc8015005e18e41bb804100c1005600482db0016005c001812f0372005404f801b0352403480b83a72031006e16d800b00063ad475d852d1aa1005e000801680070004001801780220a247c04003800600441448f7a8007) (q (ReplayFast.packedGroup 2 0x1e002802d000a001c4038003051200240088f9b000e00bc8fc806105720cfc79281051d55001e001800100220a247c9800b005e010c003400b851247e41a88060800f0ae478e4005851200140038061000200447d1804103663a7400584cb1c2e113401e8f8d03d60eb47d54007800a007400580110076) (ReplayFast.packedGroup 1 0x4002828900120184008836b000e061402e40018002000c00282890022001c1b58f9307520032004c3510009)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36558 : (runProg 6 (evenMask 217) (s36558,get4 s36558 0) p36558).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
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
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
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
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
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
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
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
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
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
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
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
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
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
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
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
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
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
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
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
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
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
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3224 := (m.upC 62 0 [60, 58, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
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
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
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
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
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
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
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
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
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
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5914 := (m.poolC false [33] [15, 63] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [15, 63] 0 1 (by decide))
  have Z5926 := (m.poolC false [40] [15, 63] 0 1 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5946 := (m.poolC false [58] [15, 63] 0 1 (by decide))
  have Z5950 := (m.poolC false [60] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6117 := (m.poolC false [6, 18] [15] 0 0 (by decide))
  have Z6119 := (m.poolC false [6, 18] [63] 0 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6141 := (m.poolC false [6, 40] [15] 0 0 (by decide))
  have Z6143 := (m.poolC false [6, 40] [63] 0 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6183 := (m.poolC false [9, 18] [63] 0 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [15] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6241 := (m.poolC false [10, 18] [15] 0 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6243 := (m.poolC false [10, 18] [63] 0 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [63] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6297 := (m.poolC false [12, 18] [15] 0 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6299 := (m.poolC false [12, 18] [63] 0 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6313 := (m.poolC false [12, 34] [15] 0 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6315 := (m.poolC false [12, 34] [63] 0 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 33] [15] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 33] [63] 0 0 (by decide))
  have Z6413 := (m.poolC false [18, 34] [15] 0 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6415 := (m.poolC false [18, 34] [63] 0 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6425 := (m.poolC false [18, 51] [15] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6427 := (m.poolC false [18, 51] [63] 0 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6429 := (m.poolC false [18, 53] [15] 0 0 (by decide))
  have Z6431 := (m.poolC false [18, 53] [63] 0 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 53] [15] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6482 := (m.poolC false [20, 57] [15] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6505 := (m.poolC false [24, 40] [15] 0 0 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [63] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 40] [63] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [15] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6577 := (m.poolC false [34, 51] [15] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 51] [63] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [15] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [15] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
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
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  intro h2 h3 h9 h50 h51 h53 h57 h68 h70 h74 h82 h89 h114 h115 h119
  have u2 := posOk (f:=f) (i:=2) ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mpr h2)
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u1 := Z1
  have u65 := Z2
  have u5 := (R u2 (R u1 Z4 1) 2)
  have u17 := (R u2 (R u1 Z6 1) 2)
  have u33 := (R u2 (R u1 Z7 1) 2)
  have u66 := (R u2 Z35 2)
  have u4 := (R u68 Z141 68)
  have u6 := (R u70 Z247 70)
  have u18 := (R u82 Z883 82)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u177 := (R (R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u53 53) u57 57)
  have u55 := (R u119 Z2787 119)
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
  have u81 := (R u113 (R u82 (R u65 Z866 65) 82) 113)
  have u135 := (R Z3384 u196 196)
  have u139 := (R Z3424 u196 196)
  have u141 := (R Z3445 u198 198)
  have u147 := (R Z3500 u196 196)
  have u149 := (R Z3521 u198 198)
  have u153 := (R Z3559 u200 200)
  have u162 := (R Z3632 u194 194)
  have u163 := (R Z3644 u196 196)
  have u165 := (R Z3665 u198 198)
  have u169 := (R Z3703 u200 200)
  have u180 := (R Z3793 u194 194)
  have u182 := (R Z3810 u194 194)
  have good : Claims4 f s36558 := ⟨⟨⟨⟨⟨⟨(R u65 Z24 65),Z3719,Z7658,(R u65 Z24 65)⟩,⟨(R u82 (R u70 Z1138 70) 82),Z5259,(R u82 (R u70 Z1138 70) 82),(R u82 (R u70 Z1138 70) 82)⟩,⟨(R u70 Z1960 70),Z6272,(R u70 Z1960 70),(R u70 Z1960 70)⟩,⟨Z2671,(R Z7192 u74 74),Z2671,Z2671⟩⟩,⟨⟨Z333,Z4396,Z7801,Z333⟩,⟨Z1406,Z5583,Z1406,Z1406⟩,⟨Z2128,(R Z6452 u89 89),Z2128,Z2128⟩,⟨Z2892,(R Z7285 u74 74),Z2892,Z2892⟩⟩,⟨⟨(R u68 Z600 68),Z4893,(R u68 Z600 68),(R u68 Z600 68)⟩,⟨(R u96 Z1556 96),Z5758,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2241,Z6612,Z2241,Z2241⟩,⟨Z3082,Z7378,Z3082,Z3082⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5125,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R Z1759 u114 114),Z6108,(R Z1759 u114 114),(R Z1759 u114 114)⟩,⟨(R u112 Z2377 112),Z7097,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨(R u112 (R u96 Z3300 96) 112),Z7571,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3830,(R Z7690 u89 89),(R u65 Z129 65)⟩,⟨(R u119 Z1193 119),Z5293,(R u119 Z1193 119),(R u119 Z1193 119)⟩,⟨(R Z2002 u55 55),(R Z6308 u89 89),(R Z2002 u55 55),(R Z2002 u55 55)⟩,⟨(R u113 Z2725 113),(R Z7222 u74 74),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R Z378 u4 4),Z4652,(R Z378 u4 4),(R Z378 u4 4)⟩,⟨(R u96 Z1445 96),Z5657,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2156,Z6492,Z2156,Z2156⟩,⟨Z2978,Z7324,Z2978,Z2978⟩⟩,⟨⟨Z654,Z4934,Z654,Z654⟩,⟨(R u32 Z1582 32),Z5810,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2281 112),Z6672,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3145,Z7418,Z3145,Z3145⟩⟩,⟨⟨(R (R (R (R Z962 u3 3) u17 17) u51 51) u147 147),Z5152,(R (R (R (R Z962 u3 3) u17 17) u51 51) u147 147),(R (R (R (R Z962 u3 3) u17 17) u51 51) u147 147)⟩,⟨(R Z1817 u115 115),Z6158,(R Z1817 u115 115),(R Z1817 u115 115)⟩,⟨(R u48 Z2411 48),Z7117,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3432,Z7589,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u68 (R Z193 u66 66) 68),Z3879,(R Z7711 u89 89),(R u68 (R Z193 u66 66) 68)⟩,⟨(R u96 Z1242 96),Z5372,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2025,Z6340,Z2025,Z2025⟩,⟨Z2776,(R (R Z7240 u74 74) u89 89),Z2776,Z2776⟩⟩,⟨⟨(R u2 Z477 2),Z4757,(R u2 Z477 2),(R u2 Z477 2)⟩,⟨Z1482,Z5705,Z1482,Z1482⟩,⟨Z2197,Z6535,Z2197,Z2197⟩,⟨Z3018,Z7342,Z3018,Z3018⟩⟩,⟨⟨(R Z697 u6 6),Z5051,(R Z697 u6 6),(R Z697 u6 6)⟩,⟨(R u32 Z1632 32),Z5850,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨Z2318,(R Z7044 u74 74),Z2318,Z2318⟩,⟨Z3179,(R Z7439 u89 89),Z3179,Z3179⟩⟩,⟨⟨(R u82 (R u68 Z1029 68) 82),Z5189,(R u82 (R u68 Z1029 68) 82),(R u82 (R u68 Z1029 68) 82)⟩,⟨Z1856,(R Z6194 u74 74),Z1856,Z1856⟩,⟨(R u48 Z2465 48),Z7136,(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3512,Z7607,Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u70 Z288 70),Z4124,Z7748,(R u70 Z288 70)⟩,⟨(R u82 Z1351 82),Z5478,(R u82 Z1351 82),(R u82 Z1351 82)⟩,⟨(R u112 Z2070 112),Z6418,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R u119 (R Z2834 u115 115) 119),(R Z7260 u74 74),(R u119 (R Z2834 u115 115) 119),(R u119 (R Z2834 u115 115) 119)⟩⟩,⟨⟨Z550,Z4811,Z550,Z550⟩,⟨(R Z1517 u89 89),Z5738,(R Z1517 u89 89),(R Z1517 u89 89)⟩,⟨Z2225,Z6570,Z2225,Z2225⟩,⟨(R Z3049 u115 115),Z7360,(R Z3049 u115 115),(R Z3049 u115 115)⟩⟩,⟨⟨Z749,Z5069,Z749,Z749⟩,⟨(R u96 Z1654 96),Z5869,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨Z2344,Z7065,Z2344,Z2344⟩,⟨Z3234,Z7460,Z3234,Z3234⟩⟩,⟨⟨(R Z1094 u81 81),Z5236,(R Z1094 u81 81),(R Z1094 u81 81)⟩,⟨Z1912,Z6234,Z1912,Z1912⟩,⟨(R u112 Z2484 112),(R Z7173 u74 74),(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3614,(R Z7638 u89 89),Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3739,Z7662,(R u65 Z30 65)⟩,⟨Z1149,Z5263,Z1149,Z1149⟩,⟨Z1967,Z6284,Z1967,Z1967⟩,⟨(R (R Z2675 u114 114) u115 115),(R Z7196 u74 74),(R (R Z2675 u114 114) u115 115),(R (R Z2675 u114 114) u115 115)⟩⟩,⟨⟨Z345,Z4492,Z7817,Z345⟩,⟨(R Z1410 u89 89),Z5597,(R Z1410 u89 89),(R Z1410 u89 89)⟩,⟨Z2134,Z6460,Z2134,Z2134⟩,⟨(R u113 Z2930 113),Z7295,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z622,Z4904,Z622,Z622⟩,⟨(R u96 Z1560 96),Z5781,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2249 48),Z6628,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3104,Z7383,Z3104,Z3104⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5133,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1765,Z6120,Z1765,Z1765⟩,⟨(R u112 Z2387 112),Z7101,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3331,Z7576,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3859,(R Z7696 u89 89),(R u68 Z174 68)⟩,⟨(R u32 Z1209 32),Z5303,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u119 Z2009 119),Z6314,(R u119 Z2009 119),(R u119 Z2009 119)⟩,⟨Z2749,(R (R Z7227 u74 74) u89 89),Z2749,Z2749⟩⟩,⟨⟨(R u68 Z385 68),Z4712,(R u68 Z385 68),(R u68 Z385 68)⟩,⟨(R u96 Z1452 96),Z5671,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2170,(R Z6504 u89 89),Z2170,Z2170⟩,⟨Z2985,Z7329,Z2985,Z2985⟩⟩,⟨⟨Z663,Z4980,Z663,Z663⟩,⟨(R u96 Z1602 96),Z5815,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨Z2295,Z6684,Z2295,Z2295⟩,⟨Z3154,(R Z7423 u89 89),Z3154,Z3154⟩⟩,⟨⟨(R (R Z986 u81 81) u115 115),Z5164,(R (R Z986 u81 81) u115 115),(R (R Z986 u81 81) u115 115)⟩,⟨Z1824,Z6168,Z1824,Z1824⟩,⟨(R u112 Z2431 112),(R Z7121 u89 89),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3437,Z7594,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z227 65) 70),Z3883,(R Z7720 u89 89),(R u70 (R u65 Z227 65) 70)⟩,⟨(R (R (R Z1275 u9 9) u17 17) u153 153),Z5389,(R (R (R Z1275 u9 9) u17 17) u153 153),(R (R (R Z1275 u9 9) u17 17) u153 153)⟩,⟨(R u48 Z2039 48),Z6348,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R Z2783 u114 114),(R (R Z7245 u74 74) u89 89),(R Z2783 u114 114),(R Z2783 u114 114)⟩⟩,⟨⟨Z518,Z4763,Z518,Z518⟩,⟨Z1486,Z5712,Z1486,Z1486⟩,⟨Z2203,Z6541,Z2203,Z2203⟩,⟨(R (R (R Z3023 u51 51) u57 57) u187 187),(R Z7346 u89 89),(R (R (R Z3023 u51 51) u57 57) u187 187),(R (R (R Z3023 u51 51) u57 57) u187 187)⟩⟩,⟨⟨Z724,Z5057,Z724,Z724⟩,⟨(R u32 Z1642 32),Z5856,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨Z2330,(R Z7050 u74 74),Z2330,Z2330⟩,⟨Z3184,Z7445,Z3184,Z3184⟩⟩,⟨⟨Z1044,Z5197,Z1044,Z1044⟩,⟨(R u68 Z1863 68),(R Z6202 u74 74),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u112 Z2472 112),Z7143,(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3531,Z7612,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u70 (R Z295 u66 66) 70),Z4200,Z7753,(R u70 (R Z295 u66 66) 70)⟩,⟨Z1364,Z5498,Z1364,Z1364⟩,⟨Z2084,Z6425,Z2084,Z2084⟩,⟨(R u119 (R Z2839 u115 115) 119),(R Z7265 u74 74),(R u119 (R Z2839 u115 115) 119),(R u119 (R Z2839 u115 115) 119)⟩⟩,⟨⟨Z558,Z4848,Z558,Z558⟩,⟨(R u32 Z1521 32),Z5742,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2229,Z6577,Z2229,Z2229⟩,⟨Z3054,Z7364,Z3054,Z3054⟩⟩,⟨⟨Z765,Z5077,Z765,Z765⟩,⟨(R u96 Z1658 96),Z5883,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2349 48),Z7070,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3250,Z7466,Z3250,Z3250⟩⟩,⟨⟨(R (R Z1116 u6 6) u18 18),Z5242,(R (R Z1116 u6 6) u18 18),(R (R Z1116 u6 6) u18 18)⟩,⟨Z1923,Z6243,Z1923,Z1923⟩,⟨(R u113 Z2516 113),(R Z7178 u74 74),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3618,Z7643,Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3760,Z7670,(R u68 (R u65 Z115 65) 68)⟩,⟨(R Z1173 u55 55),Z5267,(R Z1173 u55 55),(R Z1173 u55 55)⟩,⟨Z1971,Z6292,Z1971,Z1971⟩,⟨(R u119 (R u113 Z2708 113) 119),(R Z7201 u74 74),(R u119 (R u113 Z2708 113) 119),(R u119 (R u113 Z2708 113) 119)⟩⟩,⟨⟨Z349,Z4568,Z349,Z349⟩,⟨(R u32 Z1420 32),Z5624,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2139,Z6468,Z2139,Z2139⟩,⟨Z2958,Z7302,Z2958,Z2958⟩⟩,⟨⟨(R (R (R Z644 u5 5) u9 9) u141 141),Z4915,(R (R (R Z644 u5 5) u9 9) u141 141),(R (R (R Z644 u5 5) u9 9) u141 141)⟩,⟨(R u32 Z1574 32),Z5786,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2260 48),Z6644,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3115,Z7397,Z3115,Z3115⟩⟩,⟨⟨(R (R u82 (R Z931 u81 81) 82) u114 114),Z5140,(R (R u82 (R Z931 u81 81) 82) u114 114),(R (R u82 (R Z931 u81 81) 82) u114 114)⟩,⟨(R (R (R (R Z1788 u3 3) u33 33) u51 51) u163 163),Z6132,(R (R (R (R Z1788 u3 3) u33 33) u51 51) u163 163),(R (R (R (R Z1788 u3 3) u33 33) u51 51) u163 163)⟩,⟨(R u48 Z2402 48),Z7106,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3339,(R Z7580 u89 89),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u68 Z184 68),Z3863,(R Z7700 u89 89),(R u68 Z184 68)⟩,⟨(R u32 Z1218 32),Z5307,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2016,Z6320,Z2016,Z2016⟩,⟨(R (R (R Z2756 u50 50) u53 53) u182 182),(R Z7231 u74 74),(R (R (R Z2756 u50 50) u53 53) u182 182),(R (R (R Z2756 u50 50) u53 53) u182 182)⟩⟩,⟨⟨(R u65 Z447 65),Z4732,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1466,Z5692,Z1466,Z1466⟩,⟨(R Z2184 u74 74),(R Z6512 u89 89),(R Z2184 u74 74),(R Z2184 u74 74)⟩,⟨(R Z2994 u114 114),Z7333,(R Z2994 u114 114),(R Z2994 u114 114)⟩⟩,⟨⟨Z668,Z5001,Z668,Z668⟩,⟨(R u96 Z1606 96),Z5834,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨Z2307,Z6708,Z2307,Z2307⟩,⟨Z3158,Z7428,Z3158,Z3158⟩⟩,⟨⟨(R (R Z1010 u4 4) u18 18),Z5178,(R (R Z1010 u4 4) u18 18),(R (R Z1010 u4 4) u18 18)⟩,⟨Z1845,(R Z6176 u74 74),Z1845,Z1845⟩,⟨(R u112 Z2435 112),(R Z7126 u89 89),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3454,Z7598,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3984,Z7734,(R u65 Z237 65)⟩,⟨Z1307,Z5414,Z1307,Z1307⟩,⟨(R u48 Z2047 48),(R Z6408 u89 89),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u119 Z2817 119),(R Z7249 u74 74),(R u119 Z2817 119),(R u119 Z2817 119)⟩⟩,⟨⟨(R (R Z535 u9 9) u139 139),Z4773,(R (R Z535 u9 9) u139 139),(R (R Z535 u9 9) u139 139)⟩,⟨Z1502,Z5721,Z1502,Z1502⟩,⟨Z2208,Z6548,Z2208,Z2208⟩,⟨Z3031,(R Z7351 u89 89),Z3031,Z3031⟩⟩,⟨⟨Z738,Z5061,Z738,Z738⟩,⟨(R u96 Z1646 96),Z5860,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2334,Z7056,Z2334,Z2334⟩,⟨Z3207,Z7451,Z3207,Z3207⟩⟩,⟨⟨(R (R (R (R Z1068 u5 5) u17 17) u53 53) u149 149),Z5221,(R (R (R (R Z1068 u5 5) u17 17) u53 53) u149 149),(R (R (R (R Z1068 u5 5) u17 17) u53 53) u149 149)⟩,⟨Z1873,(R Z6214 u74 74),Z1873,Z1873⟩,⟨(R u112 Z2476 112),Z7150,(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3540,Z7617,Z3540,Z3540⟩⟩⟩,⟨⟨⟨Z300,Z4224,Z7761,Z300⟩,⟨Z1375,Z5506,Z1375,Z1375⟩,⟨(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169),Z6429,(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169)⟩,⟨Z2856,(R Z7270 u74 74),Z2856,Z2856⟩⟩,⟨⟨Z562,Z4858,Z562,Z562⟩,⟨(R u32 Z1532 32),Z5746,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2233,Z6584,Z2233,Z2233⟩,⟨Z3061,Z7369,Z3061,Z3061⟩⟩,⟨⟨Z769,Z5100,Z769,Z769⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5926,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u48 Z2359 48),Z7074,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨(R u119 Z3255 119),Z7471,(R u119 Z3255 119),(R u119 Z3255 119)⟩⟩,⟨⟨(R u82 Z1122 82),Z5247,(R u82 Z1122 82),(R u82 Z1122 82)⟩,⟨Z1930,(R Z6252 u89 89),Z1930,Z1930⟩,⟨Z2645,(R Z7182 u74 74),Z2645,Z2645⟩,⟨Z3656,Z7647,Z3656,Z3656⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z125 65),Z3764,Z7680,(R u65 Z125 65)⟩,⟨(R u119 Z1187 119),Z5284,(R u119 Z1187 119),(R u119 Z1187 119)⟩,⟨Z1988,Z6300,Z1988,Z1988⟩,⟨(R u119 (R u113 Z2718 113) 119),(R Z7218 u74 74),(R u119 (R u113 Z2718 113) 119),(R u119 (R u113 Z2718 113) 119)⟩⟩,⟨⟨Z353,Z4604,Z353,Z353⟩,⟨(R u32 Z1431 32),Z5644,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2146,Z6482,Z2146,Z2146⟩,⟨(R (R (R Z2967 u50 50) u57 57) u186 186),Z7320,(R (R (R Z2967 u50 50) u57 57) u186 186),(R (R (R Z2967 u50 50) u57 57) u186 186)⟩⟩,⟨⟨Z650,Z4926,Z650,Z650⟩,⟨(R u32 Z1578 32),Z5803,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2274 112),Z6656,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R (R (R Z3131 u53 53) u57 57) u189 189),Z7414,(R (R (R Z3131 u53 53) u57 57) u189 189),(R (R (R Z3131 u53 53) u57 57) u189 189)⟩⟩,⟨⟨Z936,Z5144,Z936,Z936⟩,⟨Z1798,Z6143,Z1798,Z1798⟩,⟨(R u48 Z2407 48),Z7110,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3394,(R Z7585 u89 89),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u68 (R Z188 u66 66) 68),Z3875,(R Z7705 u89 89),(R u68 (R Z188 u66 66) 68)⟩,⟨(R u96 Z1232 96),Z5312,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u119 Z2020 119),Z6328,(R u119 Z2020 119),(R u119 Z2020 119)⟩,⟨Z2768,(R Z7236 u74 74),Z2768,Z2768⟩⟩,⟨⟨Z471,Z4750,Z471,Z471⟩,⟨Z1477,Z5698,Z1477,Z1477⟩,⟨(R Z2188 u74 74),(R Z6530 u89 89),(R Z2188 u74 74),(R Z2188 u74 74)⟩,⟨Z2999,Z7337,Z2999,Z2999⟩⟩,⟨⟨Z677,Z5027,Z677,Z677⟩,⟨(R u32 Z1627 32),Z5846,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨Z2312,(R Z7040 u74 74),Z2312,Z2312⟩,⟨Z3166,(R Z7435 u89 89),Z3166,Z3166⟩⟩,⟨⟨(R u82 (R u68 Z1018 68) 82),Z5185,(R u82 (R u68 Z1018 68) 82),(R u82 (R u68 Z1018 68) 82)⟩,⟨Z1850,(R Z6186 u74 74),Z1850,Z1850⟩,⟨(R u48 Z2457 48),Z7130,(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3464,Z7603,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u70 Z277 70),Z4072,Z7741,(R u70 Z277 70)⟩,⟨(R Z1329 u18 18),Z5453,(R Z1329 u18 18),(R Z1329 u18 18)⟩,⟨(R u112 Z2061 112),Z6413,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u119 Z2827 119),(R Z7255 u74 74),(R u119 Z2827 119),(R u119 Z2827 119)⟩⟩,⟨⟨Z541,Z4783,Z541,Z541⟩,⟨(R Z1513 u89 89),Z5730,(R Z1513 u89 89),(R Z1513 u89 89)⟩,⟨Z2217,Z6560,Z2217,Z2217⟩,⟨Z3041,Z7355,Z3041,Z3041⟩⟩,⟨⟨Z742,Z5065,Z742,Z742⟩,⟨(R u96 Z1650 96),Z5865,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨Z2340,Z7060,Z2340,Z2340⟩,⟨Z3223,Z7455,Z3223,Z3223⟩⟩,⟨⟨(R Z1089 u81 81),Z5231,(R Z1089 u81 81),(R Z1089 u81 81)⟩,⟨(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165),(R Z6226 u74 74),(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165)⟩,⟨(R u112 Z2480 112),Z7155,(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3569,(R Z7633 u89 89),Z3569,Z3569⟩⟩⟩,⟨⟨⟨Z320,Z4248,Z7774,Z320⟩,⟨Z1385,Z5537,Z1385,Z1385⟩,⟨Z2116,Z6442,Z2116,Z2116⟩,⟨Z2866,(R Z7277 u74 74),Z2866,Z2866⟩⟩,⟨⟨Z588,Z4875,Z588,Z588⟩,⟨(R u96 Z1546 96),Z5750,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2237,Z6600,Z2237,Z2237⟩,⟨Z3077,Z7374,Z3077,Z3077⟩⟩,⟨⟨Z774,Z5110,Z774,Z774⟩,⟨(R u2 Z1727 2),Z5946,(R u2 Z1727 2),(R u2 Z1727 2)⟩,⟨(R u48 Z2363 48),Z7080,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z7567 u89 89),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R u70 Z1129 70),Z5255,(R u70 Z1129 70),(R u70 Z1129 70)⟩,⟨(R u70 Z1954 70),Z6260,(R u70 Z1954 70),(R u70 Z1954 70)⟩,⟨(R (R (R Z2649 u50 50) u51 51) u180 180),(R Z7187 u74 74),(R (R (R Z2649 u50 50) u51 51) u180 180),(R (R (R Z2649 u50 50) u51 51) u180 180)⟩,⟨Z3677,Z7652,Z3677,Z3677⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3724,Z7659,(R u65 Z25 65)⟩,⟨(R u82 Z1139 82),Z5260,(R u82 Z1139 82),(R u82 Z1139 82)⟩,⟨Z1962,Z6274,Z1962,Z1962⟩,⟨Z2672,(R Z7193 u74 74),Z2672,Z2672⟩⟩,⟨⟨Z335,Z4400,Z7802,Z335⟩,⟨(R Z1407 u89 89),Z5586,(R Z1407 u89 89),(R Z1407 u89 89)⟩,⟨Z2130,Z6454,Z2130,Z2130⟩,⟨(R u113 Z2921 113),(R Z7286 u74 74),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z614 u74 74),Z4899,(R Z614 u74 74),(R Z614 u74 74)⟩,⟨(R u96 Z1557 96),Z5759,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2243 48),Z6620,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3100,Z7380,Z3100,Z3100⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5126,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R (R Z1761 u66 66) u114 114),Z6110,(R (R Z1761 u66 66) u114 114),(R (R Z1761 u66 66) u114 114)⟩,⟨(R u112 Z2378 112),Z7098,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨(R u112 (R u96 Z3306 96) 112),Z7572,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3831,(R Z7692 u89 89),(R u65 Z130 65)⟩,⟨(R u119 Z1194 119),Z5297,(R u119 Z1194 119),(R u119 Z1194 119)⟩,⟨Z2004,Z6310,Z2004,Z2004⟩,⟨(R u113 Z2726 113),(R Z7224 u74 74),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R (R Z379 u4 4) u6 6),Z4656,(R (R Z379 u4 4) u6 6),(R (R Z379 u4 4) u6 6)⟩,⟨(R u96 Z1446 96),Z5658,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2164,(R Z6494 u89 89),Z2164,Z2164⟩,⟨Z2979,Z7325,Z2979,Z2979⟩⟩,⟨⟨Z656,Z4935,Z656,Z656⟩,⟨(R u96 Z1599 96),Z5811,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2285 112),Z6678,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3151,Z7420,Z3151,Z3151⟩⟩,⟨⟨Z967,Z5156,Z967,Z967⟩,⟨Z1818,Z6160,Z1818,Z1818⟩,⟨(R u112 Z2428 112),(R Z7118 u89 89),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3433,Z7590,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z221 65) 70),Z3880,(R Z7712 u89 89),(R u70 (R u65 Z221 65) 70)⟩,⟨(R u96 Z1245 96),Z5373,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u48 Z2032 48),Z6342,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2780,(R (R Z7241 u74 74) u89 89),Z2780,Z2780⟩⟩,⟨⟨Z478,Z4759,Z478,Z478⟩,⟨Z1483,Z5706,Z1483,Z1483⟩,⟨Z2199,Z6536,Z2199,Z2199⟩,⟨(R (R (R Z3020 u51 51) u57 57) u187 187),(R Z7343 u89 89),(R (R (R Z3020 u51 51) u57 57) u187 187),(R (R (R Z3020 u51 51) u57 57) u187 187)⟩⟩,⟨⟨(R u70 Z706 70),Z5052,(R u70 Z706 70),(R u70 Z706 70)⟩,⟨(R u32 Z1633 32),Z5852,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨Z2319,(R Z7045 u74 74),Z2319,Z2319⟩,⟨Z3180,(R Z7442 u89 89),Z3180,Z3180⟩⟩,⟨⟨(R u82 Z1030 82),Z5190,(R u82 Z1030 82),(R u82 Z1030 82)⟩,⟨(R u68 Z1857 68),(R Z6196 u74 74),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u48 Z2466 48),Z7137,(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3514,Z7609,Z3514,Z3514⟩⟩⟩,⟨⟨⟨(R u70 Z289 70),Z4148,Z7749,(R u70 Z289 70)⟩,⟨(R (R Z1356 u74 74) u89 89),Z5480,(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,⟨(R u112 Z2073 112),Z6420,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u119 (R Z2835 u115 115) 119),(R Z7262 u74 74),(R u119 (R Z2835 u115 115) 119),(R u119 (R Z2835 u115 115) 119)⟩⟩,⟨⟨Z551,Z4812,Z551,Z551⟩,⟨(R Z1518 u89 89),Z5739,(R Z1518 u89 89),(R Z1518 u89 89)⟩,⟨Z2226,Z6572,Z2226,Z2226⟩,⟨(R Z3050 u115 115),Z7361,(R Z3050 u115 115),(R Z3050 u115 115)⟩⟩,⟨⟨Z761,Z5070,Z761,Z761⟩,⟨(R u96 Z1655 96),Z5870,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨Z2345,Z7066,Z2345,Z2345⟩,⟨(R Z3235 u55 55),Z7461,(R Z3235 u55 55),(R Z3235 u55 55)⟩⟩,⟨⟨Z1095,Z5238,Z1095,Z1095⟩,⟨Z1919,Z6236,Z1919,Z1919⟩,⟨(R u112 Z2485 112),(R Z7175 u74 74),(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3615,(R Z7640 u89 89),Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3741,Z7664,(R u65 Z32 65)⟩,⟨Z1151,Z5264,Z1151,Z1151⟩,⟨(R u70 Z1968 70),Z6286,(R u70 Z1968 70),(R u70 Z1968 70)⟩,⟨(R (R Z2676 u114 114) u115 115),(R Z7197 u74 74),(R (R Z2676 u114 114) u115 115),(R (R Z2676 u114 114) u115 115)⟩⟩,⟨⟨Z346,Z4512,Z346,Z346⟩,⟨Z1411,Z5601,Z1411,Z1411⟩,⟨Z2135,Z6462,Z2135,Z2135⟩,⟨(R u113 Z2933 113),(R Z7296 u89 89),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z628,Z4909,Z628,Z628⟩,⟨(R u96 Z1561 96),Z5782,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2254 48),Z6632,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3105,Z7389,Z3105,Z3105⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5137,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1770,Z6122,Z1770,Z1770⟩,⟨(R u112 Z2388 112),Z7102,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3333,Z7577,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u68 Z175 68),Z3860,(R Z7697 u89 89),(R u68 Z175 68)⟩,⟨(R u32 Z1212 32),Z5304,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u119 Z2013 119),Z6315,(R u119 Z2013 119),(R u119 Z2013 119)⟩,⟨Z2750,(R Z7228 u74 74),Z2750,Z2750⟩⟩,⟨⟨(R u70 (R u68 Z391 68) 70),Z4716,(R u70 (R u68 Z391 68) 70),(R u70 (R u68 Z391 68) 70)⟩,⟨(R u96 Z1456 96),Z5674,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2176,(R Z6505 u89 89),Z2176,Z2176⟩,⟨Z2988,Z7330,Z2988,Z2988⟩⟩,⟨⟨Z665,Z4984,Z665,Z665⟩,⟨(R u96 Z1603 96),Z5816,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2300,Z6686,Z2300,Z2300⟩,⟨Z3155,Z7424,Z3155,Z3155⟩⟩,⟨⟨(R (R Z988 u81 81) u115 115),Z5167,(R (R Z988 u81 81) u115 115),(R (R Z988 u81 81) u115 115)⟩,⟨Z1832,(R Z6170 u74 74),Z1832,Z1832⟩,⟨(R u112 Z2432 112),(R Z7122 u89 89),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3439,Z7595,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3884,(R Z7726 u89 89),(R u65 Z231 65)⟩,⟨(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153),Z5410,(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153)⟩,⟨(R u48 Z2041 48),Z6402,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R Z2785 u114 114),(R (R Z7246 u74 74) u89 89),(R Z2785 u114 114),(R Z2785 u114 114)⟩⟩,⟨⟨Z519,Z4766,Z519,Z519⟩,⟨Z1489,Z5716,Z1489,Z1489⟩,⟨Z2204,Z6542,Z2204,Z2204⟩,⟨(R (R (R Z3025 u51 51) u57 57) u187 187),(R Z7347 u89 89),(R (R (R Z3025 u51 51) u57 57) u187 187),(R (R (R Z3025 u51 51) u57 57) u187 187)⟩⟩,⟨⟨Z735,Z5058,Z735,Z735⟩,⟨(R u96 Z1643 96),Z5857,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2331,(R Z7051 u74 74),Z2331,Z2331⟩,⟨Z3189,Z7446,Z3189,Z3189⟩⟩,⟨⟨(R (R (R Z1064 u17 17) u53 53) u149 149),Z5203,(R (R (R Z1064 u17 17) u53 53) u149 149),(R (R (R Z1064 u17 17) u53 53) u149 149)⟩,⟨(R u68 Z1864 68),(R Z6206 u74 74),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u112 Z2473 112),Z7144,(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3533,Z7613,Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u70 (R Z296 u66 66) 70),Z4204,Z7756,(R u70 (R Z296 u66 66) 70)⟩,⟨Z1371,Z5499,Z1371,Z1371⟩,⟨(R (R (R Z2105 u9 9) u33 33) u169 169),Z6426,(R (R (R Z2105 u9 9) u33 33) u169 169),(R (R (R Z2105 u9 9) u33 33) u169 169)⟩,⟨Z2840,(R Z7266 u74 74),Z2840,Z2840⟩⟩,⟨⟨Z559,Z4850,Z559,Z559⟩,⟨(R u32 Z1522 32),Z5743,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2230,Z6579,Z2230,Z2230⟩,⟨Z3055,Z7365,Z3055,Z3055⟩⟩,⟨⟨Z766,Z5083,Z766,Z766⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5895,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u48 Z2350 48),(R Z7071 u89 89),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨(R u119 Z3251 119),Z7467,(R u119 Z3251 119),(R u119 Z3251 119)⟩⟩,⟨⟨(R Z1119 u6 6),Z5243,(R Z1119 u6 6),(R Z1119 u6 6)⟩,⟨Z1924,Z6244,Z1924,Z1924⟩,⟨(R u113 Z2518 113),(R Z7179 u74 74),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3619,Z7644,Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3761,Z7671,(R u68 (R u65 Z116 65) 68)⟩,⟨(R u119 Z1178 119),Z5272,(R u119 Z1178 119),(R u119 Z1178 119)⟩,⟨Z1977,Z6297,Z1977,Z1977⟩,⟨(R u113 Z2712 113),(R Z7215 u74 74),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z350,Z4572,Z350,Z350⟩,⟨(R u32 Z1425 32),Z5634,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2141,Z6472,Z2141,Z2141⟩,⟨Z2959,Z7304,Z2959,Z2959⟩⟩,⟨⟨Z645,Z4916,Z645,Z645⟩,⟨(R u32 Z1575 32),Z5788,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2261 48),Z6648,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3121,Z7411,Z3121,Z3121⟩⟩,⟨⟨(R (R u82 (R (R Z932 u66 66) u81 81) 82) u114 114),Z5141,(R (R u82 (R (R Z932 u66 66) u81 81) 82) u114 114),(R (R u82 (R (R Z932 u66 66) u81 81) 82) u114 114)⟩,⟨(R (R (R (R Z1789 u3 3) u33 33) u51 51) u163 163),Z6138,(R (R (R (R Z1789 u3 3) u33 33) u51 51) u163 163),(R (R (R (R Z1789 u3 3) u33 33) u51 51) u163 163)⟩,⟨(R u48 Z2403 48),(R Z7107 u89 89),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3341,(R Z7581 u89 89),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u68 Z185 68),Z3864,(R Z7702 u89 89),(R u68 Z185 68)⟩,⟨(R u32 Z1219 32),Z5308,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u119 Z2017 119),Z6322,(R u119 Z2017 119),(R u119 Z2017 119)⟩,⟨(R (R (R Z2757 u50 50) u53 53) u182 182),(R Z7232 u74 74),(R (R (R Z2757 u50 50) u53 53) u182 182),(R (R (R Z2757 u50 50) u53 53) u182 182)⟩⟩,⟨⟨(R u65 Z450 65),Z4733,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1471,Z5694,Z1471,Z1471⟩,⟨(R Z2185 u74 74),(R Z6516 u89 89),(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨(R Z2996 u114 114),Z7334,(R Z2996 u114 114),(R Z2996 u114 114)⟩⟩,⟨⟨Z669,Z5005,Z669,Z669⟩,⟨(R u96 Z1607 96),Z5837,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨Z2309,Z6712,Z2309,Z2309⟩,⟨Z3163,Z7429,Z3163,Z3163⟩⟩,⟨⟨(R (R Z1015 u4 4) u18 18),Z5179,(R (R Z1015 u4 4) u18 18),(R (R Z1015 u4 4) u18 18)⟩,⟨Z1846,(R Z6182 u74 74),Z1846,Z1846⟩,⟨(R u112 Z2436 112),(R Z7127 u89 89),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3455,Z7599,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4028,Z7735,(R u65 Z238 65)⟩,⟨Z1311,Z5417,Z1311,Z1311⟩,⟨(R u48 Z2048 48),Z6409,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u119 Z2821 119),(R Z7250 u74 74),(R u119 Z2821 119),(R u119 Z2821 119)⟩⟩,⟨⟨(R (R (R Z536 u3 3) u9 9) u139 139),Z4779,(R (R (R Z536 u3 3) u9 9) u139 139),(R (R (R Z536 u3 3) u9 9) u139 139)⟩,⟨Z1507,Z5722,Z1507,Z1507⟩,⟨Z2209,Z6550,Z2209,Z2209⟩,⟨Z3032,(R Z7352 u89 89),Z3032,Z3032⟩⟩,⟨⟨Z739,Z5062,Z739,Z739⟩,⟨(R u96 Z1647 96),Z5862,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨Z2337,(R Z7057 u89 89),Z2337,Z2337⟩,⟨Z3208,Z7452,Z3208,Z3208⟩⟩,⟨⟨Z1070,Z5222,Z1070,Z1070⟩,⟨(R (R (R Z1892 u33 33) u53 53) u165 165),(R Z6216 u74 74),(R (R (R Z1892 u33 33) u53 53) u165 165),(R (R (R Z1892 u33 33) u53 53) u165 165)⟩,⟨(R u112 Z2477 112),Z7151,(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3563,Z7618,Z3563,Z3563⟩⟩⟩,⟨⟨⟨Z308,Z4232,Z7762,Z308⟩,⟨Z1376,Z5507,Z1376,Z1376⟩,⟨Z2110,Z6431,Z2110,Z2110⟩,⟨(R Z2862 u55 55),(R Z7271 u74 74),(R Z2862 u55 55),(R Z2862 u55 55)⟩⟩,⟨⟨Z563,Z4871,Z563,Z563⟩,⟨(R u32 Z1533 32),Z5747,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2234,Z6590,Z2234,Z2234⟩,⟨Z3068,Z7370,Z3068,Z3068⟩⟩,⟨⟨Z771,Z5101,Z771,Z771⟩,⟨Z1712,Z5930,Z1712,Z1712⟩,⟨(R u48 Z2360 48),Z7075,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3256,Z7474,Z3256,Z3256⟩⟩,⟨⟨(R u82 Z1126 82),Z5252,(R u82 Z1126 82),(R u82 Z1126 82)⟩,⟨Z1932,Z6254,Z1932,Z1932⟩,⟨Z2646,(R Z7183 u74 74),Z2646,Z2646⟩,⟨Z3658,Z7649,Z3658,Z3658⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z126 65),Z3827,Z7681,(R u65 Z126 65)⟩,⟨(R u119 Z1189 119),Z5287,(R u119 Z1189 119),(R u119 Z1189 119)⟩,⟨Z1990,Z6302,Z1990,Z1990⟩,⟨(R u119 (R u113 Z2719 113) 119),(R Z7219 u74 74),(R u119 (R u113 Z2719 113) 119),(R u119 (R u113 Z2719 113) 119)⟩⟩,⟨⟨(R (R Z374 u4 4) u6 6),Z4620,(R (R Z374 u4 4) u6 6),(R (R Z374 u4 4) u6 6)⟩,⟨(R u32 Z1432 32),Z5649,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2153,Z6484,Z2153,Z2153⟩,⟨(R (R (R Z2968 u50 50) u57 57) u186 186),(R Z7321 u89 89),(R (R (R Z2968 u50 50) u57 57) u186 186),(R (R (R Z2968 u50 50) u57 57) u186 186)⟩⟩,⟨⟨Z651,Z4930,Z651,Z651⟩,⟨(R u32 Z1579 32),Z5805,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2275 112),Z6664,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3132,Z7415,Z3132,Z3132⟩⟩,⟨⟨(R (R (R Z958 u17 17) u51 51) u147 147),Z5145,(R (R (R Z958 u17 17) u51 51) u147 147),(R (R (R Z958 u17 17) u51 51) u147 147)⟩,⟨(R Z1812 u115 115),Z6148,(R Z1812 u115 115),(R Z1812 u115 115)⟩,⟨(R u48 Z2408 48),Z7111,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3395,(R Z7586 u89 89),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u68 (R Z189 u66 66) 68),Z3876,(R Z7706 u89 89),(R u68 (R Z189 u66 66) 68)⟩,⟨(R u96 Z1235 96),Z5362,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2021,Z6330,Z2021,Z2021⟩,⟨Z2769,(R Z7237 u74 74),Z2769,Z2769⟩⟩,⟨⟨Z472,Z4751,Z472,Z472⟩,⟨Z1478,Z5702,Z1478,Z1478⟩,⟨Z2189,(R Z6532 u89 89),Z2189,Z2189⟩,⟨Z3005,Z7338,Z3005,Z3005⟩⟩,⟨⟨Z678,Z5028,Z678,Z678⟩,⟨(R u32 Z1628 32),Z5847,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨Z2313,(R Z7041 u74 74),Z2313,Z2313⟩,⟨Z3167,(R Z7436 u89 89),Z3167,Z3167⟩⟩,⟨⟨(R u82 Z1019 82),Z5186,(R u82 Z1019 82),(R u82 Z1019 82)⟩,⟨(R u68 Z1851 68),(R Z6188 u74 74),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u48 Z2458 48),Z7131,(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3465,Z7604,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u70 Z282 70),Z4096,Z7745,(R u70 Z282 70)⟩,⟨Z1330,Z5459,Z1330,Z1330⟩,⟨(R u112 Z2064 112),Z6414,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u119 Z2828 119),(R Z7256 u74 74),(R u119 Z2828 119),(R u119 Z2828 119)⟩⟩,⟨⟨Z542,Z4802,Z542,Z542⟩,⟨(R Z1514 u89 89),Z5731,(R Z1514 u89 89),(R Z1514 u89 89)⟩,⟨Z2218,Z6562,Z2218,Z2218⟩,⟨Z3044,Z7356,Z3044,Z3044⟩⟩,⟨⟨Z743,Z5066,Z743,Z743⟩,⟨(R u96 Z1651 96),Z5866,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨Z2341,Z7061,Z2341,Z2341⟩,⟨Z3224,Z7456,Z3224,Z3224⟩⟩,⟨⟨(R Z1090 u81 81),Z5232,(R Z1090 u81 81),(R Z1090 u81 81)⟩,⟨Z1899,(R Z6228 u74 74),Z1899,Z1899⟩,⟨(R u112 Z2481 112),Z7156,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3572,(R Z7634 u89 89),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R (R (R Z323 u3 3) u5 5) u135 135),Z4288,Z7775,(R (R (R Z323 u3 3) u5 5) u135 135)⟩,⟨Z1396,Z5540,Z1396,Z1396⟩,⟨Z2121,Z6444,Z2121,Z2121⟩,⟨(R u119 Z2867 119),(R Z7278 u74 74),(R u119 Z2867 119),(R u119 Z2867 119)⟩⟩,⟨⟨(R Z590 u4 4),Z4881,(R Z590 u4 4),(R Z590 u4 4)⟩,⟨(R u96 Z1547 96),Z5751,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2238,Z6604,Z2238,Z2238⟩,⟨Z3078,Z7375,Z3078,Z3078⟩⟩,⟨⟨Z775,Z5116,Z775,Z775⟩,⟨(R u2 Z1730 2),Z5950,(R u2 Z1730 2),(R u2 Z1730 2)⟩,⟨(R u48 Z2364 48),Z7081,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7568,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R u70 Z1131 70),Z5256,(R u70 Z1131 70),(R u70 Z1131 70)⟩,⟨Z1955,Z6262,Z1955,Z1955⟩,⟨(R (R (R Z2650 u50 50) u51 51) u180 180),(R Z7189 u74 74),(R (R (R Z2650 u50 50) u51 51) u180 180),(R (R (R Z2650 u50 50) u51 51) u180 180)⟩,⟨Z3684,Z7653,Z3684,Z3684⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z27 65),Z3733,Z7660,(R u65 Z27 65)⟩,⟨(R u82 (R u70 Z1140 70) 82),Z5261,(R u82 (R u70 Z1140 70) 82),(R u82 (R u70 Z1140 70) 82)⟩,⟨(R u70 Z1963 70),Z6276,(R u70 Z1963 70),(R u70 Z1963 70)⟩,⟨Z2673,(R Z7194 u74 74),Z2673,Z2673⟩⟩,⟨⟨Z336,Z4404,Z7811,Z336⟩,⟨(R Z1408 u89 89),Z5591,(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨Z2131,Z6456,Z2131,Z2131⟩,⟨(R u113 Z2924 113),(R Z7292 u74 74),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z618,Z4900,Z618,Z618⟩,⟨(R u96 Z1558 96),Z5760,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2247 48),Z6624,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3101,Z7381,Z3101,Z3101⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5127,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R (R Z1762 u66 66) u114 114),Z6117,(R (R Z1762 u66 66) u114 114),(R (R Z1762 u66 66) u114 114)⟩,⟨(R u112 Z2385 112),Z7099,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨(R u112 (R u96 Z3309 96) 112),Z7573,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3832,(R Z7694 u89 89),(R u68 Z172 68)⟩,⟨Z1195,Z5298,Z1195,Z1195⟩,⟨(R u119 Z2006 119),Z6312,(R u119 Z2006 119),(R u119 Z2006 119)⟩,⟨Z2734,(R Z7225 u74 74),Z2734,Z2734⟩⟩,⟨⟨(R u70 (R u68 Z380 68) 70),Z4664,(R u70 (R u68 Z380 68) 70),(R u70 (R u68 Z380 68) 70)⟩,⟨(R u96 Z1450 96),Z5660,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2165,(R Z6496 u89 89),Z2165,Z2165⟩,⟨Z2982,Z7326,Z2982,Z2982⟩⟩,⟨⟨Z657,Z4936,Z657,Z657⟩,⟨(R u96 Z1600 96),Z5813,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2286 112),Z6680,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3152,Z7421,Z3152,Z3152⟩⟩,⟨⟨Z968,Z5160,Z968,Z968⟩,⟨Z1820,Z6162,Z1820,Z1820⟩,⟨(R u112 Z2429 112),(R Z7119 u89 89),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3434,Z7591,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z225 65) 70),Z3881,(R Z7715 u89 89),(R u70 (R u65 Z225 65) 70)⟩,⟨(R u96 Z1247 96),Z5381,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u48 Z2035 48),Z6344,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R Z2781 u114 114),(R (R Z7242 u74 74) u89 89),(R Z2781 u114 114),(R Z2781 u114 114)⟩⟩,⟨⟨(R u2 Z479 2),Z4761,(R u2 Z479 2),(R u2 Z479 2)⟩,⟨Z1484,Z5707,Z1484,Z1484⟩,⟨Z2201,Z6538,Z2201,Z2201⟩,⟨(R (R (R Z3021 u51 51) u57 57) u187 187),(R Z7344 u89 89),(R (R (R Z3021 u51 51) u57 57) u187 187),(R (R (R Z3021 u51 51) u57 57) u187 187)⟩⟩,⟨⟨Z707,Z5053,Z707,Z707⟩,⟨(R u32 Z1636 32),Z5853,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨Z2326,(R Z7046 u74 74),Z2326,Z2326⟩,⟨Z3181,(R Z7443 u89 89),Z3181,Z3181⟩⟩,⟨⟨(R u82 (R u68 Z1031 68) 82),Z5191,(R u82 (R u68 Z1031 68) 82),(R u82 (R u68 Z1031 68) 82)⟩,⟨(R u68 Z1859 68),(R Z6198 u74 74),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u48 Z2468 48),Z7138,(R u48 Z2468 48),(R u48 Z2468 48)⟩,⟨Z3515,Z7610,Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u70 Z293 70),Z4164,Z7751,(R u70 Z293 70)⟩,⟨Z1360,Z5487,Z1360,Z1360⟩,⟨(R u112 Z2074 112),Z6422,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R u119 (R Z2836 u115 115) 119),(R Z7263 u74 74),(R u119 (R Z2836 u115 115) 119),(R u119 (R Z2836 u115 115) 119)⟩⟩,⟨⟨Z554,Z4831,Z554,Z554⟩,⟨Z1519,Z5740,Z1519,Z1519⟩,⟨Z2227,Z6574,Z2227,Z2227⟩,⟨(R Z3051 u115 115),Z7362,(R Z3051 u115 115),(R Z3051 u115 115)⟩⟩,⟨⟨Z762,Z5071,Z762,Z762⟩,⟨(R u96 Z1656 96),Z5871,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨Z2346,Z7067,Z2346,Z2346⟩,⟨(R Z3236 u55 55),Z7463,(R Z3236 u55 55),(R Z3236 u55 55)⟩⟩,⟨⟨Z1099,Z5239,Z1099,Z1099⟩,⟨Z1920,Z6241,Z1920,Z1920⟩,⟨(R u112 Z2487 112),(R Z7176 u74 74),(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3616,(R Z7641 u89 89),Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u81 81),Z3758,Z7665,(R (R (R u65 Z34 65) u66 66) u81 81)⟩,⟨Z1159,Z5265,Z1159,Z1159⟩,⟨(R u70 Z1969 70),Z6288,(R u70 Z1969 70),(R u70 Z1969 70)⟩,⟨(R (R Z2678 u114 114) u115 115),(R Z7199 u74 74),(R (R Z2678 u114 114) u115 115),(R (R Z2678 u114 114) u115 115)⟩⟩,⟨⟨Z347,Z4528,Z347,Z347⟩,⟨(R Z1412 u89 89),Z5603,(R Z1412 u89 89),(R Z1412 u89 89)⟩,⟨Z2136,Z6464,Z2136,Z2136⟩,⟨(R u113 Z2936 113),Z7297,(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨Z634,Z4910,Z634,Z634⟩,⟨Z1572,Z5784,Z1572,Z1572⟩,⟨(R u48 Z2255 48),Z6636,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3108,Z7390,Z3108,Z3108⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5138,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R (R (R Z1786 u33 33) u51 51) u163 163),Z6124,(R (R (R Z1786 u33 33) u51 51) u163 163),(R (R (R Z1786 u33 33) u51 51) u163 163)⟩,⟨(R u112 Z2389 112),Z7104,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3335,(R Z7578 u89 89),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u68 Z176 68),Z3861,(R Z7698 u89 89),(R u68 Z176 68)⟩,⟨(R u32 Z1215 32),Z5305,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2014,Z6316,Z2014,Z2014⟩,⟨Z2754,(R Z7229 u74 74),Z2754,Z2754⟩⟩,⟨⟨(R u70 (R u68 Z392 68) 70),Z4720,(R u70 (R u68 Z392 68) 70),(R u70 (R u68 Z392 68) 70)⟩,⟨(R u96 Z1457 96),Z5677,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2179,(R Z6506 u89 89),Z2179,Z2179⟩,⟨Z2991,Z7331,Z2991,Z2991⟩⟩,⟨⟨Z666,Z4996,Z666,Z666⟩,⟨(R u96 Z1604 96),Z5830,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z2305,Z6688,Z2305,Z2305⟩,⟨Z3156,Z7425,Z3156,Z3156⟩⟩,⟨⟨Z989,Z5173,Z989,Z989⟩,⟨(R Z1843 u4 4),(R Z6172 u74 74),(R Z1843 u4 4),(R Z1843 u4 4)⟩,⟨(R u112 Z2433 112),(R Z7123 u89 89),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3451,Z7596,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3885,(R Z7732 u89 89),(R u65 Z232 65)⟩,⟨(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153),Z5411,(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153)⟩,⟨(R u48 Z2044 48),Z6404,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R Z2786 u114 114),(R (R Z7247 u74 74) u89 89),(R Z2786 u114 114),(R Z2786 u114 114)⟩⟩,⟨⟨Z522,Z4767,Z522,Z522⟩,⟨Z1500,Z5718,Z1500,Z1500⟩,⟨Z2205,Z6543,Z2205,Z2205⟩,⟨Z3026,(R Z7348 u89 89),Z3026,Z3026⟩⟩,⟨⟨Z736,Z5059,Z736,Z736⟩,⟨(R u96 Z1644 96),Z5858,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2332,(R Z7052 u74 74),Z2332,Z2332⟩,⟨Z3190,Z7448,Z3190,Z3190⟩⟩,⟨⟨(R (R (R (R Z1065 u5 5) u17 17) u53 53) u149 149),Z5211,(R (R (R (R Z1065 u5 5) u17 17) u53 53) u149 149),(R (R (R (R Z1065 u5 5) u17 17) u53 53) u149 149)⟩,⟨Z1865,(R Z6208 u74 74),Z1865,Z1865⟩,⟨(R u112 Z2474 112),Z7145,(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3534,Z7615,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u70 (R Z298 u66 66) 70),Z4212,Z7757,(R u70 (R Z298 u66 66) 70)⟩,⟨Z1373,Z5503,Z1373,Z1373⟩,⟨(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169),Z6427,(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169)⟩,⟨Z2852,(R Z7267 u74 74),Z2852,Z2852⟩⟩,⟨⟨Z560,Z4854,Z560,Z560⟩,⟨(R u32 Z1523 32),Z5744,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2231,Z6580,Z2231,Z2231⟩,⟨Z3056,Z7367,Z3056,Z3056⟩⟩,⟨⟨Z767,Z5091,Z767,Z767⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5914,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u48 Z2351 48),Z7072,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨(R u119 Z3252 119),Z7468,(R u119 Z3252 119),(R u119 Z3252 119)⟩⟩,⟨⟨(R (R Z1120 u6 6) u18 18),Z5244,(R (R Z1120 u6 6) u18 18),(R (R Z1120 u6 6) u18 18)⟩,⟨Z1927,Z6246,Z1927,Z1927⟩,⟨(R (R (R u113 (R Z2521 u81 81) 113) u114 114) u115 115),(R Z7180 u74 74),(R (R (R u113 (R Z2521 u81 81) 113) u114 114) u115 115),(R (R (R u113 (R Z2521 u81 81) 113) u114 114) u115 115)⟩,⟨Z3620,Z7645,Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3762,Z7673,(R u68 (R u65 Z117 65) 68)⟩,⟨(R u119 Z1181 119),Z5276,(R u119 Z1181 119),(R u119 Z1181 119)⟩,⟨Z1978,Z6298,Z1978,Z1978⟩,⟨(R u113 Z2713 113),(R (R Z7216 u74 74) u89 89),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z351,Z4596,Z351,Z351⟩,⟨(R u32 Z1426 32),Z5635,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2144,Z6474,Z2144,Z2144⟩,⟨Z2962,Z7305,Z2962,Z2962⟩⟩,⟨⟨Z647,Z4920,Z647,Z647⟩,⟨(R u32 Z1576 32),Z5800,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2269 112),Z6650,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R (R (R Z3127 u53 53) u57 57) u189 189),(R Z7412 u89 89),(R (R (R Z3127 u53 53) u57 57) u189 189),(R (R (R Z3127 u53 53) u57 57) u189 189)⟩⟩,⟨⟨(R (R u82 (R (R Z933 u66 66) u81 81) 82) u114 114),Z5142,(R (R u82 (R (R Z933 u66 66) u81 81) 82) u114 114),(R (R u82 (R (R Z933 u66 66) u81 81) 82) u114 114)⟩,⟨(R (R (R (R Z1791 u3 3) u33 33) u51 51) u163 163),Z6140,(R (R (R (R Z1791 u3 3) u33 33) u51 51) u163 163),(R (R (R (R Z1791 u3 3) u33 33) u51 51) u163 163)⟩,⟨(R u48 Z2404 48),Z7108,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3392,(R Z7582 u89 89),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u68 Z186 68),Z3873,(R Z7703 u89 89),(R u68 Z186 68)⟩,⟨(R u32 Z1221 32),Z5309,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2018,Z6324,Z2018,Z2018⟩,⟨(R (R (R Z2759 u50 50) u53 53) u182 182),(R Z7233 u74 74),(R (R (R Z2759 u50 50) u53 53) u182 182),(R (R (R Z2759 u50 50) u53 53) u182 182)⟩⟩,⟨⟨(R (R Z455 u74 74) u89 89),Z4736,(R (R Z455 u74 74) u89 89),(R (R Z455 u74 74) u89 89)⟩,⟨Z1472,Z5696,Z1472,Z1472⟩,⟨(R Z2186 u74 74),(R Z6524 u89 89),(R Z2186 u74 74),(R Z2186 u74 74)⟩,⟨(R Z2997 u114 114),Z7335,(R Z2997 u114 114),(R Z2997 u114 114)⟩⟩,⟨⟨Z670,Z5007,Z670,Z670⟩,⟨(R u96 Z1608 96),Z5844,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨Z2310,(R Z7037 u74 74),Z2310,Z2310⟩,⟨Z3164,Z7432,Z3164,Z3164⟩⟩,⟨⟨(R u82 Z1016 82),Z5183,(R u82 Z1016 82),(R u82 Z1016 82)⟩,⟨Z1847,(R Z6183 u74 74),Z1847,Z1847⟩,⟨(R u112 Z2437 112),Z7128,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3456,Z7600,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4032,Z7738,(R u65 Z239 65)⟩,⟨Z1314,Z5436,Z1314,Z1314⟩,⟨(R u48 Z2050 48),Z6410,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u119 Z2822 119),(R Z7251 u74 74),(R u119 Z2822 119),(R u119 Z2822 119)⟩⟩,⟨⟨(R (R (R Z538 u3 3) u9 9) u139 139),Z4781,(R (R (R Z538 u3 3) u9 9) u139 139),(R (R (R Z538 u3 3) u9 9) u139 139)⟩,⟨Z1508,Z5724,Z1508,Z1508⟩,⟨Z2211,Z6552,Z2211,Z2211⟩,⟨Z3035,Z7353,Z3035,Z3035⟩⟩,⟨⟨Z740,Z5063,Z740,Z740⟩,⟨(R u96 Z1648 96),Z5863,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨Z2338,Z7058,Z2338,Z2338⟩,⟨Z3210,Z7453,Z3210,Z3210⟩⟩,⟨⟨Z1077,Z5224,Z1077,Z1077⟩,⟨(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165),(R Z6222 u74 74),(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165)⟩,⟨(R u112 Z2478 112),Z7152,(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3564,Z7620,Z3564,Z3564⟩⟩⟩,⟨⟨⟨Z309,Z4236,Z7768,Z309⟩,⟨Z1380,Z5508,Z1380,Z1380⟩,⟨Z2113,Z6432,Z2113,Z2113⟩,⟨(R Z2864 u55 55),(R Z7273 u74 74),(R Z2864 u55 55),(R Z2864 u55 55)⟩⟩,⟨⟨Z564,Z4873,Z564,Z564⟩,⟨(R u32 Z1534 32),Z5748,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2235,Z6592,Z2235,Z2235⟩,⟨Z3074,Z7371,Z3074,Z3074⟩⟩,⟨⟨Z772,Z5103,Z772,Z772⟩,⟨Z1723,Z5934,Z1723,Z1723⟩,⟨(R u48 Z2361 48),Z7076,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3260,Z7476,Z3260,Z3260⟩⟩,⟨⟨(R u82 (R u70 Z1127 70) 82),Z5253,(R u82 (R u70 Z1127 70) 82),(R u82 (R u70 Z1127 70) 82)⟩,⟨(R Z1948 u6 6),Z6256,(R Z1948 u6 6),(R Z1948 u6 6)⟩,⟨Z2647,(R Z7185 u74 74),Z2647,Z2647⟩,⟨Z3660,Z7650,Z3660,Z3660⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z127 65),Z3828,(R Z7688 u89 89),(R u65 Z127 65)⟩,⟨(R u119 Z1190 119),Z5289,(R u119 Z1190 119),(R u119 Z1190 119)⟩,⟨Z1992,Z6304,Z1992,Z1992⟩,⟨(R u119 (R u113 Z2720 113) 119),(R Z7220 u74 74),(R u119 (R u113 Z2720 113) 119),(R u119 (R u113 Z2720 113) 119)⟩⟩,⟨⟨(R (R Z375 u4 4) u6 6),Z4628,(R (R Z375 u4 4) u6 6),(R (R Z375 u4 4) u6 6)⟩,⟨(R u96 Z1440 96),Z5650,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2154,Z6488,Z2154,Z2154⟩,⟨(R (R (R Z2970 u50 50) u57 57) u186 186),Z7322,(R (R (R Z2970 u50 50) u57 57) u186 186),(R (R (R Z2970 u50 50) u57 57) u186 186)⟩⟩,⟨⟨Z652,Z4932,Z652,Z652⟩,⟨(R u32 Z1580 32),Z5807,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2279 112),Z6668,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3133,Z7416,Z3133,Z3133⟩⟩,⟨⟨(R (R (R (R Z959 u3 3) u17 17) u51 51) u147 147),Z5146,(R (R (R (R Z959 u3 3) u17 17) u51 51) u147 147),(R (R (R (R Z959 u3 3) u17 17) u51 51) u147 147)⟩,⟨(R Z1814 u115 115),Z6150,(R Z1814 u115 115),(R Z1814 u115 115)⟩,⟨(R u48 Z2409 48),Z7115,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3397,(R Z7587 u89 89),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u68 (R Z190 u66 66) 68),Z3877,(R Z7709 u89 89),(R u68 (R Z190 u66 66) 68)⟩,⟨(R u96 Z1236 96),Z5368,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u119 Z2022 119),Z6332,(R u119 Z2022 119),(R u119 Z2022 119)⟩,⟨Z2774,(R (R Z7238 u74 74) u89 89),Z2774,Z2774⟩⟩,⟨⟨(R u2 Z473 2),Z4753,(R u2 Z473 2),(R u2 Z473 2)⟩,⟨Z1479,Z5703,Z1479,Z1479⟩,⟨Z2192,Z6533,Z2192,Z2192⟩,⟨Z3006,Z7340,Z3006,Z3006⟩⟩,⟨⟨Z694,Z5045,Z694,Z694⟩,⟨(R u32 Z1629 32),Z5848,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨Z2314,(R (R Z7042 u74 74) u89 89),Z2314,Z2314⟩,⟨Z3175,(R Z7437 u89 89),Z3175,Z3175⟩⟩,⟨⟨(R u82 (R u68 Z1027 68) 82),Z5187,(R u82 (R u68 Z1027 68) 82),(R u82 (R u68 Z1027 68) 82)⟩,⟨(R u68 Z1853 68),(R (R Z6190 u74 74) u89 89),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u48 Z2461 48),Z7134,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3467,Z7605,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u70 Z283 70),Z4100,Z7746,(R u70 Z283 70)⟩,⟨(R Z1333 u18 18),Z5464,(R Z1333 u18 18),(R Z1333 u18 18)⟩,⟨(R u112 Z2065 112),Z6415,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u119 Z2829 119),(R Z7257 u74 74),(R u119 Z2829 119),(R u119 Z2829 119)⟩⟩,⟨⟨Z545,Z4807,Z545,Z545⟩,⟨(R Z1515 u89 89),Z5733,(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨Z2223,Z6564,Z2223,Z2223⟩,⟨(R Z3046 u115 115),Z7357,(R Z3046 u115 115),(R Z3046 u115 115)⟩⟩,⟨⟨Z747,Z5067,Z747,Z747⟩,⟨(R u96 Z1652 96),Z5867,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨Z2342,Z7062,Z2342,Z2342⟩,⟨(R Z3232 u55 55),Z7458,(R Z3232 u55 55),(R Z3232 u55 55)⟩⟩,⟨⟨(R Z1091 u81 81),Z5233,(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨Z1905,(R Z6230 u74 74),Z1905,Z1905⟩,⟨(R u112 Z2482 112),Z7157,(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3579,(R Z7635 u89 89),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R (R (R Z326 u3 3) u5 5) u135 135),Z4344,Z7776,(R (R (R Z326 u3 3) u5 5) u135 135)⟩,⟨Z1403,Z5541,Z1403,Z1403⟩,⟨Z2122,Z6448,Z2122,Z2122⟩,⟨(R u119 Z2872 119),(R Z7280 u74 74),(R u119 Z2872 119),(R u119 Z2872 119)⟩⟩,⟨⟨(R Z591 u4 4),Z4888,(R Z591 u4 4),(R Z591 u4 4)⟩,⟨(R u96 Z1548 96),Z5752,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2239,Z6606,Z2239,Z2239⟩,⟨Z3080,Z7376,Z3080,Z3080⟩⟩,⟨⟨Z777,Z5120,Z777,Z777⟩,⟨(R (R (R Z1733 u33 33) u50 50) u162 162),Z5951,(R (R (R Z1733 u33 33) u50 50) u162 162),(R (R (R Z1733 u33 33) u50 50) u162 162)⟩,⟨(R u112 Z2375 112),Z7095,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7569,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R u82 (R u70 Z1133 70) 82),Z5257,(R u82 (R u70 Z1133 70) 82),(R u82 (R u70 Z1133 70) 82)⟩,⟨(R u70 Z1957 70),Z6264,(R u70 Z1957 70),(R u70 Z1957 70)⟩,⟨(R (R (R Z2651 u50 50) u51 51) u180 180),(R Z7190 u74 74),(R (R (R Z2651 u50 50) u51 51) u180 180),(R (R (R Z2651 u50 50) u51 51) u180 180)⟩,⟨Z3716,Z7655,Z3716,Z3716⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z3735,Z7661,(R u65 Z28 65)⟩,⟨Z1148,Z5262,Z1148,Z1148⟩,⟨(R u70 Z1966 70),Z6282,(R u70 Z1966 70),(R u70 Z1966 70)⟩,⟨Z2674,(R Z7195 u74 74),Z2674,Z2674⟩⟩,⟨⟨Z344,Z4448,Z7816,Z344⟩,⟨(R Z1409 u89 89),Z5592,(R Z1409 u89 89),(R Z1409 u89 89)⟩,⟨Z2133,Z6458,Z2133,Z2133⟩,⟨(R u113 Z2927 113),Z7294,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z621,Z4903,Z621,Z621⟩,⟨(R u96 Z1559 96),Z5777,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2248 48),Z6626,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3103,Z7382,Z3103,Z3103⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5132,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R (R Z1763 u66 66) u114 114),Z6119,(R (R Z1763 u66 66) u114 114),(R (R Z1763 u66 66) u114 114)⟩,⟨(R u112 Z2386 112),Z7100,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨(R u112 (R u96 Z3310 96) 112),Z7575,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3858,(R Z7695 u89 89),(R u68 Z173 68)⟩,⟨(R u32 Z1203 32),Z5301,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2007,Z6313,Z2007,Z2007⟩,⟨Z2748,(R Z7226 u74 74),Z2748,Z2748⟩⟩,⟨⟨(R u70 Z383 70),Z4676,(R u70 Z383 70),(R u70 Z383 70)⟩,⟨(R u96 Z1451 96),Z5662,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2167,(R Z6500 u89 89),Z2167,Z2167⟩,⟨Z2984,Z7327,Z2984,Z2984⟩⟩,⟨⟨Z660,Z4965,Z660,Z660⟩,⟨(R u96 Z1601 96),Z5814,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2287 112),Z6682,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3153,Z7422,Z3153,Z3153⟩⟩,⟨⟨(R (R Z985 u81 81) u115 115),Z5163,(R (R Z985 u81 81) u115 115),(R (R Z985 u81 81) u115 115)⟩,⟨Z1821,Z6166,Z1821,Z1821⟩,⟨(R u112 Z2430 112),(R Z7120 u89 89),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3436,Z7592,Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z226 65) 70),Z3882,(R Z7717 u89 89),(R u70 (R u65 Z226 65) 70)⟩,⟨Z1255,Z5387,Z1255,Z1255⟩,⟨(R u48 Z2038 48),Z6346,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R Z2782 u114 114),(R (R Z7243 u74 74) u89 89),(R Z2782 u114 114),(R Z2782 u114 114)⟩⟩,⟨⟨Z512,Z4762,Z512,Z512⟩,⟨Z1485,Z5708,Z1485,Z1485⟩,⟨Z2202,Z6540,Z2202,Z2202⟩,⟨(R (R Z3022 u57 57) u187 187),(R Z7345 u89 89),(R (R Z3022 u57 57) u187 187),(R (R Z3022 u57 57) u187 187)⟩⟩,⟨⟨(R Z720 u74 74),Z5056,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R u32 Z1638 32),Z5855,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨Z2327,(R Z7048 u74 74),Z2327,Z2327⟩,⟨Z3182,Z7444,Z3182,Z3182⟩⟩,⟨⟨Z1042,Z5192,Z1042,Z1042⟩,⟨(R u68 Z1860 68),(R Z6200 u74 74),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u48 Z2471 48),Z7142,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3528,Z7611,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u70 (R Z294 u66 66) 70),Z4172,Z7752,(R u70 (R Z294 u66 66) 70)⟩,⟨Z1362,Z5493,Z1362,Z1362⟩,⟨Z2083,Z6424,Z2083,Z2083⟩,⟨(R u119 (R Z2838 u115 115) 119),(R Z7264 u74 74),(R u119 (R Z2838 u115 115) 119),(R u119 (R Z2838 u115 115) 119)⟩⟩,⟨⟨Z557,Z4843,Z557,Z557⟩,⟨(R u32 Z1520 32),Z5741,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2228,Z6576,Z2228,Z2228⟩,⟨Z3052,Z7363,Z3052,Z3052⟩⟩,⟨⟨Z764,Z5072,Z764,Z764⟩,⟨(R u96 Z1657 96),Z5872,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨Z2347,Z7069,Z2347,Z2347⟩,⟨(R u119 Z3248 119),Z7465,(R u119 Z3248 119),(R u119 Z3248 119)⟩⟩,⟨⟨Z1104,Z5240,Z1104,Z1104⟩,⟨Z1922,Z6242,Z1922,Z1922⟩,⟨(R u113 Z2515 113),(R (R Z7177 u74 74) u89 89),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3617,(R Z7642 u89 89),Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z44 1) 2),Z3759,Z7666,(R u2 (R u1 Z44 1) 2)⟩,⟨Z1160,Z5266,Z1160,Z1160⟩,⟨(R u70 Z1970 70),Z6290,(R u70 Z1970 70),(R u70 Z1970 70)⟩,⟨(R Z2680 u114 114),(R Z7200 u74 74),(R Z2680 u114 114),(R Z2680 u114 114)⟩⟩,⟨⟨Z348,Z4536,Z348,Z348⟩,⟨(R u32 Z1419 32),Z5608,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2138,Z6466,Z2138,Z2138⟩,⟨Z2946,Z7299,Z2946,Z2946⟩⟩,⟨⟨(R (R (R Z643 u5 5) u9 9) u141 141),Z4914,(R (R (R Z643 u5 5) u9 9) u141 141),(R (R (R Z643 u5 5) u9 9) u141 141)⟩,⟨(R u32 Z1573 32),Z5785,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2259 48),Z6642,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3109,Z7391,Z3109,Z3109⟩⟩,⟨⟨(R u82 Z920 82),Z5139,(R u82 Z920 82),(R u82 Z920 82)⟩,⟨(R (R (R Z1787 u3 3) u33 33) u163 163),Z6130,(R (R (R Z1787 u3 3) u33 33) u163 163),(R (R (R Z1787 u3 3) u33 33) u163 163)⟩,⟨(R u112 Z2390 112),Z7105,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3337,(R Z7579 u89 89),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u68 Z177 68),Z3862,(R Z7699 u89 89),(R u68 Z177 68)⟩,⟨(R u32 Z1216 32),Z5306,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u119 Z2015 119),Z6318,(R u119 Z2015 119),(R u119 Z2015 119)⟩,⟨(R (R (R Z2755 u50 50) u53 53) u182 182),(R Z7230 u74 74),(R (R (R Z2755 u50 50) u53 53) u182 182),(R (R (R Z2755 u50 50) u53 53) u182 182)⟩⟩,⟨⟨(R u65 Z443 65),Z4724,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u96 Z1458 96),Z5679,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2183,(R Z6508 u89 89),Z2183,Z2183⟩,⟨(R Z2993 u114 114),(R Z7332 u89 89),(R Z2993 u114 114),(R Z2993 u114 114)⟩⟩,⟨⟨Z667,Z5000,Z667,Z667⟩,⟨(R u96 Z1605 96),Z5831,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨Z2306,Z6704,Z2306,Z2306⟩,⟨Z3157,Z7426,Z3157,Z3157⟩⟩,⟨⟨Z996,Z5177,Z996,Z996⟩,⟨(R Z1844 u4 4),(R Z6174 u74 74),(R Z1844 u4 4),(R Z1844 u4 4)⟩,⟨(R u112 Z2434 112),(R Z7125 u89 89),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3452,Z7597,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3886,Z7733,(R u65 Z233 65)⟩,⟨(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153),Z5413,(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153)⟩,⟨(R u48 Z2045 48),(R Z6406 u89 89),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u119 Z2815 119),(R Z7248 u74 74),(R u119 Z2815 119),(R u119 Z2815 119)⟩⟩,⟨⟨Z531,Z4771,Z531,Z531⟩,⟨Z1501,Z5720,Z1501,Z1501⟩,⟨Z2206,Z6544,Z2206,Z2206⟩,⟨Z3029,(R Z7350 u89 89),Z3029,Z3029⟩⟩,⟨⟨Z737,Z5060,Z737,Z737⟩,⟨(R u96 Z1645 96),Z5859,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨Z2333,Z7055,Z2333,Z2333⟩,⟨Z3191,Z7450,Z3191,Z3191⟩⟩,⟨⟨(R (R (R (R Z1067 u5 5) u17 17) u53 53) u149 149),Z5217,(R (R (R (R Z1067 u5 5) u17 17) u53 53) u149 149),(R (R (R (R Z1067 u5 5) u17 17) u53 53) u149 149)⟩,⟨Z1871,(R Z6212 u74 74),Z1871,Z1871⟩,⟨(R u112 Z2475 112),Z7147,(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3536,Z7616,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u70 (R Z299 u66 66) 70),Z4220,Z7760,(R u70 (R Z299 u66 66) 70)⟩,⟨Z1374,Z5505,Z1374,Z1374⟩,⟨(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169),Z6428,(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169)⟩,⟨Z2853,(R Z7269 u74 74),Z2853,Z2853⟩⟩,⟨⟨Z561,Z4857,Z561,Z561⟩,⟨(R u32 Z1531 32),Z5745,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2232,Z6582,Z2232,Z2232⟩,⟨Z3060,Z7368,Z3060,Z3060⟩⟩,⟨⟨Z768,Z5097,Z768,Z768⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5922,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u48 Z2352 48),Z7073,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨(R u119 Z3254 119),Z7469,(R u119 Z3254 119),(R u119 Z3254 119)⟩⟩,⟨⟨(R (R Z1121 u6 6) u18 18),Z5245,(R (R Z1121 u6 6) u18 18),(R (R Z1121 u6 6) u18 18)⟩,⟨Z1929,Z6248,Z1929,Z1929⟩,⟨Z2628,(R Z7181 u74 74),Z2628,Z2628⟩,⟨Z3654,Z7646,Z3654,Z3654⟩⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3763,Z7676,(R u68 (R u65 Z118 65) 68)⟩,⟨(R u119 Z1184 119),Z5280,(R u119 Z1184 119),(R u119 Z1184 119)⟩,⟨Z1981,Z6299,Z1981,Z1981⟩,⟨(R u113 Z2714 113),(R Z7217 u74 74),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z352,Z4600,Z352,Z352⟩,⟨(R u32 Z1430 32),Z5643,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2145,Z6476,Z2145,Z2145⟩,⟨Z2965,Z7306,Z2965,Z2965⟩⟩,⟨⟨Z648,Z4923,Z648,Z648⟩,⟨(R u32 Z1577 32),Z5801,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u112 Z2273 112),Z6652,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R (R (R Z3130 u53 53) u57 57) u189 189),Z7413,(R (R (R Z3130 u53 53) u57 57) u189 189),(R (R (R Z3130 u53 53) u57 57) u189 189)⟩⟩,⟨⟨(R (R u82 (R (R Z934 u66 66) u81 81) 82) u114 114),Z5143,(R (R u82 (R (R Z934 u66 66) u81 81) 82) u114 114),(R (R u82 (R (R Z934 u66 66) u81 81) 82) u114 114)⟩,⟨Z1796,Z6141,Z1796,Z1796⟩,⟨(R u48 Z2405 48),Z7109,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3393,(R Z7583 u89 89),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u68 Z187 68),Z3874,(R Z7704 u89 89),(R u68 Z187 68)⟩,⟨(R u96 Z1229 96),Z5310,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u119 Z2019 119),Z6326,(R u119 Z2019 119),(R u119 Z2019 119)⟩,⟨Z2763,(R Z7235 u74 74),Z2763,Z2763⟩⟩,⟨⟨(R u2 Z470 2),Z4742,(R u2 Z470 2),(R u2 Z470 2)⟩,⟨Z1476,Z5697,Z1476,Z1476⟩,⟨(R Z2187 u74 74),(R Z6528 u89 89),(R Z2187 u74 74),(R Z2187 u74 74)⟩,⟨(R Z2998 u114 114),Z7336,(R Z2998 u114 114),(R Z2998 u114 114)⟩⟩,⟨⟨Z671,Z5026,Z671,Z671⟩,⟨Z1624,Z5845,Z1624,Z1624⟩,⟨Z2311,(R Z7038 u74 74),Z2311,Z2311⟩,⟨Z3165,(R Z7434 u89 89),Z3165,Z3165⟩⟩,⟨⟨(R u82 Z1017 82),Z5184,(R u82 Z1017 82),(R u82 Z1017 82)⟩,⟨(R u68 Z1848 68),(R Z6184 u74 74),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u48 Z2456 48),Z7129,(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3460,Z7602,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u70 Z276 70),Z4068,Z7740,(R u70 Z276 70)⟩,⟨Z1317,Z5451,Z1317,Z1317⟩,⟨(R u112 Z2058 112),Z6411,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u119 Z2823 119),(R Z7252 u74 74),(R u119 Z2823 119),(R u119 Z2823 119)⟩⟩,⟨⟨Z539,Z4782,Z539,Z539⟩,⟨Z1512,Z5727,Z1512,Z1512⟩,⟨Z2212,Z6558,Z2212,Z2212⟩,⟨Z3037,Z7354,Z3037,Z3037⟩⟩,⟨⟨Z741,Z5064,Z741,Z741⟩,⟨(R u96 Z1649 96),Z5864,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2339,Z7059,Z2339,Z2339⟩,⟨Z3211,Z7454,Z3211,Z3211⟩⟩,⟨⟨Z1082,Z5230,Z1082,Z1082⟩,⟨(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165),(R Z6224 u74 74),(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165)⟩,⟨(R u112 Z2479 112),Z7153,(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3566,Z7624,Z3566,Z3566⟩⟩⟩,⟨⟨⟨Z310,Z4240,Z7769,Z310⟩,⟨Z1383,Z5531,Z1383,Z1383⟩,⟨Z2115,Z6440,Z2115,Z2115⟩,⟨(R Z2865 u55 55),(R Z7276 u74 74),(R Z2865 u55 55),(R Z2865 u55 55)⟩⟩,⟨⟨Z565,Z4874,Z565,Z565⟩,⟨(R u32 Z1535 32),Z5749,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2236,Z6596,Z2236,Z2236⟩,⟨Z3075,Z7372,Z3075,Z3075⟩⟩,⟨⟨Z773,Z5104,Z773,Z773⟩,⟨(R u2 Z1725 2),Z5943,(R u2 Z1725 2),(R u2 Z1725 2)⟩,⟨(R u48 Z2362 48),Z7079,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3264,Z7482,Z3264,Z3264⟩⟩,⟨⟨(R u82 Z1128 82),Z5254,(R u82 Z1128 82),(R u82 Z1128 82)⟩,⟨(R Z1950 u6 6),Z6258,(R Z1950 u6 6),(R Z1950 u6 6)⟩,⟨Z2648,(R Z7186 u74 74),Z2648,Z2648⟩,⟨Z3672,Z7651,Z3672,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z128 65),Z3829,(R Z7689 u89 89),(R u65 Z128 65)⟩,⟨(R u119 Z1192 119),Z5290,(R u119 Z1192 119),(R u119 Z1192 119)⟩,⟨Z1995,(R Z6306 u89 89),Z1995,Z1995⟩,⟨(R u113 Z2724 113),(R Z7221 u74 74),(R u113 Z2724 113),(R u113 Z2724 113)⟩⟩,⟨⟨(R Z377 u6 6),Z4632,(R Z377 u6 6),(R Z377 u6 6)⟩,⟨(R u96 Z1444 96),Z5652,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2155,Z6490,Z2155,Z2155⟩,⟨(R (R (R Z2971 u50 50) u57 57) u186 186),Z7323,(R (R (R Z2971 u50 50) u57 57) u186 186),(R (R (R Z2971 u50 50) u57 57) u186 186)⟩⟩,⟨⟨Z653,Z4933,Z653,Z653⟩,⟨(R u32 Z1581 32),Z5808,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2280 112),Z6670,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3144,Z7417,Z3144,Z3144⟩⟩,⟨⟨(R (R (R (R Z960 u3 3) u17 17) u51 51) u147 147),Z5147,(R (R (R (R Z960 u3 3) u17 17) u51 51) u147 147),(R (R (R (R Z960 u3 3) u17 17) u51 51) u147 147)⟩,⟨(R Z1815 u115 115),Z6152,(R Z1815 u115 115),(R Z1815 u115 115)⟩,⟨(R u48 Z2410 48),Z7116,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3399,Z7588,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u68 (R Z191 u66 66) 68),Z3878,(R Z7710 u89 89),(R u68 (R Z191 u66 66) 68)⟩,⟨(R u96 Z1238 96),Z5371,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u119 Z2023 119),Z6338,(R u119 Z2023 119),(R u119 Z2023 119)⟩,⟨Z2775,(R (R Z7239 u74 74) u89 89),Z2775,Z2775⟩⟩,⟨⟨Z475,Z4756,Z475,Z475⟩,⟨Z1480,Z5704,Z1480,Z1480⟩,⟨Z2193,Z6534,Z2193,Z2193⟩,⟨Z3009,Z7341,Z3009,Z3009⟩⟩,⟨⟨(R Z695 u6 6),Z5050,(R Z695 u6 6),(R Z695 u6 6)⟩,⟨(R u32 Z1631 32),Z5849,(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨Z2315,(R Z7043 u74 74),Z2315,Z2315⟩,⟨Z3176,(R Z7438 u89 89),Z3176,Z3176⟩⟩,⟨⟨(R u82 Z1028 82),Z5188,(R u82 Z1028 82),(R u82 Z1028 82)⟩,⟨(R u68 Z1854 68),(R (R Z6192 u74 74) u89 89),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u48 Z2462 48),Z7135,(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3510,Z7606,Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u70 Z287 70),Z4104,Z7747,(R u70 Z287 70)⟩,⟨(R u82 Z1348 82),Z5472,(R u82 Z1348 82),(R u82 Z1348 82)⟩,⟨(R u112 Z2067 112),Z6416,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u119 Z2833 119),(R Z7258 u74 74),(R u119 Z2833 119),(R u119 Z2833 119)⟩⟩,⟨⟨Z548,Z4808,Z548,Z548⟩,⟨Z1516,Z5734,Z1516,Z1516⟩,⟨Z2224,Z6568,Z2224,Z2224⟩,⟨(R Z3047 u115 115),Z7359,(R Z3047 u115 115),(R Z3047 u115 115)⟩⟩,⟨⟨Z748,Z5068,Z748,Z748⟩,⟨(R u96 Z1653 96),Z5868,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨Z2343,Z7063,Z2343,Z2343⟩,⟨(R Z3233 u55 55),Z7459,(R Z3233 u55 55),(R Z3233 u55 55)⟩⟩,⟨⟨(R Z1093 u81 81),Z5235,(R Z1093 u81 81),(R Z1093 u81 81)⟩,⟨Z1911,(R Z6232 u74 74),Z1911,Z1911⟩,⟨(R u112 Z2483 112),Z7171,(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3589,(R Z7636 u89 89),Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z332,Z4376,Z7779,Z332⟩,⟨Z1405,Z5558,Z1405,Z1405⟩,⟨Z2125,(R Z6450 u89 89),Z2125,Z2125⟩,⟨(R u119 Z2876 119),(R Z7282 u74 74),(R u119 Z2876 119),(R u119 Z2876 119)⟩⟩,⟨⟨(R u68 Z599 68),Z4889,(R u68 Z599 68),(R u68 Z599 68)⟩,⟨(R u96 Z1549 96),Z5757,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2240,Z6608,Z2240,Z2240⟩,⟨Z3081,Z7377,Z3081,Z3081⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5122,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1749,(R Z6102 u74 74),Z1749,Z1749⟩,⟨(R u112 Z2376 112),(R Z7096 u89 89),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7570,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R u82 Z1134 82),Z5258,(R u82 Z1134 82),(R u82 Z1134 82)⟩,⟨Z1958,Z6268,Z1958,Z1958⟩,⟨(R (R (R Z2652 u50 50) u51 51) u180 180),(R (R Z7191 u74 74) u89 89),(R (R (R Z2652 u50 50) u51 51) u180 180),(R (R (R Z2652 u50 50) u51 51) u180 180)⟩,⟨Z3718,Z7657,Z3718,Z3718⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36558 ok36558)
