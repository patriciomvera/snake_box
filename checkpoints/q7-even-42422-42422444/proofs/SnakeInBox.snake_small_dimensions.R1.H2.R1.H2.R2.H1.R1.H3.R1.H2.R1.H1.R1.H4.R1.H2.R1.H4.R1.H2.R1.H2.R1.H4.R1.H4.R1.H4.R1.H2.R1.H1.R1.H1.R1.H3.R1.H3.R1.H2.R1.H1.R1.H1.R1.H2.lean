import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1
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
private def s27615 : Store4 := (node (node (node (node (node (node (lf 1138821) (lf 878288799225069596) (lf 1138821) (lf 1138821)) (node (lf 9002857885867424759956) (lf 8043699245025388494892) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1744981) (lf 1157540563290570778) (lf 1744981) (lf 1744981)) (node (lf 2023543) (lf 1098987168514752548) (lf 2023543) (lf 2023543))) (node (node (lf 783713206245908618) (lf 9372026932528314974224) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 12685107357) (lf 8043618185729653817398) (lf 12685107357) (lf 12685107357)) (node (lf 52232909840411) (lf 1157552661139882058) (lf 52232909840411) (lf 52232909840411)) (node (lf 139105067245757) (lf 9224443991430813040690) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 1270064576834273307) (lf 7379481341585722294300) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 117111747289221) (lf 9372081008709192351820) (lf 117111747289221) (lf 117111747289221)) (node (lf 2105553) (lf 8781289767206029213708) (lf 2105553) (lf 2105553)) (lf 3391773)) (node (node (lf 10920940896786848227336) (lf 7822257243650597011486) (lf 10920940896786848227336) (lf 10920940896786848227336)) (node (lf 114362968260804) (lf 88520081571852) (lf 114362968260804) (lf 114362968260804)) (node (lf 13503584177088541573198) (lf 108861583835156) (lf 13503584177088541573198) (lf 13503584177088541573198)) (lf 3424597))) (node (node (node (lf 40133852274697) (lf 954870335869190202) (lf 40133852274697) (lf 40133852274697)) (node (lf 1564855) (lf 9298239971626505338924) (lf 1564855) (lf 1564855)) (node (lf 1098997070630109380) (lf 141303619682340) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 1117028513516011702) (lf 108864805060676) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 114908697059469) (lf 7527046284777389129752) (lf 114908697059469) (lf 114908697059469)) (node (lf 8523341855) (lf 8855337977568157040698) (lf 8523341855) (lf 8523341855)) (node (lf 1126021967331868874) (lf 1157562559160598638) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 140204578824415) (lf 9224281872839343685702) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 85835946946058649289785356) (lf 7527109337371195686940) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 117661570228418) (lf 9298239994716249522262) (lf 117661570228418) (lf 117661570228418)) (node (lf 66528037642313) (lf 6567707501054132387854) (lf 66528037642313) (lf 66528037642313)) (lf 3506479)) (node (node (lf 11879702671) (lf 9298140884738121613342) (lf 11879702671) (lf 11879702671)) (node (lf 131405666967751) (lf 725160913396727822) (lf 131405666967751) (lf 131405666967751)) (node (lf 1144046262788145326) (lf 9003083046053221351444) (lf 1144046262788145326) (lf 1144046262788145326)) (lf 3309923))) (node (node (node (lf 86321394720907) (lf 6862891436130552741904) (lf 86321394720907) (lf 86321394720907)) (node (lf 16711622837) (lf 9372026949020989390894) (lf 16711622837) (lf 16711622837)) (node (lf 16577650899) (lf 17248927854) (lf 16577650899) (lf 16577650899)) (node (lf 2056315) (lf 127556905664586) (lf 2056315) (lf 2056315))) (node (node (lf 99516071190661) (lf 9298077831044803428376) (lf 99516071190661) (lf 99516071190661)) (node (lf 96718788214909369626001440) (lf 9298140900131284402234) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 6376087631) (lf 84664811470856) (lf 6376087631) (lf 6376087631)) (lf 3187075)) (node (node (lf 52231030431771) (lf 8043708243428550230044) (lf 52231030431771) (lf 52231030431771)) (node (lf 8560262142083443769540) (lf 141303619682337) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1117024664621449384) (lf 130851414065166) (lf 1117024664621449384) (lf 1117024664621449384)) (lf 3408193)) (node (node (lf 11879702697) (lf 9371846801737359360040) (lf 11879702697) (lf 11879702697)) (node (lf 5436465169) (lf 725164212334313492) (lf 5436465169) (lf 5436465169)) (node (lf 16577880275) (lf 130852219371546) (lf 16577880275) (lf 16577880275)) (lf 3309941))) (node (node (node (lf 7527046286980775231620) (lf 8855247882485865283600) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 9224227824150620029082) (lf 8855355988668131672116) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 8120901657) (lf 1098986069003108385) (lf 8120901657) (lf 8120901657)) (node (lf 140204578660539) (lf 137454926381166) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 12215107736) (lf 8855148809891132719132) (lf 12215107736) (lf 12215107736)) (node (lf 1630403) (lf 9298276015816687157320) (lf 1630403) (lf 1630403)) (node (lf 17114587343) (lf 16509747208) (lf 17114587343) (lf 17114587343)) (lf 3440913)) (node (node (lf 1319065) (lf 7527046288075924013086) (lf 1319065) (lf 1319065)) (node (lf 8634058124478226456770) (lf 141300532297736) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 8389484621) (lf 9002956941965119864846) (lf 8389484621) (lf 8389484621)) (lf 3539273)) (node (node (lf 133053390684339) (lf 9371729710346070769708) (lf 133053390684339) (lf 133053390684339)) (node (lf 16174948497) (lf 1157555956050935828) (lf 16174948497) (lf 16174948497)) (node (lf 139104664576181) (lf 9076897047244492931098) (lf 139104664576181) (lf 139104664576181)) (lf 3309947)))) (node (node (node (node (lf 10000375941) (lf 981891931620196380) (lf 10000375941) (lf 10000375941)) (node (lf 1499191) (lf 9371864818334892130348) (lf 1499191) (lf 1499191)) (node (lf 64327135043605) (lf 1157559254988521498) (lf 64327135043605) (lf 64327135043605)) (node (lf 69826975031351) (lf 1126010965704917028) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 927837191354310794) (lf 6641530511643681980440) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 16980091061) (lf 9298077847537477845046) (lf 16980091061) (lf 16980091061)) (node (lf 67626072694811) (lf 1157562556744679498) (lf 67626072694811) (lf 67626072694811)) (node (lf 69827243729007) (lf 9224263857341322543172) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 120407194837147) (lf 7600869292068403839004) (lf 120407194837147) (lf 120407194837147)) (node (lf 7822338331541218279556) (lf 8855401038958056620110) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1925349) (lf 1044912086343516172) (lf 1925349) (lf 1925349)) (lf 3359007)) (node (node (lf 1417261) (lf 9150422816960100646942) (lf 1417261) (lf 1417261)) (node (lf 114362968211596) (lf 882794047046451212) (lf 114362968211596) (lf 114362968211596)) (node (lf 140203907735787) (lf 130851816718356) (lf 140203907735787) (lf 140203907735787)) (lf 3318163))) (node (node (node (lf 10403029131) (lf 1117002671837872200) (lf 10403029131) (lf 10403029131)) (node (lf 3825655833) (lf 9372080991117006307372) (lf 3825655833) (lf 3825655833)) (node (lf 1098997070629994644) (lf 11946696754) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 66528440393833) (lf 130855037943876) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 936845490254913678) (lf 9150395792063801491480) (lf 936845490254913678) (lf 936845490254913678)) (node (lf 12819292335) (lf 9298077849736501100602) (lf 12819292335) (lf 12819292335)) (node (lf 1126020317460381850) (lf 1157562559697469558) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 9445881521099733975230) (lf 9224416980828165046342) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 86322065875085) (lf 8043618171436002656284) (lf 86322065875085) (lf 86322065875085)) (node (lf 57729259986953) (lf 9298239996915272777818) (lf 57729259986953) (lf 57729259986953)) (node (lf 1621361844068098120) (lf 9002677718788222386190) (lf 1621361844068098120) (lf 1621361844068098120)) (lf 3309875)) (node (node (lf 16040583343) (lf 6862963506918730334248) (lf 16040583343) (lf 16040583343)) (node (lf 113813078204559) (lf 88520215789582) (lf 113813078204559) (lf 113813078204559)) (node (lf 7584211025) (lf 909811792090529818) (lf 7584211025) (lf 7584211025)) (lf 3342697))) (node (node (node (lf 112711552835723) (lf 9150287701274697891856) (lf 112711552835723) (lf 112711552835723)) (node (lf 1531963) (lf 9150404814656219037748) (lf 1531963) (lf 1531963)) (node (lf 16577650887) (lf 1157532868319674418) (lf 16577650887) (lf 16577650887)) (node (lf 69827243499579) (lf 137452510462026) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 117108525670533) (lf 6198817663272125448220) (lf 117108525670533) (lf 117108525670533)) (node (lf 2105535) (lf 9298276008120105762874) (lf 2105535) (lf 2105535)) (node (lf 8523604055) (lf 294920) (lf 8523604055) (lf 8523604055)) (lf 3350935)) (node (node (lf 10551960982613844549646) (lf 8855401011470265925660) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 1663051) (lf 88520215609352) (lf 1663051) (lf 1663051)) (node (lf 1925227) (lf 7231925395697705566222) (lf 1925227) (lf 1925227)) (lf 3522881)) (node (node (lf 11879653521) (lf 9150512894450206359592) (lf 11879653521) (lf 11879653521)) (node (lf 7583965257) (lf 801729254290505748) (lf 7583965257) (lf 7583965257)) (node (lf 16309182643) (lf 7305712378589747757082) (lf 16309182643) (lf 16309182643)) (lf 3277175))) (node (node (node (lf 5301739535) (lf 7379535378184181071888) (lf 5301739535) (lf 5301739535)) (node (lf 1548349) (lf 9150512901047276126260) (lf 1548349) (lf 1548349)) (node (lf 14564384921) (lf 1157562556342026308) (lf 14564384921) (lf 14564384921)) (node (lf 9372081034555501002938) (lf 7305793456577180106802) (lf 9372081034555501002938) (lf 9372081034555501002938))) (node (node (lf 14362787998) (lf 6862945485923151052828) (lf 14362787998) (lf 14362787998)) (node (lf 46734412161093) (lf 8043735291414593568844) (lf 46734412161093) (lf 46734412161093)) (node (lf 778321) (lf 1071954575231434760) (lf 778321) (lf 778321)) (lf 3277077)) (node (node (lf 1315079681447624741) (lf 8043564129339985739806) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 8634058124478159274122) (lf 141302814277640) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 8389533741) (lf 9224470993237368012814) (lf 8389533741) (lf 8389533741)) (lf 3260747)) (node (node (lf 64324987412517) (lf 9371765739143089799212) (lf 64324987412517) (lf 64324987412517)) (node (lf 1522266157846528083) (lf 1107974028952256532) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 136905641205973) (lf 13288128548) (lf 136905641205973) (lf 136905641205973)) (lf 3441021)))) (node (node (node (node (lf 122889) (lf 878304193998700596) (lf 122889) (lf 122889)) (node (lf 12416639155) (lf 8855392013067104190508) (lf 12416639155) (lf 12416639155)) (node (lf 119311307530389) (lf 107762944606244) (lf 119311307530389) (lf 119311307530389)) (node (lf 1684415537855774774) (lf 108863597101106) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 26939175854089) (lf 9150287705672744402968) (lf 26939175854089) (lf 26939175854089)) (node (lf 4228341815) (lf 9371900852629469298742) (lf 4228341815) (lf 4228341815)) (node (lf 138003676356819) (lf 1157560358258262098) (lf 138003676356819) (lf 138003676356819)) (node (lf 69826975227999) (lf 9002920942854914785348) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 837756402579759242) (lf 9150395794262824747036) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 1630279) (lf 9372026966613175435342) (lf 1630279) (lf 1630279)) (node (lf 1925315) (lf 111060070252556) (lf 1925315) (lf 1925315)) (lf 3522847)) (node (node (lf 11812577420) (lf 8043699237328807100446) (lf 11812577420) (lf 11812577420)) (node (lf 43435743043599) (lf 945844441829752844) (lf 43435743043599) (lf 43435743043599)) (node (lf 140203907735727) (lf 7305712375291212873748) (lf 140203907735727) (lf 140203907735727)) (lf 3473761))) (node (node (node (lf 13624369291) (lf 1135039060579942512) (lf 13624369291) (lf 13624369291)) (node (lf 3825541145) (lf 8855274920576303972398) (lf 3825541145) (lf 3825541145)) (node (lf 119311441748167) (lf 13288874054) (lf 119311441748167) (lf 119311441748167)) (node (lf 113643749955258445145505848) (lf 111063962566726) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 46731190542357) (lf 9371765728147973521432) (lf 46731190542357) (lf 46731190542357)) (node (lf 17114325167) (lf 9371873833230728282170) (lf 17114325167) (lf 17114325167)) (node (lf 6241869853) (lf 945833992576417800) (lf 6241869853) (lf 6241869853)) (node (lf 1056895) (lf 9224317903835385970762) (lf 1056895) (lf 1056895))) (node (node (lf 6936696433977169445004) (lf 9371783744745506291740) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 99135754527527676485861384) (lf 9372063014101892137072) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 132506789388489) (lf 9529753614) (lf 132506789388489) (lf 132506789388489)) (lf 3359031)) (node (node (lf 3288719377) (lf 7379508369780556333096) (lf 3288719377) (lf 3288719377)) (node (lf 122609439662223) (lf 1157533965415399438) (lf 122609439662223) (lf 122609439662223)) (node (lf 1153054011731607728) (lf 1107970178647621658) (lf 1153054011731607728) (lf 1153054011731607728)) (lf 3244399))) (node (node (node (lf 112711552868493) (lf 8043492064049366286352) (lf 112711552868493) (lf 112711552868493)) (node (lf 94905178124558541550665754) (lf 8043618184630142189620) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 5973401673) (lf 891820489163980868) (lf 5973401673) (lf 5973401673)) (node (lf 140204713140467) (lf 135254024044626) (lf 140204713140467) (lf 140204713140467))) (node (node (lf 954848893111279748) (lf 6715326497336932417564) (lf 954848893111279748) (lf 954848893111279748)) (node (lf 2105533) (lf 8855365006862502707272) (lf 2105533) (lf 2105533)) (node (lf 8523603999) (lf 11945787400) (lf 8523603999) (lf 8523603999)) (lf 3514795)) (node (node (lf 8191210140627843104910) (lf 9371927859933582409756) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1486246157188972619) (lf 88521021014024) (lf 1486246157188972619) (lf 1486246157188972619)) (node (lf 8255299691) (lf 7748515294555805351950) (lf 8255299691) (lf 8255299691)) (lf 3227973)) (node (node (lf 1378133375436881971) (lf 9150666016837537234984) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 14027448521) (lf 891801246838079508) (lf 14027448521) (lf 14027448521)) (node (lf 68727597867061) (lf 8781532969282489057306) (lf 68727597867061) (lf 68727597867061)) (lf 3449251))) (node (node (node (lf 5301854223) (lf 8043681215233716191248) (lf 5301854223) (lf 5301854223)) (node (lf 8389107771) (lf 9298113875234985246772) (lf 8389107771) (lf 8389107771)) (node (lf 16711885001) (lf 1157555959406379078) (lf 16711885001) (lf 16711885001)) (node (lf 2072701) (lf 7748524321546269409330) (lf 2072701) (lf 2072701))) (node (node (lf 12416393365) (lf 7379472334386467536924) (lf 12416393365) (lf 12416393365)) (node (lf 178126521466949) (lf 8855401037858544992332) (lf 178126521466949) (lf 178126521466949)) (node (lf 106390194915959185433296928) (lf 945863679390810120) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3424537)) (node (node (lf 12282355881) (lf 8043591150937750011934) (lf 12282355881) (lf 12282355881)) (node (lf 5167996941) (lf 141303753916424) (lf 5167996941) (lf 5167996941)) (node (lf 1639378441600843820) (lf 8781343814799604269076) (lf 1639378441600843820) (lf 1639378441600843820)) (lf 3359055)) (node (node (lf 93091568025198314593222676) (lf 7896044227642150830124) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 120410953392339) (lf 88521021095962) (lf 120410953392339) (lf 120410953392339)) (node (lf 139104664330421) (lf 16375513124) (lf 139104664330421) (lf 139104664330421)) (lf 3359103)))) (node (node (node (node (lf 1677860873) (lf 1116999922052169780) (lf 1677860873) (lf 1677860873)) (node (lf 12819292339) (lf 9150566939844758159404) (lf 12819292339) (lf 12819292339)) (node (lf 134704738771141) (lf 141302814277668) (lf 134704738771141) (lf 134704738771141)) (node (lf 140204310421719) (lf 130853829984306) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 82209907429036952849072140) (lf 7379409281792660979736) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 4228309023) (lf 9372062982216054931510) (lf 4228309023) (lf 4228309023)) (node (lf 138003407855819) (lf 1126027460996972648) (lf 138003407855819) (lf 138003407855819)) (node (lf 115457138711704186634616894) (lf 9224444001326417690692) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 981886983952621706) (lf 9150404801462079504412) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 118211393167559) (lf 9298239993616737894484) (lf 118211393167559) (lf 118211393167559)) (node (lf 15638241477) (lf 134149814779916) (lf 15638241477) (lf 15638241477)) (lf 3309861)) (node (node (lf 1433647) (lf 8043735266125826129950) (lf 1433647) (lf 1433647)) (node (lf 52232104501263) (lf 1098966829160628236) (lf 52232104501263) (lf 52232104501263)) (node (lf 140203773255855) (lf 7748524305053594992660) (lf 140203773255855) (lf 140203773255855)) (lf 3162467))) (node (node (node (lf 42333143965709) (lf 7379382255796850196496) (lf 42333143965709) (lf 42333143965709)) (node (lf 12416639145) (lf 9298077843139431333934) (lf 12416639145) (lf 12416639145)) (node (lf 122609976631495) (lf 17248698450) (lf 122609976631495) (lf 122609976631495)) (node (lf 136905641238745) (lf 134153707094086) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 1243039680132513813) (lf 9297996766251510611992) (lf 1243039680132513813) (lf 1243039680132513813)) (node (lf 516145) (lf 9298113878533520130106) (lf 516145) (lf 516145)) (node (lf 8389369933) (lf 801722100888010760) (lf 8389369933) (lf 8389369933)) (node (lf 2105599) (lf 9224444009022999085138) (lf 2105599) (lf 2105599))) (node (node (lf 846764701413179532) (lf 7822338307344378200092) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 128107132035271) (lf 88520619204628) (lf 128107132035271) (lf 128107132035271)) (node (lf 136905372803241) (lf 108861181181966) (lf 136905372803241) (lf 136905372803241)) (lf 3359035)) (node (node (lf 7583703085) (lf 8855274917277769089064) (lf 7583703085) (lf 7583703085)) (node (lf 8781650092566125297806) (lf 1098966829294845966) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16846332147) (lf 108861986488346) (lf 16846332147) (lf 16846332147)) (lf 3506545))) (node (node (node (lf 112711552966797) (lf 7379472327789397770256) (lf 112711552966797) (lf 112711552966797)) (node (lf 138001528610971) (lf 8855337974269622157364) (lf 138001528610971) (lf 138001528610971)) (node (lf 8120901717) (lf 1157540566109143108) (lf 8120901717) (lf 8120901717)) (node (lf 139105067163835) (lf 135255500439656) (lf 139105067163835) (lf 139105067163835))) (node (node (lf 12282224793) (lf 7600770212876601507868) (lf 12282224793) (lf 12282224793)) (node (lf 2105521) (lf 8855419050058031251528) (lf 2105521) (lf 2105521)) (node (lf 14967070879) (lf 14093533192) (lf 14967070879) (lf 14967070879)) (lf 3293453)) (node (node (lf 270361) (lf 9372080982320913285148) (lf 270361) (lf 270361)) (node (lf 120410282221707) (lf 97867339808776) (lf 120410282221707) (lf 120410282221707)) (node (lf 16040943819) (lf 7748524301755060109326) (lf 16040943819) (lf 16040943819)) (lf 3211591)) (node (node (lf 102816619602099) (lf 9372080988917983051816) (lf 102816619602099) (lf 102816619602099)) (node (lf 16174948557) (lf 1157540562887917588) (lf 16174948557) (lf 16174948557)) (node (lf 1675407239156768820) (lf 9076689881661633511450) (lf 1675407239156768820) (lf 1675407239156768820)) (lf 3187075))) (node (node (node (lf 96217938911371) (lf 8855355968876922372112) (lf 96217938911371) (lf 96217938911371)) (node (lf 8389107757) (lf 9298239976024551850036) (lf 8389107757) (lf 8389107757)) (node (lf 67626206978123) (lf 1157562556476244038) (lf 67626206978123) (lf 67626206978123)) (node (lf 8389615677) (lf 9224263847445717893170) (lf 8389615677) (lf 8389615677))) (node (node (lf 32437673631771) (lf 9297933718055750565916) (lf 32437673631771) (lf 32437673631771)) (node (lf 125908377215173) (lf 9150666036628746534988) (lf 125908377215173) (lf 125908377215173)) (node (lf 1826977) (lf 1071965570347876360) (lf 1826977) (lf 1826977)) (lf 3244315)) (node (node (lf 1491118) (lf 9371765731446508404766) (lf 1491118) (lf 1491118)) (node (lf 100344237589254090412032012) (lf 1157503178955145228) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 69826572574799) (lf 891794094777729044) (lf 69826572574799) (lf 69826572574799)) (lf 3277139)) (node (node (lf 134702322573461) (lf 9297996777246626889772) (lf 134702322573461) (lf 134702322573461)) (node (lf 981902380739748034) (lf 1157532866709061658) (lf 981902380739748034) (lf 981902380739748034)) (node (lf 9298276040563618382004) (lf 909834881834975268) (lf 9298276040563618382004) (lf 9298276040563618382004)) (lf 3473791))))) (node (node (node (node (node (lf 1597573) (lf 878300893853155356) (lf 1597573) (lf 1597573)) (node (lf 1098979476296319124) (lf 8855355984270085161004) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 64327135158341) (lf 1157552657918656538) (lf 64327135158341) (lf 64327135158341)) (node (lf 69827109511255) (lf 945866977925742628) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 927828394321764490) (lf 9298275985030361579536) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 16980091067) (lf 9297996782744185028662) (lf 16980091067) (lf 16980091067)) (node (lf 67626341195803) (lf 1157555959674814538) (lf 67626341195803) (lf 67626341195803)) (node (lf 140754468946108) (lf 9076897060438632464434) (lf 140754468946108) (lf 140754468946108))) (node (node (lf 1270064576834289691) (lf 8043564128240474112028) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 125907840311429) (lf 8855392031758801862734) (lf 125907840311429) (lf 125907840311429)) (node (lf 1712289) (lf 81373255860236) (lf 1712289) (lf 1712289)) (lf 3440925)) (node (node (lf 15637815465) (lf 7896044219945569435678) (lf 15637815465) (lf 15637815465)) (node (lf 936861435992506508) (lf 141296639705100) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 13503584177088541573166) (lf 111060607123476) (lf 13503584177088541573166) (lf 13503584177088541573166)) (lf 3473749))) (node (node (node (lf 40134926016521) (lf 981891933633462330) (lf 40134926016521) (lf 40134926016521)) (node (lf 16577454263) (lf 9372026947921477763116) (lf 16577454263) (lf 16577454263)) (node (lf 972894631594852500) (lf 141303753916452) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 1144050661371592886) (lf 111063828348996) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 792721505079378060) (lf 7379481339386699038744) (lf 792721505079378060) (lf 792721505079378060)) (node (lf 12819325111) (lf 9298059835337991585850) (lf 12819325111) (lf 12819325111)) (node (lf 999919527894007962) (lf 1157560360539963508) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 140204578824383) (lf 9002956972751445442630) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 85837127663781805736280084) (lf 7600896313666168111132) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1646665) (lf 9372026971011221946454) (lf 1646665) (lf 1646665)) (node (lf 66528037642281) (lf 7231790287708884205582) (lf 66528037642281) (lf 66528037642281)) (lf 3162419)) (node (node (lf 16040468655) (lf 9371927861033094037534) (lf 16040468655) (lf 16040468655)) (node (lf 114912858267791) (lf 1157506477624295438) (lf 114912858267791) (lf 114912858267791)) (node (lf 1144045712696787118) (lf 9224443974938138624020) (lf 1144045712696787118) (lf 1144045712696787118)) (lf 3342691))) (node (node (node (lf 95117487743115) (lf 7379400270195359711248) (lf 95117487743115) (lf 95117487743115)) (node (lf 12416524441) (lf 9298276001523035996206) (lf 12416524441) (lf 12416524441)) (node (lf 135804653068487) (lf 17248977012) (lf 135804653068487) (lf 135804653068487)) (node (lf 69827377979483) (lf 130855440597066) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 117108257235077) (lf 9298239960631389061144) (lf 117108257235077) (lf 117108257235077)) (node (lf 1564861) (lf 9371927876426256826426) (lf 1564861) (lf 1564861)) (node (lf 8523604059) (lf 10334978056) (lf 8523604059) (lf 8523604059)) (lf 3252619)) (node (node (lf 10551960966121102983182) (lf 8043735265026314502172) (lf 10551960966121102983182) (lf 10551960966121102983182)) (node (lf 972891882211819716) (lf 137449759055994) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 1080992018976014504) (lf 134149948997646) (lf 1080992018976014504) (lf 1080992018976014504)) (lf 3440961)) (node (node (lf 11879702673) (lf 8855355982071061905448) (lf 11879702673) (lf 11879702673)) (node (lf 5436448841) (lf 88520618442772) (lf 5436448841) (lf 5436448841)) (node (lf 16577880243) (lf 134150754304026) (lf 16577880243) (lf 16577880243)) (lf 3342709))) (node (node (node (lf 7527046286980976582788) (lf 9150395787665754980368) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 1126004373065261210) (lf 9150503893848021368884) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 14564384981) (lf 1098986072023400516) (lf 14564384981) (lf 14564384981)) (node (lf 138004481663163) (lf 135256305746036) (lf 138004481663163) (lf 138004481663163))) (node (node (lf 14362591384) (lf 9150296715071022415900) (lf 14362591384) (lf 14362591384)) (node (lf 1663171) (lf 9372081006510169096264) (lf 1663171) (lf 1663171)) (node (lf 14966972575) (lf 16778215432) (lf 14966972575) (lf 14966972575)) (lf 3457297)) (node (node (lf 1319057) (lf 8043555122140730982430) (lf 1319057) (lf 1319057)) (node (lf 8043708269824413548682) (lf 141300800765960) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 8389484589) (lf 8781695092272004923406) (lf 8389484589) (lf 8389484589)) (lf 3162443)) (node (node (lf 133053390700723) (lf 6862999537914772619308) (lf 133053390700723) (lf 133053390700723)) (node (lf 8855378520966094717072) (lf 1098959680723755028) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 139104933028069) (lf 9224480007033692536858) (lf 139104933028069) (lf 139104933028069)) (lf 3375485)))) (node (node (node (node (lf 13221601413) (lf 878304192522305566) (lf 13221601413) (lf 13221601413)) (node (lf 1396149973103861810) (lf 8855364991469339918380) (lf 1396149973103861810) (lf 1396149973103861810)) (node (lf 102762089264516544363790356) (lf 1157560354500165658) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 1684415537923154006) (lf 1126015363751493668) (lf 1684415537923154006) (lf 1684415537923154006))) (node (node (lf 9346855575561) (lf 6862891440528599253016) (lf 9346855575561) (lf 9346855575561)) (node (lf 12684992669) (lf 9371864823832450269238) (lf 12684992669) (lf 12684992669)) (node (lf 67626072629275) (lf 1157552661676752978) (lf 67626072629275) (lf 67626072629275)) (node (lf 69827243728991) (lf 7748542345840383574084) (lf 69827243728991) (lf 69827243728991))) (node (node (lf 120407060603019) (lf 7822230220953321111580) (lf 120407060603019) (lf 120407060603019)) (node (lf 8412634141899923931268) (lf 8855419053356566134862) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1990885) (lf 97865930522636) (lf 1990885) (lf 1990885)) (lf 3408159)) (node (node (lf 4094009381) (lf 9297996769550045495326) (lf 4094009381) (lf 4094009381)) (node (lf 1695823) (lf 1157532865769537548) (lf 1695823) (lf 1695823)) (node (lf 132507192090831) (lf 134150351650836) (lf 132507192090831) (lf 132507192090831)) (lf 3375457))) (node (node (node (lf 13624254603) (lf 963886881576763476) (lf 13624254603) (lf 13624254603)) (node (lf 8120639543) (lf 7379508373079091216430) (lf 8120639543) (lf 8120639543)) (node (lf 1761367) (lf 17248436274) (lf 1761367) (lf 1761367)) (node (lf 66528440393817) (lf 134153572876356) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 936845490254913676) (lf 9297969744653746339864) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 12819292319) (lf 8043708259921224646714) (lf 12819292319) (lf 12819292319)) (node (lf 6241869909) (lf 9395339272) (lf 6241869909) (lf 6241869909)) (node (lf 9445881521099197104318) (lf 9224444002425929318470) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 103914386186389) (lf 8855274910680699322396) (lf 103914386186389) (lf 103914386186389)) (node (lf 57729259970569) (lf 9372026973210245202010) (lf 57729259970569) (lf 57729259970569)) (node (lf 1621361844068098088) (lf 9076464695083194810382) (lf 1621361844068098088) (lf 1621361844068098088)) (lf 3326259)) (node (node (lf 16040452239) (lf 7379472340983537303592) (lf 16040452239) (lf 16040452239)) (node (lf 122609439694991) (lf 141296773922830) (lf 122609439694991) (lf 122609439694991)) (node (lf 7584210993) (lf 945840589646364698) (lf 7584210993) (lf 7584210993)) (lf 3178861))) (node (node (node (lf 86321394720901) (lf 9297861653864642740240) (lf 86321394720901) (lf 86321394720901)) (node (lf 67624059232283) (lf 9297978767246163886132) (lf 67624059232283) (lf 67624059232283)) (node (lf 9076798002144061571270) (lf 1157536166854606898) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 13946306041455445885018) (lf 127557442535506) (lf 13946306041455445885018) (lf 13946306041455445885018))) (node (node (lf 117110136348821) (lf 6346391615862070296604) (lf 117110136348821) (lf 117110136348821)) (node (lf 1548473) (lf 9372080998813587701818) (lf 1548473) (lf 1548473)) (node (lf 6376054815) (lf 97859890610184) (lf 6376054815) (lf 6376054815)) (lf 3416479)) (node (node (lf 10671579279) (lf 8855419025868775440412) (lf 10671579279) (lf 10671579279)) (node (lf 12175328519692063703115) (lf 141296773742600) (lf 12175328519692063703115) (lf 12175328519692063703115)) (node (lf 909419) (lf 9002812826777043746830) (lf 909419) (lf 909419)) (lf 3547567)) (node (node (lf 16174686377) (lf 8855392010868080934952) (lf 16174686377) (lf 16174686377)) (node (lf 5436416017) (lf 882786895388745748) (lf 5436416017) (lf 5436416017)) (node (lf 9224480056519836713138) (lf 8781451904489196240922) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 3375481))) (node (node (node (lf 25840603766799) (lf 8043618164838932889616) (lf 25840603766799) (lf 25840603766799)) (node (lf 4094124085) (lf 9298086853637220974644) (lf 4094124085) (lf 4094124085)) (node (lf 14564368585) (lf 1157536168196784198) (lf 14564368585) (lf 14564368585)) (node (lf 9372081034554964132026) (lf 7453367409167124955186) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 10330573028833030774804) (lf 7379454319987958022172) (lf 10330573028833030774804) (lf 10330573028833030774804)) (node (lf 1459212463857270853) (lf 8855392030659290234956) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 761945) (lf 1098976173398310920) (lf 761945) (lf 761945)) (lf 3326229)) (node (node (lf 160531650773029) (lf 6862999530218191224862) (lf 160531650773029) (lf 160531650773029)) (node (lf 1679437) (lf 141303216979976) (lf 1679437) (lf 1679437)) (node (lf 7583932461) (lf 9224480000436622770190) (lf 7583932461) (lf 7583932461)) (lf 3293515)) (node (node (lf 64324987412501) (lf 7379535393577343860780) (lf 64324987412501) (lf 64324987412501)) (node (lf 185823237144659) (lf 1157560354097512468) (lf 185823237144659) (lf 185823237144659)) (node (lf 136905641074869) (lf 13556596772) (lf 136905641074869) (lf 136905641074869)) (lf 3473789)))) (node (node (node (node (lf 581641) (lf 927848737702264884) (lf 581641) (lf 581641)) (node (lf 135802102669491) (lf 9298113870836938735660) (lf 135802102669491) (lf 135802102669491)) (node (lf 134704470319301) (lf 141300398063652) (lf 134704470319301) (lf 134704470319301)) (node (lf 140204444672215) (lf 111062620389426) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 44531361898505) (lf 9297861658262689251352) (lf 44531361898505) (lf 44531361898505)) (node (lf 4228341807) (lf 9150666024534118629430) (lf 4228341807) (lf 4228341807)) (node (lf 122610245066907) (lf 1157562557281550418) (lf 122610245066907) (lf 122610245066907)) (node (lf 69826975227967) (lf 9076707919149887209540) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 981871590655615114) (lf 9297969746852769595420) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 5839069255) (lf 9298276019115222040654) (lf 5839069255) (lf 5839069255)) (node (lf 1990851) (lf 115458116829196) (lf 1990851) (lf 1990851)) (lf 3178789)) (node (node (lf 103365905588364) (lf 8855355976573503766558) (lf 103365905588364) (lf 103365905588364)) (node (lf 61029271330891) (lf 1157540562351046668) (lf 61029271330891) (lf 61029271330891)) (node (lf 132507191861423) (lf 9076599806370551054356) (lf 132507191861423) (lf 132507191861423)) (lf 3490145))) (node (node (node (lf 909811796654784651) (lf 1144046259834699888) (lf 909811796654784651) (lf 909811796654784651)) (node (lf 8120639529) (lf 9297996778346138517550) (lf 8120639529) (lf 8120639529)) (node (lf 14564384979) (lf 17248600134) (lf 14564384979) (lf 14564384979)) (node (lf 113643749955257345633878072) (lf 115462009143366) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 46732801155093) (lf 7379535382582227583000) (lf 46732801155093) (lf 46732801155093)) (node (lf 17114325151) (lf 8043735281518988918842) (lf 17114325151) (lf 17114325151)) (node (lf 6241820749) (lf 1071934784021839880) (lf 6241820749) (lf 6241820749)) (node (lf 1056893) (lf 9076843034835289964626) (lf 1056893) (lf 1056893))) (node (node (lf 720662262378037388) (lf 7527172387765978988572) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 114912455614661) (lf 9372081028500401651824) (lf 114912455614661) (lf 114912455614661)) (node (lf 136904835899561) (lf 801718802353258510) (lf 136904835899561) (lf 136904835899561)) (lf 3424567)) (node (node (lf 7583703087) (lf 9371765736944066543656) (lf 7583703087) (lf 7583703087)) (node (lf 131405532684431) (lf 1157536164438687758) (lf 131405532684431) (lf 131405532684431)) (node (lf 9445818464106941382832) (lf 1125984577425539098) (lf 9445818464106941382832) (lf 9445818464106941382832)) (lf 3285391))) (node (node (node (lf 95118293049477) (lf 7379454313390888255504) (lf 95118293049477) (lf 95118293049477)) (node (lf 103916399648923) (lf 8855274923874838855732) (lf 103916399648923) (lf 103916399648923)) (node (lf 8120901719) (lf 1157533969039278148) (lf 8120901719) (lf 8120901719)) (node (lf 140204713140459) (lf 137453047332946) (lf 140204713140459) (lf 140204713140459))) (node (node (lf 954862087519273109) (lf 6862900449926877265948) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 1515681) (lf 9150512912042392404040) (lf 1515681) (lf 1515681)) (node (lf 14967070935) (lf 13153894408) (lf 14967070935) (lf 14967070935)) (lf 3547567)) (node (node (lf 1318945) (lf 9150666010240467468316) (lf 1318945) (lf 1318945)) (node (lf 120410416455883) (lf 10804822024) (lf 120410416455883) (lf 120410416455883)) (node (lf 7449960523) (lf 8781532962685419290638) (lf 7449960523) (lf 7449960523)) (lf 3260741)) (node (node (lf 168228903354419) (lf 9298239969427482083368) (lf 168228903354419) (lf 168228903354419)) (node (lf 16174948559) (lf 909815645347594260) (lf 16174948559) (lf 16174948559)) (node (lf 66528305913909) (lf 9224254827052323602458) (lf 66528305913909) (lf 66528305913909)) (lf 3473785))) (node (node (node (lf 96216999387275) (lf 9150485859658302554128) (lf 96216999387275) (lf 96216999387275)) (node (lf 4094074909) (lf 9298122882434240004148) (lf 4094074909) (lf 4094074909)) (node (lf 14564270233) (lf 1098987171535028294) (lf 14564270233) (lf 14564270233)) (node (lf 8389615733) (lf 8781541989675883348018) (lf 8389615733) (lf 8389615733))) (node (node (lf 14563877013) (lf 7527046286976412385308) (lf 14563877013) (lf 14563877013)) (node (lf 117111747322053) (lf 9298122895628379537484) (lf 117111747322053) (lf 117111747322053)) (node (lf 1827033) (lf 1071964470836232200) (lf 1827033) (lf 1827033)) (lf 3473689)) (node (node (lf 12215238824) (lf 9297969747952281223198) (lf 12215238824) (lf 12215238824)) (node (lf 5436448837) (lf 137449758998536) (lf 5436448837) (lf 5436448837)) (node (lf 1639371844128178220) (lf 9002704743684521541652) (lf 1639371844128178220) (lf 1639371844128178220)) (lf 3162451)) (node (node (lf 101716973740181) (lf 8043618180232095678508) (lf 101716973740181) (lf 101716973740181)) (node (lf 133605361361107) (lf 10805788698) (lf 133605361361107) (lf 133605361361107)) (node (lf 134705544077493) (lf 16509747236) (lf 134705544077493) (lf 134705544077493)) (lf 3383707)))) (node (node (node (node (lf 2751602697) (lf 1135014320561684532) (lf 2751602697) (lf 2751602697)) (node (lf 1499315) (lf 9298140892434703007788) (lf 1499315) (lf 1499315)) (node (lf 119311307415701) (lf 130852689133604) (lf 119311307415701) (lf 119311307415701)) (node (lf 140204310192311) (lf 134152364916786) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 82209907429036952849072136) (lf 8043492068447412797464) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 8523341879) (lf 9372080996614564446262) (lf 8523341879) (lf 8523341879)) (node (lf 120410684874907) (lf 1157562558757945448) (lf 120410684874907) (lf 120410684874907)) (node (lf 115457138711704186097745982) (lf 9224480030123436720196) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 1286173) (lf 9297978754052024352796) (lf 1286173) (lf 1286173)) (node (lf 963883583378350274) (lf 9372026969911710318676) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 16443547845) (lf 137448349712396) (lf 16443547845) (lf 16443547845)) (lf 3326245)) (node (node (lf 11142328850567662002190) (lf 8043744273325080887326) (lf 11142328850567662002190) (lf 11142328850567662002190)) (node (lf 100949364644900102929432590) (lf 1157559254048997388) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1144046262788374734) (lf 9002902902068126203924) (lf 1144046262788374734) (lf 1144046262788374734)) (lf 3195235))) (node (node (node (lf 42334217707533) (lf 9297843639466133225488) (lf 42334217707533) (lf 42334217707533)) (node (lf 12416639129) (lf 9298086850338686091310) (lf 12416639129) (lf 12416639129)) (node (lf 14967038163) (lf 15570575464) (lf 14967038163) (lf 14967038163)) (node (lf 9445854497302812229816) (lf 135253218738246) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 86321931657349) (lf 7822320290746845429784) (lf 86321931657349) (lf 86321931657349)) (node (lf 1056831) (lf 8043744288718243676218) (lf 1056831) (lf 1056831)) (node (lf 6241755165) (lf 1071938082556772360) (lf 6241755165) (lf 6241755165)) (node (lf 2105597) (lf 9224471030620763357266) (lf 2105597) (lf 2105597))) (node (node (lf 1302559) (lf 8043699236229295472668) (lf 1302559) (lf 1302559)) (node (lf 128107668906183) (lf 141300398063649) (lf 128107668906183) (lf 128107668906183)) (node (lf 132506789159081) (lf 111060204470286) (lf 132506789159081) (lf 132506789159081)) (lf 3391803)) (node (node (lf 3288670225) (lf 9150422822457658785832) (lf 3288670225) (lf 3288670225)) (node (lf 8781650092566125265038) (lf 1157559254183215118) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16443662547) (lf 111061009776666) (lf 16443662547) (lf 16443662547)) (lf 3539313))) (node (node (node (lf 7526974222789667537028) (lf 7527046280379342618640) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 138001260109979) (lf 9150485879449511854132) (lf 138001260109979) (lf 138001260109979)) (node (lf 5973385241) (lf 1044942876494856260) (lf 5973385241) (lf 5973385241)) (node (lf 139105067032763) (lf 137454523727976) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 14429708441) (lf 7822131141761518780444) (lf 14429708441) (lf 14429708441)) (node (lf 2105505) (lf 9150566955237920948296) (lf 2105505) (lf 2105505)) (node (lf 14967038159) (lf 15570108424) (lf 14967038159) (lf 14967038159)) (lf 3326221)) (node (node (lf 270353) (lf 6862945487022662680606) (lf 270353) (lf 270353)) (node (lf 129206375243915) (lf 107762944606216) (lf 129206375243915) (lf 129206375243915)) (node (lf 16846250187) (lf 7748542316153569624078) (lf 16846250187) (lf 16846250187)) (lf 3293511)) (node (node (lf 102266796671155) (lf 6862972516317008347180) (lf 102266796671155) (lf 102266796671155)) (node (lf 14027432081) (lf 1044923634168954900) (lf 14027432081) (lf 14027432081)) (node (lf 1675405039931916340) (lf 9224263834251578359834) (lf 1675405039931916340) (lf 1675405039931916340)) (lf 3219847))) (node (node (node (lf 113810124955787) (lf 9298077826646756917264) (lf 113810124955787) (lf 113810124955787)) (node (lf 8389107741) (lf 9372026952319524274228) (lf 8389107741) (lf 8389107741)) (node (lf 67626206978075) (lf 945866983227408458) (lf 67626206978075) (lf 67626206978075)) (node (lf 8389566557) (lf 9224281861844227407922) (lf 8389566557) (lf 8389566557))) (node (node (lf 50029859676187) (lf 9371720694350722990108) (lf 50029859676187) (lf 50029859676187)) (node (lf 117111478853765) (lf 9298239989218691383372) (lf 117111478853765) (lf 117111478853765)) (node (lf 1777873) (lf 1108000964973576200) (lf 1777873) (lf 1777873)) (lf 3277083)) (node (node (lf 1384489) (lf 7379535385880762466334) (lf 1384489) (lf 1384489)) (node (lf 114912724082885) (lf 725160913262510092) (lf 114912724082885) (lf 114912724082885)) (node (lf 69826572574767) (lf 909808493555646484) (lf 69826572574767) (lf 69826572574767)) (lf 3293523)) (node (node (lf 134702859460757) (lf 9371783753541599313964) (lf 134702859460757) (lf 134702859460757)) (node (lf 1089988771796639938) (lf 891801247240732698) (lf 1089988771796639938) (lf 1089988771796639938)) (node (lf 9150688575524852891828) (lf 909835981346619428) (lf 9150688575524852891828) (lf 9150688575524852891828)) (lf 3506559))))) (node (node (node (node (node (lf 1597579) (lf 878301993364799516) (lf 1597579) (lf 1597579)) (node (lf 1098981675319574676) (lf 9150503889449974857772) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 46734814781461) (lf 1157555956453589018) (lf 46734814781461) (lf 46734814781461)) (node (lf 69827109511223) (lf 1044946171204288548) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 927837190414786698) (lf 9372080975723843518480) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 12685058221) (lf 9371846809433940754486) (lf 12685058221) (lf 12685058221)) (node (lf 67626072694859) (lf 1157559258209747018) (lf 67626072694859) (lf 67626072694859)) (node (lf 140754468896956) (lf 7748524331441874059332) (lf 140754468896956) (lf 140754468896956))) (node (node (lf 87421711769739) (lf 6862999529118679597084) (lf 87421711769739) (lf 87421711769739)) (node (lf 125908377182341) (lf 9150539936938691559502) (lf 125908377182341) (lf 125908377182341)) (node (lf 1153043564894748832) (lf 84671790792716) (lf 1153043564894748832) (lf 1153043564894748832)) (lf 3473693)) (node (node (lf 15637881001) (lf 8043618172535514284062) (lf 15637881001) (lf 15637881001)) (node (lf 114362968260748) (lf 17248124940) (lf 114362968260748) (lf 114362968260748)) (node (lf 13503521126143666798638) (lf 115458653700116) (lf 13503521126143666798638) (lf 13503521126143666798638)) (lf 3359063))) (node (node (node (lf 40134926082057) (lf 1135014320964337722) (lf 40134926082057) (lf 40134926082057)) (node (lf 2023607) (lf 9298276000423524368428) (lf 2023607) (lf 2023607)) (node (lf 1098997070630109332) (lf 137449758998564) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 1144050111280234678) (lf 115461874925636) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 936836693155233932) (lf 7379508360984463310872) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 12819325103) (lf 8043699252721969889338) (lf 12819325103) (lf 12819325103)) (node (lf 1126021967331868826) (lf 1157562559563251828) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 9445881521099734106334) (lf 9224317901636362715206) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 85837127663781805736280076) (lf 7822257242551085383708) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 57729259987013) (lf 9372081014206750490710) (lf 57729259987013) (lf 57729259987013)) (node (lf 62129453998121) (lf 7453151216593801478158) (lf 62129453998121) (lf 62129453998121)) (lf 3195187)) (node (node (lf 131403519221903) (lf 9372026940224896368670) (lf 131403519221903) (lf 131403519221903)) (node (lf 122609439695047) (lf 725164211931660302) (lf 122609439695047) (lf 122609439695047)) (node (lf 1974385) (lf 10335059994) (lf 1974385) (lf 1974385)) (lf 3178857))) (node (node (node (lf 95118293049483) (lf 7822122127965194256400) (lf 95118293049483) (lf 95118293049483)) (node (lf 16711622825) (lf 9372080992216517935150) (lf 16711622825) (lf 16711622825)) (node (lf 14967038151) (lf 17248993398) (lf 14967038151) (lf 14967038151)) (node (lf 69827377979451) (lf 134153975529546) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 117110136316053) (lf 9372026936926361485336) (lf 117110136316053) (lf 117110136316053)) (node (lf 1564857) (lf 9298239979323086733370) (lf 1564857) (lf 1564857)) (node (lf 6376087583) (lf 801725399422943240) (lf 6376087583) (lf 6376087583)) (lf 3285391)) (node (node (lf 10551960982613844549658) (lf 9298113862040845713436) (lf 10551960982613844549658) (lf 10551960982613844549658)) (node (lf 1044953874766045382) (lf 88520081375240) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 1117020815994978472) (lf 135249460641806) (lf 1117020815994978472) (lf 1117020815994978472)) (lf 3473729)) (node (node (lf 16174686383) (lf 9298077839840896450600) (lf 16174686383) (lf 16174686383)) (node (lf 7583965261) (lf 10805739540) (lf 7583965261) (lf 7583965261)) (node (lf 16846315731) (lf 135250265948186) (lf 16846315731) (lf 16846315731)) (lf 3211639))) (node (node (node (lf 1171471) (lf 9297969740255699828752) (lf 1171471) (lf 1171471)) (node (lf 1126003273486450842) (lf 9298077846437966217268) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 14564384969) (lf 1157559257807093828) (lf 14564384969) (lf 14564384969)) (node (lf 9372081034555501134042) (lf 137455329034356) (lf 9372081034555501134042) (lf 9372081034555501134042))) (node (node (lf 14362787992) (lf 9297870667660967264284) (lf 14362787992) (lf 14362787992)) (node (lf 1728707) (lf 8855365009061525962828) (lf 1728707) (lf 1728707)) (node (lf 17114587295) (lf 882803388063301640) (lf 17114587295) (lf 17114587295)) (lf 3490065)) (node (node (lf 29140078370853) (lf 9371720695450234617886) (lf 29140078370853) (lf 29140078370853)) (node (lf 8634004080183119200394) (lf 141301337702408) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 7181279277) (lf 9224443971639603740686) (lf 7181279277) (lf 7181279277)) (lf 3195211)) (node (node (lf 1482805) (lf 7822230229749414133804) (lf 1482805) (lf 1482805)) (node (lf 1728595) (lf 1098966829697499156) (lf 1728595) (lf 1728595)) (node (lf 139104933028053) (lf 11945787428) (lf 139104933028053) (lf 139104933028053)) (lf 3391869)))) (node (node (node (node (lf 13221666949) (lf 981891931754414110) (lf 13221666949) (lf 13221666949)) (node (lf 11437512784544570728498) (lf 9298086849239174463532) (lf 11437512784544570728498) (lf 11437512784544570728498)) (node (lf 102762974726248130400632852) (lf 1318948) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1684415537923153974) (lf 1126030756914511908) (lf 1684415537923153974) (lf 1684415537923153974))) (node (node (lf 26939175854093) (lf 7379400274593406222360) (lf 26939175854093) (lf 26939175854093)) (node (lf 16980091037) (lf 9150539923744552026166) (lf 16980091037) (lf 16980091037)) (node (lf 104576584825608357357961242) (lf 1098993765584617505) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 69827243663455) (lf 8560199085085080240196) (lf 69827243663455) (lf 69827243663455))) (node (node (lf 120409073885339) (lf 7896017197248293535772) (lf 120409073885339) (lf 120409073885339)) (node (lf 8412670170696942895236) (lf 9150666037728258162766) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1876163) (lf 107761535320076) (lf 1876163) (lf 1876163)) (lf 3440927)) (node (node (lf 3020201997) (lf 9371783745845017919518) (lf 3020201997) (lf 3020201997)) (node (lf 61028331806795) (lf 909815644810723340) (lf 61028331806795) (lf 61028331806795)) (node (lf 132507192090799) (lf 135249863294996) (lf 132507192090799) (lf 132507192090799)) (lf 3408225))) (node (node (node (lf 10403045515) (lf 1117009268907638868) (lf 10403045515) (lf 10403045515)) (node (lf 3825639449) (lf 7600896323561772761134) (lf 3825639449) (lf 3825639449)) (node (lf 65426781003847) (lf 13154656324) (lf 65426781003847) (lf 65426781003847)) (node (lf 66528440393785) (lf 135253084520516) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 1220629) (lf 7379517368183718068248) (lf 1220629) (lf 1220629)) (node (lf 17114325175) (lf 8855364999165921312826) (lf 17114325175) (lf 17114325175)) (node (lf 6241869901) (lf 9529573384) (lf 6241869901) (lf 6241869901)) (node (lf 9445881518900173848766) (lf 9224471024023693590598) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 103914386186381) (lf 9150422815860589019164) (lf 103914386186381) (lf 103914386186381)) (node (lf 99135754527527676485877828) (lf 9372081016405773746266) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1621357445551554600) (lf 84671925010446) (lf 1621357445551554600) (lf 1621357445551554600)) (lf 3375413)) (node (node (lf 1071961176731410574) (lf 7822194198753371848744) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 131405532717199) (lf 17248141326) (lf 131405532717199) (lf 131405532717199)) (node (lf 111225898279995991730552880) (lf 1044919782924910618) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (lf 3244397))) (node (node (node (lf 95117487743109) (lf 6862900443329807499280) (lf 95117487743109) (lf 95117487743109)) (node (lf 67624193450011) (lf 9371765743541136310324) (lf 67624193450011) (lf 67624193450011)) (node (lf 1777753) (lf 1157552659529269298) (lf 1777753) (lf 1777753)) (node (lf 13946297033705294348346) (lf 130855977467986) (lf 13946297033705294348346) (lf 13946297033705294348346))) (node (node (lf 117110136283269) (lf 6420178592157042720796) (lf 117110136283269) (lf 117110136283269)) (node (lf 1548465) (lf 8855355999663247949896) (lf 1548465) (lf 1548465)) (node (lf 8523604047) (lf 130849265975304) (lf 8523604047) (lf 8523604047)) (lf 3449251)) (node (node (lf 14966579355) (lf 9150566931048665137180) (lf 14966579355) (lf 14966579355)) (node (lf 1486246156383649867) (lf 88520618311688) (lf 1486246156383649867) (lf 1486246156383649867)) (node (lf 1007723) (lf 9224173755661961019406) (lf 1007723) (lf 1007723)) (lf 3178821)) (node (node (lf 1466419) (lf 8855419032465845207080) (lf 1466419) (lf 1466419)) (node (lf 7583965201) (lf 882794047583322132) (lf 7583965201) (lf 7583965201)) (node (lf 2007157) (lf 7453367395972985421850) (lf 2007157) (lf 2007157)) (lf 3408249))) (node (node (node (lf 43432789811215) (lf 7527172381168909221904) (lf 43432789811215) (lf 43432789811215)) (node (lf 4094124077) (lf 8855392017465150701620) (lf 4094124077) (lf 4094124077)) (node (lf 16711885013) (lf 1044943976006484038) (lf 16711885013) (lf 16711885013)) (node (lf 9298289549712696230074) (lf 9076680887656518287410) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 10330573028833030774792) (lf 8043537106642709839900) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 178125984563269) (lf 9150539935839179931724) (lf 178125984563269) (lf 178125984563269)) (node (lf 1056857) (lf 1107983372787269640) (lf 1056857) (lf 1056857)) (lf 3375385)) (node (node (lf 160532187643941) (lf 7379508364282998194206) (lf 160532187643941) (lf 160532187643941)) (node (lf 5167996997) (lf 134151224066056) (lf 5167996997) (lf 5167996997)) (node (lf 8389238829) (lf 693635708891643924) (lf 8389238829) (lf 8389238829)) (lf 3342667)) (node (node (lf 64324987297813) (lf 7527109346167288709164) (lf 64324987297813) (lf 64324987297813)) (node (lf 185823505580115) (lf 1125988427461771284) (lf 185823505580115) (lf 185823505580115)) (node (lf 139104664461525) (lf 14093533220) (lf 139104664461525) (lf 139104664461525)) (lf 3506557)))) (node (node (node (node (lf 581647) (lf 954870335466537012) (lf 581647) (lf 581647)) (node (lf 1515703) (lf 9371900847131911159852) (lf 1515703) (lf 1515703)) (node (lf 117112149942421) (lf 141300800765988) (lf 117112149942421) (lf 117112149942421)) (node (lf 140204444672183) (lf 115460666966066) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 82208726765350394861289480) (lf 6641539518842936737816) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 4228341791) (lf 9372026953419035902006) (lf 4228341791) (lf 4228341791)) (node (lf 138003676356811) (lf 1157559260223012968) (lf 138003676356811) (lf 138003676356811)) (node (lf 115457138711704186634747998) (lf 9224281871739832057924) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 981886983952629915) (lf 6863008536317934354460) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 5839118407) (lf 9372081009808703979598) (lf 5839118407) (lf 5839118407)) (node (lf 133056612303042) (lf 127552744914956) (lf 133056612303042) (lf 133056612303042)) (lf 3195173)) (node (node (lf 12617883788) (lf 9298077834343338311710) (lf 12617883788) (lf 12617883788)) (node (lf 52232104534031) (lf 1044923633632083980) (lf 52232104534031) (lf 52232104534031)) (node (lf 140203773485263) (lf 7305793440084505690132) (lf 140203773485263) (lf 140203773485263)) (lf 3514795))) (node (node (node (lf 1155085) (lf 1135043458626453624) (lf 1155085) (lf 1155085)) (node (lf 8120639513) (lf 9371783754641110941742) (lf 8120639513) (lf 8120639513)) (node (lf 14564384967) (lf 17248632906) (lf 14564384967) (lf 14564384967)) (node (lf 136905775554793) (lf 127556637229126) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 46732801187861) (lf 8043618169236979400728) (lf 46732801187861) (lf 46732801187861)) (node (lf 516157) (lf 8855392020763685584954) (lf 516157) (lf 516157)) (node (lf 8389369941) (lf 81366276538376) (lf 8389369941) (lf 8389369941)) (node (lf 1056889) (lf 9224416987425234813010) (lf 1056889) (lf 1056889))) (node (node (lf 846764701413228692) (lf 8043681221830785957916) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 119310502125765) (lf 9372081032898448162936) (lf 119310502125765) (lf 119310502125765)) (node (lf 128108474212521) (lf 97866064740366) (lf 128108474212521) (lf 128108474212521)) (lf 3506487)) (node (node (lf 3288703017) (lf 7379535391378320605224) (lf 3288703017) (lf 3288703017)) (node (lf 8781650092566125297862) (lf 1157552657113350158) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1153054011328954544) (lf 97866870046746) (lf 1153054011328954544) (lf 1153054011328954544)) (lf 3457393))) (node (node (node (lf 112710479093893) (lf 8855193839290336739344) (lf 112710479093893) (lf 112710479093893)) (node (lf 138001394393243) (lf 9297996781644673400884) (lf 138001394393243) (lf 138001394393243)) (node (lf 5973401625) (lf 1157536168062566468) (lf 5973401625) (lf 5973401625)) (node (lf 140204713140443) (lf 130857453863016) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 954862087250813060) (lf 7379409283991684235292) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 2105529) (lf 9298086864632337252424) (lf 2105529) (lf 2105529)) (node (lf 14967070927) (lf 13288128520) (lf 14967070927) (lf 14967070927)) (lf 3358983)) (node (node (lf 270367) (lf 9298239962830412316700) (lf 270367) (lf 270367)) (node (lf 113813212455051) (lf 1318920) (lf 113813212455051) (lf 113813212455051)) (node (lf 8255266891) (lf 9002893891570336563214) (lf 8255266891) (lf 8255266891)) (lf 3293509)) (node (node (lf 168229171789875) (lf 9372026945722454507560) (lf 168229171789875) (lf 168229171789875)) (node (lf 14027448465) (lf 1157536164841340948) (lf 14027448465) (lf 14027448465)) (node (lf 68727329169461) (lf 7453376403172240179226) (lf 68727329169461) (lf 68727329169461)) (lf 3506553))) (node (node (node (lf 113810124972175) (lf 9298059812248247402512) (lf 113810124972175) (lf 113810124972175)) (node (lf 8389107765) (lf 8855419039062914973748) (lf 8389107765) (lf 8389107765)) (node (lf 16711884953) (lf 1157559257941311558) (lf 16711884953) (lf 16711884953)) (node (lf 68727732084797) (lf 9002902918560800620594) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 972878685320454292) (lf 8043555121041219354652) (lf 972878685320454292) (lf 972878685320454292)) (node (lf 125907840344261) (lf 8855419052257054507084) (lf 125907840344261) (lf 125907840344261)) (node (lf 1827025) (lf 1126007667169984520) (lf 1827025) (lf 1827025)) (lf 3490073)) (node (node (lf 1425576) (lf 6863008537417445982238) (lf 1425576) (lf 1425576)) (node (lf 6241755205) (lf 141304022384648) (lf 6241755205) (lf 6241755205)) (node (lf 1639378441197944876) (lf 9076491719979493965844) (lf 1639378441197944876) (lf 1639378441197944876)) (lf 3195219)) (node (node (lf 134702591025331) (lf 8855274919476792344620) (lf 134702591025331) (lf 134702591025331)) (node (lf 133605361377491) (lf 17248239642) (lf 133605361377491) (lf 133605361377491)) (node (lf 9298276040563618513108) (lf 16778215460) (lf 9298276040563618513108) (lf 9298276040563618513108)) (lf 3408255)))) (node (node (node (node (lf 2751668233) (lf 1135014320695902262) (lf 2751668233) (lf 2751668233)) (node (lf 16577388723) (lf 9371927868729675431980) (lf 16577388723) (lf 16577388723)) (node (lf 134704738771093) (lf 141303216980004) (lf 134704738771093) (lf 134704738771093)) (node (lf 1144050661371822294) (lf 135251876560946) (lf 1144050661371822294) (lf 1144050661371822294))) (node (node (lf 82209907429036952849055752) (lf 7379454317788934766616) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 4228243487) (lf 7527172404258653405242) (lf 4228243487) (lf 4228243487)) (node (lf 138003407855771) (lf 1157559260625666158) (lf 138003407855771) (lf 138003407855771)) (node (lf 115457138711701987074490430) (lf 7748542346939895201862) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 15944730714125) (lf 9371765730346996776988) (lf 15944730714125) (lf 15944730714125)) (node (lf 113263121064130) (lf 9372081013107238862932) (lf 113263121064130) (lf 113263121064130)) (node (lf 134155989721284) (lf 9076599801972504543244) (lf 134155989721284) (lf 134155989721284)) (lf 3424553)) (node (node (lf 11142328850567662002190) (lf 8855419026968287068190) (lf 11142328850567662002190) (lf 11142328850567662002190)) (node (lf 114912858300615) (lf 1157560353560641548) (lf 114912858300615) (lf 114912858300615)) (node (lf 1144046262788374702) (lf 9224317874148572020756) (lf 1144046262788374702) (lf 1144046262788374702)) (lf 3228003))) (node (node (node (lf 42334217805837) (lf 5829873768000938803216) (lf 42334217805837) (lf 42334217805837)) (node (lf 16711622839) (lf 9298140893534214635566) (lf 16711622839) (lf 16711622839)) (node (lf 135804116164807) (lf 17248878696) (lf 135804116164807) (lf 135804116164807)) (node (lf 9445854497302006923448) (lf 137452242026566) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 99516339658901) (lf 8043681219631762702360) (lf 99516339658901) (lf 99516339658901)) (node (lf 499769) (lf 8855419042361449857082) (lf 499769) (lf 499769)) (node (lf 8389369885) (lf 1098959680723648520) (lf 8389369885) (lf 8389369885)) (node (lf 2105593) (lf 9076897093423981297774) (lf 2105593) (lf 2105593))) (node (node (lf 34636696870927) (lf 8855355975473992138780) (lf 34636696870927) (lf 34636696870927)) (node (lf 128107132035269) (lf 141300800765985) (lf 128107132035269) (lf 128107132035269)) (node (lf 136904835670185) (lf 115458251046926) (lf 136904835670185) (lf 136904835670185)) (lf 3350935)) (node (node (lf 7583703057) (lf 7600959370658021179432) (lf 7583703057) (lf 7583703057)) (node (lf 5436465225) (lf 1107974028549603342) (lf 5436465225) (lf 5436465225)) (node (lf 16443662515) (lf 115459056353306) (lf 16443662515) (lf 16443662515)) (lf 3178869))) (node (node (node (lf 7527046280383705464964) (lf 7379508356586416799760) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 855787295844221082) (lf 9298059832039456702516) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 8120901705) (lf 1157552660737228868) (lf 8120901705) (lf 8120901705)) (node (lf 140204578857179) (lf 134156391448686) (lf 140204578857179) (lf 140204578857179))) (node (node (lf 14429905049) (lf 7895918118056491204636) (lf 14429905049) (lf 14429905049)) (node (lf 9445588753034933305504) (lf 9298239987019668127816) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 17114587351) (lf 15972810760) (lf 17114587351) (lf 17114587351)) (lf 3375377)) (node (node (lf 1319071) (lf 8043537107742221467678) (lf 1319071) (lf 1319071)) (node (lf 129207314800843) (lf 141300398063624) (lf 129207314800843) (lf 129207314800843)) (node (lf 137454927306954) (lf 8781559984283183562766) (lf 137454927306954) (lf 137454927306954)) (lf 3424585)) (node (node (lf 1089973376620331187) (lf 8855220876281263800364) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 16174948553) (lf 1157552657516003348) (lf 16174948553) (lf 16174948553)) (node (lf 1675407238955171892) (lf 9076743924857162055706) (lf 1675407238955171892) (lf 1675407238955171892)) (lf 3244411))) (node (node (node (lf 113811198697611) (lf 9150539902853831098384) (lf 113811198697611) (lf 113811198697611)) (node (lf 12685107381) (lf 9298276004821570879540) (lf 12685107381) (lf 12685107381)) (node (lf 52232909905995) (lf 1157540566511796298) (lf 52232909905995) (lf 52232909905995)) (node (lf 8389566525) (lf 9224317890641246437426) (lf 8389566525) (lf 8389566525))) (node (node (lf 50031738724379) (lf 6715398554930970476572) (lf 50031738724379) (lf 50031738724379)) (node (lf 125907571875973) (lf 9372026965513663807564) (lf 125907571875973) (lf 125907571875973)) (node (lf 2105561) (lf 78074720927756) (lf 2105561) (lf 2105561)) (lf 3293467)) (node (node (lf 57727649128485) (lf 7527109338470707314718) (lf 57727649128485) (lf 57727649128485)) (node (lf 114912724082829) (lf 1157506477490077708) (lf 114912724082829) (lf 114912724082829)) (node (lf 62129856700463) (lf 97866467393556) (lf 62129856700463) (lf 62129856700463)) (lf 3342675)) (node (node (lf 846777897163571348) (lf 7527172396562072010796) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 1089990970819895490) (lf 1157533966220705818) (lf 1089990970819895490) (lf 1089990970819895490)) (node (lf 9298262528114529304756) (lf 945864778902454308) (lf 9298262528114529304756) (lf 9298262528114529304756)) (lf 3539327))))) (node (node (node (node (node (lf 13020250244) (lf 878304192388087836) (lf 13020250244) (lf 13020250244)) (node (lf 1098981675520925844) (lf 9298077842039919706156) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 64327135158293) (lf 1098966830100152346) (lf 64327135158293) (lf 64327135158293)) (node (lf 66528440148023) (lf 1071967769371164708) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 927837191354318991) (lf 5829873772398985314328) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 12685058205) (lf 8855355989767643299894) (lf 12685058205) (lf 12685058205)) (node (lf 50033349713947) (lf 1157560357721391178) (lf 50033349713947) (lf 50033349713947)) (node (lf 2089087) (lf 9002902928456405270596) (lf 2089087) (lf 2089087))) (node (node (lf 102815008792731) (lf 7379508363183486566428) (lf 102815008792731) (lf 102815008792731)) (node (lf 8412670172896167502018) (lf 9298113889528636407886) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 2900074) (lf 9395535884) (lf 2900074) (lf 2900074)) (lf 3490077)) (node (node (lf 127555698294953) (lf 8855274911780210950174) (lf 127555698294953) (lf 127555698294953)) (node (lf 112713499443340) (lf 801729253753634828) (lf 112713499443340) (lf 112713499443340)) (node (lf 13503584176538449985582) (lf 127553281785876) (lf 13503584176538449985582) (lf 13503584176538449985582)) (lf 3539291))) (node (node (node (lf 9597722763) (lf 954873085252239432) (lf 9597722763) (lf 9597722763)) (node (lf 3825655861) (lf 9372062976718496792620) (lf 3825655861) (lf 3825655861)) (node (lf 1098995421161226388) (lf 141304022384676) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 2039929) (lf 127556503011396) (lf 2039929) (lf 2039929))) (node (node (lf 7674638256168252850316) (lf 8043591147639215128600) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 17114325179) (lf 8855355991966666555450) (lf 17114325179) (lf 17114325179)) (node (lf 1126021967331803290) (lf 1126035157578367094) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 9445881521099734106302) (lf 9076843028238220197958) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 85837127663781805736230924) (lf 7896044218846057807900) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 40136939708425) (lf 9150666044325327929434) (lf 40136939708425) (lf 40136939708425)) (node (lf 66527500509225) (lf 7748299121773691174926) (lf 66527500509225) (lf 66527500509225)) (lf 3277107)) (node (node (lf 12819226767) (lf 9372080983420424912926) (lf 12819226767) (lf 12819226767)) (node (lf 131405532717255) (lf 1157509776159227918) (lf 131405532717255) (lf 131405532717255)) (node (lf 7584211049) (lf 891797393312612378) (lf 7584211049) (lf 7584211049)) (lf 3211625))) (node (node (node (lf 112710479093899) (lf 8043483056850111528976) (lf 112710479093899) (lf 112710479093899)) (node (lf 16711622809) (lf 7822239241346715402292) (lf 16711622809) (lf 16711622809)) (node (lf 16577716439) (lf 17249026170) (lf 16577716439) (lf 16577716439)) (node (lf 68727731871803) (lf 135253487173706) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 99516339626117) (lf 9372080980121890029592) (lf 99516339626117) (lf 99516339626117)) (node (lf 1564833) (lf 9372026955618059157562) (lf 1564833) (lf 1564833)) (node (lf 6376054863) (lf 1107970178647539720) (lf 6376054863) (lf 6376054863)) (lf 3318163)) (node (node (lf 86441664369572614550798350) (lf 8043744272225569259548) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 1044953874766045380) (lf 141296639508488) (lf 1044953874766045380) (lf 1044953874766045380)) (node (lf 1117024664621220008) (lf 137448483930126) (lf 1117024664621220008) (lf 1117024664621220008)) (lf 3506497)) (node (node (lf 16174686381) (lf 8855364989270316662824) (lf 16174686381) (lf 16174686381)) (node (lf 5436448785) (lf 17248190484) (lf 5436448785) (lf 5436448785)) (node (lf 16846315699) (lf 137449289236506) (lf 16846315699) (lf 16846315699)) (lf 3252619))) (node (node (node (lf 2080514063) (lf 9371765723749927010320) (lf 2080514063) (lf 2080514063)) (node (lf 1126004372998078618) (lf 7822347327737772490804) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 16711885015) (lf 1157560357318737988) (lf 16711885015) (lf 16711885015)) (node (lf 9372081034555501134010) (lf 137455463252086) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 117659959279768) (lf 9371657643955939688476) (lf 117659959279768) (lf 117659959279768)) (node (lf 1613893) (lf 9298086866831360507980) (lf 1613893) (lf 1613893)) (node (lf 778329) (lf 945853783786012680) (lf 778329) (lf 778329)) (lf 3522833)) (node (node (lf 1315079681447624741) (lf 6862972508620426952734) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 8634058123378647646346) (lf 127554154201096) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 8389533773) (lf 9076897040647423164430) (lf 8389533773) (lf 8389533773)) (lf 3244363)) (node (node (lf 29140480991253) (lf 9297969755648862617644) (lf 29140480991253) (lf 29140480991253)) (node (lf 50033618231379) (lf 1157559254585868308) (lf 50033618231379) (lf 50033618231379)) (node (lf 139104933028021) (lf 13153894436) (lf 139104933028021) (lf 139104933028021)) (lf 3416479)))) (node (node (node (node (lf 107762072780933) (lf 878300894926897196) (lf 107762072780933) (lf 107762072780933)) (node (lf 1396180759832100919) (lf 9371873825534146887724) (lf 1396180759832100919) (lf 1396180759832100919)) (node (lf 102762974726248130400518164) (lf 2105380) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 1684412239320891446) (lf 107764085456946) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 44531361898509) (lf 8043483061248158040088) (lf 44531361898509) (lf 44531361898509)) (node (lf 9298010295745849426076) (lf 9298113876334496874550) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 122610245066955) (lf 1157559258746617938) (lf 122610245066955) (lf 122610245066955)) (node (lf 69827243663423) (lf 8781560013969997512772) (lf 69827243663423) (lf 69827243663423))) (node (node (lf 120407194820747) (lf 8043591149838238384156) (lf 120407194820747) (lf 120407194820747)) (node (lf 8412670172895966150788) (lf 9298239990318203011150) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1990891) (lf 108861046964236) (lf 1990891) (lf 1990891)) (lf 3490079)) (node (node (lf 12617908397) (lf 8043681222930297585694) (lf 12617908397) (lf 12617908397)) (node (lf 61028197556295) (lf 1157536164304470028) (lf 61028197556295) (lf 61028197556295)) (node (lf 140203907735759) (lf 137448886583316) (lf 140203907735759) (lf 140203907735759)) (lf 3440993))) (node (node (node (lf 13624270987) (lf 1135023667417153620) (lf 13624270987) (lf 13624270987)) (node (lf 8120639541) (lf 8043618181331607306286) (lf 8120639541) (lf 8120639541)) (node (lf 12617996333166656897094) (lf 17248583748) (lf 12617996333166656897094) (lf 12617996333166656897094)) (node (lf 113643749955258445950812216) (lf 137452107808836) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 29139004497941) (lf 9297978751853001097240) (lf 29139004497941) (lf 29139004497941)) (node (lf 12819226783) (lf 9298086856935755857978) (lf 12819226783) (lf 12819226783)) (node (lf 8389369947) (lf 909805195020582920) (lf 8389369947) (lf 8389369947)) (node (lf 2105473) (lf 8781596046065551425610) (lf 2105473) (lf 2105473))) (node (node (lf 103914386137229) (lf 9297996768450533867548) (lf 103914386137229) (lf 103914386137229)) (node (lf 99135754527527676485877768) (lf 9298276037806919712880) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1621361843598065704) (lf 7231817309306648477710) (lf 1621361843598065704) (lf 1621361843598065704)) (lf 3424565)) (node (node (lf 3288719405) (lf 8855211866882985787432) (lf 3288719405) (lf 3288719405)) (node (lf 131406606491847) (lf 801729253887852558) (lf 131406606491847) (lf 131406606491847)) (node (lf 132507191877809) (lf 1098962979258662938) (lf 132507191877809) (lf 132507191877809)) (lf 3211631))) (node (node (node (lf 112709673787525) (lf 7379409277394614468624) (lf 112709673787525) (lf 112709673787525)) (node (lf 67623924949019) (lf 7822257255745224917044) (lf 67623924949019) (lf 67623924949019)) (node (lf 5973401685) (lf 1157559256599134258) (lf 5973401685) (lf 5973401685)) (node (lf 13946306040904549089338) (lf 134154512400466) (lf 13946306040904549089338) (lf 13946306040904549089338))) (node (node (lf 810733705035423876) (lf 6641539521041959993372) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 1548449) (lf 9298077857433082495048) (lf 1548449) (lf 1548449)) (node (lf 6375989279) (lf 134148203511816) (lf 6375989279) (lf 6375989279)) (lf 3482023)) (node (node (lf 122606218076303) (lf 9298140883638609985564) (lf 122606218076303) (lf 122606218076303)) (node (lf 1486246157188956235) (lf 141297176444936) (lf 1486246157188956235) (lf 1486246157188956235)) (node (lf 876619) (lf 7453367389375915655182) (lf 876619) (lf 876619)) (lf 3195205)) (node (node (lf 32439284441139) (lf 9150566937645734903848) (lf 32439284441139) (lf 32439284441139)) (node (lf 14027448525) (lf 1157532866306408468) (lf 14027448525) (lf 14027448525)) (node (lf 68727597867093) (lf 7748515301152875118618) (lf 68727597867093) (lf 68727597867093)) (lf 3424633))) (node (node (node (lf 43433863553039) (lf 7822320286348798918672) (lf 43433863553039) (lf 43433863553039)) (node (lf 4094124061) (lf 9150539922645040398388) (lf 4094124061) (lf 4094124061)) (node (lf 14564368537) (lf 1157552660871446598) (lf 14564368537) (lf 14564368537)) (node (lf 9372076526007534436538) (lf 9224254840246463135794) (lf 9372076526007534436538) (lf 9372076526007534436538))) (node (node (lf 84628054252200188107194376) (lf 6862963500321660567580) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 178126521434181) (lf 9298113888429124780108) (lf 178126521434181) (lf 178126521434181)) (node (lf 729121) (lf 1125997771565187080) (lf 729121) (lf 729121)) (lf 3408153)) (node (node (lf 160532187676709) (lf 7822230222052832739358) (lf 160532187676709) (lf 160532187676709)) (node (lf 42336231399437) (lf 141303619682312) (lf 42336231399437) (lf 42336231399437)) (node (lf 1639378441600843852) (lf 84672327663636) (lf 1639378441600843852) (lf 1639378441600843852)) (lf 3391821)) (node (node (lf 93091568025198314593337364) (lf 7600896322462261133356) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 185823505596499) (lf 1157562553120800788) (lf 185823505596499) (lf 185823505596499)) (node (lf 139104664461493) (lf 15972810788) (lf 139104664461493) (lf 139104664461493)) (lf 3539325)))) (node (node (node (node (lf 144040720973832) (lf 1080971125033140276) (lf 144040720973832) (lf 144040720973832)) (node (lf 16577405111) (lf 8855419034664868462636) (lf 16577405111) (lf 16577405111)) (node (lf 134704470319253) (lf 141301337702436) (lf 134704470319253) (lf 134704470319253)) (node (lf 136905775308983) (lf 127555295051826) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 82209907356971112272592904) (lf 6862900447727854010392) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 8523341883) (lf 9298276005921082507318) (lf 8523341883) (lf 8523341883)) (node (lf 122610245001371) (lf 1157560359734657128) (lf 122610245001371) (lf 122610245001371)) (node (lf 115457138711704186634747966) (lf 9224317900536851087428) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 981886983818403978) (lf 8043600157037493141532) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 1468220762757857351) (lf 9150666041026793046100) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 16443580645) (lf 130851279847436) (lf 16443580645) (lf 16443580645)) (lf 3260709)) (node (node (lf 103365905588364) (lf 8043708244528061857822) (lf 103365905588364) (lf 103365905588364)) (node (lf 61028197556239) (lf 1157552656979132428) (lf 61028197556239) (lf 61028197556239)) (node (lf 140203773485231) (lf 7453367392674450538516) (lf 140203773485231) (lf 140203773485231)) (lf 3539297))) (node (node (node (lf 24740957921293) (lf 1144052856904466556) (lf 24740957921293) (lf 24740957921293)) (node (lf 12416639157) (lf 9298059828740921819182) (lf 12416639157) (lf 12416639157)) (node (lf 16577667287) (lf 14094180434) (lf 16577667287) (lf 16577667287)) (node (lf 136905775456473) (lf 130855172161606) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 1243039680132481045) (lf 8855274908481676066840) (lf 1243039680132481045) (lf 1243039680132481045)) (node (lf 516153) (lf 9150539925943575281722) (lf 516153) (lf 516153)) (node (lf 6241820701) (lf 9932275720) (lf 6241820701) (lf 6241820701)) (node (lf 1056881) (lf 9076870056433054236754) (lf 1056881) (lf 1056881))) (node (node (lf 846764701413228684) (lf 9150485866255372320796) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 128106595147973) (lf 88520216551438) (lf 128106595147973) (lf 128106595147973)) (node (lf 136905372803273) (lf 107761669537806) (lf 136905372803273) (lf 136905372803273)) (lf 3522871)) (node (node (lf 3288702993) (lf 8043618178033072422952) (lf 3288702993) (lf 3288702993)) (node (lf 8191291231262545068174) (lf 1157555955648282638) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16577896691) (lf 107762474844186) (lf 16577896691) (lf 16577896691)) (lf 3482023))) (node (node (node (lf 112711552835717) (lf 6862963493724590800912) (lf 112711552835717) (lf 112711552835717)) (node (lf 105015911276699) (lf 7822320306140008218676) (lf 105015911276699) (lf 105015911276699)) (node (lf 5973385289) (lf 945863679390810145) (lf 5973385289) (lf 5973385289)) (node (lf 139105067163867) (lf 134155988795496) (lf 139105067163867) (lf 139105067163867))) (node (node (lf 954862087519248516) (lf 7526983236581629083676) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 1450145) (lf 9150539933640156676168) (lf 1450145) (lf 1450145)) (node (lf 17114587355) (lf 13556596744) (lf 17114587355) (lf 17114587355)) (lf 3383707)) (node (node (lf 270365) (lf 9372026939125384740892) (lf 270365) (lf 270365)) (node (lf 129207314784459) (lf 2105352) (lf 129207314784459) (lf 129207314784459)) (node (lf 16846282987) (lf 9224254820455253835790) (lf 16846282987) (lf 16846282987)) (lf 3342661)) (node (node (lf 168229171806259) (lf 9298275998224501112872) (lf 168229171806259) (lf 168229171806259)) (node (lf 14027432137) (lf 945837291111456788) (lf 14027432137) (lf 14027432137)) (node (lf 1675407239156768852) (lf 7748524308352129875994) (lf 1675407239156768852) (lf 1675407239156768852)) (lf 3539321))) (node (node (node (lf 113811198713999) (lf 9371846788543219826704) (lf 113811198713999) (lf 113811198713999)) (node (lf 4094009373) (lf 9150666023434607001652) (lf 4094009373) (lf 4094009373)) (node (lf 1794139) (lf 1157560357452955718) (lf 1794139) (lf 1794139)) (node (lf 8389615709) (lf 9076689894855773044786) (lf 8389615709) (lf 8389615709))) (node (node (lf 1269787) (lf 8855211860285916020764) (lf 1269787) (lf 1269787)) (node (lf 112713432342661) (lf 9298140910026889052236) (lf 112713432342661) (lf 112713432342661)) (node (lf 2105567) (lf 1044943972181000200) (lf 2105567) (lf 2105567)) (lf 3522841)) (node (node (lf 1491112) (lf 8043600158137004769310) (lf 1491112) (lf 1491112)) (node (lf 5167947789) (lf 725157614727577612) (lf 5167947789) (lf 5167947789)) (node (lf 1957999) (lf 9932406804) (lf 1957999) (lf 1957999)) (lf 3227987)) (node (node (lf 134702859460787) (lf 9150422824656682041388) (lf 134702859460787) (lf 134702859460787)) (node (lf 8929206034056162730178) (lf 882794047985975322) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 9298276040563618513076) (lf 891810587452260388) (lf 9298276040563618513076) (lf 9298276040563618513076)) (lf 3441023)))) (node (node (node (node (lf 22541666230281) (lf 1144021519950659638) (lf 22541666230281) (lf 22541666230281)) (node (lf 16577388723) (lf 9150666019036560490540) (lf 16577388723) (lf 16577388723)) (node (lf 134704470204565) (lf 134151224066084) (lf 134704470204565) (lf 134704470204565)) (node (lf 1144050661371822262) (lf 137450899849266) (lf 1144050661371822262) (lf 1144050661371822262))) (node (node (lf 97316511015053) (lf 6862963498122637312024) (lf 97316511015053) (lf 97316511015053)) (node (lf 8523341871) (lf 8043681238323460374586) (lf 8523341871) (lf 8523341871)) (node (lf 138003407790235) (lf 1126030759531855982) (lf 138003407790235) (lf 138003407790235)) (node (lf 140204578889967) (lf 9002920943954426413126) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 51129237069845) (lf 7379535384781250838556) (lf 51129237069845) (lf 51129237069845)) (node (lf 117661167575234) (lf 8855419057754612645974) (lf 117661167575234) (lf 117661167575234)) (node (lf 1908841) (lf 81373390077966) (lf 1908841) (lf 1908841)) (lf 3359023)) (node (node (lf 1360147564766552078) (lf 9150566932148176764958) (lf 1360147564766552078) (lf 1360147564766552078)) (node (lf 114912858300559) (lf 1157562552583929868) (lf 114912858300559) (lf 114912858300559)) (node (lf 1080995317913600174) (lf 9076843000750429503508) (lf 1080995317913600174) (lf 1080995317913600174)) (lf 3260771))) (node (node (node (lf 1207006484530167821) (lf 6641530507245635469328) (lf 1207006484530167821) (lf 1207006484530167821)) (node (lf 12416622761) (lf 9298239972726016966702) (lf 12416622761) (lf 12416622761)) (node (lf 14430134471) (lf 15973228654) (lf 14430134471) (lf 14430134471)) (node (lf 9445854496202495295672) (lf 115462277578826) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 117108525703317) (lf 8855355973274968883224) (lf 117108525703317) (lf 117108525703317)) (node (lf 466993) (lf 9150566947541339553850) (lf 466993) (lf 466993)) (node (lf 6376087639) (lf 1107966880112607240) (lf 6376087639) (lf 6376087639)) (lf 2105585)) (node (node (lf 52228882915343) (lf 9298077833243826683932) (lf 52228882915343) (lf 52228882915343)) (node (lf 128107668906181) (lf 141302814277665) (lf 128107668906181) (lf 128107668906181)) (node (lf 1117024664621449416) (lf 127552879132686) (lf 1117024664621449416) (lf 1117024664621449416)) (lf 3375425)) (node (node (lf 11879702701) (lf 8043681228427855724584) (lf 11879702701) (lf 11879702701)) (node (lf 7583965263) (lf 1125988427059118094) (lf 7583965263) (lf 7583965263)) (node (lf 16846348531) (lf 127553684439066) (lf 16846348531) (lf 16846348531)) (lf 3277173))) (node (node (node (lf 7527046286980976582794) (lf 7822230214356251344912) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 1126004373065261234) (lf 7822338320538517733428) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 5973286937) (lf 1157555959272161348) (lf 5973286937) (lf 5973286937)) (node (lf 140204578791643) (lf 135255903092846) (lf 140204578791643) (lf 140204578791643))) (node (node (lf 14429905055) (lf 8043492070646436053020) (lf 14429905055) (lf 14429905055)) (node (lf 1614019) (lf 9372026963314640552008) (lf 1614019) (lf 1614019)) (node (lf 14967038111) (lf 16375513096) (lf 14967038111) (lf 14967038111)) (lf 3408145)) (node (node (lf 1319069) (lf 6862963501421172195358) (lf 1319069) (lf 1319069)) (node (lf 120410416439435) (lf 108862456250376) (lf 120410416439435) (lf 120410416439435)) (node (lf 8389533803) (lf 9224281842053018107918) (lf 8389533803) (lf 8389533803)) (lf 3457353)) (node (node (lf 133053122248883) (lf 9297942734051098345516) (lf 133053122248883) (lf 133053122248883)) (node (lf 14027399313) (lf 1071945231933227028) (lf 14027399313) (lf 14027399313)) (node (lf 139104664576213) (lf 9076843004048964386842) (lf 139104664576213) (lf 139104664576213)) (lf 3277179))) (node (node (node (lf 113811198828687) (lf 9298113855443775946768) (lf 113811198828687) (lf 113811198828687)) (node (lf 12685107373) (lf 9372080995515052818484) (lf 12685107373) (lf 12685107373)) (node (lf 52232909905947) (lf 1044946175029739594) (lf 52232909905947) (lf 52232909905947)) (node (lf 114852675792889672658288700) (lf 9076870038840868192306) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 50031738740763) (lf 6862972507520915324956) (lf 50031738740763) (lf 50031738740763)) (node (lf 125908377247941) (lf 9298276018015710412876) (lf 125908377247941) (lf 125908377247941)) (node (lf 1777825) (lf 7231763265011608305676) (lf 1777825) (lf 1777825)) (lf 3375389)) (node (node (lf 57727112224777) (lf 7600896314765679738910) (lf 57727112224777) (lf 57727112224777)) (node (lf 112713566560397) (lf 1157509776025010188) (lf 112713566560397) (lf 112713566560397)) (node (lf 69826438094895) (lf 107762072190996) (lf 69826438094895) (lf 69826438094895)) (lf 3391829)) (node (node (lf 1098981675520925874) (lf 7600977387255553949740) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 1089990970954113218) (lf 1157536165243994138) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 9298276040562678857908) (lf 1071965570347876388) (lf 9298276040562678857908) (lf 9298276040562678857908)) (lf 878304192119652376))))))
set_option maxRecDepth 524288 in
private def p27615 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x146c2ff85f5061e16f400681fc9f8f10fc07246df8d72207c35f86bd0a0213f47e386df05e60e041c483470056150428b84291367002400346df8d721afc54a86bd15323f1c4d9852304661b7c35d8a9b103e1abc28084fd05b60b5454885cf08b212d431987cd0d961dfc2b489e91f86219c00f88b101ea02b420782e71fb13f6e01580069f8f1ae435f8a950d762a6c40f85010ad227a47e38fd987020e240158fd780ae001a4bcc6bb0d722a6c13d84bd0d7e2a541e681bd02b61af454c86af05b618cc3e687cf0d961b3438086e10f1e049404c84f101ee04fc0328f9f12f13f1e35c86bf152a1aec54d856913d23f5c35e8a990d5e13f416d82d505a20b9c1798a910b9e116425a8fd30a3e18cc3e686cb0efe103c05680f5116202c47e34fd385b20b540c346df8d721af454c86bf152a0b6416a86df0a3e148c0c389b29fa304dc7e7c031000d3f2e37086cd0de203b236fc6b90d7a2a6435f8a950d762a6c28085690ace27a45458fd71fa63f3c1c4803500a20164433891d02b606f425e827b1f921b7c3658701024a049c7e584611fa222c27ebc6b90d7e2a5435d8a9b0ace2a2c2b489e90d7a2a6440f84fd05b60b6416a82d1046a08bc4588a4d01ea03040cb8fd58092001a7e9c6b90d7a2a6454884590d762a6c2e786bf152a159c545856913d21abc16c82d10c661f3c36686e11f86219c0de81971f9300d4028886702b63f227e8c6b90d7e2a5435d8a9b103e140427e82db05aa03d406185690ace001c4f48a8b00920e227e7c6b90d7e2a5435d8a9b05e63f362b38a8a9f9703dc35c86bd15321afc54a86bb15361abc28084fd05b60b440568429026a173448e8633023a1f3c2b485670d9a27a454586e10712014443381bd1f930f3404e4fc7923a016409c4fc5846a3f123f2c7e70fc93f1607a88b09f87140416d82d900a202aa7e0c5cf08b212d43198fbf881a3df43e64fbd8d7a1afc2a046c18a0e1b043cc4fbb85d63ee63ab877902dd1d5638c871b8f121d52364cc1918ba05a438d86c905e11bde36986f69f6f0bb43a6c5070e9a3ed63ec87989f671ae435f8a950d762a6c16c82d10ad2064c4f44fb18a16078a7d7c02d02313eb60a581129dbf0dbc76f4fab8a0213f400583469f5310fc7d04fa7805a001a7d2c1ed02dd042e08581369f473e8c138826d11f13e8e4778279125d3e8617083209f2b0f5c7ca4f7f9efe049a7c2c4f70d723e127cfc2c909ee05427cec02900b93e6e27886990fe21e2a7ccc15f05020a8c16e4f979f1a128a0dfc1bf03253e5617983428b6b1afc1ee85b497132e245c582dc9f271afc2da4f918e820b027c7c5a70b093e261e88f890a093e361fc83fb0b8a129a7c5c2df06193dee7bd82c09f130cd41db4f8785c2001a7c2c3b7077615642ce45138a26001a7c1c6d30f2d3e0636687ce9eff13c438087e70f193df63f3877e8f271b443c984f09ef71cfc3f8c7f30fe1382e70584871c113de608187770df31f1c37c4f779826304416e4f75849e383a7b9c51906193dc622c840e9edf107c0ff4c258a7a18fa5c0cb8317020b72397cc25184e0b720f8c12703e21c0c3e8872e9edb16fc28a4285850a07fa7b5cc2b18520b727b4c2a304b93d6616f8f58978f2f145e382dc9ecf171c28a4f658ece1dda7b1c6fd0fc31e243f047398fe61ce27b0c5570a290c6e170831a8d3b1ac434e4f5f8d6612f416081270e823d763f387009eb71adc2d682c10f6a1edc3a24f59882a0ff27abc7771eab1f1c3ee4f53800a0c823b8c7f30ee11b1e3bd85dd0d8e1f023d5c7d90f553d463cd850693bb1afc35d86b9162a15ec58749bb8d76277451c49b985b20b440058196936b1afc35e89bb136a14844dc4ed78b823b5a3adc7890eb53d3e1c58eee8d931b243ab4f4d8a0213dc24c83b71e9710fc0744f4986522dc27a3c5b90be92a4e35f86bd0a4a149c5494f1b8aae1dd635f86b90b351d663ac87db0ee91d9e3e387668e4f3c6c3934f458ad227a23cfc4031e491de6364871a8d8b141c3cf86c50ef20fb47a1cc43080630ba7a0cf1b0ef13cfe171800b06fe0c3a360c6c10e2605ba79ec2d905a200ac005837f031e018279dc3ed1e730bc479bcedd0ee53cd600680069e6704740804f31819a001a797c42b07dd3cb60ea8f1507d93cae3c4877a9e53174c7924f239e46141a793c5d51e4b141c1f68f238f3e3c863d987789e3f0cdc29f4f1d84ba199a78dc6c51e331e7c7744f1787de075c78ac77b0f121ca277bc5071dee075a789c00b000d3c461b88ee69e1f02cc5f34f0d823a02e2785c79f0a0d3c2677f8f0782de1c8c782c7d90e253c0e77f8f019dee141a77fc1e903a93bf62a78ee69df73b143b34ef98a0e075477bc79f1deb1ecc3934ef3804e0212778c36b1dcd3bbe770835093bf141c1c787a11dda0d424eec6bf0d76277c4ee4edf869e3b7c1764eed8f121daa775c79d1dd3152c2834ee79dc20d3a772c00b1da13b8e360874d05dd3b8636187669dbf1d8c76ec7d90e993b6e35e86b9087a187276cc2f307013b5e35e86b91dab110430e49df8d7e1aec2b5856d147d27764ef856713b93b4e08e803e9da3009c0034ecf8f363b363ed87588d871b0c765c79d0a0d1446288850f1d9310fc1ff4ec78ad615b45944ec58f8e1e72761c3ef18713b061c783509d7f140427e83190681) (q (ReplayFast.packedGroup 6 0x2ccc35e8b3109fa0b541688efb203640742de85cd0d721af435f8b310da2231411a84610d761abc27e82d905aa002c76781870a3e145c31985f51e1e1f3c21186cd0e863f1c7d9c6b90d7a1afc59886d1118a08d40ac86bb16661abc0ec8171158e29041388293058206c40d78881009a288a767c6d10d7e1af47d98ecf1f55406e80e85bd18de1b4435f86b910661af435d82d905aa17dc28b901b000d407663786d10d7e1ae435d8b3310661af459882d905aa0b440038009001607f453d85d120022a4428b901b9f56061c7d9500198422f9c0f38c4e98eb400463a501992ae12f4057901798a6219c07550158e860b02637c2db004e31ba7b7cf6f14113bee214820716363bec53d50138a3214fa808c6bf0d7214047c285a0a01f0564077809d201b1bc43e886e08e6f2c6c0658a7a8da300d480586bf0d721aec59988330d7a2cc428082db000e1b44013802900563d140568f9f12ae26940ab84bd18a61c0c36687810dfe1f8c5d380511fd203741c08b2305ce107c229840f16351bfe35d86b90d7e2ccc35e8b310b9e174458d80c514f51b4e3eb820f0da61cda368d00b006a1afc35c883305b60b441648007004e00a40158f451f3e255c4d28b110fc6014406e8b2309961b4407c8ac704360972368c6bb0d721afc599827b097a055c35782d10592049437f87070dae1b4438487ed028a19fc14a864104c62b1a3f1c6bb0d721afc599827b097a055c35784f705321f8c09286ff0e0e1b5c36887090fda051433f84c50c82129c59547e385321ae435e86bf166208ac35d8b3304f612f435784f705a20b2407d80f916562b1c253825d0c82073433f820b0fc62ff63f98730974f1aec35c86bf166609ec25e82db1f3e269435e8b310d5e13dc16882c918122eec07d80f9027a2cac56384a704ba19040e6867f0fc6086c36b80510e6208ac1054b118d721afc16d8f9f0d762ccc35e8b3109fa0b5416885cd0b9e174458d8a7b084a0804588821b01d12c4635c86bf05b63e7c4d2850109ee0fc421f8b2b076e03ec5888ba717fe0e445fe500b89fa0b6c16a800901e93d1635d86b90d7e2ccc02380451e8a2822804c6bf0d72140416d82d905a20e0c1ac802f00620d5459580a7026e3e7c588888112ae269403680fb174d401e280870118a600d41c450058faa400e3ca86f4a0032dbc1938c649fff00bc0034fcd8a4a3f327f0c6bf0d7206ac2ce4c5384f6049a364c6c918a5270635f86b9138214847f049c18d7e1ae44e08ade9533148c54c4ffd9ff61e2a7e8c2db05a23f4406846cf8d9e1b8a3c3c6d30f0d3fee3f9870898a7314c62e832916b93fe6006830e9fef10fc1fd47c58fb61f127fac24f1ded3fce35e86bb0d7216dc30e861f0bee10ac10481e51e2b0fac78a81d29fe316f40fc8fdf8436077a637c0291f3d0c4e18982ee8d931b241958c6e9f8713f428083431fbd3dbe35f86bb0d723dbc7e18b329fdf065c7b78fc49fdb1af435d85bd03f217da7f5c0ab11013fa65048fe78d761ae47f185670ad63f9636f8a289fc71afc35d86b916661b7c7b74fe18a4e27527eecc6706da321a4e0c52313813f5e35e86bb017e02f42fc4fcd80462da27e5c6bd0d761ae459a860716493f2627886331f021e3a7e2c6bb0d721afc59982d905a2065c7e1c56b14513dbe35f86b91edd31be1938c6e9f671afc35e85470d722cc446289d515be149c0128b689edf159c7a2c56d14453c3e35f86bd0a0213f41a1853e9df717447874ecf8a2e15025b0c2d505a23dbc0fe47558eaa05b257ec6d30dcd282636f8a089533007c5b44a959d9e141a548c6bd0d7613f42fb85f90b76108a545c50105b60b640318061004e02a20f8c15703e12a16014800694131ae435f8afd0d762c042b48a08949b0b4416c86b90d7e2bf435d8b010ad2064c50449e98e9a0bc23ccc7990a0d25e62838efb0699247617688b18eaa05aa433c7010fce1bba40fc6cf0f691d7e02180068dbf0b64168818e8d932d845ae832516d117fe3db875e8bf317fc28585f880a31afc35d86b915362a547a286b90d7e2a5435d8a9b00a23f3202cc0ad0851014635c86bd15320164458823502b21b7c542845d0d7e2a543648f7300a2219c0de8fcb1f911b2635c805911621b7c54280211f86219a02cca910d721af454c82d905a225e44f48059018a02fc526891d045e1b240cb40598d721afc54a86bb153601642b38a8b12f22a4440f84fd085226e400380491f6527a602c8a910d721af454c86bb15360b5416885d1149a031410349798d721afc54a86bb1e8a2a6a02cc6bf0d7a1b7c7ee80588d9300d435c86bf152a1af454c86df150a148422e86bb153625e42b3886700a22a2a02cc5cd1522100435c86bf152a1af454c86df150a148422e86bb153614042b4856713d22a2c7e28389006a014402c8867123a25e4119822f0d913f1635c86bf152a1aec54d86bd15321b7c54285210ace2a2c2b489e90b9a2a4422e84fd05b60b5420f8fb3006a014402c8867123a3f144bc4f7385b20b440cb4a918d721afc54a86bd15321b7c54285210d762a6c40f8a910b9e3f5c7b989b91e893dce1868f730a3632527ebc5010d721aec54d86bf152a159c5458389070200ac40f85691fae27a27efc6bf0d7a3f7628b853e8dbf1ae435f8a950d762a6c36f8fcc9fb31af435d82d505a2) (ReplayFast.packedGroup 6 0x1aec41986bd018e032c36b85f881971ae435f805112ae0b4402082db0272031c7eb86d1106614040658fd10709031e35e86bb018e03242fc40918da21ae435f850105b20b6c02080ab11021bfc168805112ae04e45b7808b17760244006838881231ae435f82db00820b440288957026e00b404846ff85a2010416d86b90d7e01444ab81390d762ccc35e8b310b9e174439b46ef97fe0dc45bf46cb82ae03bc4338122812320cc003408d87e2108a028c6d100a21b2c38080410d7e1ae428083890dde02340488b1b05e62b7a377c6b90d7e010416882d9032e288c28082db006e3faa368c041081f0b6416883c79fde28220a1c50105b20b4401880938326023e1c28f6e811b1ae435f850105b20b6c02080ab11021dfc38086bb166612f40ab86bd1662173c22c808f18a6103c01c82e70119023e35f86b909fa0b6c16a80ad0162023a048c6b90d7e140416c82db008202ac44086bb166609ec25e815709fa0b540938b47015a0084047c0f5118902361c48a4c80a31ae435f815700821af4598850105b60b6437787cd011a29ec02888c508c208d407680eb015a02ac440801f13aa1abc16c82d505a2081c0c385cd0a3e18ca028c0410d721afc28082db05b23fac35c86bd0d7e2cc41e38b2308a61e3438586bb166612f40ab80410d5e024415b822b00a203644d284cb09e20524049808f168d02463e686b90d7e023453d86bd16620f1c59184530e861e343a0870b0d762ccc13d84bd02ae010435782d105920b0404886ff0c5e181c02880d9134a132c14a84f1158e076412e80f70da2050c0498b468e871afc35c84fd05b60b5415f81bb13aa03d435c86bd0d7e2cc435786ff03e218ca1e3c6b90d7e023453d87cd0e821aec599827b02ae010435e8b310d5e140416d82d901b603744d2805104560a6416080910dfe03140558b1b110211640dd863313aa07c628f8fd2812313f416d82d501e902363a0870b0dde1aec35c86bf166609ec0ab80410d7a2cc4357850105b60b6411783c7118a07c427384531646036c06e89a500a20a64160814900ca029c440808d01211b5e20f86d6811b1afc35c82b9011a052406d89a481231ae435f86bd166207c42298b2309ce1bbc1e388c5045e1d0438586bb166609ec0ab80410d5e036c06e89a500a20a64160814901222d1a0f8c6b90d7e1af459886ef078e231427e82db05aa07c405680f48da31e3438586bb0d721afc59984bd02ae010435e8b310d5e140416d82d90c0e014406c89a5099613c40a18065011e029c44041f18d721af435f8b31045e1aec59985d10d5e1f3431986ef078e231427e82db05aa03d436881f08daf402400346d18a3e1ae435e86bf1662079408d80410a020b6c16c82d50156220401c8a4d0da2061c4e046d18a0213f41a3800d05e6035a0f8c51f0d721af435f8b31045e1aec59985d104f612f402082d905aa07c45a3818702fe27521e3c22f02ae118405780ea80831aec35c86bf16661af459880350da223140ac8461046a010453d90190d721afc36b88331e8a001a0d7c159097a02bc62940418d721afc168804105b61b5c41981af078e001c014813512ae00ac2e68f0f134a00d43f1821b00a10f1e02086d70d721afc41983c7000e1ae435f82db05a2009c014802b026a2e9c4ab43c780821b5c35c86bf0d762ccc41986bd166213f416d82d10b9e2c6c21480071dca00a401581351622255a0dac6bd0d7208742e1861e808306d436b86b90d7a1afc59886d1118a08d42308159006a1aec5998833015a1d0c0038027148203bc37786f10d961b3438086e118a6255c0228041008e288c4408a09036e0f1c04e4a418d7e1ae428082db05b20b540c380a913aa007c44041b58dae1ae435e86bf16621b44462823510660b54168851f036a081c0568007005200ac5958a4116352cae35d86b90d7e2ccc35e8b310d5e13dc2e78fc1181232141f2848709462caa520c6bd0d7e1ae40da82d505a2081c3a180ad16621b44462823508c2056401a86bb1666032c80b8956836b06bc35e86bf0d7616f40fc85170bea14fc0da82f30d721afc36b88330a020b6c16c82d1000e3b9401480a9026a063c03141b58dae1ae435f88330a02001c0158fe3070228220d7c6b90d7e06bc4ea82d505a206d40fe47438d761ae435f8b33097a12d44ab80cb163506d605686d70d721afc78789a50d7a2cc436888c5046a11840ac86bb166620cc35782d1059203ac00386f100521b3412e8743158e09c414a82c1037606d44408043144506be35c86bf1e1e269435e8b310da2231411a846102b21aec59986af05aa406c0569007050a288c13c80eb01c21bc40b886cd14821d0c14e81af0581401e80d8fe9015a1b5c35c86bd0d7e2cc436888c5046a11840ac86bb166620cc07580070dde011c365895701a212f420f9006a0370b5416881fc9f8f1af435d84131f6716ec2fa4efb8fa21bc2767c50105b60b6403b80a88daf1ae435f86d1118a0b6416a82d10012002c77d8ecf030e145c54881fd0d721af435f8b310da22314004800b1df6173411a84610d5e0b6416a8ecf030e147c31987cf0d9a1d0c3e586d70e62145c5488f0f134a07347d980510532082a77dc6bb0d721afc59986bd166213f416a82d11df53c3e35f86b9106631bc003800918de1ae435f8833000e002c36888c50d76))) (q (ReplayFast.packedGroup 6 0x9b4565414796ba00945b786bb0d7213f45b2842108062c7205ec5c11db5014e35c86bb05b60b5427e80f5118e009435e8b35008200843728b6f06b22d3a022c6bb0d720b6c28084fd05b20b540548885008a02f407a88c70dae014a05ec1470d721aec28082d905b602a444286bf0d7a1f8c28c8301017a14fa180c2d905921ae435d850105b602a444284f7077606b418040bd8d7e1ae435d850105b20b6c05488850fc6051c28c86bd0a82147c05682e7008a01041e681bd02b62cd435784fd09ee15dc80885ad02e21ed454d87b70456103c3e986f30f063e5458e84590c6218cc3008fcb0ba6112c53f83e501d6102c46384b7017a25620a3c0450a021aec35c83891f8a2c02029cb7d169e022c5d140458d761ae441b82db09ee0b2402289a702a231bc54289b300a5011635d86b9106e0f140048fdb078a02b435d86b9008a256401a80410a020b6416d80a9110a0f340de86bf09ee0edc58a806d028e2ecc07b80fb01f22cb456584a717620e3c331859b176d016e1bf802b00b50f1635d86b9008a256428082d905b602a444284fd09ee0b5407a88c7078a11f45d1806d162a3cf41db46e588c20f340de815b0a42008404e83310dce1d2c3b043c58d721aec16d82d509fa03d446380250a020d0c2148ae3163a00840588b4e80a7009435d86b90a0213f4005834306f231d457140458d761ae441b8045000e015402983c51451011635c86bb008201140238a290ad62c0223ec0ad004a1aec35c82d505a211f236bc0250d761ae416d82d505a202b409c847d840e25640578a7e878b1ae435d8b010ad601021acc0250d761ae427e82e708120d621bcc0250d761ae435e8b3509fa0b541688207085229fc2e98b1c86b310a458e43018d761ae458a8041148a15f435d86b9162a1afc52285a100de2eda047c7950dc901260de83cd013100961ac80490d761af416d850109fa0b5416880f5011e0094548834303fa16f410d85f501ca10fc21140258d761ae435e8b3505b60b5402484fd01ea231c23082350b9a009428f86af0c66056404787cf0fa21e3c3e687e70ede20dc173877f0dae0c041798b01081e01041e286bb0d7220dc35782db09ee0b4401a8a85026a256425d84f106f20d242518b2d08fa120460043018d761ae441b808f0dae1abc2e680250a3e0b6c16a804909fa03d446386bd166a1d0c1ac82d1163a0c3c05889590272011c18046d785ee0bec7ec46cd8b6e1872047c6bd004a0d6435f853e804b012435d86b90d7a2cd441b804105b613f416a82d1004a04d409c802901ea231c0478ae30a422da401088850096001a047c6bb0d720b6c02482d1004a04e409a8029106e3eac00340258d721aec02486bd166a010416d850109fa0b6416a808f01ea0d1c4638ae30a4200945b4408f8d721aec024808f15c6010435d86b90d7a2cd429082db09fa0b6416a80f516d2231c012c0250d99023e35c86bb12b2012435e8b35106e010416d850109fa0b5407a8345118e023c00586d715163f4c4ec8a990ebe221236bc77f06b2012435e86bb0d7213dc179837f163a17d405885b917b22fbc5ea84a1090a2cb21acc6bb0d723f9435c86bb06b217cc53f85170a361aec35c86bd166a140427e82d905aa061c1a389d91382059460c43598d761af428b851b0d722cd4020850109fa0d641a08ae30a4230f21acc50b06b21aec35c88371fed0d6628b851b00921aec35c86bd166a010428084fd08462c741868521068e2b8a186cbdd18ba101464540498d761ae441b85011fd20124284850b0a361b5c1c080091fb5012602480c70d761ae441b850109fa0d641a28ae30d92107c006830c86b3012406386b90d763fa441b86bd09fa13dc7e1877f083e003458e85f50b7216dc2258b2506b22cb41f38c3886b312841ac8006809301247b947098182001a382c5b70dc7145c28a40499fd2012400488c4828f056c03684cf01321b7437187f30f6e1c243828147056a0482462c6bb0d7220ce41b80068fc7010435d86b90a0213f416c82d5030e0d144ec8fcd15c5031e7f4808f006a1f8c0158047018e20cc3c0c781187920ce7f486bf0d7a140428b853f066e0e023c0c6bb0d721af459a804105b20b5429186cd830e2762063c0410d72031c7f480ad0b9a010435e86b90a02055c25e827b024e1c0c2b486cd0702289c3c082e7083e3dc450a47e385c226cc047c2e1011e20cc7f48f350fc520ce7b9808f05c220cc7b74881887e038a419c7e306031af435d82d505a220cc003830103fa17e2419c51b0d7a1aec2de85f50602001a3f1c50107111dfe28d8fc68e87056411a846101d6401431947418fda1c1e3ca87068e6f16dc28a470186020e2236bc5010dae145237fc51b0a2902460488951126203fc47340918122263407d8ac28daf146c1c446d185c214521adcb97180604745ee414385e60e22065c2e10b763b22053cbf5188e093c615408f85b20b440c980a7005e023a053c14305b20b247b9808f1ede0d641aa835b0eea06b416882db026e010435d86b9014e2564063c56911f5029e16d8f9f0a020b6405380410d761ae40638569110a291458a803700de2de2063c0410d72283c4f08965143a15f407d8c04811f1404047409181fa03e44d140518b4e010637f804100a202445cd40518da2010435c86bf00a2255c16882db0272) (q (ReplayFast.packedGroup 6 0x5540a44a7f8ab629fa246c6b90919016e005805a86f30b941bc404585c60112024c15b00912c4616f8ff896030b7c7ec4af788d63e52085c15f02150a1611f828493bb15f44ee40ab82c602aa052c1630149028e0b180a28153058c054413582be04d2185c2df061504ce0af81328263057c098413782be04da1b2c2e306c916ce35f85b28b631afc2d8430f85be0c3a1fdc2e507f50fe617283f887ef0b941fb430785be0c1a18fc2e1063d0c76170831c87fb0b941fe43ff85ca0ffa1b0c2e306c10da6171836881eb058407a436385c60d8a1b3c2e306cd1a1635d86848c7f1af431f46ad8d721ab231ec6bd0c7918ee35e863a82a305740a846ab8d721aaa354c6b90d511a9e35c86a68d4b1ae435246838d761a0a571c3230a511c763e8871c8e930b042788f830e911cfe39f82c08e970b043a5874895bf052c041432185c20ecc19047a3805a1e8a569c42d15a31214565c351158f3d941f747b18a0e3b143d84ab18d76328460e8c5f193a2f84339840903da29c2556c36d1df91ed62a887b48e3f1fcc38f4aa988561f3a3d7c71302d51e6e283879b0fb61ebc7c7477b8d7a1ae430f82090ef52a9e2a98eee8fc3199423b8eee8ed7193c3f0876a80a31a240284a9b802a2eda3bdc5070f423bdc3c4876f0ef5048635d86b902412a663398c949517052c7d74a7f8d761ae424f85bf0cc929ee23b82491e2d29367988206843f087c30f4a458d7e1af428084fd0a8e150428c834285b70b6c28082d901512906314860e8f6f1afc3db8a410a4e148c5684a418d7e1af4586852515a528a624d836894471aec35c84990cc91f263d987c88fbf1ecc3ef4a15800e030c0714a0f8ba240023dbc6bf0d7a1eda4ffc9df1889278624f866493ab31e44ea8ca8939f1af447389bf939e14844df49df987210b461949d98ce600924eac42d192527362a989de8e27141c7da871293931afc35d80411652191455e49c788ee0fba4e0c5cf13951e762a886731dd219347aa879c937b1f1c3d849a78aa21a2424486c2934b154434486c28e03140438049a38d12193a4b2c56714112566191817b0a8d1f762aa848b06a11b0e32786c30fb9255e08882491ded04e680582db05a204e2498c4890f9d23ee2a5878291cf1afc35e8ad9164e149c4e648c79066188a462c4230be91e0635f86bd0d761e02458c64f1eae0fba442c14b01d104e605d8138906f15f435f86b9155a15ec558483384123bda3f1c42d0f9f3c8c1f7477b8ef60fba3dbc9c7139214844de47b58d12161a3d1c14b01111e1e3ed87ae8f0b328c648877f18cd1e0e3d185068f032cbc4e9852715b91dbe324864700491d861b68bf88ebf190c4fc4743954e1cc62b48aa88e230dac4bc46f5864a0bb2378c9f30c8a286a2bfc371173d15f62bf857d00811bb6036806f12d11b9e24586e58aaa3b9a36bcaf715ea15a4500460d94121afc35d8ae50af227fc2b48ae68bbf055c058823101dd16b62ef85ed0a29123626b86ac88fb1374225442f8b06148c306440f87ae1412205c6b70b590f1e35d82410bce18ea1e2c15f02710de62e183fe861313c47fe81488603051424687870e21051e0f481ed1b21024e2dd82e5082e0ff2022c02b06c5009604986b90d7600940228027106500960128009060104862df866681270b6416883c70a020e24012c045004a2314013802f0a020b641688092804b009435d86b90d7a2cd416d850109fa0b6416a82d10016003409c80ab040e03d44ac888514fe231c0578be7169e174c0108b1d05f62b8a06cc3850611022e35f86bd066e404a022c0451759014e45882ee808b011435d86b9106e1af416d850109ee0b6416480530f020cdc0548885060204840a3815101b6036454d86231f962dc40458b9d06b3002454241478d761ae44d38053008a140416c82db0f0202a4442806d162a0c6459284cb0d7a2cd4229833706020b5427e812101d201ac52280ad00820f340ad8025106e1abc168821b02e207fc4ec8fbd14fe142c0a380c3017e108400386df12b20ffc514827306be00dc7bf838109762c020a3c6b90d76009435e8b35163a174c61081651fc9048616a82d9008a014c3c086b90d76231c28082db0152221419b8379028e009416884fd08420d640ff81cd01161af459a8461046a0c04056815b09ee0b2410d80eb1536038437686f102a21fcc3e880f70e621c0c10582b505220484565810712b10de635d86b90d7a2cd44638461046a01140298781066e0c0405680410a020b6416d80a9110a0f340de815b0a3e0c4435784f705920f9421f8fa901d62c9407186ed0dea05443f987950f0a1ee421785ad097e15dc596849b07710d6635c86bb14fe231c02280530f020cdc18080ad0a3e1af459a86af163a174c3a14301804a1aec35c82db09fa0b54168820701ea0de42148a7f118e2f9c0598b1c80a71ae435d80410d7a2cd4571852100a62da435e86bf008a14fc28c86bb0d7220dc18f843f028d014e35d86b915c6011401286bd166a20dc02086bf05b6140427e82d905aa02a4442815b037a022c010802300a6231c4ec8187063e0c7429f843f01b60374284850b0a32269c54d842104560a6458e830117162e6c2018b928603010435d86b90d7a2cd429083c9106e140427b82d10592002454280070dbe00ac51483b9094615dc3328f5b04c6) (ReplayFast.packedGroup 6 0x427c50c80410c861afc4da8107021a26741508144936b149c84f8a1900821914191851f1fa626d2850c1d903f9427e50c81f1864607c43c04a2783ca16dc2fb4a19a13e14842b486730ace289c3218c430c821af428084f705b20b440c78a19140a0e043bf84a0944f1af435c82d905a2063c5134c0398060c72305c6890c15427e0f8909aa13b121461c4fb59f6a15d284dc3230d7a1aec3c085250a42275a5b5c32916d542660f6816ca12f247460750959e420fb2835d06b18ca28c65188c59080e2f3a7f9c4f707e21282615c6bd0d7616dc2fa840118723fcc6155093975a00445ab42eb8e9a0baa7a6cfe102a2086c7a6509182fe2d8a847c6670cca096c25147b18f621ed2832c55512f129fe8328c4082430b44164812114fe0972846d05b1865288e2e28a22a11710fc1ff508985c60b4424d811307fa001c06483c4a10f15442834fb99f720bb2842c6bf0d720e9c2cd508386463eda840c4fd07e2108283fc2d505b2061c0ba507d86de25e251ec6bb139215ec51e8a2ea0f71f943a35079805a04440258080a0ef100483ac74d05dd28f62bd8a3ca0e712141f75071890a1f3a51fc579147d41be3e48f0a9e033c040e94a3d8c8a28f2836c353094141ae5188c8f080a2f9a518c40308122f62516ca31145941a62248fa094631afc35c8a311469419e224831ea0c341847d04bef89fa2fba648cc910d12324a832cc470d123112518c5791461418e16a82d103fa2a425f7c34706392fae5f7868917d541861aa8006a0bf326c3448c96a0bb037c043505b80262d5a82cc50109fa0d1282bc6431ddd41566408c6b064a3152829cc7918d20c9464d5051864a3eda64ec5d11939413e2cc86ac847b08f431e42bf82b61e343c586cf1df6026c15f80eea09b04cc09b828701a9412e820807f00f20d92824c07f2081411e0e285b0a08b265407c893ea08706b40e08176a0830abc0a8503f848603d281ec46b08c60c6a81dc5a71f6a15ca81cc5c5093a0ff281bc6290a5540d604490338106070e0e180aaa0630e3c1a6502f89c20ed2816c323063d40ae070846901e940a633f87e51f21409e2d385290c0616027e8c36d1fa14096200847707f9408e1048176a04339cc674c01319d1407e24e8f9e9f8f3f1c63a501d85ca2a125c9c2e51f4d2e465c98b9105b9406e1b687d8a03318a42975017880617722ecc6290bb1071e0e385b0a0270384808c469089540261e9831c9ef73dec34b4bb1890e3b2c28387671e562ec2803cb1b0f6540162158fa0a003100423b83ec9ffb0fac7fcc32308560c7a7fbcb5d06a1018e21f8fa9063e0f4418f8f9f0676124202fc0630002017a7f7c3a11db53fae3368667055a12327f2c23d0c753f8e1d08fd986720c727ebc1750a76167a673c01319cd3f461a7847707fa10041784fcb887e0c7a7e3c38b1f513f161b68f949f8717cc28e4491892214127e0c00b06153ef62b88fb58f561e627d7c41307f53e7e2e283fe9f2b141c5bcc71b18ea0e2c5bc4f8d830a05d27c1c5571e1d3dfe0c2821502ed3dce09681109ee30e3c4bc4f6587b216c27afc3d30b6137fe1a88f6507d933366ff801319993d5e2ab86fe8a5b169c2964f45830605d279ec11302be1412789c40707d53c3e2dc86e2974f121c5d34f079eca0d4277ec6270a813ba620083ec9dcb1b6c3ab4edb86660c72335c337063919a6335850f0cd13b261c783169d8b1c3c1604ca1866e0c7a63ac36d12f1301628c8c050a0d1ef63a687bc98df119c31d4c059dda3cac1a6836b180a0c1a62fc2df0a321452629c20902f605da2edc6290bb530960b0815d01c51f9e3f38506983b052c0404c0588020faa12cc36d090e3b9a12ac25504b1300e1c58978980307ac0e9425984b20b725fcc7cd0fca19fa5f0c3d303963e4a5dbc36d080a0bc25d9c17f02d505a60bd816897631ecc1a88b1b88562c6a5d3c3511eca1eca5d1c17b02e92e7e7958718971700a47894b7f835605d25bcc31d06460bb25b7c3b306392cce0f38b3296d3101c0f58f1496cb0c8c5aec38b06392d3e0d587a28fb310143ec4b3583d22cce78381d29663086c0bc4b2d8b8e086c0f14b2b8052002c16f80068dff0b7c2dc86fe964b3d443e2860e96471e4c3fd4b1d86460c7258dc38b1f4128a61b682f08fe7171c12d81e08fcf3cac1f547db9e461eca3eccf3907d51f460148129022d1f1e1708a848f7f0dc41a6476d8e561db23dec36d05d91ece24383ee8f5b002406b430182aa0c0206cc2df01b11e9e1728f8c8f2b055c7af4789806228a22efc45b0bbd1cf60ab8c528d371af461246338d6a18ca318c6b50c6104960ab81248247055c091412782ae049a34cc6b10d311a5e358869a8d2b1ac434a462f8d621a5a04ac15b0129025e0ad809682b31ad4317409d82b6027204cc15b013103be0ac80ee81d7056407540ed82b203b233fc6b30cfd1c3e3ca870e8e571cf439546eb8e7a1baa36dc73d0db51bf63c486fc8db31e2436c475d8fa21d72399c7d10e651cee3f3873a802f1fcc00b47a58f661efa37dc7b30df51ba63d986e88f431f1c3d647978fb61e9a3c8c7d90f791e3e3ec87a48a0f1e8428344f18f2e13c23c6c79109e11e2e3c784f08e8f1e3427847458f1613c2160c74705811b563a282c0802f1b5400b4b1585be3b920a2c1550289026e0ad809a8293)))) (q (q (ReplayFast.packedGroup 6 0x7fc4f789fb13ea27dc4fc89e30af23272085c02b06fe0d92062c50914460f9428686bf0d76140427b82d10592042c21f80c504be045c0038031005e00ac1aa835f014e3e140a881bf026e3dbc4da89ed13f223bc4f9895f0972130c32180fb05420c0208bc10b087e0b44164850914461104062825f0d7e1aec27e800103660f241f883670e022bdc02b80550012045c21480a70a2e1b245508aa30ad227aa1e4c1b305a20b242848a2304be142c35f86bb05b20b541fe849b06a6029c1e4851703fe063c384885793ea27b42b389f88e130b4416c818f0d7626d48058009026a017c16d83ad15621c24398c6bf00822ad445b8a5301662faa384c56b0e610f2675f86c9014e0b44164825f0d7e1aec5508aa30ace2a720d9c2d105921424511825f0a161afc28082d90a320c1400582fd1fa626e41fe80ab136a126c05389eb13ea215c7e689a88217143428583ff07f60d7c00383050a0213f4085851703660d6e1a3831e8367142c1fd84170be6145c1ff83530936142451182d10592098c0f080a705a20b640c79059026a1afc28084f705920d6c7c2815105b606ca1adc2d105b2063c09a85090d7e13dc83f904b00ee06ce074805f02e226d44d488ef13ea27ac292835a8217143428583ff06be1af4003835309360fec2848a230d7e140427e84f705b20b441648429015a3cc450a8009018603240a8904b032e02ac07283a90686086c13189b5014e278c47789f1113e27d44fb89ed10ae27ac4ed822f08a206cc1e480390042403a062c50d0a160b541688b6b164e146c0858207018a2d843844b2796d61424511850b05a20b245ae85f307fa126c5934b6b8a12288c286850b05a20b240f081df04c6037c018849b2112044c003805506cd2d861af83fc96bb1424511850d0a020b5416882c9040e086c7d8826309360d64018838906cd2cee2848a230a1a0b441648789164f098c10d8fb08217143428582d505a2146c103800d082a001c1fe80d10056042a58fc36b1613153c4bc4acd8a020b641688193070a2e141b8860d188129d61cb8c40944f19f43a44a1f802a2eb250cc97912930dc45c248558e360bba295c1b518550ede35f86bb159a15a456741f1885a1f9a083c6bf0d72140427b81070a5607c42ab859b1fc20eda0f8c10703e2140427b83b51292215434a86bf0d7a169c5864949820e2dac638485598d60ca45b14695871e30ca2bfc5c70d761ae427b908e8a572524083c323020e14ac2bf8c890a9e300a2bfcc8906d61b347e0857e8a5714ac2ab87750766424a295cc4103e20c8c295854f0a96320a295c5a716ba3b2c7a889bd0f2e3e3c29583e983322e8a13cc2e11ec107c61f48521008207c4261845d0a4e041c191851f0d7e1abc28084f705b20b54168831d030e063c84d8175135e12bc13c8ecf136a215401a815b079606dc3a384f10f261f9457e87fb0cfe026431480650d2a15dc1dc49cf81be02024dacc0f031a2e121f9c2d1004e00b409b43e983e211dc28f86bd0d761ae41f989490cd216fc30f83e90bea17dc0ec8b610d910fa64a486b907e616fc35e861f0a3e0c8c28084fd139e06d41f486c9136a2cac2128385001a0c2a4e7c6bd0d720fcc4a485bf1da925260838c7906522dd21f9c5210082041c191851f1292414c65483f3136a18a430184011e163294790877f07d6324a4a4c1f108ee148402086bb0d7219a412489cf0b72171c1f989490c52181477b8c4e939f1aec0f884770d72199461985210082155c4a486030c52140427b83b50a3e1afc27e86c9186a3104621838f0efe112c58449499e9231da3c2c35908450fa635d86b909ee0b442518f690cd107c629081f107e6149c29083230a3e0fa41b5856d12921a2a366cc8906da31a2345cc350cf30db461743f38a9e30d21f4cee7020e322429083230a020fcc1c089b508020fa4642877f1e16425463e43e988021af435c85cd0c52174464385bf0c3e1874215867918fa3c8c1f446798d7e1aec35c82d505a20fc420a866914ea076410043f38a4e148428f86bf1fa6270a083c3230d7e1af435d850109ee190450c80410a9a427c3218673020e19e4345838115ea12841f98ee71f6632121f9c6bf0a020e043cc8edd09ee2bd425080410d7a1ae420083f31fe61874578860305e2319a345c9b5139e1a2c7858f2108020b9c3bf86cd08560fa47738c7c8d9b010435f86bd0d722c7c30186cd07da1e124e7c64109ee12843bf868a936b14047c5830700160e12345cee7190919e635f86bd0a0213dc5938af9094e0e145958380820f427c50c86bf0d7a15b408386df143d041e84f8a190082190c32084f705a20b2408380f7094e098c4e441078a3e0c8c50c836b213e15b429389490ce6153402086bd0d76041c266868b1fba26d41b68679144e32124dac04120ae315233cd09f0ada15341b686c11829041e28f832314320dac84f856d0a4e25243b089b508ba0f0c33b86af0e8e041c7ae8678936b2cec1b68b3c8ec31d845ff49498d7e0c2c4dc8fd3135d19e632084f706462864020909f0c8619dc33c8527136a1284339851f0d7a1aec4a4836d20aa32142dd85f51fe60c7a4a4c4f70942010435f86bd0d761ae462a8c6506e216ec2fa81251fe618744a486031fb926d628f89b4820f427c33b845d0d5e0f0c3a28ffb020d26d67e989ce820f) (q (ReplayFast.packedGroup 6 0x1afc36086931386272c1b685708d831ef428585090d761ae4632867318d23e8484086648d271afc16c82d10d262bac2b6818f14211a4e35f86bd0d5e12d42b8836d15f20dfc119845916823f222f9cf810f1515c6632837f0baa15b436043758d7e1aec01285790cf22bea0becc4107161c04062850d0a16142435f86bd0d761ae428084f705aa0b4459e8c150ef600942bc84cd165e274c18e83230f6e0e0462a8afb06ee2e3c0be8c810a2e32140bb83731632174c201840914f231f45ea81ff06b207641fe8667094d0dce0628c551882152c83b417d8d7e1aec28080c507022bec1b983750d7a2cbc119854b0a3e05f428e8693080217cc1778a790ea205943d085708d27173435d86bd0d7e2cbc01286af163217e422c81e50f2613c43ea81590d261b040c5874a8f6f031428c909119011dee0628c1507161c0462086bf0d7a1dec28c851b190232142d3831d05f22d8c3c7c17f138227423bdcc41018a14041c0877b0f1315e44b2477b818a305462a8c410a961afc35e877b190a14742a383231f6e15b43c2c7830f321de476e816f0baa0bba3bdcc41018a315428083810716152c35f86bd0a2e32043bd856d0a4f270c57c85271f6d1dee0628c55182a1c04620854b0d7a1aec3cc86c11dba07942fc84010ebf2c741774701818a310438086958d2a30d2380c2d105b2063c062850109ee0ed462086bf0d761d7c5068b0f0b4e15ac3808ae68ebf0b4416c818f018a140427b83b518821d7c2b6860d07020bd428c87b718791d7e16882d9031e031428084f7076a310435f8a0b0b4e159c30687018702146461e460ba0de182a362cef503a515be0628c348a531ae435d850b0a12199423b854b0af21496770834a86ff1afc35e8af90b9e2baa0d9c02902520182062c5090d7e1ae406290850b3604861d68a1f186503160628c40821714940b540c5818a30e4284854b06fe14a40d985a71d961e842b7836b021626d4015836708ee1b22085c1210c8215dc0854529824206cc32085770216169c02086430a961b220d9c121187a145c0d983e98ce6310a0d9c121004a1a2461e851709fa031428c842106fe152c35f86bb07d2328c633840316321e642b581b287d304842a5850b0d7a1ae416c82d505a20b2430e842b0ef606d47b543c9804a1afc35d8a3f14750dfe09083e91fce0dfc09080c507d201042d380250ce614a47f38a090a161ae435e83c90c3a10ac28685010a32145c63283890fb200ac4d98be68a53322c28b8c8e87d3031409086c50e0219042a5850909ee1d7c64585a70ae60dac29484a50062305c1b2838b1d961e644de8f050b0a0fa40b5475f818a048436287010c82152c28484fd09ee0b6416a82d10592146428b842118b2323c60b86730aea1e641b583771e0a14a45c88fa502de12945ec873183ca1c26004812901ad1c063d08eea8d8b0f2436281210a961b243218fb48d93142c35c86bd15521872362c1210a161ae435e83c90c3a10ac2a5850906d614a4304c4770f9d14a632086bb05b20b441648367006200ac13181930de21dbc3af43c98242190406285090d760b6416882c907920dac7f38689192214a41b380310056098c605819309121bc2294c64107923f9c64886890a961aec27e84f705b20b442528529194619cc304851918ce1084201818f142518262a58c970b4e3ef2294c50d0d7a1aec27e851b18ce308c1bb86c1173a07943c285f88793152c35f86bd06aa1a24012867306fe146428b8c6518421e647828edd02d62564176437f8082169c2a586bd0d760dfc28d8c5d18321e647828edd02de0bc40f284010bf10dfe02080250b4e2a621aac54b0f3240ec3d58c970aea145c3398ca282431ae435d850b0a1204843328c4682430d541e4812108ee031428585090d761ae427b84a50cce30e42a58c450a52145c61e85a700823d4478587971e420fbc215837f13bd14a62a586c50a961afc35e86bb188630f42d3862900822cbc7a88f0b1e4e1e5c7908a77206e14a41f781d90c122a4a362c5190d890f26062850b0a121aec35c84f705a20b241aa8f1d09490dfe18f860315c50d5609084770a960314286803106aa324c65487991ea23c2c3c787871e420fbc1f6842b13aa001c18f8fa105fa0c8c1c58c69204e100c64d85171949048623b854b018a142c35e86b90c3a10ac09087cf1925087e01780888243142c28481210d7a1ae410f43558a16142435d86b913c10c0634488b085b70b64168800905b604d40c7805e837f00c424d836683673b74178410b988229fc0858041022f145c2d38c3c8217311c53f89d9188503162848a230a1a0b6416882c9018a1dd43c48fa904c6042c08b81b3014e06fc0d68301153631c2180c837145906fe28487750a1a142c35e86bb0d72140427e82d505a200bc1b280070712402c004804f03fa3bcc0df8517148a10a40b88ab10c3e1cc42b480250af22aba0dfc50109fa0d0c35f86bb0d922a842b48aa28367031459d411782161424511850d018a1e247d481b300560d9459d850109fa14341a182c905a2098c2848775014e001c02b811713d6145c36441b38216142451182c90a1a03143c482d104c61afc35d850105b20e240c98b3b014e215a085c5091446143406287890eea146c08589b51676045e16882d9031e0b2413186bf0d7a1aec35c82d5014e) (ReplayFast.packedGroup 6 0x27141aac535068d0cbe5ab82d105b2063c42d88a10042007c84b42ff83160cb4014850d000d0be616a82d105b20b242868359178e1afc35d851b00160be4607818f1886081c80e82ff03da30e42038a6d14e215a44f2432d821a0cb45fa86e7188d04360c580c50d7e1aec27b82d905a20b241b5836d1fce30bc28d800b031e310c0868c470ce60be4253826317ea122c594856b0de10be616882d9031e002c28486bf0d72008c2ce859b1d9e3e72086c50b0a121aec35c86650cce0cb4014810d00c1062e5c283710a121ae435f80230b360e2c285818b0d7619942a782f8865b1ae435d85090a16199c33286bf0046166c06284f705a20b242518f4d04b90bf607d896085eb1afc35d86d6831725240c5423393ce15ac53c418b988e1ae428486bf0046166c1c5906480bb0b6416a82d105920dc41b68b888047017401185351fa504e610d80e0822f05c4070407d831a1eba02ec0c5186a310403e82d105b2063c28080c50a320e0428b823306da0bd418e805d188501de776871880bb0db416882d9031e140406285190702153c0c58501018a13dc1dc85190702282416882d9031e008c4da8027022e15ec2b489bb00fe01dc0b8805f00ba04e407042f58a0213dc1da86950c1908ce03e8519185d045e28080c50a320e0428b850d0d7e1aec16a82d1022e2bec526837e8317282435f8a030af225e20bec6bd0d762bfc2b48a04822f1afc35e86bb15f62be42e88a6080fb3f4c011c6bf0d7a310417e85a70046151c61e402385fa008c2b58c41022e00942d3817d00fa30f41b685190a2e304c632836d0a961e0c2be877918d205bc34481e918ce06d4624407d86460bf4011856b1882045c2d3817d0e0203142a5850b0d7a1aec60a8c810a32145c62a8c8506e6141c3c1871b0ef20bbc0b784030ba631f4589831907f5008e62082fd0b4e03142a586bf0d7a008c64085190a8e420c62a40239882045c01282fd0af6169c2d5817d0e02031428586bd0d761ae4357850109ee008c03e8ae71472271457f83b9063201fc119861d15e626543018453099205541508c230c621f2c3eb87f10e961a640c5835480fb031428082f50701008e08b802518820bf42bd817d018a1afc35e86bb0a0213dc2a380231626275c5218ae1077201dc7e6888280471afc35e8547022e009462082fd0af605f4062850d0d76140427b8023159e2b5451b838106060ee403e80068047310417e85a7167e045c012857b0b5205f43808311018a152c357845d004617fc76585290ece326c1a5868d08f21e32011c6bb0a0213dc196832f05ce0e045738a39138a0ee403b802310f50bf608b817d0e020c44062850b0d7e1af435d86b90a0213dc5978b0f13a60ee4119806506ea180430e83190a8e2b743c0845d190218c43e985ff071a0bf457d438d87860db419643758a02031427b86bb0d7e045c0be8b0f07721af459780250e020dd428d851707022bec7ee8603164215bc75f836d0f0231721bac065018a1afc35d82d905a20bf457d838d06ea00d41b88197182a0634510438d8d761af435f8b2f004a031428e8fdd0a8e180c18c8b2086eb019435d86bf13a61af459780250a320dd418c8b210726180c611817f16e10dd628c878107190bf60628501070a0e0417a80350a321e041c9411782fa1c0462080c50a161afc35e850106ea0e042b781170a3a151c17e80410a4a149c57c8ae506322bc43018c448a4f03142a58fdd0d1215f436645258d7e1af435c84fd0c3a02f418c8421161a2b94581836d0b9e319217ec3230a0203141c0850b0d7a1ae416c82d10ace0bf430e8319031e183217ec5690ace140406283811412152c29282fd194a31a43c28c2685fb142c28486bb0d720bf208bcc41022e149c2b7817d0d263102293c0410a2e15bc28080c506ea0e040be87011882152c35f86bd0afe417c2938525818a152c34486431fba14922bfc0410a2e140406283810d7e13dc05e84a10afe317464d836d0c862bd22bfc0c509ee02f4250850b0d721af430e80410a020e042a586bf0afe190c293cc690d9a149a2bfc6bf16160c6447343758e02031435f86bd0a32146c1ba86c1182a32046428673191215fc64386290f6e27422bfc6b90d76142428586670492199423b80c50d7a187430f80bd0856082463e857f1e2e312a360c3750082146c0be870118821b04364869319491b262a586890c86328c05e86c9191d1b06620817d0ce6311c349c6b90d76142c284866508ee2a9a2bec6b90d76142c28487e086eb146c28c817d018a31042a5850b0a121aec35c85a70ace320464a867319360bf633282f988ee14920bec70118820e2c1ba82fd02fa1e2417a831c82fb0bf41ba851b0a3205f41c587010afa0c7417a82f90d262c543608c95172e0dc41bf46c18d7e1b7c58a8571136a0dc450146938d7e270c2b686df135d15f617e83750a361464620817d072e0e2c38086bf0d7a2eac5da8bbb063a0be43c78b4a85fb0dd428c8c4102fa0e5c2be838b0e021afc35d82d9059200941e4857913a60c7417a82fd15f60dc41c98f870ae2009c0d64571970605fc5a34393976a0e3658a8b9686eb0dd4280838b17de1c021bac501018a0e040be870118821afc35e851f0a2e151c19183750f120e341c9838b0a960b6416a82d1059215c43de8f768ae3140406283810a96))) (q (q (ReplayFast.packedGroup 6 0x16ec01283e9188d04d635f86bb04662992086c0c51341041e07d892e818f28cc51a8643145d02f635c876f0c8a2872045c5dd07da3cac3e0405180a2022c02e82e300461452028cc4700a202f4339864300823f9c7f485a70ad2008c35f86bd0d76310c61e85f50bee14fc20081e506460bcc6178fbb181d02f662380510ede15dc35f86bb05a20b240128a7f017a15ec56281b504bd02f62bb802514fe311c028876f0a9a008c35f86bd0d761ae416882c90c3e06d4104825f14662b140b885a70a823bdc62640a793ba0f22028c02300ba0b8c28a85770d720b64168805114fe01040128fe9031e15a405e4051836a15dc62386bd0d720b44164825f00a219cc0128a7f0c3a187c3ce80a70856311c2a6805d0a0e1d6c79580c71392126c76140c78856009401186bf0d7a169c2bd8579187a150429f8323062e30cc0b88319079102f61ab8a1c80a30b442bb8c4700461afc35e86bb05b20b5405e8c430bea17dc53f8c451fd2014461e853f031e07f40638af6817b310c0118ed70a55022e02e8559188101ee3aa82ee80eb01742ac908480bb01740b28c4680bf1c4c5d9405d986a076433c908d00f6043404582d105b201740c7800903b23fa4011810703122a44831825b017a04d416d805f00ea3ea20c4c07b021a4234045805d001217140c4405d936a423403d810d01160b641688193186a076402e86bb140e1afc50180230b8a09e42a78c410f1225e20ecd08d00f6043404585c5001a1dfc0c4c43f0a49043628080cd870a002c1c0408b80f630d401186bd0d7613f427b808b0016002421180cd094604340c48f4709fa108c8358c8f1812121c574418989fa108c35e86bb05aa0b442e68a31040e2bbc17c8aec821b13dc06684a300f6022c0058c3505b20b443b0832d090e063c0c440cd80f6022c00584fd0012108c61a80230d7e1aec12d87f3152241ac066836d179e319462481eb14da159c53840cd8d7a1aec5778aed141e297a045c2d905a2065c03d808b136a0332083c6bf0d7a0432066c6bf14063fa461a854f12f20e2c2bc8f1b1881022e8468c3500461afc35d82d905aa0b44164837100ba2e4404589b90a4e0dcc5cb8571020e03342b6856b13a503364d582fb135901ee066908d05c230d401184f705b20b5416882c9000e0bfc013802d032607641b886ef00ba0c3c03d84a31722121c0c4407ba11a13f416a843f1f52105403d80f501c50766011908d05c2001c17f802d065e145416c82d1004e064c1f980cd03b23ea4288807b0cc60e4c5fa41d9a11a0b8400382ff005a0b6416880270326033461a84f709460762197c6bb0d7213dc16882c9065d0bfe8468c350a9e0bfc78d835507161f1c50c42ff85fe42343e383b685ff423428084f707723ea416c82c9035a1aec35c82d1094619a4598825c83b306245fa84871871033606682ff03b22eb2066c50107020e140668f1a83b330d40ec8c408a5b101c79242fd89a20a847cd41d9872e2c7a066d08d05c2140427b8b1517160d541dc40bd8a020e0484682e100461af435d82d905a23fb42de8a910a2a17d40668401017a15bc12d818f026a2fd434583930cc607640c482fd0a5a1814622452d8d7e1aec296456f986a153c0b28c690d9a27a2066c0230d7a1aec27e85f50bee0334211452d951215a4543452983d63c02293c08b1fa5149684684fd063e0fec17d842888f33d443cb852c88bb08242158b6888a724ec4c880f915490f0e24e8112876f140427b83b9175a30d453a8acc87271afc35d838d0e861afc35d90450ad2264c07c893c871b27b447980f912c10bf617e88f286ff232c4b180fd12bd0d5684680230d761ae427b82d1059209e4197c5c70b8a0974251866884b7008c35e86bb09fa0b54168820703fa16e412d88c4861b159c47b42ff8a020e1458a838085f3174452f42f5897a049a12dc6bb0d72127412d866885d71e5c3e2852f18a6183a0c4c6bf0d7606245008a1b0ace285a0c4c1890d7e1aec76382f482cb0594846808b185e059461a80230d7e1af429f83230aaa1ef20b2c16505f230f40118107186a155435e86bb18861dfc2dd85f5185e10041b682ea82cb423417c80bd187a008c0838c350aaa19cc62286291ea23c2c3cb87a50a5e176435e86bb05b20b440c78c0f02ca289217cc32f05f2322c1aa8c35090a1554846802305fe3c94186836b06da10045888c5c861b322c8468c3500460bfc792836b08020c3c1864355a11a30d47d5800b00120c7c62e8bdd0856406a17fcecb0ece3c2c79082ff06950be661a909d1872008c083832f0c8213dc25082f9186a15548468c351e163b2c7928f210ece0fbc2158fa1063e0e2c1a5836b0802008c28084fd061e0d1a197cc35065e0d542808385186a1554372805d06e20dcc79243759e560fb21b9c02308022c045888b9b080e2df21aac55505b20b5416882c91e222e42197d09d18690cb61b68c5885ff0e2c7978fa085f31afc35e82d905aa3eac56d8ad9030e148c4df418b88563d3c7d0417d805a2b7a062cac101f2253a011c0c5004630d2086c17d15f1008e0c5832d05f230bc28080c50702043428486bf0d72008c2ce859b09fa0bfc8058ecf16ae0cbc1b98569117e21e4010801f076e0d544e143738d72142435f80230b3616747678501018a0e0435d84fd118221ec010801f076e) (ReplayFast.packedGroup 6 0x49a08bc16302ba213c0af8843022621c407d8bc0812b02340714017803a002400b8bc4803709ec33f4017803a1af400b816102ba22640af888d0002058c04a8111116603e45a8801b00ce22745d286cd01c10256000800902c2057444c815f111a025408988bd01f600040b1815d059e019c5d281390d5e020204ac16102be2234169815d059e038c070808d117602d485088a4802f1af400b801916b5005e000801d0012045c36080b1015e0bbc3a78ecd02c2057400e80e30012000416982cf002e019c35f896c802f10ac00f81bb02c605745a4809501061b741c58317002d1b06000801d0012045c00f86c102720b4c0af82cf0dae2d6208bc6c102ba057c0b086c911d6045c36f46e58b7a077a36fc15f02ba235436082d302c60b3c040890100d604e45d786d783fa079c48346c182c605740af816116a6007c07086c111aa23ac0b880810dae2402360c16102ba2d4c070801f02c602bc36089b112da05c40408a2b0daf01ac5d446c185a60b3c35fc13903f9007635f800102c605740b080e10d822d14008801d16ee214c366c17101011b0635f801916891afe0b1815d02c220e444c86c10d7e22b44518171113a006c5a246c182ba058436046c9816202bc03d46bf8002058c0ae86be811b13fc04646c18412038235fc19900d602045bb46bd8002058c0ae815f02c2002c5a286bd10862354446801f11d603840b880810d82240235ec00b168a1afc0bd86bc8d7f002c0068b7b00020b4c0b1815d059e058435f80af01c204e40fe885d12da26c40b8808114561b060358b768d7f002c00681390d811af600582c705ae0b4c1678b81001a000c27f85030d7a05fc5ca85190a8615140ba81770d7e1b0410e8fe50b7a083c28a46c196f60b1c16b82d3059e2e040b081fd170e079c45246bf96f60b4c0b182cf015e007c09c81fd10b91af65bd82d3059e058444e80af027207f44d846bb86560c945af4237847e08dc0bb46b989120fba357c1a704b91a6e016814b0d2b0f14088419581d20384234844b0b92077c13e81e28323064416681948d27154c818468f837a0f34205468d846a1184076900d01351a2e232844a8cf301ac14e81488ccb08d40ac460f89120fb2306c50f0c0b05e40bb81df03c60a940e0823f03ee0172235c46b08c60c7a301c3eb1e6e0bba2ffc02f07520d922d0cfa10b3e16842ab825a8a4b149480485b2865f0c747d08465068d07160e2832f0a4a0c722f0c559075a0d922d5c22102f10f661ec90468b530f5c1c445a3847605da2cec4d70cc21aa22c6c2b109dd15fe334866f0b721a122bec59b0af3168c0e28f928ae30c747d083e989a60fa22b7c4df208115ae2428dfe8a5741ec33f4527890a0fb2292c3dd0b6514460d581788a0b1124072450189c21aaa27ec733202913de19382ec89df1384827449184860382207c53d030d0fce2168ba687d3119409043c9866a01d21dbc40905dd0e4e18c861c827305740b0813886e7097c0884355801a0342197c3d30b2607142d9432d88c60bfe26d807485f316742d18be102e90b7624c836685b700bc2ad836685b3185c7f242d588ce18f2168c4eb09da13bc322829720510b2622085c107f509e6122869a84cf0a441138f9084cb08bc2e8815884b71374156861b0d51095623a824701e900f612a8039007a216212ac8f10076210a119c46508e60392107c58d0b6108167c985b104071a0c2ab81d99e1e1a120dac86701d506262f082890a2a155c3414185867e1512031c185042e05da011c02300c505a60118f3c82cb008c248413580460952090c023081d02f60118f98814f008c7c440758046141202ec02305b9014613282c304cd010610282cb040500962158f4107dd008e028805d004a156c35d86b905b20b5416882c91ed6008c23b866904920974018836920b630cc03a83a9188206b42a58ef7041205e2011c02500ba156c5118c390082008c4ff8c3307de3c84785854b18823c6c1d68a1e8047009405385b9188601742ad8a2318720b2416882d505b20b8c01180751882152c2838f2b07de0fb42158401080e3d0c5e3800d20c22c42053c05100ba00942ad86bb0d720b4416486650cce127c12e405180ba00942ad82e300463d9a020c05d004a156c17180231ed9009602e80510a1e009484281210ee900966208c470a9a1e0c28387791e5604d4053802500821af435d85a70ad202f420085f903ca008c35f86bd187a303c0b48540817b029c02080250ad20b441648051026a16f412f8165188e1ae416c818f07da27ec23b80bc826b310c05380250ce6311a053cc470a9a3c8c0b2805114fe170c2db8c47014e19cc62786430c8a153435e86b907de10ac46340a7814e10ac0c48c470ede05942a687ce814f014453f85c3031216dc6218c470ede31040b2854d0d7e1af435d86b905b20b5416882c90c4608240538c3d0b4e2cbc3c185070e563cac7b581d30ba60fb2053c6bd0d7e008c2a08a7f0d72188c02885b70b8606246218c470ede310416882c904be05942a6805d0d760b6416a8171031e07fc0538a3d06a626ec09a857b1e522cba0c4cc4718821a3c34682d10592014453f85c304be1afc35d82d9158a15ec2bc8a33155e06b4032807f1316089435d86bd15921804541822b041e0524387873482cb05940288c390b8229fa0b2cc3900a2)) (q (ReplayFast.packedGroup 6 0x5740af88df09a21acc0b1884702a60de44a581bd079a1d2c3a487d70cf618ca1bcc15d02be237c26886b302c6211c0a9850305ae16c42bb86970fee1fec3fe8f810e9618cc0d8867b12061e4c2c983c112810aee359815f02c6211c04b815d02a6140c30082bb0a3e18c43e587d70fe21d2c0db81b1037a23d4481894b038e16442bb862f01210aee30080970d66057c0b1884709fe05740a9850305ae3e4c64c894b0b4e06f429085230ace15a43a5893511da114c47a87fd0fae18bc0ac877504ca02442e68943121e0a1417984210b86078c30d8378818f09c4359867102ba057c46f829502c6211c15f809709fe0b4c0a9850305ae031c334809105763e4c31e863f1932252c30085cd0b4e06f431787f50ffa1f943a5867f045a12d448785eb12850aee04b815f02c6211c5b98021003e24d429e88ec841b007c5b940c78ce213fc27c82d3058e031c35686a90c76155c2dc866c818f05740b0820c812f13e40ae82c702c2190404b86a9018e083630a861301cd031e04b82cf0c821a0c0ae815f018e083407f80fd0c8e2392106c64109f20b1c35486010d56058c0af8677041a11ec15d80fb10820f341e0892b0b1e248a23dc24b08c208d416786410d06041c359848308f6058c0a9815f0a060b5c08687930a3e1f547c981590cea1d2429c80fb108206f4495453982c6057442681bd130d083616786410d06041c12584f9058e1aac35486010a72083233bc15d02be262407d892c820f05740af81068a73058c0af82bb01f60a7442088ff079a164449542bb82c6057442683cd0782261c2c7897e849705740af8161111603ec44b420d856e0aec241847b02a611843c987d50419031e32084f9058e025c3548601059e1a0c0b1815d02a6140c16b8161018e3e4c34e824b130a21ac56088b5157e2af4359827b046a11840de853915fa1bdc3a5813d049b012408e80ea8497058c0ae81530496093415f80f9133e2684428867713391a760b1815302be0584494894f129a211c447894b0496093433bc6b3046a11840de874b0a731f5c106c67302b1031e32084f9058e025c35486010d560b3c341815d02be147c063824f0496093429c820d129a03e44cf420d857e18040b1815302be1ad411a84610c621f2c3e987d717fa207c3a58677021a1a7407c84cf0996211c4a08947041a06c42cc861b11f91a762bb816302ba214434781b1133a16444b446778aee058c0ae85f301f2214434783c1133a163c4cb45f38aee058c0af88470d1e0f044a5858f128114e616786410d0605740af844f0cee253a227c0f9097a268215fc15d02be058444d80f9111d043635a823508c217cc31840c78aee058c0ae815302be05844c2886b158224a445a8abf0d6612f411a84610c621f4c3ea881f0d1e2af42c78aab099e0f043c94097859e1904341816302ba054c0af850305ae058404886b1021a1e044c2886b158224a445a84d1097a1b5422781b7037a06ec0d886f1157a26dc06381c71f2614e429d8593157e2a7c555846100420f2c036878d057e1b3c08e8096889f057c49482cf0c821a0c56084bd04f605744c284d10542058445a816310d61ac40a9850305ae113c3a587fd0fae1a743008789157a3e4c28f878f157e14dc54f83cb08be1d223c7c2cf0c821a0c5608161116a118433986328f13054c3a587bb02c222d40b1886b09fe0b4c1e6868f0e92147c230863d157d113e0ae898509a20a840b088b502c621ac35884ff05a6054c1188229046a08b44db8a81157e29443c28abd079a1e2431e87610c02185c559869d1576113c59147898a3e14f42058a9f0f72117c3c947858a060b5c29c8f928dab0b3c320868302ba057c048810d0f0224a4560827b130a1344150816310d61ac428182d70aee16c455e857b037a0f340638161116a058c435815d130a054c16b82c7035a01943248a8102e226dc00f82310137026c36786d48c9308a476281488c8b112411280e6821b05740af86490c8a04323c0c15d02be190c083c10713151dfe2168f128ed7154c127848b0fba1a243b5477b88d601d21adc75106b51dd622c85cf02b11dbe3548f830d591d8612085eb0c7d106620c80748eab08942884751863e0f447d0474f9f4a07b428385638ac617723a1c6b909123de239ac367079e0da238ac7970e291cce0008fac8e271d4c79087008e1b1394354470b8a1e0ffa381c50f0a1217d412085fc865b0f3c2e28f9f065a0ff2380c40507d91bbe2a587988823104421983f88dbf15641b446dd8dd21c5a36bc3370a32150a366c18d02d51b2634f859a8d83152c81d43018aa20c0235fc17b0a891af60b1815d01051abe0b1815d056b0ea4041414583ce3be2093c15d02c2220208bc6350bed01de03b834a811b19cc7da401d98620c9c5aa401789fe058c0ae815f02c2000435e801d0012005c4218839109e045c05880af10de217421485eb0be217344398875046a118413d84bd184a0234089887101f604945fb8b5117e21c0c3648f8102fe18ca08bc16302ba005c42781611072057c421801d00121af400082c7169a309408b808d10de12dc22d80e1056a049c35f81451782134408886af10ed1afe0b1815d109e057c42182c701f221a4357887709a200440a442bd9df64052093c70b0e1a3d7477d8127057a03aa357c61b0b390ad615a82b7036a) (ReplayFast.packedGroup 6 0x1d2c1e081b11556164c51741418a060b5c2d8816310d605744c28153041e163c5178aab0362133c1e08748827f2fe4319411f859e080a075c161013622d40638abf08c208d40cd815f1252058c435815d130a054c16782d7037a0f3408f80eb04ee063c4f9411f82c222d40b1886b02ba261409e829d05321a345178a81003e05c44db40eb827e0f340de87490582047c80180ea827f06f40a0813f0582023c801824c818f066c04d882302c222d40af892902c621ac0ae8985012e13fc1698153059e09cc0638231045208b44db8a8114a21e1423d8abd01220f3426881d90d0a18ec13c80c50c022a7c25e845f05f907660b088b502be24a40ae898502a617342f585e71566031425b845b0a55066e04d882302ba261404b815f059e140c16b86b70d621acc5a18abd0122031432981d91f25031e04d829504e6031c0b088b502be24a40b1886b02ba261404b84ff05a6054c16782d705823e44047900304da1f9454f826f136e007c2ef8ab303361a1431f80c50a6e2af41e68569013a27cc15bc035032d09be04d829504e6031c04b826e852b208c0ae898502be0a8414c809108f62a02139c15f013624a40ae8985059e09cc13d8a5109060312137c161116a057c494816310d605744c284ff02a60b047c890030fca09b454f827903362acc22d80b101d509b6801808f08be0af20cdc5cd0bca031425e867e818f058c43581bb037a26dc3c28abc8137025c0b1815d02a6057c15f80c701f209bc40688510136139c27684eb08b6115422f84611332266c4c7899f033606dc048826d052a1d2c0dd81bd12ba0de44ce429589fe0574118822d12ba25c42f5827884db13fc169815d0ffa1fbc34c86010c7617342f2840e836f13fc27c82d3058e184c31e876f0c75066e0ae880d02be0a4414b897708f6024204dc15d018e03e40b18851101a09bc15f809705a6054c0af82cf0336257400f81bb046209b4048809b133a1adc1e681b7052225dc23d899f0a460a54807809d015a02bc37089711f0218cc2e68206852b05740af82cf05ae00d401b819706fd06de11881bb003e0b040db808f0529026e0b1815d10a2054c28182d70b62163c1078997010e25a41e086ed05262cdc04d426d857e08c40b1815d01f221440dd801f04de054c28182d70d620a5c0db874b058204743fe808f013a13a41e68697133a15dc2d8419b82ba031c07c816310a2203415f809702a6057c167826d03360adc1148235045a25dc4cf89710f0a26741e6847b01220f1c30086171336132434c87fb0f26113c241c5e70d090f1e0ae815f01f2203423d809102c621441e6826f09fe0b4c0a983c70c7a3f9422789a10cd2147c2e68ca70cfe1fac3f6881f0f261a44347447b89fe13e416982c70c2a18f43b78fe48337031c07c815d03360a4c148896902e225da107c50305ae16442d8419b818e03e4136816302ba214404b815302be0b3c28182d7033606c40de8969133a083c2d883790aee164c2c8898f132e02442bf83cb099a1a0c34b844f1645103e33f89a08337031c07c815d033625c415f816310a2054c136826f202a3bec160808f057a263c1bc899d059e103c34285f108a626620cdc153018e03e4136826f202a3bec15f80af033603ba229c0b1003203ba207c0c701f205740af82cf05ae26841c0c569031e0dfa1bcc50305ae14ec7c942bd80420f2c15dc0ef052b047404e426d82ba1adc35a899d0f0a267a0cdc0c702ba03e415f816300322142063c2bf05a6058c0ae815302be0b3c16b816111be211c14a80c7129e1a140cd85e70bca243c069894304d608b4059845b167206dc4768785129606f480a8efb01de00842078934836f007c0dd82bd01dd066e167815f018e253c34186850b72057446f829510120afc28182d7129a08d423081b71f26252c1368653033609ac48785ef0a29066e0af8163108e06f423082350d6a17340ae88df09f2054c163874b0e7e1f5c38f86330cca14842918601126a23b435682bb033601ac036890309de25020cdc57702ba057c46f81530c92066c48b817112050aee0af815d11be13fc28184cf099625044a38319068909b60af82d70a06031c4a782bf129a08d423081b71f26252c16786830d0a16e43378557038f30fc2d38c3a836f057c4a686b5059e1a0c34285cd02ba237c14a8163108e20240a9850305ae147c7c186330b621f5c4a581bd0e9609b40c788f4833b13e416386530e0a1dba063c15d02be237c14a8163108e0afc281867104e2031c4a6823508c20aec33483790a3e06740db81b1037a23d4481894b0b22071a0cec6710cd2118411a86b302be058c423815d11be13e40a982c70e961cfc3eb87bb0e3e18c430086ad0aee17cc7ad894b0b1e16444a0890300da06721bcc671046a118415d86690d66057c0b1884709f2054c28182d7058e3e4c4a581bd079a1d2c16087d7011e400c1bc86311eb618042bb86ac86f319c4334815f05ae140c7c9894b0a4224d43f787d702c6211c1e68461046a1acc0ae88df012e054c2b3855f08a60de433f84f10b9e174409f8783009203ac3758f0c86f3118427f84f902be140c163867b096a19944a1860105e61ab41c08389068200ac1d386de85771acc0af8163108e057446f809709f2054c28182d7058e0aec354809109a20de428f8f93129606f42d38f7a86f3))))) (q (q (q (ReplayFast.packedGroup 6 0x25c0a9850305ae01bc04884c30f2613c43fd8afd0dee02642d885770d2e0ae415e819d12f6007c1bc895a8133026c12580870cee11840a9815d02be01ac46984b1033601bc04884c303b101be04d824b010e19dc2308235033605740af806b11a612c40b1884d02a6140c16b80c709e201bc2d881ae80df066c04d824b010e19dc230815d02be01ac46984b102a6031c27886f715fa1e4c3ea823502c62134405850305ae06ec4bf82031f26083c28f811f12ce18cc08381b100de173c15e80991302065c4bd420382ba01ac0cd809b0496021c33b846102be234c2588153018e0766278823502c606bc42641bb8336026c12580870cee11840ae815f00d6234c2588153018e13c411a8163109a05640d7c5390032067637b8afd0575031e04d80870cee05740af806b11a612c4405824b059e0b5c25f848108fe13044c1897f02b2261c063819d0b2a06bc07586830702041a075c69f01d506be0ae8319074e25ec2908c7e81d713fc27c82cf0896171433680eb07f90676230815d02be234c40584f9059e0b1c35686ab0c0218640c0855b0cda145434285ef0b9a17b44b58665130202bc7df418189f2140c1da843d18f5031e035815d013613044bf81590a7212fc4c1824b010e19dc230823502c621340af88d3101613e41678503058e147c06386ad0d56180430c86310faa09b44bd8319205e156c38286850cd9031e28f806b02ba261c04d824b010e19dc230823502be234c2588163109a202c04b8577023e1a3c08387b904f61c1c09f85cd0ba215a44b580c706fd056628182d70b1e16c2043c19b02ba01ac405809b02be05640c08087097e130c4c181b70121066e0ae806b1016025c0af82cf0a060b5c35b86b10d662d0c4c3809113163e4c0ce868483030574035815f11a6202c04d824b09fe0b4c22d845508be26044c1897b036e02440628539032e060431e863f0ec2185c2f2896b12ea041c13a80af045a0a6c3ca4181818a14e40ae815902c6213428f853d12b6007c118809d0dc21c740c0419782ba058c426815f11a6140c01a8039028625f2062c50305ae03120acc15d02c6213428182d7079a0f2c4c3897b018b14dc7c94087813605740af806b11a612c40b1884d0496054c28182d70f261d1c27887ed1eba2bf437b8087130e3e4c3c2853712b625ec0dd82310579021e04d815d02be01ac46984b102c621341258097059e140c0de80870b9a1a1408385670ad225f41bf80c51302031c4b5822d035e0af401a814312f5031e0ae815f11a609ec16982cf018e00d417a8141815a081a063c2cf05ae065a062c15d02be234c16782d701620adc39e408782ba058c426815f11a60b3c00d898b0d0a17942f3898112d608b4229406b8136092c0b1815d02a6057c167816101f61314420806b01221ac4043892b079a031434186850afe17342ad80c70cee17942f38925120a034c255845b01661d1c5e98f7d090e1032063c15f013603ec043892b098a057403580910d620b3c06286850b9a1a0c2bf855b049608d423085090282031c0e341418c4e058c0af884112560f340a985030a3e14fc31987d50f2612b425589211db22492062c0c702c6057c04d80fb1082021c49583cd037a057403580910d620314262824b012e054c0838669095e327c2d38c99028219dc11a84610e921e4c33e87d50c6505060b1815f10822dcc010801f123e14f447440c782c6057c04d80fb1082021c49583cd037a057403580910d620314262824b012e13fc1698153059e15dc34b87f90ff6207c205851f027a1a0c08384af0f26118433b80c70c7d04f616785570afd031e2e687f50fca1fec0a9815f095e19fc3c9827508b624142f58924810f05740af806b01221ac40628163013603ec4208807098a092c04b850305ae16c47c985770a3e047c34b81070cd21fdc3fd87fd095e3e0404386770f0a0834474408782c6057c4208153046a118431987930cfa0f043a589230362164c47f406b818a058c0af809b01f6210440384c5012e13fc169815d02a6140c16b80c7125616c47c9820f0b1e162408f88ff1246021c09e8107036201ac1e08bbf0d661a7c7c18bbd0c762ee433b862b0c5a289a063c15f013603ec403815d02c2031c0ac81410ced05660b1815f01f6210447f83cd0d6e1314125815308c205643a28ffb0cf105660af82cf095e24bc0ec8682818f031404d80fb09f2057c16380c70d5a1aac300819b0cee0564257892f03b3194c09e41598136092c230823502c6057c07d8841079a06f435b80c5098a054c16782d70e921e4c3ea81590b9a1a140c78fa28337057c07d880702ba05840a0c47b036e039a063c16302be03ec42083cd0d6e201c262824b02a615dc2cb8599124601b409e80c70cee06dc49384550611031e23080c6827b057c40382cf095e12ac497892501d716b434240c782c6057c42083cd037a1adc27f81530a061e4c3a287b90ee2102c1cd851f0a420c441a2891e818b058c0af809b01f62104403824b02ba0ae4150813d053a0a6404888ff122a083c23d892b0cee0f3400c868c813705740af809b130a03ac55e80c505420a74048820f145d03160af809b125205744c288230a060b5c0758abd0b623e4c08f80c504f612f42bb8161116a031c55f8461046a066c0b1886b012e054c0a0809109a21a5c3fd87fd0f26) (q (ReplayFast.packedGroup 6 0xdfe0e0818686f334ec2a98d408663152c1b68f7085ff0da439a82fe865b0854248817686370a940bc431989e610a217ec4fb08510bd60b0815f019d0afe15f8d2903ce352a175c43106760c7a16ec16d05b31b1438b42d185621aaa160c50b0a120a3405e866685771de439582ba857f07a40f68d20857b1c6439482bb857605b204dc1e907d6026c3b98f051dba05bc2b682f0857705ec81181d2857308740ef42b58a9e1d345db42a788620c7a142c285063d0a8619d829f886a0c7a14dc42108de033a14bc509052d0a661d38fa0852f0cec298807509ae166a14ac54f1a490a4e2b88368829312640a4832d06d109de3ab8276850b10ac3f342799e0a1c8c77f42598a9e096213bd02d05dd09d60b685d30a5d09ce2a7836d13d1099e137826704e30bc43ab87530ef21e942b1816e84cf15942b0816f04ce1772137cf0b0f0627a43d287790bba15b40b7426d8aca15840b7901704cf1e9438b42658a9a153c6af425b874e41a2126c1e91a85092e0eb864f046308243438624845b093c2448f16841f129400f420d849e12247964205874e0c747d0836507d20da2101cd27081235820ecc4690635071e20184051a5106ee23b836b06cd06de2a5879a8367154430541b18a9611e20d7c54f18e905a60148168833b09ac133419b86660f220cbc5bb1f5d064e2ab8f6c830b14640c2401b897a006a0c4c51b001a107c7c541818aae1b220acc02f0569054e00481b28293156c16e4143805e1aba0a0c2b30e1904f623382d8823f0a9c2ce410d88e640fa083c5c903c503fe11b81de81df146c21240eb834605e2063c22502f10316331825e813b1c3c0a4409b83d21b1c1f540998c520baa04bc66d0cd216fc27740918ca2317a047c5510f6102363448610803f05740af8115003e2fca033c0671749021e28b86350a7d01be28b86350a8101ae3c3858280b32b1c1a74049890a3b9a01dc54d0119007e27f82d302c605740a9815f059e058404b809b00d603fc07e8887107a007c47086b7037a0f3402c803b0aee0124048813d052e1a0c34b88e50fea1fe43f884af04e21f9440f87450cfe102c23085cd0a3e18fc4714049807615dc02c815f013601ac07f816302ba03f441e801f11c20f3435b880102a60b3c024806f0d1e1ee43c984af0956239446d86830d0a194c2d6406f813601ac07f80fd009200ec02c815f02c6057441e801f11c20f340de86b702c2221c04b84ff05a6054c167851f00de180434f868311ca12bc13885690e8e1e2c3c9837f0fca3e0433f85cd0c7e238c11a852304ca0b0446488cf05220a1410e88d080df147c024815f02c6057441e83cd037a1adc0b0888709fe0b4c31e88e3046a148446a806f02be058c0ae883d02c20064443406f82be058c0ae883d02c2221c0a9850301da1bcc77d86cf0f16027425684ab006a235c0a188da807700ec0af809b00d603fc0ae80fd059e1a14472801f11c20b5c1c0404982be05744008161110e115423088dd036e238a01dc05902be026c03580ff02c6057407e883d003e23841e681bd0d6e20040b08887012e054c2e6803b11ca12bc138867f0fda1e4c22d845508c2236c46e88e30bd606dc4678091045a0b4201dc5cd00b2057c04d806b01fe058c0ae80fd107a007c47083cd0d6e058444381530076179c2f888e311b608d423084ab0f163e04319851f038d00ee167868300b2057c04d806b01fe058c0ae80fd107a007c47081bd0d6e0584443809702a6140c16b82c7119e09ac116806f012215fc14b855b05821d2c04787fd0d2e15ec46681ad00ca012401a83850326235c01d837e80df057c0ae88cf059e1a0c2dc8163107a0f344008161110e13e40a982c70d5a194c30085150b5a178c46d80d311c612ac059810d0b4e2f7a02cc09b00d603fc0af815d01fa20040b0888709f20b3c16384bf0986120423f84c111ba024446c80590d5a1aac30d8619030223442ad85150cda1a142f685ef11b6233c06981dd0166073c5e4405982be026c03580fd01fe057440082cf00b209c413588e5119e1a142f7818880b301ac04d80ff01fa05740af84c30122130446c8599119a0a4c2ca857702c2221c40084bf11ba06dc471823502c620f400f88e1079a06f40a98f5b0a42235418c80eb04b605e200fc09b00d603f407f815d02be140c16b85b1003e130c26080910b1e236200fc09b00d603fc07e808700de05740af88010a060b5c2d88f93023e239413884af0d66147c0b1883d02c2221c04b84ff05a6054c3c984f10f161fb437b875d0cfe173400f88d500420cc4173805911c618ec5b9869f0cd101662e6815d02c2057c44384ff046a173c077805911b5007e2e6808702ba057c400850305ae16c47c9811f11ca058c41e8161110e0b4c16780c506f2238c46482350ba2007c467814101dd021e0ae816102be221c22f846111aa0314471406f80d6057404d80ff01fa057c400850305ae16c47c9811f11ca09c4359857702c620f40b08887012e054c27483c10796236446a81590b26031404888cd11c60a5c0d882351ef501ae04d809702c605740a9815f059e140c16b824b00d6202c469884d0336021c33b823500de13a41e683c1130e25fc2d881590b2608142bb809112ce041c14f81b104f63dea037c09b0496021c33b8461046a066c0ae815f00d6234c2588163109a) (ReplayFast.packedGroup 6 0xb3c163861a86e705740af82cf058e0f0c1b9477b800614523bac3f1003d186e12e861a8ee30894225405780ae3f5235dc6bb16ce0c9c636418f859e0b5c0c743b589f2058c0ae85030102020c0d583b48edf11dc77346d384ba007a20ec0f3083a034220dc41b00e918c6369863081cf11bc073476188ee024a3aec21d0eb50b5631e82d508da0fea3adc177038205e215cc5c305711d660e480aa85530aa415282c50586081c0fe87578b7a078a155c2ab01c907be11381cf03dd19b63ab8dd50cda3a723abc7571d4a122c6eb4757890e12146ed474f85c63f3a3a6c74d18ae2f5c2048c8c8e9b1d345e5840718c11d36201840517c518162de86048bdf101c2f74213842607cc0ef41a9835216aa3a5c137019d07862de81e08e931d243a5848709123a523a5ce9709163a2a3a4cdd31b9e12146e647478e8e36cc6d584851b511d1e705848b0912380a1ddc77b07750f4e1e98593208d1d161a984a6809b0134003473f8f0e1ed239ec21b02e51c8e2dd83fc848316e42fe85f508e2090431e471f886a03d4070471788c61c5a38ec31d08950fa61f48f8a869f0dbc1a743e9861e0fa41fe471789a601d2389c4db07711c3e7c5846300e91c3619c90090a7d1676201859c8e0f06340b7470580623692300c3d10c010b0616682c08293156c0a441178a2e045a342c5170d090d9e0188366898b00c426246f78a9e3f4237ac7c10e9d076623981d88de704a408846f189ee336a376c2e11da11b8601582048dbf0e9c18e46dd85c6156c787456d857615b236acd430d9f004466f41bb8efa1d5c0dd46c9874e0fb41f5847708563d4c36f46c785c63ffa149c02f0525045e2db811685d3154c1c785070fce1d6c76482e912f11b161c5861c8d63004c66846af80263382356c01319911aae2a984f08d3f10b4301469d8efa1d5c20181ba86cf156c1b344c58ab61312137c1e504dd1a6611181a702f115162a281cb0b611a5e0098ce28d2335942a98d5e8d1b10b4180468789121e7a342c5b70c6a17d22f5cef50fbe07542f5864c8cfb093c799467b8ab216c2189c7990fce3b7418946799c7a155471846779c7a154471b46758912121c750466f885a0e3c5d3466d89123a82333c42d0d72155479146659c121544703464b8d12192a331c1c90151194626e86a48c9f34d4324c01119a1191e2aa87828c5f0acc356462d8aaa062a315c551134518462a886108c4f34c430fc0111991026e201809a8c3b10141b2836906d611dc79c87008c37128c00f46199ca61544726461589fe185230bce3f0aaa394a30ac4210799184e72485511c85102e201840a82031be4080426183d216820c5c485031641c2107c2c7059e098410745ef83d6083205bc0b702d9130e10485ee85b30b6426145a185761e0a29dc3a91f4109de73085b91cb9026e0f4809b057610ac13b42ad855a18721d9c3b316fe12b42d0853b0639184678587c90119182e0088cdc8c0313d41eb84a506c517fe0088d3a8b2b2edc2428712872716dc1c9458b849e075a1c9c6350bf5021e2c585950b6e021c31a83928be718d430e45f189160d3a2f7c42b011916861d981ab0b4214422f6c5fd0bea090416a42038ab6080a102c559040917ae33881e50bf9179e0f58e008bcb004466a45e38562166428045df9a7a17760088cd882170ddc0c6810a8b6b152c7c745af8aa61e0a2cec4091b0914de2a785368b2f05fc261458f87620e8c03a45898a9e3f12277c1e709dd160e0f3854b09dd148e24385530b05131e26381d68963148c25845838af63cac8038eee850b154c142457f875e3e822bdc5530a0d0d9e24f8366879b0584167815f05a607fc06942f1831a0ddc08e84e905e1080e1e68495040515e62a58d88895b0c841d981ab0a222dfc256905c879b0da41e6836686570cac0d8429382860a4a2b6c77d0eae102a291c40508190a1620282850a4506ee17881bb07d90a1619182848acb093c71e41b7871606da2b1c32b02fe06c22b0c54b06ee063481d42ad8c420ab428042938bfe0ea4149455f880e0fb2229c18108a616bc2da45398aa62a52277c7831e021de427741d198a6074229bc54b1c8514c61928523880a41d2278c4870a0e3bbc7958315862a1eca277cc53098513b62a7836d20a113ae0098cc289d33b9401f44e7831a3e920dbc199036d132620284c889a30ddc37a44cd83d2079c6c544c98806362a263c1030dfa1ca2133c40903da099a262c49f06d1130e0f3816c898315347fa44bf8026334a258c1e7057912be2a58e28847305e411c8174895b072424144ab8a963682248c54b1c3109b620181e904d9120e0ba8179042a061a13ac17f04e9026e201809a8217141c76587990e361e84782810b05d9120633f84c720f511fe1128176862f1d6418b40b78dba02da23dc24f0a9a3c0a23ccb9f21310ede19383b688d3153c3c144618f061de484c44558a9638da085c10b0ae5114e284869f0af20602227c403080a366a214c4630845103e1b589e8881b1c6c795840b9ffa0bba101c02b040601d41ce8364879b0e94101427183fe0a1c068407b865605fc03d411b82360402137c17b02d909b6137826d04e10f2e23983468793004c65842fd8562187a101c37d00e9071e0e3820282d30bf40b4431b85460c6a1e3c77903322e8c0b6439b81e203740bb838182f2))) (q (ReplayFast.packedGroup 6 0x5a175cfe305d601d421c857e87ab0f543ac420f8e6a10fc0c783a9074a083c1fc454788ce0392289c3f10bf9140e222807489ff093c67144f981621b2a1d0c3a100e90aae155815088bb1d04091441b8b3a38942038d7e8833132471543c3878636921f4c74100350f360a581108787063468242cf801a105416743bb89aa3e82002c0051ec1049e07180e908de049a1dac14b01c50e0e7d4908b087e0a8426a875100e90b4611284491f420c7c0bc817705a20d6c29e803d0bc6188a168c4f308e200f4311859905a101ae2d3806b1ea107ae1b98ccb199e07ac65a437386e633ac0f68cb886e707a40f38cbc86ab0f3c19e830a869b16ec20982ce8683144c0f14329859608fc3a542ff88c6112a17ac4851ddd0b662a6854f1c910b5e2ad8292859f0b3c1fd418187a20f740c042d383c6077c18d827d00b9005e00b8604859f005c1f442c7802e1c3a15bc01708350a5e00b82fe84bb005c38b420f802e0eea102c0170b1d080e00b82028293005c0a44201802e0a5a0cdc0170dc1063e00b820482cb005c20c4163802e15c20b0c0170c19057e00b819a8047005c011415d802e059209ac0170269048600b8120814f005c0534075802e01d202ec01700b9053e11281770c4214cc12285e908da18fa02cc555090a01620a1c02d029e40d209ec14b110a04e60718127847603d207dc2df0a361cda067c00d019d03660c68bb281a70e3c3ee40958a9e0d32033c02f0bc1016e2aa8ad0807b16fc310403783d20b7200fc54f0f7d00762028602802f04e4614801700b6049c618401780b60b9400b80070a0613fc0338127003a0d0400f832900261e04013818f070600dc5a2401f802e1b1c3c040178a0613fc033805b024e00741a0801f039a13e40b1815d059e0b5c0008781076a020c1b984990e8a0ca400b82b7002e00de0b1815f007a24cc436803713f9007602d812700ce007c04a8c2507e20fd400e800101a5007627f850301b200d41a18017002600745ad40d980020b940e6800f079a145c28a835d0d7a1e0204ac05b039a0b4c0af82cf02c20254068841703fe0bd204ac05b00ce049c27f82d302ba140c16b81610686025416480e104121e0406c8171035616c42a185470a2e18ea06cc2d3059e0b5c163817502f630340628bc6812b007c033815d02c2025200fc2cf003e0734163825d02ba057c089802d0f0103160f382d880cf016c033812709fe140c1a287810a32016c06c8067039a0574167850302c2038c58a813d02860fd462f80c50d3603ec000802f0401031616782c70189050e16782c7003e0ff42e2825e827b05740e6805b02c2038c16382e5059e0bec1f88fa70da503660af8161082a0d52033c05b039a05740b0806701c61e0400082cf0a060b1c01680270d8e09743ba80d880cf019c07dc05b024e0b940e6815d059e0b1c0b080e1000e0824006800b01a603ec39486d30dfa11dc24c801316a22d345a2867d16e503ee0e981d70492007c24c80fb03ce2fb41278bc081f70b4c16782d7058e1cbc1278bf081a70ed43c04067839a0dcc02dc05b062203ea02dcc3100b630dc0ae816101c2038c104842b00ce04f4616805b186e034c0ae816101c2038c215820900ce04f40a182e1178a10141f587730efa3b7439581d70492007c107835f0ebd083e00084f909462a142028a290fb20ddc5c6414384120b840e680070786083c22e801f0d7611dc0a1855b07de1df439581d30b5a18545d0801116991856202861d03ce0e9c60d854b0fcd16b65e681e7182111760e682cf058e09721e1c15d02be117209ec1cd02ba057c09e8b2b078611760888a7b02250f0e09e851b0a0600040188201870a0c3a033c16102ba038c21580e10412073432280d300b630dc27f84f905a6057c16785030802108c03383eb0a3607943be872b03ae092400f813d1656044434d861b006216e437f86570aae17dc1dc866b0c7904f63c2820e81a7016c61b81cd09fe05740af850302c203ec17080e101c61914104842b01a6100420f806707d607943be82f50e5600040eb824902221aec10786dd0ab616e41a385ad0dbe3faa069c1cd02ba057c16782c702c20344069800103ca074c3948f2b07de11dc00f811304b903ee27f84f902ba058461280f98ee2038202dcc37039a057c0b0805b0c2a003406882f508020794033c15d02c20384071820908563c5202dcc3700b62f445f2815d02c203840718645041210ac09e8be9178607a404d81d3179a1c943e28a4117b60b7419b85190d7d016e02d80f9186e07340ae815f02c2019c63980e101c6082421581d30e523cac1f7847702261e245b680111771019e0ae816101c21174071405b839a0b3c169820109fe109461b816302ba016c5fd8c0703d6101c42f896f0786050c033405b986e016c07cc1eb03ce307a02dc1cd059e0b4c10084ff084a058c0af816101f210142038c6316da016c4448019107d016e27c816302ba057c0b080b1023a22545cc80fb00b6128c45340f982ba057c485896f01f603e47964789828600b41e1461b841e05740af82cf058e186c12f803102211e1637f855b0785083e27c820e861b0c3447c46bb800213e40ae815f003e0444251464582ba0584322432986521aec6284781802a004c5a443298d76316c1948b5a8c3713e416782c704be128400f43c389f2) (q (ReplayFast.packedGroup 6 0x20843ff846f0845071e158848d035605c426b865f0da2145417283990422042407b82df0ef6195432081c100ba071c226847d01ca07bc17f842310360a2c40141ef889a0b9417185fd072a18ec08681ef08ae116441441ef904e114441541c783820ac402e865502e2135c32f86d10a2a0b9424681ab0b220b8c3bd86410b1a071c17f85fd072a07bc23e825083df0ac4246859102e208cc1e080e508ce14fc1bf40b3816607ba1e0c17104660704158848d0b22091c3a2439981c24044074439581ae04ac25142ff85ca0b7c17182ff0946039407480f7021211bc21180ad03de207400d8804838f17a417282df05c6204c1de88171036071c17f84a301ca03a407b810908de200c211828b815a006a0e3c81b05ca0b7c17182690bfa205439c84b50ad2203c145880301ae055c0e3852b07320e5474f43bf8d6e1acc35a8b2e877b0efc1de83c114b20f7c43047458a7e061a231ca7d14ee159c53140e788c6039a3a0c74114ce29a42e78a6a8e831d143a08b048e8b174c2ea8b128e831744583473b9a7613960088cd689bb139426e81ab20811ce67438e910722355239bc54f0c25102639b844f08123a8a39bce851b2a0fb4743406b8d1201aa39acad714b6175457043bb888a0eea34fc4030d3d1cb621689308e3f0e442d942b9801a105415c46f38816141a318c22b0c611b2e284840503751b0610d80fe8beb17d40ef40a3805a0222026c04d014510262048d9884f309e4236402980521bca169c2e31fb503fe3ad850b01fe0b4a15bc31d056e0c7a35dc3ab00e90a9e19a82a68b47090c2d1406b8a9601aa331c1ad0905196e21a80748ca70b140c3464b8a9e1682317c01119e5188e0088cf088f311e42af46219e0e157a2fbc2bb11f515162a2853e81333e84191809888db07a422d423d8bee17f4236823c8beb1c540f145f38e3e03a22b5c22501d1116e0bf816c839f0a440e740b188b602c2024c5550091050e27a814284f715542b5401b84f6006a2f3c5510c950b0616582c08b67155456944b7896e1b2a2ccc5b70be5048e2e281228a7b146435d43938a2e0e4a1bdc28306f51376272862e84030ce410044bd8c6a16dc28b85f505120e4a1efc3df0cc507160e281748927086c072445d85be3cd2105c3db0385073e0e7820a8683063468b425389b613742cd423588de03920a3c2531cea051c6fb413f846a04fa135ccf90b4e33da128c0f501c907be135829103de073c396873904a10676148819c8037006c25e845c84af36e42168dbc84a7094c0f381e91b35094e2f38d78824f049c1fd424d849a34d20dac1b50b65088e0f4818d1e1105ce24980748183086c016814b065a038411180c104ae01740b981a103920202060c1db01820d02111c12b04a6044201ed06720d2112411280c708fe03a429e82af0c46166401e42178446085c02e41f583ea07dc02e44998ab612641b040918ca60242280c02f031d13e61b886c088171c6c795840a897717041ff403da0d2112401e85010c4512e61f58d3c858f0cdc163434d8002146c1a644b789e641b2114c22909f1106e0ad81570e9a211220cc419083612d425b893e8837106449c84bd15dd106625984b9097625121f4c41b0832393a1bdc65b0d050b0e1f482c2820f172410d810684ab0dec03a40c3844a188407280c304a91cce1b0825d1f4110f62e0843c8e47104c391472f873a3b6a29cc5391d91041e0ef81070e2b09f418d875b0e291c9628c82ce829300bc0a44717887201d2045c40703da022a38ac23700b917ee284850f0bf50f461e883df01050d561cf8364858f146418f831d06aa146416343c58a160fea1d7c475078a2a2a17ac55505e90e861d783a08e23098c0ed470f8646100c77146f783f21b9237ac6990eb601722d5c1a70b551b8626984a6886f038421b80f485730e44388830e8423136482041f3842207cc0ed41a5804e052c0d2805d026a3dca0d2c027034a027c040421384260ae410e875d03c615c40bc443d887a1b7e1ff86d387f63e843a884d508d601d20cec26b039e067439d8250840700ac10146cb89aa0f3c03a458f87be163a163c4db058d1afe2ad86fe82e706840b946bd8eee1d9c7fb43ed880e0fb43b98f2b1e0a1bd235dcca10cd60cdc15bc4db056d1aa608c869b82260f1614083c489ef0ddc27b467d8392028a185c31d1f420cd428142b7801a0c2c7c583cf056d191632e807507ba166a31fc08107aa02220ffc3fb01a30e6c06a80d1046e07fa138c39b04e203520ffc28703fd14be38a852e813310ac04c414f8a1611040a782c88c673b7477686f688bf413406840ef81de108a091c49907f900ee1b8803a816302c425b8122858712f413d812481db0084114845f01d906b616182cd035918763358ca10542136c1ce80748c3713541dc461585621aa2306c36106c61424000830e8c0b146478f86d7048a31bc6504005800a063a14dc46500e9000e17282df00060a6c06b45e98d6e1acc41845e38bc620542e8882c8bc717542e788188bc316ec20b83fa8b6308bc31945ad837a14847ad459d82e2150a0dac63900e9048e0da81228b1f0b2c1668473015603d4054830980123b42036c155078201b418444cf81ea01d411d84db01d10c26267830888eb1ccc7d3424788ea091c31d457f9bd20634687457184fa0a9402e40178436) (ReplayFast.packedGroup 6 0x344c6de8377031a047405a40a98d7e10ac19184c505de1d4c79080a8815f066c1d38123015e126202bc3a7063a0b8c0028f830ab216e428a845303361afc14c84650006131428083470b520f741b081330b3e166c08f86550ade334c02b80111a5d015e0c8801119fe348c036811d061a0e32002c00500ae066c2ac83a705320c742328fe301a902a61f580a91a25035603a838909a60d82002c3a7063a0a642328559000a1cbc06d857c816b13a417640058a3a0e9c18e8559000a03541b083d7016a15f4350815e81ab0e9c18e829908ca156424a8644816b0e9c18e819b0b5102a67128ded1b7a0bc46c24003874e02d42808559063a0d8424a829908ca01d41ee859b0d46167c054800306660ce4262856f0cc20b8c32e851503460cb4596805d03f63f0c13840b586d6000c1d385590a020b8c18e8fa1088a10d40cd83d702be0d1c787831d1f420c8c7d4842b03ca02cc2ef86271f7201b430184030d9d01b667e818d1a61000e05483a700da0b2c05a80d501ae0764140828d00060c740b183d70cd2036e3508074819b0c747d084450241000e1d381d90ab20d8424a831d053201d41ee81810b3e166c06e865d000605da05ac3a70ab2100481e8203063a0a64191842b015e126439983330a0202d2057c31d05e602ba036c0a900da0e9c2ac831d019a1cbc1798732819b02a403683a7207a080c14c842b063a0c8c2008501015e126405ac0b305de1d4c79084b90d921772059cd370163004466940af8b520c72054c001031d01b61d384c501aa035c0ec8203026d01a62ac82530531015e1d3866a809b12b419b8b6e8087086c0b0403386da15d2010c1f903c1000e0268033009a0084001850d056212342c881ab0aee198432a81710c82070402e82690b1a01b40548211048e03dc084828f019a0efc2fc804301ce02d403480e506fe147c07a8191089a00d402b85b108321f343e98f5d103e0494425868f12a901a606d8069128a224c49780b3123501a6117815701da02bc0588d2910fe01a458340ed9172230c457883b037a0672073c2b1091a06ac10880cd021203dc2c881c100ba09a42c6817101ce036c0c3850d09ae147c29a81910e3a00d402b844d0586106433f87e91f023bec2d88849126e2244076891881cf14342bb81c100ba09a40b880e506fe147c07a8191089a00d402b82c3083219fc3f487eb1f02207c2d888490d1e254a021c04d0caa0ac42468003015206ac10880cd0bf216441df850d038201743308109051e163407b824700da0084320804301de064401a82c312120ef407340ef80ba09a406d81870a1a135c28f853503221c7401a8057089a0b0c20c8889027e2442073c50d03820174134817101ca0dfc28c80f50322106c226803500ae0b0c20c84811219010e02686550b1a010a066c53306fd02a600184d702e2163407080e907320c7429a839b0219010e0218a6a809b000c158848d0356198426b8655038201742c68171009a02a407080e901ce0e64077871d04020e6a054c50d02e208440878007060a091c077842904690086001850d056212340d5866109ae19540e0805d02e21734010804d015208440878007060a091c21340a981d2039c1cc825d1fde1082026c49d07e21374074402182e217340e382b1091a1644330865503820174134803300420134036c17109ae1634158848d03560f7c18e83990006143433086550382017405484fb08fa091c81f80e4809b0efc03680b50baa2adc5468b17009a21f205ac3bf152e2cbc5648883009b089c026406d8ba61744117887f15722a3c58c804d839e056c0de829109f900862e680330b1a05c40e386550e82000c28682b1091a16440d585770cc2135c0e0805d04d20ef4021806d0042043418e8399042213140878109000e0a3c07a804d030e13ec28c80cd083602d42314021856212340d585910b1a05c42e681c70caa1d041de850d0aee198426b81c100ba09a407080e5042203dc0878109051e01340c385190a6a064420d871d00ae113420c80b514de2924488873510c622a40108228816b173c5238a4f14da295c42f8291045616b2036c0030a1a0ac424681ab0cc219540e0805d02e201b412380e080db05c42c686550066000c28682b1091a06ac33084d703820174079824701d202d438e403380060ac424685910356198432a81c100ba16340b8849d07f610cc09184dd02ba038407a80b500660f8c33e812f0f5900ce286806d006611741c3406d825e015c1474043856212340d58591077a19541df80030aee19840b88a7114f229f452a8a4b04560a44036849d09ba25cc0aa850d0382017413480b514ba14842d68f5b10ca06e433e89e70086013205ac535030d01b60b881c1056201741348655091a06ac525822b03de198452a829108b2164453c80030a1a135c2c680b501e6091c074839912e61c740b1858f14ca2194259806c848f0844084835903220a3a0f7c0e111560844084891301ee02c205aca4b021a0c7452e83990a42036c318860714e5000e158848d0356197c26b865502e2145436882df05ca0e641088109016a17340018427038e178c0f7881a838f071c31d41ef8bc620bc2e98834838f091c2a340b5856212340d5817109ae197c368851505ca0e64108810901ee0b7c33086550c82071c4038811104a006c05680b5015e)))) (q (q (ReplayFast.packedGroup 6 0x3267d380c908e909a658a83ae81bb052c06e4263962a344212cc40106e9095e12c8e20845316e4114423b885a1f6a113cb151a05081e31a820683ff1c2480087d083e70c8c48e41cf86ee247202acfa700aa11d20dfcdb9000637020c7c00d0e9d05461b381510989059e2f28d3882a30e9412a815f053d04be6f480031bdd0496162815081af10041f380d681a30024169409988020c62024c1991fbe09bc39e400b801604dc6dd8dbd0092371c17a808b1b7236ec0df838f0eaa3702045c0c7044a41a40c784e3209101262df8291018e08948348449031e189415984e3044d002e02481cf009236ec00582570116002c04c80491b760a3c097826880ef003403b84150a162c44068836b0ede0492097cda51b7a36e46da850709de3bb46b7800d00ee1054287850b16220ae47c5836b1a5a3b9c4bc869308ee0e2c6e0812503563f5c068408b801601246dd82570115011e28d800d0312107c22e830f07ae0d14079841d08be04bc023408b801609a417f8dbc809337146dd800b04d2059c024808b1b4901260b3800b013236ec1348da5051e371c6da804903f9059e04c826903e636946de843f1f963284191816683e708ec6de4099801602640ff8dc503e636ea12bc3e5051e095c8388dc683e7086c0f981788423086c2fa41f39b72371c38f83051a5a06ac6e040cd8436144204ccdbb00160a3c13480991bc6041c6ee8485019a37841088ddf1bc612146d88cc702fe11e40f98d74842314f43358d750716188204ccdbb001609a40ff80990422022a0f9c21b02ee1d6c0c382c50596098c0f9408b851e371c6e184850ce6022c6b7853d1b7e18a42838f510f061e6479587970ef21e4416185d719860c8c13a409984221b0404c4211819a09a20ffc1071b79033628d80cc81330f946dd828f04d236cc3a38daf03fe36b429682f51ea235b41c58099056d07fe19b853d1ada1af42af40cd8b7a010c368400b84d236ec005803f019a37141088db503fe35bc167c1e70c9507fe2a7821107220f947ab81891b820c8c12b85391b7103366dd803f1b4a36d413480cd1b8607a432540cd8a9e03340fec4ef1add033628d854f0312107c19a8b111d960dac3b38095071603320b3cdb51b86330c6df862908da05fc297400b84d236ec1c68dbd007e002c6da854f0722369203bc00d0e4a10540ff400b8b8a0b7c28d834d08263d5c37f81970e460b3c003843b086611dc32b800b00ea1c0c2f685fd07860cf40f281fd060e0b341b58f650a8605ec2a78da51b82059c1c78076871b0e346dc439184c2370a1c6c2711b7909a62758268862706847a242e9871e0ba418983e71ddd09a61348db886ff0e5c17a414f8f323c1410d8b3102ee410c0bd831b06fd04de220814e807f171c10d81371659006e0c6803f003615d21c3c38f0455074638c872903a205b21bfc16d03ca076a1b6c403090a155429387730e1e1af21b0c38f05e90ab63bc85ae810f18d42db808705590d560f484031e59021e2db8229010e41a2156d06908920ab21a5cf211dd217aa0e9c1e703a508461088da6868f002437643199de20c3a186c3371f95012628d841f00922c420abc2df087e055c7d44305871e16ca17fc1970dc21c8a17ecdc90026331211dc23b032d0bce2aa8689071e179c2c0856706950bc617a838b200a41ca155c55505550b0e161831e85db0dbc5bc42c3885641ca155c42d20e10a6e2aa8fc4851716ec1454299a0ea1004101429189d636e2147c5551b8d0a3621f80ca85170dbc773902513d109a61348db684e3171411742698b1236ea0c1c6ef0c66141a07fc0ff1ecd059631a85b70a323284134870d00c6110c0c1821702ca12f2134c66b02ea0f4c36b4217842e017417e817884bb170c10e85f484b705d40bb81990412023c58d861084a705ec0ba81770332082421740918312107c19f833d0d0a12f434180750122111c2cc4251864e1a7a0a7c5c105ca08940a784bb0c4a145426b865f094d091e25e81fd072508ee21c84310a36104c0848074819716ec36980ca846b1724117c43f0dbd08ae2a8808f078e1e0a114c5170da1089e03f815080df05d4823806e8423004c66041df872e06ba09bc71503bd02de0f380b6808f011c09b4203887e0fe2100c4d3053507ee1c7907c83f311cc03a41ef88e201d20ecc4e10d49073e6ec8013198d070600984fe837f34b41c88dba837b0aac07141b9994219ac215838b00b5067621f8138833703d411d8f4a831f112407441818e1606fa0b9c24f03a9058e19e830682c30e7c35d415d887e003420a83c5061d04e609c80e882b70f5c179833502e60fe20abc125082a13547cb415583920f6c02780aa827f1a242d38eb4826738442b28db8824b10541fc4123882616ec1fb412187fe0fe42dd8318823f3aac2d38ea88237046c218839d0e2d046e76d84310e2d043e00582d2821b13ec212810986660c1c1e78eda81df3adc2d38eb281db0cdc28c854481af046c06b40e7805e0d5206ec02d20661e8a06dc66b05420812024c36b009102be655801119f902a61bb82ec80070e9c18e825b00063e8422283dd0cb501a60c68d128007000c1d385590b3e166c034861480af123c03a40059c5e3dd46db400380060e9c280819b063a0a640028057015e02a406acd1f016b004465b40a98646131405484051bda) (q (ReplayFast.packedGroup 6 0xb3c04b854f009a006c04a83491762002c0848d8f1a3e0bd4595829f05150426170800d1f4e18b46a3409780220a9a026c2a7012e079c00d80950b420aec2a485530efa1f0c37f8011009a101c78985db085632840c4404d9a86013472e4097854e006c1a480970a7a04240088261052a154c0268d888213006c29e8ca10cd60e2c2158337012a0abc6024097854e006c04b810904c2154c00881899a7e013472a4109812e361c04b8e57003602541a4851b0312107c37f81090a9e090458885070b422ec432c83851e5607940ff800a812f0a9c04a817f055a07a4130827905760b742a482490efa1ea43e18209203217640bb81790eb60c8c3388187063e0c74162842b138e025a156c2a70036089e1568227055f152437f8d8a844f0ab40bf879900223c140b5818d044e347a156c17f001a153c04a834905c21e645d880111e0a002c0b583591f4e01b2153c54f09de006c1538035069232dc1308cdf0a36062420f8333070a2c42153c09505c22ec4150ccab196e0d6466140338ce200ca00dc58900350a2e1c580dc839b0eec250401b99a607342a780950a0e004479583491762002c27782e1003635fc1ac8d371c5e0bd4161838b0672037200dc26109de2ec4170801b06b235fa00dc6411d961e8428386d91a1a0dc400d41cd8b1207341458d0d0542154c71484ad00a50a86713817f00f907362c482a1039a0b8469b84ad1c52154c18480a685430044145c58919a5000600082c684e318fc0ba4095812a008c6f640958046336414580111a7a013458a8e4d1a2601a41b884f91c9619ac29e838b1b0a02540f38270845708ac67d429980461772145c58905150a3615685968517008c71242719dda0af20c0c1811a0d055e264815684a712141b78edf1ff2016211ac4ef1afd081612786c283f30984727407783f201da101c5550aa63ae20fcc42b174d055e266856c804708d421f80230a7607e410281571b7507e621f8023076a3e8418f8751076207e20abc253040a384c0ab8271004610fc19082050c263f2c191843d20ea100410184771c9208be1278e43134a391a0abc20504e2008c21f832102ae37e2102c023045e0a841028fa8845f0d241178253804610fc7d082a7040908be21f80231f420c7c1ad83b108d611cc1da87a684470f6c1c441bd837a19920ecc5bb082e0b542fc41d18ca207647d041bf9afa0d1c1768d0a833b38742778d8c829b0dbc373412f8aee154c309411b89162692053cde71afe13bc70740238046046c05380228237046c18f8fa1074a057a090c4cd0b4101c61ce8fd8804708d40388003004634ec038800300461392038c071025e000421f82e1024104be000843f045e1d447e58fa90a1e0e940a6849b033a015a090c22f0ea23ea409783b90406138c50a8120825f0fd47d087510c3504960f3817280e3049413880711c320b840038e1f0aa2383c7e58fa906460d7c14c407180e234c40388d4100e20494138874f1a8e34b42a8824f051a3c0c6a14071824a0c440df812f037e049413882e1087a1d3c00380511bea1c140388df2837f049413881d106221d3c1698e61037e093c68b828d044639720e8c12504e20b8421e874f000e01440ad8253051637141278fcb1f520a34191835f1cc6080c0f4840110aa0742145c55104b61e0c0bd877902da07a4038828d1b8501c62a88689049e3bdc10481790332410c04782af056201c44c64253800a1544781828d1c5509362a8825b0f0605ec3bc86cc82af3a3c74a828d0aa2093c7818e90824b09c4011843f063e3e843a883230c360fe42008e2305de1c6c72190871c91038e3ad81770ca6410a05fceed017d029e21f87511f963ea409282a7014e138c0ab84cf01c5092e2a985551cc1090e2ae851483370d240cd41bd8aa61554706419b8aaa1a42092cfa91f9610fc15380a7037a055c0cd812501e9083e1668662804708d4011419d88e606f20c0c36f1f29008e138802280ef122c3ee824f0ed23bd43ef824a8047008c0ce820f051a090c6a685550c8e1de469985891a9201dc0c082bf08b506ce76589bd0c521a240d98253085640b480c4243869209941468d4304c234c2107c19d004634fa0cec19d0022077c7e381819f520e2c7e5834919de339476580a70ece06020efc5551c3d06760088ce30aaa0a34664826119bd06063ee800a80a7004469b40238046014a07fc2e101fd05761218328829b083c7d441158936060205fc5550be1014e11a830d0692014c05f800a8197004467a40bf887e0c7c1918fa1007a1d44175838b0692186c1018401017e3984717855320e902fe3ee87631dba0bbc7078e2d0ed638a2029c2eb087a0b940298de51bde379c6fa8d311be615441cb83830b7637c404789790c8e06641b7872b02f2341c1048359180235da029c43d06920b940298d411a8e351469b83791a6a13bc323825b1a3e1de40bd835902da33f4145824c80a70d24172843f1f420c7c3a880cb0772186c191814d0242080c7a580e306b2100411080bf022a097c0d6817502f6014c73081df1c5d014e0ae82ef00a61c6c843834082bb38ac686818d0075056e0088ce2814f10fc153815b02ba067427180a6856700b42249067076a1d4423983cb08ba04f214fc3a31db50a3e24e903904eb03241d7409981323c9203dc1e7080a01ea137cbb10015) (ReplayFast.packedGroup 6 0x65418985ab1efe017458a821b02f217d42878154832b01440998e3b13f638dc3448e3c810b012c3638067005e3dfc042819504361b0400b85f5038e003c28780e70a8a02261198088832b1ab40ca86c700ce186409b41958d8e019c0ca80dd0d8e019c356802f03de38a403d8013197507be7408e7f0e5a372a0cac6ad005e06542a88e1f1b1e01ec71741958d5a06740f880a7080a06160098cb6810b3dfc189804b0d8e2c54042821b02f217d40d3850f00ba055616383ab00fe0652042c0670d5a021409fc0dd1c3213bc6c440858d5a152c04281379b0a047e2778e14810b152c356819d0a961ab42168f190dde3c8478283ef08ee02140bd86cd1a0a342c1528d1a810b14640bb8175041202141e98efd1649012e13c804a8233063468140858a32019c017836305ee02141ec859c81f3003c36340dd8a9a398203dc1e7080a13bc15d85490375019e01783ad03560214033404b809601ec71b804b00f602360098cdc80f70eb45a7404b8586012a027c401012d012e06e8b1505c6036c363804b08ee125c1538209009e01ec04680a1814239c42778d9881433c2c79080ef01423642077c4ef1b01023606d808d00f715dc30c855119c6387c6c78e2f00f6396a050c7011cd10236046818519cd02367a887c501420b7c046801319dd02867858f2109de0fbc2168013197d013e10482e30096125c23b80db0aee02840738075009e0e2c077854b01f2046471984091e49046606d85770a9603e408c815500260dcc11541199e163c841f7842d036a364c1f68e8281f3145c07c40ef8d160902027c02f02fa013c1b240a1892e14241ae87a302fa06840b880a10cf6150c0f7854081bb00bc0a58119092e04dc16a857701de19dc06d86c7001e0b0c11182a709f6088406e820b07160b340558081033215fc7a887830f0e1de42c2858702d609ac08f868902fe3a9a09bc2d50aee1b1c00782230a3204fc09b422382c200bc0a1825506c906162778d84827f13ec31b833f0a8903d6017817d04460d92077c0db05aa00bc0a58119092e11dc2bb86c7001e0b0c1538209042a088416780f504160e2c1cf8353059a02ac040819902e206142a582eb1ea21e1c2c28587027e03ba175c5071e563c941f78401085610b41da8473060e146c0da82df802633b20dac4cd1e01061662f8519067e150c0c281b50b950b56017814b02320d7419682cf8586037427d80f4859315446e342c7805e0da425284d90589055673e8d9d0a523aea042c08502aa05d208cc119051f0a3c08940bd823202f4089420b84be1a52044c6010685020e01780890106082c1b142c5805e13d41d59034827b0a0425084f3027907fe0a5802d0d362a2a06dc1ff0aee041c06d42a9976237aa0ffc57703fe00fc06d4285811e2d9483a41ff83fe37b2137c6c5011d07fe1548285069207fc14a826f04f2036a142c2850553036c0edc21b1662410c18d82a903b50a2e10d80e316610a1614a80db038b37ac0dbc2930a1e08420c1c5530305036e06d81b180460a520afc1c50396149206dc6271bca057c14a82d701b6002c0d885231bd5036e6f2829502be036c16b81b11aee37ac1428de681b70a540af80db053e2c54683837105162c2206dcb1505ae0a7c01680db0296037470281b704e10b0e0a582250ad60cb421b415f8d5a057c15fc0231bd1057e313815f1bc906c604a8e0282bf37d40af81b1052a0ae63a384a900a207420d8c29503620ae215ec31d0c020cba15cc3a9063a14ec191842b05710ace7998f630c5506c66f6815f00a237d414a81b109521d1c0e8c00b049e022c0e88ac30d1237ca0d8c3a9021e19ac6d28d77049e12247d0831d08560c8c35c822d0eee082437c81771e6605ec0d88d0881cb168c21a821501c9057e31382b3052a057c1a482e1039a0382159cde5052a057c0ff80951bea121414f802d162a052c13880dd03320e2c0dc835105661d9439f8df282bf057c31342b78e5e3e8421a850282bf057c15e8e031af637e420286ad1bf60adc70442bd852a0ea47d0820106390ae66bb8ded003a379a100c2e3005a052c07083d104010ade2069086852b1ab46f4415f9bd61ab46f483a9063a0a540af42b189162732073c37d01cd01de1c78076855f190c1a542a58912093c346428189a61282123c4db028504de62f81390b95025e031824680ab0b9409b80c31f4d01160228055012d03867d3814b151611d4025828104be003c15180bb01c10a5e1728a8b08ea0a3e14082758636097a08ac2e5051d025e017849b012d012e0a58027151611d4140804b04be0a94040404585ca126c02240c38b82110406182c880ab00bc172849b04ea10441fc83fd0a1e0a5a022c055022a01142198160855b131403f82ac83eb07d437242ad8062127c35442a78296404c44242959656050a13cc0c10436052c442832d205504e628d84fb067e03e631c854481eb052c07a813901f20eac22540f9829604f40a180f8811b10b4046424188e60ed20ffcdf50aa237ba0c4c109031207fa113c57b1e560bc20ffc2250a0906262d18225070211fa084c01b009a0424153801101b63512084c54f059e042402682a70022006c04a83491762002c0c4802d08ba36320c4c62d1ad504262778349012a006c02682a704c200446a28bb1001600b422e82271b3d025e0a586a8809b))) (q (q (ReplayFast.packedGroup 6 0x9600e80c10049021603386c6809b080c75885511d5d0096012804d0109045e70a80951c7d02160128085022d03860448e32810b007409b814b004a021430b80e100520a0412488331109038607084a0810b0094042811799ce39c2042c01d005a0b8c1ac814b058a009436380670c320cb42d580a303420174095811104920a0c2b8812501ea045c0fc8084824b186441982a6817739344d28e50810b1ab46fe4025804a04dc04281cc80c3077c709402580c2009405d81250eaa39ca092c75519d102ee01280bb00c2052c09b856b08ee2aa2030c025003a049403090210356013c11c8313029604dc2d58b4f0052017425b827f02a5018600e812506b20b8c0948009005a117401280bb029604dc2d5802908ee092412f827d04fe1c24030840106d604bc73b89a51cf104be4f48e6f1cda0c147354125804a044c810813701c20a9c0128e1104120b7c21680130c2233ba05dc5511c3d00960128137017611dc00e802d02960cb411287550ad603d437a842b02560fbc088877d049209f4141872b022e333477f8e5c817704dc23b801d01760d641718281029616ac44280290412092412f827d03ae1c2412c8728817700940898e37022604dc01280e1003a0a9c2508221042a052c23b802d08ba1b1c0928249022204ac05d805d076a0684189842b0f4639541f7838b1c520c9418b412584123c5c2168e5e822706ac079c14b0145038626a8142814700b4051808107aa05d2012c01d004a03cc0a5802d0b560cb404f81a101c1027e2418081013e09c2079c14b005a0c4c7bf85ab01c301740958111022609241408885041204bc77b4025829615dc00e802d08ba0b8c0708477004a03d407985510d2e19da07ac0c708fe0cb40d0818681e700b400e82e308ba038423b814b06b20b1436382a704120884079825f022202ec55483b481e7052c016812b12ad00960a5801d05c60d6401682c506263dfc2d5805d0256044412480f3004a2212079c2e306b2052c016845d04123c5c21583b501e6058403a80f5043e05f41e883e10a121672025c6990626018c25e805c803b00746c2804b0766049400e86191bda2cc410d85ab034205dc0fa817b08c2393a092c01d1b0a012c1d9801d027a393406d8dbd1ca638543938124827b012c00e804d9c2a02540428e3e803b012c1d9801d036e0134005813d023e360a09ec04b003a06dc026800b0766047c3098e49091214b400b8e44809b09e400ec04b009a022c00e411f84962ec2026c2c3003b007408f804b027a36346c1804d1af904f6025801d023e0ecc09e8e131c3e089c70c413d8766042430984ee803b012c09e808b009604f41498549076600746c68d6f1b1235f46c786890912081200ec3a9063a0c8c29d842b05261524363801d014e0bec17b86090c1904f6042804a823f012c1d980f981b637ba042c3a9063a14ec15b8200809703e4719804b04ba0212025c0f91c66012c07c86791c62021413c800b0952033471e84851c76360471b86890b2a14b47108e39162a16f4687811d056609240f081e303ee086409886a712a1021607c8e3d009638c42428d811bd238440f38085001604cc092820d0e52101437e8e211e662c5468740f9809603e408f825d001604f46f68e3f1b0a394c70a81250e523bb406987551c9904f607c804b023e002c12e86ad0eaa0654244813d034e27346c441a7833a1ca4092857b1c3106767768f2b062a1f720cace490d56398208fc0f90096065430b800b1bda38fc6c28e5305623934288821b023d065602580f900161ab40aa86af032a144410d842d0f661df439582090cce363c0e98e1e832b092c0c8c6af07e60e3c04641558026335a09fc42d045904f63098d8309de384a09bc14b005a0a3c54540f984f202160a5802d009604f454581ff022604b413a404f96fe06ac016848303923072025c6c700ce012c14a8677010a09746c084ef1c21012e363806700961864356808504ba04da025c6c700ce1ab4042825d0096013c09f825d02aa154478580f91e42122430786b9085606441f485b7032a35f43808e0e832b3c2c77a824f03ae08c4361419184ba05542a887991e0a03e458a81911c2e334406c8d0a832312247658f551e16093c09086c30c9a16dc28d82ae82ab363c2c18e1e809f1b1c03386ad010a097402581551c3239846c48dc103ce17bc106804f1cb90556356808504ba012c2a58f0b1e42028407c84890c1e100404b81211c36157c6be40f983fa36d2050cd8f09de387a042c04b010a38cc36380671c6e1b1c03386771c7a36e46c08e3b0d121224361852d049204cc71c821b0ead0216042808980263362042c0a10d8e019c025808501ba397c04481f1080a3a643968dd08113368c3968d70810b0284042854b0112363472c85311c59022604286ad00960224073c21b02ee05e43ad8187034e0b2c11b87108113152c044879881431b1c033808d009602140508b15043617d40bc81770eb6143c0c382c700fe0cb2050c54b0d5a06742a586ad0dde022678280890e5a396c70f8d8f0b2e338a044cdbf1b6a35bc2cb8cc2810b012c042829502aa03e47198f7f0d8e019c01780a104361b0400b85f50112071c28780e70a89028633b80a11b7103be4d38e3c8143028407784891cf103e607c8155962a1b1c0338085009616ac35381910afe) (ReplayFast.packedGroup 6 0x3dfc2d5813500ba0444095812d001d008600e800700721d54010800b02aa153c24387e30d5d00860a581ab0042028a01cc01d000e14dc01c804b0016055424389cd00a32ab47738e2906e22c5468b404b8a6e141c7958225029615ac3ad842b138e009201cc01d0072002c29b819102a900e600e85370d5a001c0aa808d0072012a026c013054100e60a5802d009a01440148039013d0146189814b1efe04d4014404b8a0e3bb47608477151609240258ef6804b052c0128a8a809b13bc0c2404b84120a9c1238884804306ac11c81a90349007600e8e330112007614a801d000e008470886c7005e156c02580091c4201340a3844f057606ea026c55b05c616e428a8d8103ce0aec365404b8ab600bc3638e2100a2019c71b8d0f1c72158436e8e3480431ac414a801d0d8e019c01780210012012c11a807b03090086033800700420132028c1e905761a72026c2610f323b7425f80470dba01341bb809c809b4144378404b895e01ec2bc40478026337a01cc1a1004b0cb409a401d8d8e019c003855b05c6003414a801d1eda03ec18182db08ee00942488d7d0a5a386a012c12108aa00862a5808c803b007414a80070d7e2c54363800d00ce008470884910f063c2c3758f21004a00e420381ed0efe3c3468e4039802632e2012c01319d500863638067001a1afc0908455004207a415d877d0a9615e43bf8e5e8043019c35f800d0ab60b8c320802108ee0b6c18185150a9609da010c4ab03ce0aec3be83ef085a152c75e401d852a001c363800d00ce007417e86bf0042152c6e0402189de09846b9401d962a1b1c00682ad01e5001e00e8025000e00e41a383b3008e0134005811704ba394c7268e3f1a263944245804b1c9e008412480ba80971b9c7858f5106de1f243cb8e25036614f47254047807200741a38007004a1b1c01783a90a76003418e82bd0646180418980ab02b2037c0bb8ded02f6344c7128069039d00e60708007804a007401c80070766011c005804b0e6e01445d8848904361bdc3cf8e4480a3047c724404b8072012c0128007008e00741a3800b00a2022c24483b30e6e016408482531a1501661178e1280a30b9c70f801b1c91012e00383b3008e06f4012800b1762009400383b3008e07146fa8def05723792023c007003a0d1c01c82e7004a00bc1d4853b063a0af4300833b062602ac0ac84df00e9001e00380cd000e097401280470072007439b804b00161224030873704ba01ca025c039003a009400380470e6e002c0ca866d0f3e3fc47564007804a011c2548039003a001c28880510412012c33c866d0266208c1848e311c22343c0eb876d069d012e0238025000e002c288820900961d5402c82ab033a1ca42c58e1c80b3384c09f8e468097011c012800b1c920b642784007804a011c2548039003a0144003866d001604cc4118e3d061238c40a68d0e800f00e414a80470e6e009402884a9003a012c005848900b201dc0138009000e208c12780791c3101de03c8e1900ee390a03cc36102a901663968e4705d2397a025c047004a065400540478072009400e86c700ce011c12e804b0522122402c867700c338ec71b89a50f3e09240108e3880b3024403040478d8e019c00e8039004a0a5403c804b0a9a1b1c004806700b2122404c81331c2238dc6878cd506aa38e423f817b06ee0cac79d80471c6902760098caa81331ac4244824f06aa3b2c79285a10df2004c20081e50206337c1c9813b01e9016602c8db91a0a330c28383270e3602a203cc04b052201e433b80918aa2023203cc48900c204cc71d89a51c6d018639686ae80b30b246e0404b8d2e38f2023c401009500e6012801d0072011c1d981b700161cdc02c8bb11c45016629e80e6808f00e4012801d008e002c066825d0e6e01640308e2104ba04f471140619d123a5474c866f1d35016639b825d001a0184244807300b238c2039c72d1c8e0d8472f40618e6e0654750867500b31b0404c4047824a007201cc025003a03a401c80470952016400583b300a21cdc0308bb11c25018600584890766093c0308e2300cb022c08440618a7a057c0c48abd1c86169c7204059804a00e400e80e90766011c005873700b22ec473d40599c5e392429e8188808f0d1c363802f075214ec006831d057a10ac0028601062602ac0ac813b1c5e1d0c6db4039825e009400e81250952019402880390aee06ac288800b0412011c7088e1300c2031c11d8e1c808f1224127822d098e28bc265829d033e02743904039803a0094074812502520144097800b0072386470883611c2500e612787370952030402380771c42343c22e8489018e01e4039856b10d610ac35c80590eee00e40804077849e024468b80771e0616dc68c4091849e067438c872903ae08240bb817b0d99011e7118f031c8a024402340c1849e122439b813701ae38dc0608e3a81af035c09ece29060a38b206bc24f033a1ca40ea81e5001a035c11d8e5e81af093c244838f01a62b2c13d87690df6035a09bce311c860a94723412f803a00940928e3d1b8e392470f8487032a14443aa82091cce10b40e08f16825301442548027162a002400380050e92208a092c6c7001a12fc71040e9804a007414a80e909521d1c1d980511bca37d40e88dee81d31b1c0068de681831a241808ac308560504353822101d1)) (q (ReplayFast.packedGroup 6 0x7600985530b8a13bc65b83310e4a334a007c00120722e4c02b8413001e0092003c0070002008c70886b1000f0004011801f1c7a00745bf817b0a2208240d58007000a0d2417280c51b020c242bf8d0f01e605ac1b8800b017e1c6200fc01d16fe05ec2888209000e00141a4800105ca007c027800b05b2031477b824f1b1e0c2403e8d1a803f00742888209000a0d2416c801f00163fd434b401f803a001c2888209000a0d2416c800105ca044c01383090369007600283490002008c00e800b003e38ec71e8e370266046a00fc001000a0d24003801d00160b9400f802105ca0c2412585071dda0d2417f8093006611dc0698050803f001412580010692001c00f8f0b1dea00740058029099a05cc34b402986920bfc014401f800a0d24000801d00161574003802305ca007c0108e3d08f638e2010c24b1e163b2c2778ef50ece0084184802d01a600ea016c2611cc90086266802e803f0b942dd86e2803b0014003800100460b94010801d1c6e38d402583091b020a3466a401d804200b407b80050496001c00082e51e163b2c3ef8767137a0074056830908ba00cc01b803b071e007c0264037805a11740498477006e13b425f40379caa0bcc72c401d800a092c01087991dba1e0c3bc8007003a1a5c266816f031a00dc02c84ed08b6334a02ccd871c4e336c1db8e56806f2c5408c803b1a2a0a34655401d80420014003801d0053092c05384ef09da361a00ec00506920072010c001000a092c0038023004e0084016824b05ca3b2c4de8029061211740798199006600ec1c78037035e38b201dce5d1a2e0d0401d4037871e1ed2019c24b1cc2346c0fd8e2e8053092c27780a1099a36241c38d8c804f00141a4800105ca16ec28b85150aba06ac7c68511062600b45c980f3029641e405e837b0546017400082e50612009c2dd814b052e04b41e6812704fa144a002c0050052384c0198b7f02f614441048005006e00140148dea8067000400280290046016470980330a6e1e0a019c77900020b940f480331b060c24030403389ce099c019405785ca407c81c849d0296045421d8433019209a40b4402980020524000802300520004011829503d2021402285a0805f363c0b98d6e800b00147228001004638e4000802300ae386c042800102920114000802f05ca13bc03385070e36362c1848d1909ee337a033c4ef1c5611746c540578d5a380201cc0930caa0762002c00500ae00e2030c7071a2101663568dfa80af05240004005800a021401cc00100460554718401b881e0d92002c005000e00e400d80010e6e384c01182e509de1e646c18edd1c62390418484d11a21006e01c8007000a00040228023003600a2022c54b01b9006e000802300ae00040228023003601640098e370ac638d202cc7830e56338c12781d7041205e40cc8cdb00d63372022c045000100e600085bb05ca145c28a855d0002001c01180450052008c00d803900af1abc71d403985ca16ec28b85150a92008c2778039002638f40998e371b021d844d2403985ca16ec28b85150a923b2c7aa8039012611dc66e8ce309fe18aa01cc4ef196d006e0118290800b001c00287370002006c00e8e8f1d2a39ac7498e8d09de01ac7a88d9703321f142f084c302f1007600085bb05ca146c121401b800a00042dd82e50a2e090a002c001000a006c00e4005800212bc7168005014d00762dd82e50a36145428d84130b761c8c0cb83570bda0c1c341828908ca0b2c31e85fa800b024c23b849b000a38bc4d28e2880370b942dd85170a2a00bc20981391e7e058400d83630106048c26f825480370d5c0b18056800f06c4000c03900b2007400080610036001c16b83b30a6e00fc70782b5037e141a030c059000e007416b83b31c8614dc00086ef0f563b747828e2300c200fc7094061800e007416b826109de39146c183471a22042c1bb818d0d9a02a4720857302f60c8c28b85a50a850166003801d05ae0ecc0008deb0a6e37bc6f380db068e0602000c0010073007400382d7007e045a000c007003a0ecc0008b15053e00e401f801d0766386400e800705ae0ecc70985371d962ec44de800b01e606640e1817d071616d470b4039962a007401c806103120162030c01d007200f400e8b15076604240008059800e007416b83b30a6e1e0c3bc8d111c82036466b4001962a0a7c29e8313066e19ac07685191ebe150c122800102e201fc2f94039800e007416b83b30072002c29b82a8807300741d9802d08ba03e2000c29f02ea1d640bc8ca10002273a019c2631c450076003803f003a0382014c6b11c21007600e8e11003a1ac2010c2611c710076010801d0052001c00580331c6237a412b851104122c547ab857f166a38e2019c00b0a6e38c412b8487162a3c4468740298042001c0198b7f02f6144410481ab047200b40a58081039204d40148de9018a3602014c14b0052044a019c021006637a471b8e390dde09b40f48f051c422c542bf816e8067007429b802d0042001c2dc8e311bd238dc01980391c69012e2bf84f91a1d00e623484ef1b02117471082730ac20aec20087311a1d00ce3cc87ab08d2145c2778d8108ba388413982bb0802079438485fd0afe00ca012c5b9005a052c2d5832d013e06840c38025026a01740bb848d02221a0414382c10479003e189802d0296) (ReplayFast.packedGroup 6 0x40838005000500060008003800e000c69840078c3e000e0018107000d000e0058d3d002a002c71980030016007c71f8e5305360022005c00f000e007c0058009001a0044011825d090a155410d85950f3e34ac37b8d6680230aac6a3400d801e002c001800c801f002c69c80070016007c0078d470012000c69d836d0031003e001800b003e007400480071a76062c3798020801700542f280070012007c00580170022337c1b68ce280171394001c00b001e006c00180128037002c0078015000638ca009c3c91ab1003e0058d3d002a003c003800b04ba3942007c00b1c9a001c005800f0c3238cc729825b03b61e0c0bd80d10ef201a40b5400f8ab638cc10d80fe80170024003800b001e004c00d402384ba35aa010c0171ad1006e00d825d1a89006e00c82511959006610d81a901d607d46a14013802a003e00580031a72002c00185e48017002c00780150017001c12e800b1a723514004801f1a82001c59881990026351c1428403002e350a005c0191c76007c00c80070012006c71b85bd0436010c37b81e3004219dc71e800b1b021e0c018826f0ef20122010c24901dd006e00f80191c6e00240038021043608440bc850f033219dc71e8e391b72023c20180310716006a010c6771c7a1a1c71c4019800e005c00f80090d9e102c0088cdd210e338a005cdb90d821b42004c009001e0054004c0091a72002400580191aa2001c01f8d57000618b46a740199a7a007c003825d004a2cc410d81a302ee061c00385a3092610ac00182651e163c846a390731a75002e0048d37000e008430e800a80131794003825d0046001c0048019004a188a00cc009004600647124023800e002401180b1004b19ac59880170b261812011c0230c5a002400180191c45008e004801f019600667f780071662086c0d18177030e039400c4009803e002433b814f000d00260048021000e002c3118007003e0024010800b1c4638bc1bf862e8017005c0054009803e008400480070b86084c10e80630eba05e482181ad0636085c10381dc80131874003804505c238b47178e290f06096c3bc817b02da002401589b31afe07b400b8e2a80430a2c003401f807e001a00ec19b0d2215446ae40139a8215446a340098d9a3432003c009000e003e0098cac801b004c6574009802a001e31380071a721794003c0071a6a1924003c00700120034007801d003e026c69d8d43010e042200fc00f1a8e34dc0dc8d3a803b00340c48d3a801b000c6a08023001a000c00e80711a8e34f4258809b1a3e350c068851719fa09346a2863500de01b42a2817b06ee07ca00ec0231a7e34f42588d1f01a2158467e400d800600346b28d530c3a000c0878d01031a1534659805f1ac500366568d370c3a043c2a58d3f00da017a004c009003a00440068cd6803b0084004c2990012000c00f80070c1602c40ad801d01a20044655824d007a338200ec4b10169002601185dd003e001c001860b0006002410480b109620074012855109620b8477b824f00220a82012cd1b01a2363a00ec0030039007e0118007003e0094650866b08560e2c08b84e500b6056a012c01f00430624272401f8c3a001c00f8011021e32aa00fc011031a000c6718009041213045998cc3031e32da00cc3a10615003e01180951ab5003601e81088017008c29e8519194219ac08687128013038c0bc40078c9e189c003800902ce008c08b800d01aa12c4029800a801b035401182e1001a1464650866b09b6003c69d810902ca064c08683b8801f0034650842b03ce008c08b82bb00221df466b83eb1e260424200809719bd002600381670046002400c800f1a7a12c469b40198006008c2ad8d851b1235fc0ab82291b0e158c65b400f80120044005c02319a612c466c40098006008c2ad86ff021e1cbc02084cd014a18741078151026200246968d3d1a3e33f46a18cad1a7e0474203817f107e006405b40098ab61bfc001801119ba152c0904007800e002c0b3853d0012003408786bf1a3100360c485ff00190026004810f015d002629e800d0022002469d8b2b00c900360c48cd68017001c01a81670a7a00240c4800b1a761afc6a1400b89ca1afc367400983d2117429e800d0016004469f817f05ba08240bb875b0012061c19680f1047e0414067400b83d214f40c48cd7000617dc66e400982ee1d6c0ae8186800f001c0b380af00120b4c0054007800e059c059800b001e1b5400186dd003b00746a085611a7d00760088cdd0ac2336a007c09b0bbd002e16881090e75001e0118166800b00040028055000a000406186c6800b000401180051c221ac4002c001000e00145bf817b0a2208240d582390aae003c01182e51bd2031416e81e503d2360471c8f8300720be2002c00f0002001c2e280050692008c00e800b1c6e007c0c18e20803f000458a80231a1e17142bf804b1c6a11a41b887250db63b4c6c0401d803a0d24000802305ca40e424e85371516032412481451b01007615f8000801f0004003800f16fe05ec28882090aae06ac00286ad05ba03140f4801d0906072c2cf838b0a9e3bbc009847719be024c65b401d85ca3c3c023400f811a00141a48001000e003c00586ad0b8a154c1c78013003a3c2c77786e91dea11dc1fe8401003e336c2768cd2803f11dc7ac872303d6075407e80b9196d))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27615 : (runProg 6 (evenMask 217) (s27615,get4 s27615 0) p27615).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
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
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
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
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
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
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1647 := (m.upC 31 1 [30, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1650 := (m.upC 31 1 [29, 15] (by decide))
  have Z1651 := (m.upC 31 1 [29, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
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
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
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
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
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
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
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
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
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
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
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
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3140 := (m.upC 60 1 [61, 52, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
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
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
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
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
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
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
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
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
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
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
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
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5914 := (m.poolC false [33] [15, 63] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [15, 63] 0 1 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [63] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6193 := (m.poolC false [9, 33] [15] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 36] [63] 0 1 (by decide))
  have Z6205 := (m.poolC false [9, 40] [15] 0 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [15] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6221 := (m.poolC false [9, 57] [15] 0 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6470 := (m.poolC false [20, 51] [15] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 57] [15] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6641 := (m.poolC false [40, 57] [15] 0 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  intro h3 h9 h21 h50 h51 h54 h57 h68 h73 h75 h82 h83 h85 h110 h115 h118
  have u3 := posOk (f:=f) (i:=3) ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mpr h3)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := posOk (f:=f) (i:=83) ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mpr h83)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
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
  have u19 := (R u83 Z936 83)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u81 := (R u113 (R u83 (R u65 Z872 65) 83) 113)
  have good : Claims4 f s27615 := ⟨⟨⟨⟨⟨⟨(R u65 Z20 65),Z4124,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1356,Z5476,Z1356,Z1356⟩,⟨Z2136,Z6324,Z2136,Z2136⟩,⟨Z2999,(R Z7536 u82 82),Z2999,Z2999⟩⟩,⟨⟨(R Z347 u67 67),Z4900,(R Z347 u67 67),(R Z347 u67 67)⟩,⟨(R u96 Z1548 96),Z5658,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2310,Z6608,Z2310,Z2310⟩,⟨Z3191,Z7729,Z3191,Z3191⟩⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z5105,(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨Z1756,Z5816,Z1756,Z1756⟩,⟨(R u112 Z2484 112),Z6897,(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3452⟩,⟨⟨(R Z1014 u19 19),Z5261,(R Z1014 u19 19),(R Z1014 u19 19)⟩,⟨(R (R Z1971 u110 110) u118 118),(R Z6046 u82 82),(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨(R Z2808 u51 51),(R (R Z7229 u21 21) u85 85),(R Z2808 u51 51),(R Z2808 u51 51)⟩,Z3710⟩⟩,⟨⟨⟨Z159,Z4528,Z159,Z159⟩,⟨(R u83 (R u75 Z1403 75) 83),Z5504,(R u83 (R u75 Z1403 75) 83),(R u83 (R u75 Z1403 75) 83)⟩,⟨(R Z2183 u110 110),(R Z6392 u82 82),(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨(R Z3049 u115 115),(R (R Z7643 u21 21) u85 85),(R Z3049 u115 115),(R Z3049 u115 115)⟩⟩,⟨⟨Z383,Z4957,Z383,Z383⟩,⟨(R u32 Z1582 32),Z5713,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R Z2342 u110 110),Z6700,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3251,Z7775,Z3251,Z3251⟩⟩,⟨⟨Z692,Z5139,Z692,Z692⟩,⟨(R (R Z1817 u67 67) u115 115),Z5858,(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,⟨Z2645,Z7042,Z2645,Z2645⟩,Z3542⟩,⟨⟨(R u83 Z1180 83),Z5305,(R u83 Z1180 83),(R u83 Z1180 83)⟩,⟨Z2009,Z6102,Z2009,Z2009⟩,⟨(R Z2838 u115 115),Z7287,(R Z2838 u115 115),(R Z2838 u115 115)⟩,Z3773⟩⟩,⟨⟨⟨Z275,Z4757,Z275,Z275⟩,⟨(R u96 Z1452 96),Z5583,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u75 Z2231 75),(R (R Z6480 u21 21) u85 85),(R u75 Z2231 75),(R u75 Z2231 75)⟩,⟨Z3105,(R (R Z7661 u21 21) u85 85),Z3105,Z3105⟩⟩,⟨⟨Z499,Z5027,Z499,Z499⟩,⟨(R u32 Z1642 32),Z5745,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2403 48),(R (R Z6779 u68 68) u82 82),(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3318⟩,⟨⟨Z740,Z5167,Z740,Z740⟩,⟨Z1865,Z5942,Z1865,Z1865⟩,⟨(R Z2676 u115 115),(R (R Z7114 u21 21) u85 85),(R Z2676 u115 115),(R Z2676 u115 115)⟩,Z3615⟩,⟨⟨(R u96 Z1232 96),Z5381,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u48 Z2039 48),Z6174,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u113 Z2933 113),(R (R Z7430 u21 21) u85 85),(R u113 Z2933 113),(R u113 Z2933 113)⟩,Z3848⟩⟩,⟨⟨⟨Z298,Z4834,Z298,Z298⟩,⟨Z1515,Z5621,Z1515,Z1515⟩,⟨(R u48 Z2261 48),Z6557,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3147,(R (R Z7684 u21 21) u85 85),Z3147,Z3147⟩⟩,⟨⟨(R u75 (R (R Z559 u67 67) u73 73) 75),Z5069,(R u75 (R (R Z559 u67 67) u73 73) 75),(R u75 (R (R Z559 u67 67) u73 73) 75)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5786,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u112 Z2435 112),(R (R (R Z6827 u21 21) u68 68) u85 85),(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3394⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5213,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1918,(R Z5996 u68 68),Z1918,Z1918⟩,⟨(R u54 Z2742 54),Z7155,(R u54 Z2742 54),(R u54 Z2742 54)⟩,Z3660⟩,⟨⟨(R (R Z1305 u73 73) u81 81),Z5430,(R (R Z1305 u73 73) u81 81),(R (R Z1305 u73 73) u81 81)⟩,⟨(R u112 Z2076 112),Z6220,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2979,Z7486,Z2979,Z2979⟩,Z3871⟩⟩⟩,⟨⟨⟨⟨(R u65 Z66 65),Z4172,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1360,Z5480,Z1360,Z1360⟩,⟨Z2156,Z6340,Z2156,Z2156⟩,⟨Z3018,(R Z7545 u82 82),Z3018,Z3018⟩⟩,⟨⟨(R Z352 u67 67),Z4908,(R Z352 u67 67),(R Z352 u67 67)⟩,⟨(R u96 Z1558 96),Z5678,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2314,Z6628,Z2314,Z2314⟩,⟨Z3222,Z7740,Z3222,Z3222⟩⟩,⟨⟨Z648,Z5119,Z648,Z648⟩,⟨Z1760,Z5824,Z1760,Z1760⟩,⟨(R u113 Z2507 113),(R Z6953 u82 82),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3460⟩,⟨⟨Z1095,Z5265,Z1095,Z1095⟩,⟨(R (R Z1976 u110 110) u118 118),Z6062,(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨Z2815,(R (R Z7234 u21 21) u85 85),Z2815,Z2815⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4580,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u32 Z1419 32),Z5508,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R Z2188 u110 110),(R (R Z6450 u21 21) u85 85),(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨Z3054,(R (R Z7648 u21 21) u85 85),Z3054,Z3054⟩⟩,⟨⟨(R Z404 u68 68),Z4988,(R Z404 u68 68),(R Z404 u68 68)⟩,⟨(R u96 Z1603 96),Z5723,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R Z2346 u110 110),Z6712,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3260,Z7786,Z3260,Z3260⟩⟩,⟨⟨Z702,Z5143,Z702,Z702⟩,⟨Z1828,Z5864,Z1828,Z1828⟩,⟨(R (R Z2649 u50 50) u51 51),Z7050,(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,Z3560⟩,⟨⟨(R u83 Z1192 83),Z5316,(R u83 Z1192 83),(R u83 Z1192 83)⟩,⟨Z2016,(R Z6114 u82 82),Z2016,Z2016⟩,⟨(R u54 Z2843 54),(R Z7403 u82 82),(R u54 Z2843 54),(R u54 Z2843 54)⟩,Z3800⟩⟩,⟨⟨⟨Z283,Z4765,Z283,Z283⟩,⟨Z1466,Z5595,Z1466,Z1466⟩,⟨(R u75 Z2235 75),Z6496,(R u75 Z2235 75),(R u75 Z2235 75)⟩,⟨Z3121,(R (R Z7666 u21 21) u85 85),Z3121,Z3121⟩⟩,⟨⟨Z503,Z5057,Z503,Z503⟩,⟨(R u96 Z1647 96),Z5750,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2407 48),(R (R (R (R Z6794 u21 21) u68 68) u82 82) u85 85),(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3328⟩,⟨⟨(R Z749 u11 11),Z5179,(R Z749 u11 11),(R Z749 u11 11)⟩,⟨Z1871,(R Z5958 u68 68),Z1871,Z1871⟩,⟨Z2681,Z7118,Z2681,Z2681⟩,Z3619⟩,⟨⟨(R u96 Z1244 96),Z5394,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u48 Z2047 48),Z6190,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u113 Z2939 113),Z7435,(R u113 Z2939 113),(R u113 Z2939 113)⟩,Z3855⟩⟩,⟨⟨⟨(R u3 Z307 3),Z4849,(R u3 Z307 3),(R u3 Z307 3)⟩,⟨Z1519,Z5629,Z1519,Z1519⟩,⟨(R u112 Z2275 112),Z6568,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3154,Z7688,Z3154,Z3154⟩⟩,⟨⟨(R u75 (R (R Z564 u67 67) u73 73) 75),Z5077,(R u75 (R (R Z564 u67 67) u73 73) 75),(R u75 (R (R Z564 u67 67) u73 73) 75)⟩,⟨Z1723,Z5797,Z1723,Z1723⟩,⟨(R u48 Z2458 48),(R Z6835 u68 68),(R u48 Z2458 48),(R u48 Z2458 48)⟩,Z3417⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z5230,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨Z1923,(R Z6008 u68 68),Z1923,Z1923⟩,⟨(R u54 Z2749 54),Z7171,(R u54 Z2749 54),(R u54 Z2749 54)⟩,Z3666⟩,⟨⟨Z1316,Z5453,Z1316,Z1316⟩,⟨(R (R Z2105 u9 9) u33 33),Z6226,(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨Z2986,(R (R (R Z7503 u21 21) u82 82) u85 85),Z2986,Z2986⟩,Z3876⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z89 1) 3),Z4428,(R u3 (R u1 Z89 1) 3),(R u3 (R u1 Z89 1) 3)⟩,⟨(R u75 Z1389 75),Z5490,(R u75 Z1389 75),(R u75 Z1389 75)⟩,⟨Z2166,(R Z6362 u82 82),Z2166,Z2166⟩,⟨(R (R Z3025 u51 51) u57 57),(R (R Z7634 u21 21) u85 85),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨Z359,Z4918,Z359,Z359⟩,⟨(R u32 Z1573 32),Z5692,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2333,Z6648,Z2333,Z2333⟩,⟨Z3228,Z7745,Z3228,Z3228⟩⟩,⟨⟨(R Z665 u73 73),Z5124,(R Z665 u73 73),(R Z665 u73 73)⟩,⟨Z1765,Z5834,Z1765,Z1765⟩,⟨(R u113 Z2516 113),(R (R Z6974 u21 21) u85 85),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3467⟩,⟨⟨(R (R (R Z1144 u82 82) u85 85) u118 118),Z5280,(R (R (R Z1144 u82 82) u85 85) u118 118),(R (R (R Z1144 u82 82) u85 85) u118 118)⟩,⟨Z1990,Z6074,Z1990,Z1990⟩,⟨Z2822,Z7239,Z2822,Z2822⟩,Z3761⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4716,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u32 Z1430 32),Z5538,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2217,(R (R Z6458 u21 21) u85 85),Z2217,Z2217⟩,⟨Z3077,(R (R Z7652 u21 21) u85 85),Z3077,Z3077⟩⟩,⟨⟨Z472,Z5001,Z472,Z472⟩,⟨(R u96 Z1607 96),Z5731,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2352 48),(R Z6741 u68 68),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨(R u48 (R u32 Z3274 32) 48),Z7802,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z718,Z5147,Z718,Z718⟩,⟨Z1844,Z5870,Z1844,Z1844⟩,⟨Z2666,(R (R (R Z7083 u21 21) u82 82) u85 85),Z2666,Z2666⟩,Z3572⟩,⟨⟨(R u32 Z1209 32),Z5342,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2021,Z6136,Z2021,Z2021⟩,⟨(R Z2890 u118 118),(R Z7409 u82 82),(R Z2890 u118 118),(R Z2890 u118 118)⟩,Z3821⟩⟩,⟨⟨⟨Z289,Z4779,Z289,Z289⟩,⟨Z1489,Z5603,Z1489,Z1489⟩,⟨(R u48 Z2247 48),Z6534,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3132,(R (R Z7671 u21 21) u85 85),Z3132,Z3132⟩⟩,⟨⟨(R Z507 u73 73),Z5061,(R Z507 u73 73),(R Z507 u73 73)⟩,⟨(R u96 Z1651 96),Z5764,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2411 48),(R (R (R Z6818 u21 21) u68 68) u85 85),(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3337⟩,⟨⟨Z774,Z5186,Z774,Z774⟩,⟨(R (R Z1897 u5 5) u33 33),(R Z5970 u68 68),(R (R Z1897 u5 5) u33 33),(R (R Z1897 u5 5) u33 33)⟩,⟨(R u49 Z2692 49),Z7130,(R u49 Z2692 49),(R u49 Z2692 49)⟩,Z3635⟩,⟨⟨(R (R Z1275 u9 9) u17 17),Z5412,(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,⟨(R u112 Z2061 112),Z6198,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2959,Z7449,Z2959,Z2959⟩,Z3861⟩⟩,⟨⟨⟨(R u3 Z318 3),Z4863,(R u3 Z318 3),(R u3 Z318 3)⟩,⟨(R u32 Z1523 32),Z5636,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u112 Z2285 112),Z6588,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3158,Z7698,Z3158,Z3158⟩⟩,⟨⟨(R u75 Z594 75),Z5092,(R u75 Z594 75),(R u75 Z594 75)⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z5803,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2471 48),(R Z6841 u68 68),(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3434⟩,⟨⟨(R u83 Z967 83),Z5242,(R u83 Z967 83),(R u83 Z967 83)⟩,⟨(R u54 Z1934 54),(R Z6024 u68 68),(R u54 Z1934 54),(R u54 Z1934 54)⟩,⟨(R u54 (R Z2756 u50 50) 54),Z7198,(R u54 (R Z2756 u50 50) 54),(R u54 (R Z2756 u50 50) 54)⟩,Z3680⟩,⟨⟨Z1333,Z5458,Z1333,Z1333⟩,⟨Z2110,(R Z6294 u82 82),Z2110,Z2110⟩,⟨Z2991,(R (R (R Z7509 u21 21) u82 82) u85 85),Z2991,Z2991⟩,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u3 Z146 3),Z4460,(R u3 Z146 3),(R u3 Z146 3)⟩,⟨(R u83 Z1397 83),Z5500,(R u83 Z1397 83),(R u83 Z1397 83)⟩,⟨Z2176,(R Z6380 u82 82),Z2176,Z2176⟩,⟨Z3037,(R (R Z7639 u21 21) u85 85),Z3037,Z3037⟩⟩,⟨⟨Z377,Z4927,Z377,Z377⟩,⟨(R u32 Z1578 32),Z5706,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2338,Z6670,Z2338,Z2338⟩,⟨Z3234,Z7765,Z3234,Z3234⟩⟩,⟨⟨(R Z670 u73 73),Z5135,(R Z670 u73 73),(R Z670 u73 73)⟩,⟨Z1796,Z5848,Z1796,Z1796⟩,⟨(R u113 Z2551 113),(R (R Z6979 u21 21) u85 85),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3495⟩,⟨⟨Z1148,Z5293,Z1148,Z1148⟩,⟨Z1995,Z6090,Z1995,Z1995⟩,⟨Z2833,Z7258,Z2833,Z2833⟩,Z3765⟩⟩,⟨⟨⟨Z262,Z4741,Z262,Z262⟩,⟨(R u96 Z1444 96),Z5557,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2226,(R (R Z6468 u21 21) u85 85),Z2226,Z2226⟩,⟨Z3092,(R (R Z7657 u21 21) u85 85),Z3092,Z3092⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z5010,(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,⟨(R u32 Z1629 32),Z5736,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2362 48),(R Z6753 u68 68),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨(R u112 (R u96 Z3300 96) 112),Z7829,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨(R Z723 u110 110),Z5158,(R Z723 u110 110),(R Z723 u110 110)⟩,⟨Z1850,Z5887,Z1850,Z1850⟩,⟨Z2672,(R (R Z7109 u21 21) u85 85),Z2672,Z2672⟩,Z3589⟩,⟨⟨(R u32 Z1216 32),Z5369,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2027,Z6158,Z2027,Z2027⟩,⟨(R u113 Z2924 113),(R (R Z7425 u21 21) u85 85),(R u113 Z2924 113),(R u113 Z2924 113)⟩,Z3831⟩⟩,⟨⟨⟨Z293,Z4803,Z293,Z293⟩,⟨Z1508,Z5613,Z1508,Z1508⟩,⟨(R u48 Z2254 48),Z6544,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3140,(R (R Z7676 u21 21) u85 85),Z3140,Z3140⟩⟩,⟨⟨(R u75 Z544 75),Z5065,(R u75 Z544 75),(R u75 Z544 75)⟩,⟨(R u96 Z1656 96),Z5779,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2431 112),(R (R (R Z6822 u21 21) u68 68) u85 85),(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3378⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5192,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1906,(R Z5986 u68 68),Z1906,Z1906⟩,⟨(R u113 Z2719 113),Z7138,(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3644⟩,⟨⟨Z1281,Z5417,Z1281,Z1281⟩,⟨(R u112 Z2070 112),Z6208,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R (R Z2968 u50 50) u57 57),Z7459,(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩,Z3866⟩⟩,⟨⟨⟨Z340,Z4872,Z340,Z340⟩,⟨(R u32 Z1534 32),Z5648,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2303,Z6600,Z2303,Z2303⟩,⟨(R u54 Z3167 54),Z7704,(R u54 Z3167 54),(R u54 Z3167 54)⟩⟩,⟨⟨Z621,Z5100,Z621,Z621⟩,⟨Z1752,Z5811,Z1752,Z1752⟩,⟨(R u112 Z2476 112),(R Z6852 u68 68),(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3445⟩,⟨⟨(R (R u83 (R (R Z988 u67 67) u81 81) 83) u115 115),Z5257,(R (R u83 (R (R Z988 u67 67) u81 81) 83) u115 115),(R (R u83 (R (R Z988 u67 67) u81 81) 83) u115 115)⟩,⟨Z1946,Z6032,Z1946,Z1946⟩,⟨Z2795,(R Z7206 u82 82),Z2795,Z2795⟩,Z3703⟩,⟨⟨Z1343,Z5462,Z1343,Z1343⟩,⟨(R Z2131 u73 73),Z6312,(R Z2131 u73 73),(R Z2131 u73 73)⟩,⟨Z2995,(R Z7523 u82 82),Z2995,Z2995⟩,Z3884⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z4140,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1357 u82 82),Z5477,(R Z1357 u82 82),(R Z1357 u82 82)⟩,⟨Z2144,Z6328,Z2144,Z2144⟩,⟨Z3005,(R Z7539 u82 82),Z3005,Z3005⟩⟩,⟨⟨(R Z348 u67 67),Z4901,(R Z348 u67 67),(R Z348 u67 67)⟩,⟨(R u96 Z1549 96),Z5661,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2311,Z6616,Z2311,Z2311⟩,⟨(R (R Z3208 u110 110) u118 118),Z7730,(R (R Z3208 u110 110) u118 118),(R (R Z3208 u110 110) u118 118)⟩⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z5110,(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨Z1757,Z5819,Z1757,Z1757⟩,⟨(R u112 Z2485 112),(R (R Z6905 u21 21) u85 85),(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3454⟩,⟨⟨(R u83 Z1022 83),Z5262,(R u83 Z1022 83),(R u83 Z1022 83)⟩,⟨(R Z1972 u110 110),(R Z6048 u82 82),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R Z2809 u51 51),(R (R Z7230 u21 21) u85 85),(R Z2809 u51 51),(R Z2809 u51 51)⟩,Z3712⟩⟩,⟨⟨⟨Z160,Z4536,Z160,Z160⟩,⟨(R u83 Z1404 83),Z5505,(R u83 Z1404 83),(R u83 Z1404 83)⟩,⟨(R Z2184 u110 110),(R Z6396 u82 82),(R Z2184 u110 110),(R Z2184 u110 110)⟩,⟨(R Z3050 u115 115),(R (R Z7644 u21 21) u85 85),(R Z3050 u115 115),(R Z3050 u115 115)⟩⟩,⟨⟨(R Z400 u68 68),Z4969,(R Z400 u68 68),(R Z400 u68 68)⟩,⟨(R u96 Z1599 96),Z5715,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R Z2343 u110 110),Z6704,(R Z2343 u110 110),(R Z2343 u110 110)⟩,⟨Z3252,Z7779,Z3252,Z3252⟩⟩,⟨⟨Z694,Z5140,Z694,Z694⟩,⟨Z1818,Z5859,Z1818,Z1818⟩,⟨Z2646,Z7043,Z2646,Z2646⟩,Z3553⟩,⟨⟨(R u83 Z1181 83),Z5306,(R u83 Z1181 83),(R u83 Z1181 83)⟩,⟨Z2010,Z6104,Z2010,Z2010⟩,⟨(R Z2839 u115 115),Z7289,(R Z2839 u115 115),(R Z2839 u115 115)⟩,Z3774⟩⟩,⟨⟨⟨Z276,Z4758,Z276,Z276⟩,⟨(R u96 Z1456 96),Z5584,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2232,(R (R Z6484 u21 21) u85 85),Z2232,Z2232⟩,⟨Z3108,(R (R Z7663 u21 21) u85 85),Z3108,Z3108⟩⟩,⟨⟨Z500,Z5052,Z500,Z500⟩,⟨(R u96 Z1643 96),Z5746,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2404 48),(R (R (R Z6781 u21 21) u68 68) u85 85),(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3322⟩,⟨⟨(R Z746 u11 11),Z5173,(R Z746 u11 11),(R Z746 u11 11)⟩,⟨(R Z1866 u68 68),Z5951,(R Z1866 u68 68),(R Z1866 u68 68)⟩,⟨(R Z2677 u115 115),(R (R Z7115 u21 21) u85 85),(R Z2677 u115 115),(R Z2677 u115 115)⟩,Z3616⟩,⟨⟨(R u96 Z1235 96),Z5386,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u48 Z2041 48),(R Z6178 u82 82),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u113 Z2934 113),(R (R Z7431 u21 21) u85 85),(R u113 Z2934 113),(R u113 Z2934 113)⟩,Z3849⟩⟩,⟨⟨⟨Z299,Z4835,Z299,Z299⟩,⟨(R Z1516 u85 85),Z5622,(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨(R u112 Z2269 112),Z6558,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3151,(R (R Z7685 u21 21) u85 85),Z3151,Z3151⟩⟩,⟨⟨(R u75 (R (R Z560 u67 67) u73 73) 75),Z5070,(R u75 (R (R Z560 u67 67) u73 73) 75),(R u75 (R (R Z560 u67 67) u73 73) 75)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5788,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u112 Z2436 112),(R (R (R Z6828 u21 21) u68 68) u85 85),(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3395⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5217,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1919,(R Z6000 u68 68),Z1919,Z1919⟩,⟨(R u54 Z2743 54),Z7159,(R u54 Z2743 54),(R u54 Z2743 54)⟩,Z3661⟩,⟨⟨(R (R Z1306 u73 73) u81 81),Z5432,(R (R Z1306 u73 73) u81 81),(R (R Z1306 u73 73) u81 81)⟩,⟨Z2079,Z6221,Z2079,Z2079⟩,⟨Z2983,Z7488,Z2983,Z2983⟩,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z4212,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z1381 u11 11) u19 19),Z5484,(R (R Z1381 u11 11) u19 19),(R (R Z1381 u11 11) u19 19)⟩,⟨Z2158,Z6344,Z2158,Z2158⟩,⟨(R (R Z3020 u51 51) u57 57),(R Z7551 u82 82),(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩⟩,⟨⟨Z354,Z4910,Z354,Z354⟩,⟨(R u96 Z1559 96),Z5679,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2315,Z6632,Z2315,Z2315⟩,⟨Z3223,Z7741,Z3223,Z3223⟩⟩,⟨⟨Z653,Z5120,Z653,Z653⟩,⟨Z1761,Z5828,Z1761,Z1761⟩,⟨(R u113 Z2508 113),(R (R Z6971 u21 21) u85 85),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3462⟩,⟨⟨(R u54 Z1113 54),Z5266,(R u54 Z1113 54),(R u54 Z1113 54)⟩,⟨Z1977,Z6064,Z1977,Z1977⟩,⟨Z2816,(R (R Z7235 u21 21) u85 85),Z2816,Z2816⟩,Z3758⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4652,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u32 Z1420 32),Z5511,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2189,(R (R Z6452 u21 21) u85 85),Z2189,Z2189⟩,⟨Z3055,(R (R Z7649 u21 21) u85 85),Z3055,Z3055⟩⟩,⟨⟨(R Z405 u68 68),Z4989,(R Z405 u68 68),(R Z405 u68 68)⟩,⟨(R u96 Z1604 96),Z5727,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2349 48),(R (R (R Z6719 u21 21) u68 68) u85 85),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3261,Z7793,Z3261,Z3261⟩⟩,⟨⟨Z703,Z5144,Z703,Z703⟩,⟨Z1834,Z5865,Z1834,Z1834⟩,⟨(R (R Z2650 u50 50) u51 51),Z7051,(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,Z3561⟩,⟨⟨(R u83 Z1193 83),Z5317,(R u83 Z1193 83),(R u83 Z1193 83)⟩,⟨Z2018,(R Z6116 u82 82),Z2018,Z2018⟩,⟨(R u54 Z2844 54),(R Z7404 u82 82),(R u54 Z2844 54),(R u54 Z2844 54)⟩,Z3810⟩⟩,⟨⟨⟨Z284,Z4766,Z284,Z284⟩,⟨Z1476,Z5596,Z1476,Z1476⟩,⟨Z2236,Z6504,Z2236,Z2236⟩,⟨(R Z3126 u57 57),(R (R Z7667 u21 21) u85 85),(R Z3126 u57 57),(R Z3126 u57 57)⟩⟩,⟨⟨Z504,Z5058,Z504,Z504⟩,⟨(R u96 Z1648 96),Z5752,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2408 48),(R (R Z6795 u68 68) u82 82),(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3331⟩,⟨⟨(R u75 Z761 75),Z5183,(R u75 Z761 75),(R u75 Z761 75)⟩,⟨(R Z1892 u33 33),(R Z5960 u68 68),(R Z1892 u33 33),(R Z1892 u33 33)⟩,⟨(R u54 (R u49 Z2682 49) 54),Z7125,(R u54 (R u49 Z2682 49) 54),(R u54 (R u49 Z2682 49) 54)⟩,Z3620⟩,⟨⟨(R u96 Z1245 96),Z5399,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u48 Z2048 48),Z6193,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2942,Z7440,Z2942,Z2942⟩,Z3858⟩⟩,⟨⟨⟨Z308,Z4854,Z308,Z308⟩,⟨(R u32 Z1520 32),Z5630,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u112 Z2279 112),Z6572,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3155,Z7689,Z3155,Z3155⟩⟩,⟨⟨(R Z588 u11 11),Z5078,(R Z588 u11 11),(R Z588 u11 11)⟩,⟨(R (R Z1733 u33 33) u50 50),Z5798,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u48 Z2461 48),(R Z6836 u68 68),(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3420⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z5236,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨Z1924,(R Z6016 u68 68),Z1924,Z1924⟩,⟨(R u54 Z2750 54),Z7172,(R u54 Z2750 54),(R u54 Z2750 54)⟩,Z3668⟩,⟨⟨Z1317,Z5454,Z1317,Z1317⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z6228,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨Z2988,(R (R (R Z7504 u21 21) u82 82) u85 85),Z2988,Z2988⟩,Z3877⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z92 1) 3),Z4440,(R u3 (R u1 Z92 1) 3),(R u3 (R u1 Z92 1) 3)⟩,⟨Z1390,Z5492,Z1390,Z1390⟩,⟨Z2170,(R Z6364 u82 82),Z2170,Z2170⟩,⟨Z3031,(R (R Z7635 u21 21) u85 85),Z3031,Z3031⟩⟩,⟨⟨Z360,Z4919,Z360,Z360⟩,⟨(R u32 Z1574 32),Z5702,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2334,Z6652,Z2334,Z2334⟩,⟨Z3229,Z7746,Z3229,Z3229⟩⟩,⟨⟨(R Z666 u73 73),Z5125,(R Z666 u73 73),(R Z666 u73 73)⟩,⟨(R u3 Z1774 3),Z5835,(R u3 Z1774 3),(R u3 Z1774 3)⟩,⟨(R u113 Z2518 113),(R (R Z6975 u21 21) u85 85),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3488⟩,⟨⟨(R (R Z1145 u85 85) u118 118),Z5281,(R (R Z1145 u85 85) u118 118),(R (R Z1145 u85 85) u118 118)⟩,⟨Z1991,Z6076,Z1991,Z1991⟩,⟨Z2823,Z7246,Z2823,Z2823⟩,Z3762⟩⟩,⟨⟨⟨(R Z244 u85 85),Z4720,(R Z244 u85 85),(R Z244 u85 85)⟩,⟨(R u32 Z1431 32),Z5540,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u75 Z2219 75),(R (R Z6460 u21 21) u85 85),(R u75 Z2219 75),(R u75 Z2219 75)⟩,⟨Z3078,(R (R Z7653 u21 21) u85 85),Z3078,Z3078⟩⟩,⟨⟨Z475,Z5002,Z475,Z475⟩,⟨(R u96 Z1608 96),Z5733,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2359 48),(R Z6744 u68 68),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7821,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R Z719 u110 110),Z5148,(R Z719 u110 110),(R Z719 u110 110)⟩,⟨Z1845,Z5871,Z1845,Z1845⟩,⟨Z2669,(R Z7084 u82 82),Z2669,Z2669⟩,Z3575⟩,⟨⟨(R u32 Z1210 32),Z5362,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2022,Z6140,Z2022,Z2022⟩,⟨Z2891,(R Z7410 u82 82),Z2891,Z2891⟩,Z3823⟩⟩,⟨⟨⟨Z290,Z4789,Z290,Z290⟩,⟨Z1498,Z5604,Z1498,Z1498⟩,⟨(R u48 Z2248 48),Z6536,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3133,(R (R Z7672 u21 21) u85 85),Z3133,Z3133⟩⟩,⟨⟨(R Z508 u73 73),Z5062,(R Z508 u73 73),(R Z508 u73 73)⟩,⟨(R u96 Z1653 96),Z5765,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2428 112),(R (R (R Z6819 u21 21) u68 68) u85 85),(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3339⟩,⟨⟨Z777,Z5187,Z777,Z777⟩,⟨Z1899,(R (R Z5974 u68 68) u82 82),Z1899,Z1899⟩,⟨(R u49 Z2693 49),Z7133,(R u49 Z2693 49),(R u49 Z2693 49)⟩,Z3637⟩,⟨⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z5413,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨(R u112 Z2064 112),Z6202,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2962,Z7452,Z2962,Z2962⟩,Z3862⟩⟩,⟨⟨⟨Z329,Z4865,Z329,Z329⟩,⟨(R u32 Z1531 32),Z5641,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u112 Z2286 112),Z6590,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨(R u54 Z3163 54),Z7701,(R u54 Z3163 54),(R u54 Z3163 54)⟩⟩,⟨⟨(R u75 Z595 75),Z5093,(R u75 Z595 75),(R u75 Z595 75)⟩,⟨Z1749,Z5805,Z1749,Z1749⟩,⟨(R u112 Z2473 112),(R Z6844 u68 68),(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3436⟩,⟨⟨(R (R u83 (R Z984 u81 81) 83) u115 115),Z5245,(R (R u83 (R Z984 u81 81) 83) u115 115),(R (R u83 (R Z984 u81 81) 83) u115 115)⟩,⟨(R u54 Z1936 54),(R Z6026 u68 68),(R u54 Z1936 54),(R u54 Z1936 54)⟩,⟨(R u54 (R Z2757 u50 50) 54),Z7199,(R u54 (R Z2757 u50 50) 54),(R u54 (R Z2757 u50 50) 54)⟩,Z3697⟩,⟨⟨Z1336,Z5459,Z1336,Z1336⟩,⟨Z2115,(R (R Z6302 u21 21) u85 85),Z2115,Z2115⟩,⟨Z2992,(R (R (R Z7510 u21 21) u82 82) u85 85),Z2992,Z2992⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u3 Z147 3),Z4464,(R u3 Z147 3),(R u3 Z147 3)⟩,⟨(R u83 (R u75 Z1400 75) 83),Z5501,(R u83 (R u75 Z1400 75) 83),(R u83 (R u75 Z1400 75) 83)⟩,⟨Z2177,(R Z6386 u82 82),Z2177,Z2177⟩,⟨Z3044,(R (R Z7640 u21 21) u85 85),Z3044,Z3044⟩⟩,⟨⟨Z378,Z4932,Z378,Z378⟩,⟨(R u32 Z1579 32),Z5707,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z2339,Z6672,Z2339,Z2339⟩,⟨Z3235,Z7768,Z3235,Z3235⟩⟩,⟨⟨Z671,Z5136,Z671,Z671⟩,⟨(R Z1812 u115 115),Z5849,(R Z1812 u115 115),(R Z1812 u115 115)⟩,⟨(R u113 Z2556 113),(R (R Z6981 u21 21) u85 85),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3496⟩,⟨⟨(R Z1172 u21 21),Z5298,(R Z1172 u21 21),(R Z1172 u21 21)⟩,⟨Z2002,Z6092,Z2002,Z2002⟩,⟨(R Z2834 u115 115),Z7262,(R Z2834 u115 115),(R Z2834 u115 115)⟩,Z3767⟩⟩,⟨⟨⟨Z263,Z4749,Z263,Z263⟩,⟨(R u96 Z1445 96),Z5564,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u75 Z2228 75),(R (R Z6470 u21 21) u85 85),(R u75 Z2228 75),(R u75 Z2228 75)⟩,⟨Z3101,(R (R Z7658 u21 21) u85 85),Z3101,Z3101⟩⟩,⟨⟨Z496,Z5014,Z496,Z496⟩,⟨(R u32 Z1631 32),Z5738,(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R u48 Z2363 48),(R Z6760 u68 68),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨(R u112 (R u96 Z3306 96) 112),Z7831,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z724,Z5160,Z724,Z724⟩,⟨Z1852,Z5914,Z1852,Z1852⟩,⟨Z2673,(R (R Z7110 u21 21) u85 85),Z2673,Z2673⟩,Z3591⟩,⟨⟨(R u32 Z1218 32),Z5370,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2028,Z6160,Z2028,Z2028⟩,⟨(R u113 Z2927 113),(R (R Z7426 u21 21) u85 85),(R u113 Z2927 113),(R u113 Z2927 113)⟩,Z3832⟩⟩,⟨⟨⟨Z295,Z4804,Z295,Z295⟩,⟨Z1511,Z5614,Z1511,Z1511⟩,⟨(R u48 Z2255 48),Z6546,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3141,(R (R Z7677 u21 21) u85 85),Z3141,Z3141⟩⟩,⟨⟨(R u75 Z545 75),Z5066,(R u75 Z545 75),(R u75 Z545 75)⟩,⟨(R u96 Z1657 96),Z5780,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2432 112),(R (R (R Z6823 u21 21) u68 68) u85 85),(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3380⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5197,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1907,(R Z5990 u68 68),Z1907,Z1907⟩,⟨(R u113 Z2724 113),Z7145,(R u113 Z2724 113),(R u113 Z2724 113)⟩,Z3649⟩,⟨⟨(R (R Z1301 u73 73) u81 81),Z5420,(R (R Z1301 u73 73) u81 81),(R (R Z1301 u73 73) u81 81)⟩,⟨(R u112 Z2071 112),Z6210,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R (R Z2970 u50 50) u57 57),Z7460,(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩,Z3868⟩⟩,⟨⟨⟨Z341,Z4874,Z341,Z341⟩,⟨(R u32 Z1535 32),Z5649,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2305,Z6602,Z2305,Z2305⟩,⟨(R u54 Z3175 54),Z7711,(R u54 Z3175 54),(R u54 Z3175 54)⟩⟩,⟨⟨Z622,Z5101,Z622,Z622⟩,⟨Z1753,Z5812,Z1753,Z1753⟩,⟨(R u112 Z2481 112),(R Z6867 u68 68),(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3446⟩,⟨⟨Z989,Z5258,Z989,Z989⟩,⟨Z1951,Z6034,Z1951,Z1951⟩,⟨Z2796,(R Z7207 u82 82),Z2796,Z2796⟩,Z3704⟩,⟨⟨Z1352,Z5463,Z1352,Z1352⟩,⟨(R Z2133 u73 73),Z6314,(R Z2133 u73 73),(R Z2133 u73 73)⟩,⟨Z2996,(R Z7531 u82 82),Z2996,Z2996⟩,Z3885⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z30 65),Z4144,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1358 u82 82),Z5478,(R Z1358 u82 82),(R Z1358 u82 82)⟩,⟨Z2145,Z6336,Z2145,Z2145⟩,⟨Z3006,(R Z7540 u82 82),Z3006,Z3006⟩⟩,⟨⟨(R Z349 u67 67),Z4903,(R Z349 u67 67),(R Z349 u67 67)⟩,⟨(R u96 Z1556 96),Z5671,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2312,Z6620,Z2312,Z2312⟩,⟨(R (R Z3210 u110 110) u118 118),Z7734,(R (R Z3210 u110 110) u118 118),(R (R Z3210 u110 110) u118 118)⟩⟩,⟨⟨Z646,Z5116,Z646,Z646⟩,⟨Z1758,Z5820,Z1758,Z1758⟩,⟨(R u112 (R Z2487 u110 110) 112),(R (R Z6934 u21 21) u85 85),(R u112 (R Z2487 u110 110) 112),(R u112 (R Z2487 u110 110) 112)⟩,Z3455⟩,⟨⟨(R u83 Z1024 83),Z5263,(R u83 Z1024 83),(R u83 Z1024 83)⟩,⟨(R (R Z1974 u110 110) u118 118),(R (R Z6056 u21 21) u85 85),(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨(R Z2810 u51 51),(R (R Z7231 u21 21) u85 85),(R Z2810 u51 51),(R Z2810 u51 51)⟩,Z3716⟩⟩,⟨⟨⟨Z161,Z4548,Z161,Z161⟩,⟨(R u83 (R u75 Z1406 75) 83),Z5506,(R u83 (R u75 Z1406 75) 83),(R u83 (R u75 Z1406 75) 83)⟩,⟨(R Z2185 u110 110),(R Z6398 u82 82),(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨(R Z3051 u115 115),(R (R Z7645 u21 21) u85 85),(R Z3051 u115 115),(R Z3051 u115 115)⟩⟩,⟨⟨(R Z401 u68 68),Z4981,(R Z401 u68 68),(R Z401 u68 68)⟩,⟨(R u96 Z1600 96),Z5720,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R Z2344 u110 110),Z6708,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3258,Z7781,Z3258,Z3258⟩⟩,⟨⟨Z695,Z5141,Z695,Z695⟩,⟨Z1821,Z5862,Z1821,Z1821⟩,⟨Z2647,Z7045,Z2647,Z2647⟩,Z3555⟩,⟨⟨Z1184,Z5309,Z1184,Z1184⟩,⟨Z2014,Z6110,Z2014,Z2014⟩,⟨Z2840,(R (R (R Z7399 u21 21) u82 82) u85 85),Z2840,Z2840⟩,Z3793⟩⟩,⟨⟨⟨Z281,Z4761,Z281,Z281⟩,⟨(R u96 Z1457 96),Z5586,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u75 Z2233 75),(R (R Z6488 u21 21) u85 85),(R u75 Z2233 75),(R u75 Z2233 75)⟩,⟨Z3109,(R (R Z7664 u21 21) u85 85),Z3109,Z3109⟩⟩,⟨⟨Z501,Z5053,Z501,Z501⟩,⟨(R u96 Z1644 96),Z5748,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2405 48),(R Z6782 u68 68),(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3324⟩,⟨⟨(R Z747 u11 11),Z5176,(R Z747 u11 11),(R Z747 u11 11)⟩,⟨(R Z1869 u68 68),(R Z5954 u68 68),(R Z1869 u68 68),(R Z1869 u68 68)⟩,⟨(R Z2678 u115 115),(R (R Z7116 u21 21) u85 85),(R Z2678 u115 115),(R Z2678 u115 115)⟩,Z3617⟩,⟨⟨(R u96 Z1236 96),Z5388,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u48 Z2044 48),(R (R Z6186 u21 21) u85 85),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u113 Z2936 113),(R (R Z7432 u21 21) u85 85),(R u113 Z2936 113),(R u113 Z2936 113)⟩,Z3852⟩⟩,⟨⟨⟨Z300,Z4836,Z300,Z300⟩,⟨(R Z1517 u85 85),Z5623,(R Z1517 u85 85),(R Z1517 u85 85)⟩,⟨(R u112 Z2273 112),Z6560,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3152,(R (R Z7686 u21 21) u85 85),Z3152,Z3152⟩⟩,⟨⟨(R u75 (R (R Z562 u67 67) u73 73) 75),Z5071,(R u75 (R (R Z562 u67 67) u73 73) 75),(R u75 (R (R Z562 u67 67) u73 73) 75)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5792,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u112 Z2437 112),(R Z6829 u68 68),(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3397⟩,⟨⟨Z894,Z5221,Z894,Z894⟩,⟨Z1920,(R Z6004 u68 68),Z1920,Z1920⟩,⟨(R u54 Z2744 54),Z7169,(R u54 Z2744 54),(R u54 Z2744 54)⟩,Z3663⟩,⟨⟨Z1307,Z5436,Z1307,Z1307⟩,⟨Z2083,Z6222,Z2083,Z2083⟩,⟨Z2984,(R (R (R Z7501 u21 21) u82 82) u85 85),Z2984,Z2984⟩,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z70 65),Z4236,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1383 u11 11),Z5486,(R Z1383 u11 11),(R Z1383 u11 11)⟩,⟨Z2159,(R (R (R Z6354 u21 21) u82 82) u85 85),Z2159,Z2159⟩,⟨(R (R Z3021 u51 51) u57 57),(R Z7563 u82 82),(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩⟩,⟨⟨Z356,Z4911,Z356,Z356⟩,⟨(R u96 Z1561 96),Z5690,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2318,Z6641,Z2318,Z2318⟩,⟨Z3225,Z7742,Z3225,Z3225⟩⟩,⟨⟨Z654,Z5121,Z654,Z654⟩,⟨Z1762,Z5832,Z1762,Z1762⟩,⟨(R u113 Z2509 113),(R (R Z6972 u21 21) u85 85),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3463⟩,⟨⟨(R u54 Z1114 54),Z5267,(R u54 Z1114 54),(R u54 Z1114 54)⟩,⟨Z1980,Z6070,Z1980,Z1980⟩,⟨Z2817,(R (R Z7236 u21 21) u85 85),Z2817,Z2817⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4664,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u32 Z1425 32),Z5534,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2203,(R (R Z6454 u21 21) u85 85),Z2203,Z2203⟩,⟨Z3056,(R (R Z7650 u21 21) u85 85),Z3056,Z3056⟩⟩,⟨⟨Z459,Z4992,Z459,Z459⟩,⟨(R u96 Z1605 96),Z5728,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2350 48),(R (R (R Z6736 u21 21) u68 68) u85 85),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3262,Z7795,Z3262,Z3262⟩⟩,⟨⟨Z705,Z5145,Z705,Z705⟩,⟨Z1839,Z5868,Z1839,Z1839⟩,⟨(R (R Z2651 u50 50) u51 51),(R (R Z7070 u21 21) u85 85),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,Z3563⟩,⟨⟨(R Z1198 u85 85),Z5320,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨Z2019,(R (R Z6124 u21 21) u85 85),Z2019,Z2019⟩,⟨Z2865,(R Z7405 u82 82),Z2865,Z2865⟩,Z3813⟩⟩,⟨⟨⟨Z285,Z4773,Z285,Z285⟩,⟨Z1482,Z5597,Z1482,Z1482⟩,⟨Z2242,Z6512,Z2242,Z2242⟩,⟨(R Z3130 u57 57),(R (R Z7669 u21 21) u85 85),(R Z3130 u57 57),(R Z3130 u57 57)⟩⟩,⟨⟨Z505,Z5059,Z505,Z505⟩,⟨(R u96 Z1649 96),Z5757,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2409 48),(R (R Z6802 u68 68) u82 82),(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3333⟩,⟨⟨(R u75 Z763 75),Z5184,(R u75 Z763 75),(R u75 Z763 75)⟩,⟨(R (R Z1894 u5 5) u33 33),(R Z5962 u68 68),(R (R Z1894 u5 5) u33 33),(R (R Z1894 u5 5) u33 33)⟩,⟨(R u54 (R u49 Z2686 49) 54),Z7127,(R u54 (R u49 Z2686 49) 54),(R u54 (R u49 Z2686 49) 54)⟩,Z3632⟩,⟨⟨Z1254,Z5408,Z1254,Z1254⟩,⟨(R u48 Z2050 48),Z6194,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2946,Z7445,Z2946,Z2946⟩,Z3859⟩⟩,⟨⟨⟨Z309,Z4859,Z309,Z309⟩,⟨(R u32 Z1521 32),Z5634,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u112 Z2280 112),Z6578,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3156,Z7695,Z3156,Z3156⟩⟩,⟨⟨(R Z590 u11 11),Z5083,(R Z590 u11 11),(R Z590 u11 11)⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z5799,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2466 48),(R Z6837 u68 68),(R u48 Z2466 48),(R u48 Z2466 48)⟩,Z3432⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z5237,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨(R u54 Z1930 54),(R Z6018 u68 68),(R u54 Z1930 54),(R u54 Z1930 54)⟩,⟨(R u54 Z2754 54),(R Z7188 u82 82),(R u54 Z2754 54),(R u54 Z2754 54)⟩,Z3670⟩,⟨⟨Z1327,Z5455,Z1327,Z1327⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z6230,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨Z2989,(R (R (R Z7505 u21 21) u82 82) u85 85),Z2989,Z2989⟩,Z3878⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z101 1) 3),Z4444,(R u3 (R u1 Z101 1) 3),(R u3 (R u1 Z101 1) 3)⟩,⟨(R u83 (R u75 Z1394 75) 83),Z5493,(R u83 (R u75 Z1394 75) 83),(R u83 (R u75 Z1394 75) 83)⟩,⟨Z2171,(R Z6372 u82 82),Z2171,Z2171⟩,⟨Z3032,(R (R Z7636 u21 21) u85 85),Z3032,Z3032⟩⟩,⟨⟨Z374,Z4924,Z374,Z374⟩,⟨(R u32 Z1575 32),Z5704,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2335,Z6664,Z2335,Z2335⟩,⟨Z3232,Z7747,Z3232,Z3232⟩⟩,⟨⟨(R Z667 u73 73),Z5127,(R Z667 u73 73),(R Z667 u73 73)⟩,⟨(R u3 Z1783 3),Z5837,(R u3 Z1783 3),(R u3 Z1783 3)⟩,⟨(R (R u113 (R Z2521 u81 81) 113) u115 115),(R (R Z6976 u21 21) u85 85),(R (R u113 (R Z2521 u81 81) 113) u115 115),(R (R u113 (R Z2521 u81 81) 113) u115 115)⟩,Z3489⟩,⟨⟨(R (R (R Z1146 u82 82) u85 85) u118 118),Z5283,(R (R (R Z1146 u82 82) u85 85) u118 118),(R (R (R Z1146 u82 82) u85 85) u118 118)⟩,⟨Z1992,Z6078,Z1992,Z1992⟩,⟨Z2827,Z7248,Z2827,Z2827⟩,Z3763⟩⟩,⟨⟨⟨Z247,Z4724,Z247,Z247⟩,⟨(R u32 Z1432 32),Z5541,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u75 Z2224 75),(R (R Z6464 u21 21) u85 85),(R u75 Z2224 75),(R u75 Z2224 75)⟩,⟨Z3080,(R (R Z7654 u21 21) u85 85),Z3080,Z3080⟩⟩,⟨⟨Z478,Z5007,Z478,Z478⟩,⟨(R u32 Z1627 32),Z5734,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u48 Z2360 48),(R (R Z6750 u68 68) u82 82),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7822,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R Z720 u110 110),Z5152,(R Z720 u110 110),(R Z720 u110 110)⟩,⟨Z1846,Z5872,Z1846,Z1846⟩,⟨Z2670,(R (R Z7107 u21 21) u85 85),Z2670,Z2670⟩,Z3578⟩,⟨⟨(R u32 Z1212 32),Z5363,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2024,Z6148,Z2024,Z2024⟩,⟨(R Z2892 u118 118),(R (R Z7423 u21 21) u85 85),(R Z2892 u118 118),(R Z2892 u118 118)⟩,Z3829⟩⟩,⟨⟨⟨Z291,Z4795,Z291,Z291⟩,⟨Z1502,Z5606,Z1502,Z1502⟩,⟨(R u48 Z2249 48),Z6540,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3134,(R (R Z7674 u21 21) u85 85),Z3134,Z3134⟩⟩,⟨⟨(R Z509 u73 73),Z5063,(R Z509 u73 73),(R Z509 u73 73)⟩,⟨(R u96 Z1654 96),Z5766,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2429 112),(R (R (R Z6820 u21 21) u68 68) u85 85),(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3340⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5188,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1901,(R (R (R Z5982 u21 21) u68 68) u85 85),Z1901,Z1901⟩,⟨(R u49 Z2698 49),Z7134,(R u49 Z2698 49),(R u49 Z2698 49)⟩,Z3639⟩,⟨⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z5414,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨(R u112 Z2065 112),Z6204,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2965,Z7453,Z2965,Z2965⟩,Z3863⟩⟩,⟨⟨⟨Z335,Z4866,Z335,Z335⟩,⟨(R u32 Z1532 32),Z5643,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u112 Z2287 112),Z6592,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3165,Z7702,Z3165,Z3165⟩⟩,⟨⟨(R Z617 u68 68),Z5097,(R Z617 u68 68),(R Z617 u68 68)⟩,⟨Z1750,Z5807,Z1750,Z1750⟩,⟨(R u112 Z2474 112),(R Z6847 u68 68),(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3437⟩,⟨⟨(R (R u83 (R (R Z985 u67 67) u81 81) 83) u115 115),Z5247,(R (R u83 (R (R Z985 u67 67) u81 81) 83) u115 115),(R (R u83 (R (R Z985 u67 67) u81 81) 83) u115 115)⟩,⟨(R u54 Z1941 54),(R Z6028 u68 68),(R u54 Z1941 54),(R u54 Z1941 54)⟩,⟨(R u54 (R Z2759 u50 50) 54),Z7200,(R u54 (R Z2759 u50 50) 54),(R u54 (R Z2759 u50 50) 54)⟩,Z3699⟩,⟨⟨Z1337,Z5460,Z1337,Z1337⟩,⟨Z2121,(R (R Z6304 u21 21) u85 85),Z2121,Z2121⟩,⟨Z2993,(R (R (R Z7511 u21 21) u82 82) u85 85),Z2993,Z2993⟩,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u3 Z149 3),Z4508,(R u3 Z149 3),(R u3 Z149 3)⟩,⟨(R u83 Z1401 83),Z5502,(R u83 Z1401 83),(R u83 Z1401 83)⟩,⟨Z2178,(R Z6388 u82 82),Z2178,Z2178⟩,⟨(R Z3046 u115 115),(R (R Z7641 u21 21) u85 85),(R Z3046 u115 115),(R Z3046 u115 115)⟩⟩,⟨⟨Z379,Z4942,Z379,Z379⟩,⟨(R u32 Z1580 32),Z5708,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2340,Z6692,Z2340,Z2340⟩,⟨Z3236,Z7769,Z3236,Z3236⟩⟩,⟨⟨Z676,Z5137,Z676,Z676⟩,⟨(R (R Z1814 u67 67) u115 115),Z5852,(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,⟨(R (R Z2574 u82 82) u118 118),Z6990,(R (R Z2574 u82 82) u118 118),(R (R Z2574 u82 82) u118 118)⟩,Z3510⟩,⟨⟨(R Z1173 u19 19),Z5303,(R Z1173 u19 19),(R Z1173 u19 19)⟩,⟨Z2004,Z6096,Z2004,Z2004⟩,⟨(R Z2835 u115 115),Z7277,(R Z2835 u115 115),(R Z2835 u115 115)⟩,Z3769⟩⟩,⟨⟨⟨Z267,Z4751,Z267,Z267⟩,⟨(R u96 Z1446 96),Z5579,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2229,(R (R Z6472 u21 21) u85 85),Z2229,Z2229⟩,⟨Z3103,(R (R Z7659 u21 21) u85 85),Z3103,Z3103⟩⟩,⟨⟨Z497,Z5016,Z497,Z497⟩,⟨(R u32 Z1632 32),Z5743,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u48 Z2364 48),(R Z6761 u68 68),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨(R u112 (R u96 Z3309 96) 112),Z7849,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z738,Z5161,Z738,Z738⟩,⟨Z1856,Z5922,Z1856,Z1856⟩,⟨Z2674,(R (R Z7111 u21 21) u85 85),Z2674,Z2674⟩,Z3613⟩,⟨⟨(R u32 Z1221 32),Z5374,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u48 Z2035 48),Z6162,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R u113 Z2928 113),(R (R Z7427 u21 21) u85 85),(R u113 Z2928 113),(R u113 Z2928 113)⟩,Z3842⟩⟩,⟨⟨⟨Z296,Z4828,Z296,Z296⟩,⟨(R Z1513 u85 85),Z5615,(R Z1513 u85 85),(R Z1513 u85 85)⟩,⟨(R u48 Z2259 48),Z6548,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3143,(R (R Z7682 u21 21) u85 85),Z3143,Z3143⟩⟩,⟨⟨(R u75 Z548 75),Z5067,(R u75 Z548 75),(R u75 Z548 75)⟩,⟨(R u96 Z1658 96),Z5784,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2433 112),(R (R (R Z6825 u21 21) u68 68) u85 85),(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3392⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5203,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1911,(R Z5992 u68 68),Z1911,Z1911⟩,⟨(R (R Z2731 u85 85) u118 118),Z7148,(R (R Z2731 u85 85) u118 118),(R (R Z2731 u85 85) u118 118)⟩,Z3654⟩,⟨⟨(R Z1302 u81 81),Z5427,(R Z1302 u81 81),(R Z1302 u81 81)⟩,⟨(R u112 Z2073 112),Z6212,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R (R Z2971 u50 50) u57 57),Z7472,(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩,Z3869⟩⟩,⟨⟨⟨Z342,Z4886,Z342,Z342⟩,⟨(R u96 Z1546 96),Z5650,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2306,Z6604,Z2306,Z2306⟩,⟨(R u54 Z3176 54),Z7717,(R u54 Z3176 54),(R u54 Z3176 54)⟩⟩,⟨⟨Z628,Z5103,Z628,Z628⟩,⟨Z1754,Z5813,Z1754,Z1754⟩,⟨(R u112 Z2482 112),(R (R Z6889 u21 21) u85 85),(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3447⟩,⟨⟨Z1002,Z5259,Z1002,Z1002⟩,⟨Z1954,Z6036,Z1954,Z1954⟩,⟨Z2797,(R (R Z7227 u21 21) u85 85),Z2797,Z2797⟩,Z3706⟩,⟨⟨(R Z1354 u82 82),Z5464,(R Z1354 u82 82),(R Z1354 u82 82)⟩,⟨(R Z2134 u73 73),Z6316,(R Z2134 u73 73),(R Z2134 u73 73)⟩,⟨Z2997,(R Z7532 u82 82),Z2997,Z2997⟩,Z3886⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u73 73) u81 81),Z4148,(R (R (R (R u65 Z34 65) u67 67) u73 73) u81 81),(R (R (R (R u65 Z34 65) u67 67) u73 73) u81 81)⟩,⟨(R Z1359 u82 82),Z5479,(R Z1359 u82 82),(R Z1359 u82 82)⟩,⟨Z2146,Z6338,Z2146,Z2146⟩,⟨Z3009,(R Z7542 u82 82),Z3009,Z3009⟩⟩,⟨⟨(R Z351 u67 67),Z4904,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨(R u96 Z1557 96),Z5676,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2313,Z6624,Z2313,Z2313⟩,⟨Z3211,Z7738,Z3211,Z3211⟩⟩,⟨⟨Z647,Z5117,Z647,Z647⟩,⟨Z1759,Z5821,Z1759,Z1759⟩,⟨(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),(R (R (R Z6947 u21 21) u82 82) u85 85),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57)⟩,Z3456⟩,⟨⟨(R (R Z1041 u68 68) u82 82),Z5264,(R (R Z1041 u68 68) u82 82),(R (R Z1041 u68 68) u82 82)⟩,⟨(R (R Z1975 u110 110) u118 118),Z6058,(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨(R Z2813 u51 51),(R (R Z7232 u21 21) u85 85),(R Z2813 u51 51),(R Z2813 u51 51)⟩,Z3741⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4564,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u32 Z1414 32),Z5507,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R Z2187 u110 110),(R Z6400 u82 82),(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨Z3052,(R (R Z7646 u21 21) u85 85),Z3052,Z3052⟩⟩,⟨⟨Z403,Z4986,Z403,Z403⟩,⟨(R u96 Z1602 96),Z5721,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R Z2345 u110 110),Z6710,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3259,Z7785,Z3259,Z3259⟩⟩,⟨⟨Z697,Z5142,Z697,Z697⟩,⟨Z1822,Z5863,Z1822,Z1822⟩,⟨Z2648,Z7046,Z2648,Z2648⟩,Z3559⟩,⟨⟨(R u83 Z1191 83),Z5312,(R u83 Z1191 83),(R u83 Z1191 83)⟩,⟨Z2015,Z6112,Z2015,Z2015⟩,⟨(R u54 Z2841 54),(R Z7402 u82 82),(R u54 Z2841 54),(R u54 Z2841 54)⟩,Z3794⟩⟩,⟨⟨⟨Z282,Z4763,Z282,Z282⟩,⟨(R u96 Z1458 96),Z5591,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u75 Z2234 75),(R (R Z6492 u21 21) u85 85),(R u75 Z2234 75),(R u75 Z2234 75)⟩,⟨Z3115,(R (R Z7665 u21 21) u85 85),Z3115,Z3115⟩⟩,⟨⟨Z502,Z5056,Z502,Z502⟩,⟨(R u96 Z1646 96),Z5749,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2406 48),(R Z6791 u68 68),(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3326⟩,⟨⟨Z748,Z5178,Z748,Z748⟩,⟨(R Z1870 u68 68),(R Z5956 u68 68),(R Z1870 u68 68),(R Z1870 u68 68)⟩,⟨(R Z2679 u115 115),(R (R Z7117 u21 21) u85 85),(R Z2679 u115 115),(R Z2679 u115 115)⟩,Z3618⟩,⟨⟨(R u96 Z1242 96),Z5393,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u48 Z2045 48),(R (R Z6188 u21 21) u85 85),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u113 Z2937 113),(R (R Z7433 u21 21) u85 85),(R u113 Z2937 113),(R u113 Z2937 113)⟩,Z3854⟩⟩,⟨⟨⟨(R u3 Z305 3),Z4848,(R u3 Z305 3),(R u3 Z305 3)⟩,⟨(R Z1518 u85 85),Z5625,(R Z1518 u85 85),(R Z1518 u85 85)⟩,⟨(R u112 Z2274 112),Z6564,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3153,(R (R Z7687 u21 21) u85 85),Z3153,Z3153⟩⟩,⟨⟨(R u75 (R Z563 u67 67) 75),Z5072,(R u75 (R Z563 u67 67) 75),(R u75 (R Z563 u67 67) 75)⟩,⟨Z1712,Z5794,Z1712,Z1712⟩,⟨(R u48 Z2457 48),(R Z6832 u68 68),(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3399⟩,⟨⟨(R (R Z904 u2 2) u17 17),Z5224,(R (R Z904 u2 2) u17 17),(R (R Z904 u2 2) u17 17)⟩,⟨Z1922,(R Z6006 u68 68),Z1922,Z1922⟩,⟨(R u54 Z2748 54),Z7170,(R u54 Z2748 54),(R u54 Z2748 54)⟩,Z3665⟩,⟨⟨Z1315,Z5441,Z1315,Z1315⟩,⟨Z2084,Z6224,Z2084,Z2084⟩,⟨Z2985,(R (R (R Z7502 u21 21) u82 82) u85 85),Z2985,Z2985⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R (R Z87 u68 68) u82 82),Z4320,(R (R Z87 u68 68) u82 82),(R (R Z87 u68 68) u82 82)⟩,⟨(R (R Z1385 u11 11) u19 19),Z5487,(R (R Z1385 u11 11) u19 19),(R (R Z1385 u11 11) u19 19)⟩,⟨Z2162,(R (R (R Z6356 u21 21) u82 82) u85 85),Z2162,Z2162⟩,⟨(R (R Z3023 u51 51) u57 57),(R (R Z7633 u21 21) u85 85),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨Z357,Z4916,Z357,Z357⟩,⟨Z1570,Z5691,Z1570,Z1570⟩,⟨Z2332,Z6644,Z2332,Z2332⟩,⟨Z3226,Z7744,Z3226,Z3226⟩⟩,⟨⟨Z659,Z5122,Z659,Z659⟩,⟨Z1763,Z5833,Z1763,Z1763⟩,⟨(R u113 Z2515 113),(R (R Z6973 u21 21) u85 85),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3465⟩,⟨⟨(R (R (R Z1143 u82 82) u85 85) u118 118),Z5272,(R (R (R Z1143 u82 82) u85 85) u118 118),(R (R (R Z1143 u82 82) u85 85) u118 118)⟩,⟨Z1989,Z6072,Z1989,Z1989⟩,⟨Z2821,(R (R Z7237 u21 21) u85 85),Z2821,Z2821⟩,Z3760⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4668,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u32 Z1426 32),Z5537,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R Z2211 u11 11),(R (R Z6456 u21 21) u85 85),(R Z2211 u11 11),(R Z2211 u11 11)⟩,⟨Z3075,(R (R Z7651 u21 21) u85 85),Z3075,Z3075⟩⟩,⟨⟨Z471,Z5000,Z471,Z471⟩,⟨(R u96 Z1606 96),Z5730,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2351 48),(R Z6740 u68 68),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3264,Z7799,Z3264,Z3264⟩⟩,⟨⟨Z714,Z5146,Z714,Z714⟩,⟨Z1843,Z5869,Z1843,Z1843⟩,⟨(R (R Z2652 u50 50) u51 51),Z7072,(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,Z3566⟩,⟨⟨(R u32 Z1203 32),Z5323,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2020,Z6126,Z2020,Z2020⟩,⟨Z2876,(R Z7408 u82 82),Z2876,Z2876⟩,Z3820⟩⟩,⟨⟨⟨Z286,Z4774,Z286,Z286⟩,⟨Z1485,Z5601,Z1485,Z1485⟩,⟨(R u48 Z2243 48),Z6524,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R Z3131 u57 57),(R (R Z7670 u21 21) u85 85),(R Z3131 u57 57),(R Z3131 u57 57)⟩⟩,⟨⟨(R Z506 u73 73),Z5060,(R Z506 u73 73),(R Z506 u73 73)⟩,⟨(R u96 Z1650 96),Z5759,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2410 48),(R (R Z6803 u68 68) u82 82),(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3335⟩,⟨⟨Z765,Z5185,Z765,Z765⟩,⟨(R (R Z1896 u5 5) u33 33),(R Z5964 u68 68),(R (R Z1896 u5 5) u33 33),(R (R Z1896 u5 5) u33 33)⟩,⟨(R u54 (R u49 Z2687 49) 54),Z7129,(R u54 (R u49 Z2687 49) 54),(R u54 (R u49 Z2687 49) 54)⟩,Z3633⟩,⟨⟨Z1255,Z5409,Z1255,Z1255⟩,⟨(R u112 Z2058 112),Z6196,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2958,Z7446,Z2958,Z2958⟩,Z3860⟩⟩,⟨⟨⟨Z310,Z4861,Z310,Z310⟩,⟨(R u32 Z1522 32),Z5635,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u112 Z2281 112),Z6580,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3157,Z7696,Z3157,Z3157⟩⟩,⟨⟨Z591,Z5091,Z591,Z591⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z5800,(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2467 48),(R Z6838 u68 68),(R u48 Z2467 48),(R u48 Z2467 48)⟩,Z3433⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z5240,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨Z1931,(R Z6020 u68 68),Z1931,Z1931⟩,⟨(R u54 (R Z2755 u50 50) 54),(R (R Z7190 u21 21) u85 85),(R u54 (R Z2755 u50 50) 54),(R u54 (R Z2755 u50 50) 54)⟩,Z3672⟩,⟨⟨Z1330,Z5456,Z1330,Z1330⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z6232,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨Z2990,(R (R (R Z7508 u21 21) u82 82) u85 85),Z2990,Z2990⟩,Z3879⟩⟩⟩,⟨⟨⟨⟨(R (R (R u3 Z113 3) u11 11) u19 19),Z4456,(R (R (R u3 Z113 3) u11 11) u19 19),(R (R (R u3 Z113 3) u11 11) u19 19)⟩,⟨(R u83 Z1395 83),Z5499,(R u83 Z1395 83),(R u83 Z1395 83)⟩,⟨Z2172,(R Z6376 u82 82),Z2172,Z2172⟩,⟨Z3035,(R (R Z7637 u21 21) u85 85),Z3035,Z3035⟩⟩,⟨⟨Z375,Z4926,Z375,Z375⟩,⟨(R u32 Z1576 32),Z5705,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2336,Z6668,Z2336,Z2336⟩,⟨Z3233,Z7753,Z3233,Z3233⟩⟩,⟨⟨(R Z669 u73 73),Z5133,(R Z669 u73 73),(R Z669 u73 73)⟩,⟨(R (R Z1786 u33 33) u51 51),Z5847,(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u113 Z2550 113),(R (R Z6978 u21 21) u85 85),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3493⟩,⟨⟨(R (R Z1147 u82 82) u118 118),Z5287,(R (R Z1147 u82 82) u118 118),(R (R Z1147 u82 82) u118 118)⟩,⟨Z1993,Z6080,Z1993,Z1993⟩,⟨Z2828,Z7249,Z2828,Z2828⟩,Z3764⟩⟩,⟨⟨⟨Z261,Z4732,Z261,Z261⟩,⟨(R u96 Z1440 96),Z5549,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u75 Z2225 75),(R (R Z6466 u21 21) u85 85),(R u75 Z2225 75),(R u75 Z2225 75)⟩,⟨Z3086,(R (R Z7656 u21 21) u85 85),Z3086,Z3086⟩⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z5008,(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,⟨(R u32 Z1628 32),Z5735,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2361 48),(R (R (R Z6752 u21 21) u68 68) u85 85),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7828,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R Z721 u110 110),Z5154,(R Z721 u110 110),(R Z721 u110 110)⟩,⟨Z1847,Z5883,Z1847,Z1847⟩,⟨Z2671,(R (R Z7108 u21 21) u85 85),Z2671,Z2671⟩,Z3579⟩,⟨⟨(R u32 Z1215 32),Z5368,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2025,Z6156,Z2025,Z2025⟩,⟨(R u113 Z2921 113),(R (R Z7424 u21 21) u85 85),(R u113 Z2921 113),(R u113 Z2921 113)⟩,Z3830⟩⟩,⟨⟨⟨Z292,Z4802,Z292,Z292⟩,⟨Z1504,Z5610,Z1504,Z1504⟩,⟨(R u48 Z2253 48),Z6541,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3139,(R (R Z7675 u21 21) u85 85),Z3139,Z3139⟩⟩,⟨⟨(R Z510 u73 73),Z5064,(R Z510 u73 73),(R Z510 u73 73)⟩,⟨(R u96 Z1655 96),Z5771,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2430 112),(R (R (R Z6821 u21 21) u68 68) u85 85),(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3341⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5189,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1905,(R (R (R Z5984 u21 21) u68 68) u85 85),Z1905,Z1905⟩,⟨(R u113 Z2718 113),Z7136,(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3641⟩,⟨⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z5415,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨(R u112 Z2067 112),Z6205,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R (R Z2967 u50 50) u57 57),Z7454,(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩,Z3864⟩⟩,⟨⟨⟨Z336,Z4867,Z336,Z336⟩,⟨(R u32 Z1533 32),Z5647,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2295,Z6596,Z2295,Z2295⟩,⟨(R u54 Z3166 54),Z7703,(R u54 Z3166 54),(R u54 Z3166 54)⟩⟩,⟨⟨Z618,Z5098,Z618,Z618⟩,⟨Z1751,Z5809,Z1751,Z1751⟩,⟨(R u112 Z2475 112),(R Z6850 u68 68),(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3439⟩,⟨⟨(R (R u83 (R (R Z986 u67 67) u81 81) 83) u115 115),Z5253,(R (R u83 (R (R Z986 u67 67) u81 81) 83) u115 115),(R (R u83 (R (R Z986 u67 67) u81 81) 83) u115 115)⟩,⟨(R u54 Z1943 54),Z6030,(R u54 Z1943 54),(R u54 Z1943 54)⟩,⟨Z2787,(R (R (R Z7203 u21 21) u82 82) u85 85),Z2787,Z2787⟩,Z3701⟩,⟨⟨Z1340,Z5461,Z1340,Z1340⟩,⟨Z2130,Z6310,Z2130,Z2130⟩,⟨Z2994,(R Z7513 u82 82),Z2994,Z2994⟩,Z3883⟩⟩⟩,⟨⟨⟨⟨Z158,Z4512,Z158,Z158⟩,⟨(R u75 Z1402 75),Z5503,(R u75 Z1402 75),(R u75 Z1402 75)⟩,⟨Z2182,(R Z6390 u82 82),Z2182,Z2182⟩,⟨(R Z3047 u115 115),(R (R Z7642 u21 21) u85 85),(R Z3047 u115 115),(R Z3047 u115 115)⟩⟩,⟨⟨Z382,Z4955,Z382,Z382⟩,⟨(R u32 Z1581 32),Z5712,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2341,Z6698,Z2341,Z2341⟩,⟨Z3248,Z7773,Z3248,Z3248⟩⟩,⟨⟨Z678,Z5138,Z678,Z678⟩,⟨(R (R Z1815 u67 67) u115 115),Z5853,(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,⟨Z2628,(R (R Z7041 u21 21) u85 85),Z2628,Z2628⟩,Z3536⟩,⟨⟨(R (R Z1174 u19 19) u21 21),Z5304,(R (R Z1174 u19 19) u21 21),(R (R Z1174 u19 19) u21 21)⟩,⟨Z2007,Z6100,Z2007,Z2007⟩,⟨(R Z2836 u115 115),Z7281,(R Z2836 u115 115),(R Z2836 u115 115)⟩,Z3771⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),Z4755,(R (R Z272 u2 2) u5 5),(R (R Z272 u2 2) u5 5)⟩,⟨(R u96 Z1450 96),Z5582,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u75 Z2230 75),(R (R Z6478 u21 21) u85 85),(R u75 Z2230 75),(R u75 Z2230 75)⟩,⟨Z3104,(R (R Z7660 u21 21) u85 85),Z3104,Z3104⟩⟩,⟨⟨Z498,Z5025,Z498,Z498⟩,⟨(R u32 Z1636 32),Z5744,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2402 48),(R Z6762 u68 68),(R u48 Z2402 48),(R u48 Z2402 48)⟩,(R u112 (R u96 Z3310 96) 112)⟩,⟨⟨Z739,Z5163,Z739,Z739⟩,⟨Z1858,Z5930,Z1858,Z1858⟩,⟨(R Z2675 u115 115),(R (R Z7112 u21 21) u85 85),(R Z2675 u115 115),(R Z2675 u115 115)⟩,Z3614⟩,⟨⟨(R u96 Z1229 96),Z5377,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u48 Z2038 48),Z6166,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u113 Z2930 113),(R (R Z7428 u21 21) u85 85),(R u113 Z2930 113),(R u113 Z2930 113)⟩,Z3847⟩⟩,⟨⟨⟨Z297,Z4831,Z297,Z297⟩,⟨(R Z1514 u85 85),Z5618,(R Z1514 u85 85),(R Z1514 u85 85)⟩,⟨(R u48 Z2260 48),Z6556,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3145,(R (R Z7683 u21 21) u85 85),Z3145,Z3145⟩⟩,⟨⟨(R u75 Z557 75),Z5068,(R u75 Z557 75),(R u75 Z557 75)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5785,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u112 Z2434 112),(R (R (R Z6826 u21 21) u68 68) u85 85),(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3393⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5211,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1912,(R Z5994 u68 68),Z1912,Z1912⟩,⟨(R u54 Z2736 54),Z7151,(R u54 Z2736 54),(R u54 Z2736 54)⟩,Z3656⟩,⟨⟨(R (R Z1304 u73 73) u81 81),Z5429,(R (R Z1304 u73 73) u81 81),(R (R Z1304 u73 73) u81 81)⟩,⟨(R u112 Z2074 112),Z6218,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z2978,Z7477,Z2978,Z2978⟩,Z3870⟩⟩,⟨⟨⟨Z346,Z4887,Z346,Z346⟩,⟨(R u96 Z1547 96),Z5652,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2308,Z6606,Z2308,Z2308⟩,⟨Z3181,Z7728,Z3181,Z3181⟩⟩,⟨⟨Z634,Z5104,Z634,Z634⟩,⟨Z1755,Z5814,Z1755,Z1755⟩,⟨(R u112 Z2483 112),Z6891,(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3451⟩,⟨⟨Z1005,Z5260,Z1005,Z1005⟩,⟨Z1957,Z6044,Z1957,Z1957⟩,⟨Z2807,(R (R Z7228 u21 21) u85 85),Z2807,Z2807⟩,Z3708⟩,⟨⟨(R Z1355 u82 82),Z5473,(R Z1355 u82 82),(R Z1355 u82 82)⟩,⟨(R Z2135 u73 73),Z6320,(R Z2135 u73 73),(R Z2135 u73 73)⟩,⟨Z2998,(R Z7535 u82 82),Z2998,Z2998⟩,Z4080⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27615 ok27615)
