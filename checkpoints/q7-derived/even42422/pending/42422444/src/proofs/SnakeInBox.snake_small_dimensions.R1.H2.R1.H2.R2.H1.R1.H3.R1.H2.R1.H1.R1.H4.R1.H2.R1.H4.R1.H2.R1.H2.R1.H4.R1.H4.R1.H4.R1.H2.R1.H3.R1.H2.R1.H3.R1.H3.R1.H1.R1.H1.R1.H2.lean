import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1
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
private def s19530 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 88520618459156) (lf 57349) (lf 57349)) (node (lf 64324987297813) (lf 90167201644580) (lf 64324987297813) (lf 64324987297813)) (lf 14967070923) (lf 3318163)) (node (node (lf 94568470151309) (lf 1126010968322555978) (lf 94568470151309) (lf 94568470151309)) (node (lf 12819325103) (lf 135247849947186) (lf 12819325103) (lf 12819325103)) (lf 1958123) (lf 7379454317788934766616)) (node (node (lf 954862087250813074) (lf 909801896485994504) (lf 954862087250813074) (lf 954862087250813074)) (lf 1486237360290619402) (lf 136905641107641) (lf 9150666011339979096094)) (node (node (lf 3557072901) (lf 9002749776382260445198) (lf 3557072901) (lf 3557072901)) (lf 12544200349672429731860) (lf 3440913) (lf 1135039059707527280))) (node (node (node (lf 1006706695) (lf 945846092506480676) (lf 1006706695) (lf 1006706695)) (node (lf 16510288055) (lf 9002920925262728740900) (lf 16510288055) (lf 16510288055)) (lf 16980353243) (lf 3449251)) (node (node (lf 81605370723237347941498886) (lf 16375881844) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 2105535) (lf 135253487173706) (lf 2105535) (lf 2105535)) (lf 9372026984762366017742) (lf 8043564126041450856472)) (node (node (lf 828750302635262088) (lf 5460875833932270125068) (lf 828750302635262088) (lf 828750302635262088)) (lf 990906280989769868) (lf 114852675792886373586534460) (lf 1144014372185554984)) (node (node (lf 96768365985928) (lf 130851414065166) (lf 96768365985928) (lf 96768365985928)) (lf 5973401683) (lf 3490079) (lf 725156514947497992))) (node (node (node (lf 22541129293829) (lf 108862456250418) (lf 22541129293829) (lf 22541129293829)) (node (lf 16711622825) (lf 9224471005331995918372) (lf 16711622825) (lf 16711622825)) (lf 14967038111) (lf 819742003263946768)) (node (node (lf 114908697059469) (lf 6051162634893771505672) (lf 114908697059469) (lf 114908697059469)) (node (lf 1736908) (lf 1099009158747635820) (lf 1736908) (lf 1736908)) (lf 1126035163149394130) (lf 8043681219631762702360)) (node (node (lf 119857371906194) (lf 8781388846397831544844) (lf 119857371906194) (lf 119857371906194)) (lf 131406606491851) (lf 1056895) (lf 1116992774823936046)) (node (node (lf 12684992653) (lf 9932423188) (lf 12684992653) (lf 12684992653)) (lf 1108007568621101254) (lf 3326259) (lf 1157506477490077708))) (node (node (node (lf 900812294652559497) (lf 1157540566243360838) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 8389107757) (lf 135247849947174) (lf 8389107757) (lf 8389107757)) (lf 2105553) (lf 6346391613663047041048)) (node (node (lf 46731190542357) (lf 9076464691784659927048) (lf 46731190542357) (lf 46731190542357)) (lf 1035941177416278150) (lf 2023543) (lf 963870386285101084)) (node (node (lf 12819095695) (lf 9002956940865608237068) (lf 12819095695) (lf 12819095695)) (lf 16174948557) (lf 3350935) (lf 981894682144096328)) (node (node (lf 16174686383) (lf 134150351650836) (lf 16174686383) (lf 16174686383)) (lf 14564270233) (lf 3539273) (lf 1125988426924900364)))) (node (node (node (node (lf 155655) (lf 945844442366623764) (lf 155655) (lf 155655)) (node (lf 134702591025317) (lf 1125990074983792676) (lf 134702591025317) (lf 134702591025317)) (lf 16846119123) (lf 3285391)) (node (node (lf 1171471) (lf 115459526328402) (lf 1171471) (lf 1171471)) (node (lf 12819292319) (lf 945864780647383110) (lf 12819292319) (lf 12819292319)) (lf 8389533805) (lf 7895963151853741735960)) (node (node (lf 5838675987) (lf 1125974681821003784) (lf 5838675987) (lf 5838675987)) (lf 128656686547147) (lf 69827377979483) (lf 819754099502645288)) (node (node (lf 12081004709) (lf 945833992576712718) (lf 12081004709) (lf 12081004709)) (lf 134705007206611) (lf 3211543) (lf 1144052856032051324))) (node (node (node (lf 122887) (lf 108862456250406) (lf 122887) (lf 122887)) (node (lf 8120639541) (lf 945846088949710884) (lf 8120639541) (lf 8120639541)) (lf 14832803997) (lf 3244411)) (node (node (lf 783713206245908614) (lf 16778215457) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 2105533) (lf 130855977467986) (lf 2105533) (lf 2105533)) (lf 9372026984762097385646) (lf 7379508360984463310872)) (node (node (lf 7969822190145161560200) (lf 639588120148426764) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 43435743043599) (lf 1153060609204125884) (lf 7896161319033439420456)) (node (node (lf 12550791341) (lf 1071934784022609934) (lf 12550791341) (lf 12550791341)) (lf 7986667603) (lf 3309863) (lf 88519813152776))) (node (node (node (lf 40133852274697) (lf 1318962) (lf 40133852274697) (lf 40133852274697)) (node (lf 1548475) (lf 13288128550) (lf 1548475) (lf 1548475)) (lf 106390194915959185433296928) (lf 7895963147455695224848)) (node (node (lf 1204243) (lf 76974940848136) (lf 1204243) (lf 1204243)) (lf 1468220762355195910) (lf 8121131061) (lf 9371927857734559154200)) (node (node (lf 1286173) (lf 945832893064986636) (lf 1286173) (lf 1286173)) (lf 122609439662223) (lf 2105599) (lf 9371873826633658515502)) (node (node (lf 11879702671) (lf 9932521492) (lf 11879702671) (lf 11879702671)) (lf 8120901719) (lf 3506491) (lf 88520081686540))) (node (node (node (lf 1155085) (lf 1098987171535028294) (lf 1155085) (lf 1155085)) (node (lf 12685107357) (lf 945866977925742642) (lf 12685107357) (lf 12685107357)) (lf 1990887) (lf 7600770210677578252312)) (node (node (lf 46732801187861) (lf 7453223270889304653832) (lf 46732801187861) (lf 46732801187861)) (lf 1477229061658451976) (lf 135805995245751) (lf 7379454321087469649950)) (node (node (lf 999903581619609742) (lf 135249326424076) (lf 999903581619609742) (lf 999903581619609742)) (lf 50033618231379) (lf 3514795) (lf 963883582169464910)) (node (node (lf 11879653521) (lf 909817289648685092) (lf 11879653521) (lf 11879653521)) (lf 67626072694859) (lf 3293515) (lf 88520215805966)))) (node (node (node (node (lf 1196166) (lf 1157559254585868308) (lf 1196166) (lf 1196166)) (node (lf 134702322458773) (lf 8781541981979301953572) (lf 134702322458773) (lf 134702322458773)) (lf 6241869909) (lf 3457393)) (node (node (lf 43432789811215) (lf 1108000967859552338) (lf 43432789811215) (lf 43432789811215)) (node (lf 17114325151) (lf 135253218738246) (lf 17114325151) (lf 17114325151)) (lf 69826572574799) (lf 9297915701458217795608)) (node (node (lf 5838725127) (lf 115457848393736) (lf 5838725127) (lf 5838725127)) (lf 59928551710733) (lf 1702429936633724986) (lf 8043591156435308150824)) (node (node (lf 161631296610310) (lf 108861181181966) (lf 161631296610310) (lf 161631296610310)) (lf 134704470319253) (lf 3408153) (lf 9372062992111659581512))) (node (node (node (lf 581639) (lf 2105382) (lf 581639) (lf 581639)) (node (lf 12416639157) (lf 11006738468) (lf 12416639157) (lf 12416639157)) (lf 6376087639) (lf 3383707)) (node (node (lf 1187857) (lf 141304022384748) (lf 1187857) (lf 1187857)) (node (lf 1450145) (lf 16375513196) (lf 1450145) (lf 1450145)) (lf 1153054011731607728) (lf 918834389742878744)) (node (node (lf 12550643859) (lf 666609714020384780) (lf 12550643859) (lf 12550643859)) (lf 114912858300615) (lf 115457138711704186634616894) (lf 963870387358842924)) (node (node (lf 15704998060) (lf 7305649324896429572116) (lf 15704998060) (lf 15704998060)) (lf 135804250415303) (lf 3391789) (lf 945844441561317384))) (node (node (node (lf 79791760605869319544422404) (lf 141303619682354) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 2056379) (lf 115455969345574) (lf 2056379) (lf 2056379)) (lf 2105567) (lf 1116992772810670096)) (node (node (lf 417811) (lf 7453124191697502322696) (lf 417811) (lf 417811)) (lf 113812943986823) (lf 139104933028053) (lf 6346436651858344083484)) (node (node (lf 10537312397) (lf 9395650572) (lf 10537312397) (lf 10537312397)) (lf 8781650092566125297806) (lf 3162371) (lf 1144014372990861364)) (node (node (lf 16040452239) (lf 9002902902068126203924) (lf 16040452239) (lf 16040452239)) (lf 14564384981) (lf 3506497) (lf 1157540562351046668))) (node (node (node (lf 42333143932939) (lf 945866983227408458) (lf 42333143932939) (lf 42333143932939)) (node (lf 16980091061) (lf 115455969345586) (lf 16980091061) (lf 16980091061)) (lf 892965) (lf 8855148807692109463576)) (node (node (lf 83418980840616371454885892) (lf 9002749773083725561864) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 14027399305) (lf 9372063017957968232630) (lf 900819991636017182)) (node (node (lf 270353) (lf 666610813532012558) (lf 270353) (lf 270353)) (lf 120410953392339) (lf 3211529) (lf 981902378725490774)) (node (node (lf 168229171781650) (lf 1071946878649942052) (lf 168229171781650) (lf 168229171781650)) (lf 138003542139091) (lf 3227987) (lf 945844441963970574)))) (node (node (node (node (lf 1409392645) (lf 891802896977936420) (lf 1409392645) (lf 1409392645)) (node (lf 9002857885867424645268) (lf 7748542328248197529636) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 6241820701) (lf 3309943)) (node (node (lf 43433863536651) (lf 1319020) (lf 43433863536651) (lf 43433863536651)) (node (lf 1564861) (lf 945866979670638666) (lf 1564861) (lf 1564861)) (lf 132507191861423) (lf 7379481339386699038744)) (node (node (lf 1253401) (lf 130851011411976) (lf 1253401) (lf 1253401)) (lf 13758980237) (lf 9372081034554964132026) (lf 954863187835650088)) (node (node (lf 10920724719606218129416) (lf 9076707889463073259534) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 14832803989) (lf 3473693) (lf 8855419053356566134862))) (node (node (node (lf 13355835527) (lf 135250735710246) (lf 13355835527) (lf 13355835527)) (node (lf 12416622761) (lf 137449960325156) (lf 12416622761) (lf 12416622761)) (lf 14967070927) (lf 8043465042451602014224)) (node (node (lf 82209907429036952849072140) (lf 1157560360539963508) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 14295867593) (lf 137454926381166) (lf 14295867593) (lf 14295867593)) (lf 16443662547) (lf 981884784526180376)) (node (node (lf 14698143891) (lf 738667308058443788) (lf 14698143891) (lf 14698143891)) (lf 114912858267791) (lf 9445881521099733975230) (lf 7896107278036934131756)) (node (node (lf 90673421238059478307602444) (lf 8781388850795878055956) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (lf 9076798002144061571270) (lf 3195187) (lf 1125988426656464904))) (node (node (node (lf 756688309946753158) (lf 141304022384690) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 4094074925) (lf 16375513126) (lf 4094074925) (lf 4094074925)) (lf 1810593) (lf 819740904289173528)) (node (node (lf 14161191059) (lf 666607514191822856) (lf 14161191059) (lf 14161191059)) (lf 127008023109831) (lf 1135043461982863540) (lf 7379454319987958022172)) (node (node (lf 1302559) (lf 7748542315054057996300) (lf 1302559) (lf 1302559)) (lf 7583965201) (lf 3260675) (lf 1080966177365033018)) (node (node (lf 7583703057) (lf 115458653700116) (lf 7583703057) (lf 7583703057)) (lf 14564368585) (lf 3293511) (lf 1071945231396356108))) (node (node (node (lf 42333143932933) (lf 1157555959674814538) (lf 42333143932933) (lf 42333143932933)) (node (lf 8523341883) (lf 16375513138) (lf 8523341883) (lf 8523341883)) (lf 16577781959) (lf 6420223625954293252120)) (node (node (lf 117110136316053) (lf 9127116808) (lf 117110136316053) (lf 117110136316053)) (lf 50033081278475) (lf 113643749955258445950812216) (lf 981884784928833566)) (node (node (lf 1319057) (lf 7453223274187839537166) (lf 1319057) (lf 1319057)) (lf 1089990970819895442) (lf 3244303) (lf 1080983769551077466)) (node (node (lf 33538661834773) (lf 891802890870865956) (lf 33538661834773) (lf 33538661834773)) (lf 122610245066955) (lf 3391829) (lf 1071945231530573838))))) (node (node (node (node (node (lf 90117) (lf 88520618557460) (lf 90117) (lf 90117)) (node (lf 93089501971846011145191444) (lf 1071946878650040356) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (lf 16846151899) (lf 3408225)) (node (node (lf 112160656195725) (lf 1157562556744679498) (lf 112160656195725) (lf 112160656195725)) (node (lf 12819325087) (lf 111063962566726) (lf 12819325087) (lf 12819325087)) (lf 16846250187) (lf 7527028270378879615000)) (node (node (lf 954862087519248530) (lf 945830694041829384) (lf 954862087519248530) (lf 954862087519248530)) (lf 120410416455883) (lf 1153058410315055288) (lf 6641611585233067819048)) (node (node (lf 99517413531813) (lf 9076536752677232869390) (lf 99517413531813) (lf 99517413531813)) (lf 12544308438262711230484) (lf 3178773) (lf 1144046258962284656))) (node (node (node (lf 73735) (lf 11007172644) (lf 73735) (lf 73735)) (node (lf 135252682408119) (lf 9076707901557701165092) (lf 135252682408119) (lf 135252682408119)) (lf 14832853149) (lf 3473785)) (node (node (lf 96217938911367) (lf 17248977012) (lf 96217938911367) (lf 96217938911367)) (node (lf 1548473) (lf 137452510462026) (lf 1548473) (lf 1548473)) (lf 9372026984762366017710) (lf 9150368770466037219352)) (node (node (lf 972865490711117960) (lf 6051171644292049518604) (lf 972865490711117960) (lf 972865490711117960)) (lf 1695823) (lf 139105067245789) (lf 7822320299542938452008)) (node (node (lf 101166412497032) (lf 134149948997646) (lf 101166412497032) (lf 101166412497032)) (lf 6376054867) (lf 3211559) (lf 725157614459142152))) (node (node (node (lf 40133315338245) (lf 141300532297778) (lf 40133315338245) (lf 40133315338245)) (node (lf 16711622809) (lf 9224480012531250675748) (lf 16711622809) (lf 16711622809)) (lf 17114587343) (lf 7526983229984559317008)) (node (node (lf 7674638256168252850316) (lf 630578717172793352) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 1630279) (lf 1126034055449444460) (lf 1630279) (lf 1630279)) (lf 2007157) (lf 9150485864056349065240)) (node (node (lf 119859250970780) (lf 9002749775282748817420) (lf 119859250970780) (lf 119859250970780)) (lf 122609439694991) (lf 1056893) (lf 7896134300734210031662)) (node (node (lf 846773498580074636) (lf 891794094777843732) (lf 846773498580074636) (lf 846773498580074636)) (lf 1108007568553951430) (lf 3391797) (lf 738678858970333196))) (node (node (node (lf 1006739467) (lf 13288874054) (lf 1006739467) (lf 1006739467)) (node (lf 8389107741) (lf 13288128562) (lf 8389107741) (lf 8389107741)) (lf 1712289) (lf 6420178589958019465240)) (node (node (lf 29138736029701) (lf 738665108229881864) (lf 29138736029701) (lf 29138736029701)) (lf 1035945575462789254) (lf 69827109511255) (lf 981884784794615836)) (node (node (lf 14966579343) (lf 9396125708) (lf 14966579343) (lf 14966579343)) (lf 14027432081) (lf 3416479) (lf 1144024268729729096)) (node (node (lf 11879686313) (lf 135249863294996) (lf 11879686313) (lf 11879686313)) (lf 16711884953) (lf 3195211) (lf 1157562552583929868)))) (node (node (node (node (lf 155659) (lf 10805739540) (lf 155659) (lf 155659)) (node (lf 134702591025301) (lf 7453376408669798318116) (lf 134702591025301) (lf 134702591025301)) (lf 16846119115) (lf 3309935)) (node (node (lf 17043571204107) (lf 141301337915474) (lf 17043571204107) (lf 17043571204107)) (node (lf 17114325175) (lf 13288439878) (lf 17114325175) (lf 17114325175)) (lf 68727060930637) (lf 8043537104443686584344)) (node (node (lf 2080579591) (lf 111059801817096) (lf 2080579591) (lf 2080579591)) (lf 128657491853515) (lf 69827377979451) (lf 7379508369780556333096)) (node (node (lf 1324083581899038726) (lf 9529868302) (lf 1324083581899038726) (lf 1324083581899038726)) (lf 121510330785941) (lf 3277079) (lf 7822320309438543102010))) (node (node (node (lf 2617368583) (lf 111061479538726) (lf 2617368583) (lf 2617368583)) (node (lf 3825541145) (lf 9002956954059747770404) (lf 3825541145) (lf 3825541145)) (lf 16980353229) (lf 3391869)) (node (node (lf 927828394321764486) (lf 17249026170) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 1515697) (lf 134154512400466) (lf 1515697) (lf 1515697)) (lf 9372022478413690945710) (lf 8043591147639215128600)) (node (node (lf 10671595667) (lf 9002650696090946486284) (lf 10671595667) (lf 10671595667)) (lf 61028197556239) (lf 2089087) (lf 8043744278822639026216)) (node (node (lf 15772115117) (lf 1107963581578444814) (lf 15772115117) (lf 15772115117)) (lf 7986733143) (lf 3326247) (lf 88519813251080))) (node (node (node (lf 40134926016521) (lf 2105394) (lf 40134926016521) (lf 40134926016521)) (node (lf 1564859) (lf 108858899480614) (lf 1564859) (lf 1564859)) (lf 1827037) (lf 819750799357100048)) (node (node (lf 172051) (lf 5460875831733246869512) (lf 172051) (lf 172051)) (lf 1468220762757849094) (lf 66528305913909) (lf 9150666008041444212760)) (node (node (lf 10478020867438799912972) (lf 9395552268) (lf 10478020867438799912972) (lf 10478020867438799912972)) (lf 131405532684431) (lf 2105597) (lf 8855401021365870575662)) (node (node (lf 16040468655) (lf 81371108622356) (lf 16040468655) (lf 16040468655)) (lf 8120901717) (lf 3350935) (lf 891801246301208588))) (node (node (node (lf 15944059559947) (lf 1107994370789785670) (lf 15944059559947) (lf 15944059559947)) (node (lf 16980091067) (lf 13556596786) (lf 16980091067) (lf 16980091067)) (lf 1990891) (lf 7822131139562495524888)) (node (node (lf 46732801122309) (lf 90169080578056) (lf 46732801122309) (lf 46732801122309)) (lf 14027399367) (lf 140204310323415) (lf 819750800296624158)) (node (node (lf 270367) (lf 137448349712396) (lf 270367) (lf 270367)) (lf 1522263958689046546) (lf 3547567) (lf 1080977172481310798)) (node (node (lf 1378133375302656018) (lf 945846087204519972) (lf 1378133375302656018) (lf 1378133375302656018)) (lf 12765696389844770185298) (lf 3342667) (lf 88520215904270)))) (node (node (node (node (lf 872488965) (lf 1125988427461771284) (lf 872488965) (lf 872488965)) (node (lf 846777897163456660) (lf 9002902910864219226148) (lf 846777897163456660) (lf 846777897163456660)) (lf 6241869853) (lf 3211639)) (node (node (lf 43433863553039) (lf 1157560358258262098) (lf 43433863553039) (lf 43433863553039)) (node (lf 499769) (lf 137452242026566) (lf 499769) (lf 499769)) (lf 69826572574767) (lf 9371702677753190219800)) (node (node (lf 1252017190694174726) (lf 945830695786921992) (lf 1252017190694174726) (lf 1252017190694174726)) (lf 14027432139) (lf 9372081034555501134042) (lf 9150395800859894513704)) (node (node (lf 1384489) (lf 891790798793261070) (lf 1384489) (lf 1384489)) (lf 16443449557) (lf 3375389) (lf 8855401038958056620110))) (node (node (node (lf 4765048839) (lf 17247862822) (lf 4765048839) (lf 4765048839)) (node (lf 12416639145) (lf 130852890460196) (lf 12416639145) (lf 12416639145)) (lf 8523604055) (lf 3473791)) (node (node (lf 9346855575561) (lf 1108016361022341230) (lf 9346855575561) (lf 9346855575561)) (node (lf 2105521) (lf 16509747308) (lf 2105521) (lf 2105521)) (lf 140753663295664) (lf 927841588997636120)) (node (node (lf 14698127507) (lf 7748299120674179547148) (lf 14698127507) (lf 14698127507)) (lf 131405666967755) (lf 115457138711704186097745982) (lf 1144014372453990444)) (node (node (lf 15704998062) (lf 7453223277486374420500) (lf 15704998062) (lf 15704998062)) (lf 122609976631495) (lf 3440941) (lf 10805641224))) (node (node (node (lf 110511187370119) (lf 135250735710258) (lf 110511187370119) (lf 110511187370119)) (node (lf 4094124085) (lf 1071972167417741350) (lf 4094124085) (lf 4094124085)) (lf 1826977) (lf 1144014370574942224)) (node (node (lf 679955) (lf 78074452492296) (lf 679955) (lf 679955)) (lf 127008023060679) (lf 139104933028021) (lf 6420223628153316507676)) (node (node (lf 14832345237) (lf 76973062111244) (lf 14832345237) (lf 14832345237)) (lf 8781650092566125265038) (lf 3195139) (lf 9298140896832749518900)) (node (node (lf 1071961176731410574) (lf 111060607123476) (lf 1071961176731410574) (lf 1071961176731410574)) (lf 14564384969) (lf 3211591) (lf 10805673996))) (node (node (node (lf 15944059559941) (lf 13557309514) (lf 15944059559941) (lf 15944059559941)) (node (lf 12684992669) (lf 1108000964973576242) (lf 12684992669) (lf 12684992669)) (lf 958501) (lf 9150296712871999160344)) (node (node (lf 117108257235091) (lf 9076536749378697986056) (lf 117108257235091) (lf 117108257235091)) (lf 14564270217) (lf 9150697582724241866934) (lf 918834390145531934)) (node (node (lf 1319071) (lf 81373390077966) (lf 1319071) (lf 1319071)) (lf 1089990970954121427) (lf 3293449) (lf 1080981570527821910)) (node (node (lf 1482805) (lf 1098968476816818212) (lf 1482805) (lf 1482805)) (lf 14832853203) (lf 3277139) (lf 10805690382)))) (node (node (node (node (lf 2483134469) (lf 909817289648668705) (lf 2483134469) (lf 2483134469)) (node (lf 12752191671) (lf 111061680865316) (lf 12752191671) (lf 12752191671)) (lf 8389369885) (lf 3342711)) (node (node (lf 43432789794823) (lf 2105452) (lf 43432789794823) (lf 43432789794823)) (node (lf 1564857) (lf 13556875338) (lf 1564857) (lf 1564857)) (lf 140203773452463) (lf 7600842268271616311320)) (node (node (lf 1677893641) (lf 134149546344456) (lf 1677893641) (lf 1677893641)) (lf 121509793849485) (lf 9298289549712696230074) (lf 963870387090407464)) (node (node (lf 97318121808009) (lf 115458251046926) (lf 97318121808009) (lf 97318121808009)) (lf 16443416725) (lf 3490077) (lf 9371927887421373104206))) (node (node (node (lf 108861181722759) (lf 141303753916454) (lf 108861181722759) (lf 108861181722759)) (node (lf 12416622745) (lf 1125990074984267812) (lf 12416622745) (lf 12416622745)) (lf 17114587355) (lf 5829873768000938803216)) (node (node (lf 82209907429036952849055752) (lf 1157562559697469558) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 14228750536) (lf 135256305746036) (lf 14228750536) (lf 14228750536)) (lf 16846348531) (lf 1080963976328511512)) (node (node (lf 14698373279) (lf 7305649320498383061004) (lf 14698373279) (lf 14698373279)) (lf 122609439695047) (lf 9445881521099197104318) (lf 9150485875051465343020)) (node (node (lf 11879686309) (lf 9076536755975767752724) (lf 11879686309) (lf 11879686309)) (lf 999917878962176198) (lf 3227955) (lf 1157562552315494408))) (node (node (node (lf 900803498022609030) (lf 909835987185123398) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 4094074909) (lf 16509747238) (lf 4094074909) (lf 4094074909)) (lf 1777873) (lf 7379400274593406222360)) (node (node (lf 1728659) (lf 666607514997129224) (lf 1728659) (lf 1728659)) (lf 127008023044231) (lf 1117027414004367540) (lf 7600815248872875294748)) (node (node (lf 4228112399) (lf 111060070252556) (lf 4228112399) (lf 4228112399)) (lf 14027448525) (lf 3293443) (lf 1135009372893577274)) (node (node (lf 11879702701) (lf 9076743921558627172372) (lf 11879702701) (lf 11879702701)) (lf 16711885013) (lf 3342663) (lf 1098966829160628236))) (node (node (node (lf 81000834017446539126980612) (lf 1098989370558283850) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 8523341871) (lf 16509747250) (lf 8523341871) (lf 8523341871)) (lf 135255904018630) (lf 6641584554839210524696)) (node (node (lf 117110136348821) (lf 74774038757384) (lf 117110136348821) (lf 117110136348821)) (lf 1486237360290627659) (lf 13872528070710125068344) (lf 1080963976731164702)) (node (node (lf 1351717) (lf 7748371179367729233934) (lf 1351717) (lf 1351717)) (lf 1089990970954113170) (lf 3293455) (lf 1117012566570106970)) (node (node (lf 29140480991253) (lf 909817289648783396) (lf 29140480991253) (lf 29140480991253)) (lf 138003676356819) (lf 3424597) (lf 1125988427059118094))))) (node (node (node (node (node (lf 155653) (lf 891801246838079508) (lf 155653) (lf 155653)) (node (lf 93091568025198314593222676) (lf 1098968476816916516) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (lf 138003407855819) (lf 3514795)) (node (node (lf 112161729937549) (lf 14094180434) (lf 112161729937549) (lf 112161729937549)) (node (lf 17114325179) (lf 909835983628353606) (lf 17114325179) (lf 17114325179)) (lf 2056427) (lf 7600815246673852039192)) (node (node (lf 954862087519273109) (lf 9127215112) (lf 954862087519273109) (lf 954862087519273109)) (lf 129207314800843) (lf 1153058410180837560) (lf 819750800967712808)) (node (node (lf 11544101029) (lf 9224110705267177717774) (lf 11544101029) (lf 11544101029)) (lf 14564368595) (lf 3195157) (lf 1135043457754038392))) (node (node (node (lf 2617319431) (lf 1157559255659610148) (lf 2617319431) (lf 2617319431)) (node (lf 16510337207) (lf 9224281854147646013476) (lf 16510337207) (lf 16510337207)) (lf 14832804045) (lf 3187075)) (node (node (lf 113810124955783) (lf 16510099574) (lf 113810124955783) (lf 113810124955783)) (node (lf 1548465) (lf 1098989367538319434) (lf 1548465) (lf 1548465)) (lf 8855513644349823500462) (lf 9297942723055982067736)) (node (node (lf 972878685320454292) (lf 639588116256112652) (lf 972878685320454292) (lf 972878685320454292)) (lf 61028331806791) (lf 9445872513900345000124) (lf 9150485872852442087464)) (node (node (lf 101166882300040) (lf 135249460641806) (lf 101166882300040) (lf 101166882300040)) (lf 65426781003847) (lf 3227943) (lf 725160912994074632))) (node (node (node (lf 22541666164741) (lf 111061479538738) (lf 22541666164741) (lf 22541666164741)) (node (lf 1531963) (lf 409638) (lf 1531963) (lf 1531963)) (lf 14966972575) (lf 7600770206279531741200)) (node (node (lf 7674638256168252850312) (lf 630578717978099720) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 1468220762757857351) (lf 1126035154961088620) (lf 1468220762757857351) (lf 1468220762757857351)) (lf 68727597867093) (lf 8043708241229526974488)) (node (node (lf 119859250954386) (lf 9076536751577721241612) (lf 119859250954386) (lf 119859250954386)) (lf 131405532717199) (lf 1056889) (lf 8043708253324154880046)) (node (node (lf 1433647) (lf 909808493555761172) (lf 1433647) (lf 1433647)) (lf 1777753) (lf 3424565) (lf 1157515273583230988))) (node (node (node (lf 5033271307) (lf 17248600134) (lf 5033271307) (lf 5033271307)) (node (lf 12685107381) (lf 108858899480626) (lf 12685107381) (lf 12685107381)) (lf 9445732885817342951584) (lf 819742003800817688)) (node (node (lf 46730922074117) (lf 738665109035188232) (lf 46730922074117) (lf 46730922074117)) (lf 1035945575865442438) (lf 205616728432726) (lf 1144014371380248604)) (node (node (lf 14966841503) (lf 130851279847436) (lf 14966841503) (lf 14966841503)) (lf 14027399313) (lf 3449251) (lf 963882482657837132)) (node (node (lf 11879686289) (lf 90163309232164) (lf 11879686289) (lf 11879686289)) (lf 1794139) (lf 3244363) (lf 725160913396727822)))) (node (node (node (node (lf 1161938600137375748) (lf 17248190484) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 103915996881045) (lf 7748524313849688014884) (lf 103915996881045) (lf 103915996881045)) (lf 9224371956933029675210) (lf 3408241)) (node (node (lf 25839664226315) (lf 1157555960211685458) (lf 25839664226315) (lf 25839664226315)) (node (lf 12819226783) (lf 130855172161606) (lf 12819226783) (lf 12819226783)) (lf 68727060930605) (lf 8855193843688383250456)) (node (node (lf 5838725145) (lf 909801898767892488) (lf 5838725145) (lf 5838725145)) (lf 128657491869899) (lf 69827243499579) (lf 7600869298665473605672)) (node (node (lf 1324083581899038726) (lf 78072573739022) (lf 1324083581899038726) (lf 1324083581899038726)) (lf 16443416787) (lf 3293463) (lf 7896107285733515526202))) (node (node (node (lf 4764852231) (lf 115459526115366) (lf 4764852231) (lf 4764852231)) (node (lf 8120639529) (lf 9076743930354720194596) (lf 8120639529) (lf 8120639529)) (lf 14832738461) (lf 3416479)) (node (node (lf 927837191354318991) (lf 130852689133676) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 1515681) (lf 135254024044626) (lf 1515681) (lf 1515681)) (lf 13577380161132323012656) (lf 837769596450062360)) (node (node (lf 12550660253) (lf 6051198665889813790732) (lf 12550660253) (lf 12550660253)) (lf 61029271330887) (lf 69827243729007) (lf 9150548923247225389096)) (node (node (lf 12483674284) (lf 738671705299648532) (lf 12483674284) (lf 12483674284)) (lf 7986667591) (lf 3457321) (lf 891801246032773128))) (node (node (node (lf 40134926082057) (lf 17247862834) (lf 40134926082057) (lf 40134926082057)) (node (lf 16845889723) (lf 13556596774) (lf 16845889723) (lf 16845889723)) (lf 1827033) (lf 900819990696493072)) (node (node (lf 3422724115) (lf 6051171642093026263048) (lf 3422724115) (lf 3422724115)) (lf 118211393167559) (lf 8389566517) (lf 9298275989428408090648)) (node (node (lf 10478164982626875768844) (lf 1071933684510408716) (lf 10478164982626875768844) (lf 10478164982626875768844)) (lf 8781650092566125297862) (lf 2105593) (lf 9371909855430677545006)) (node (node (lf 12819226767) (lf 1071938082557018132) (lf 12819226767) (lf 12819226767)) (lf 5973385241) (lf 3375425) (lf 909815644810723340))) (node (node (node (lf 24740152582155) (lf 1157560357452955718) (lf 24740152582155) (lf 24740152582155)) (node (lf 12685058221) (lf 111057922768946) (lf 12685058221) (lf 12685058221)) (lf 16242262246) (lf 7895918115857467949080)) (node (node (lf 83417800140907063963435012) (lf 738665112927502344) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 14564270279) (lf 9372063017957968363734) (lf 7379481342685233922078)) (node (node (lf 270365) (lf 1071933684510982156) (lf 270365) (lf 270365)) (lf 1522266157712302098) (lf 3383707) (lf 1117005969500340302)) (node (node (lf 168228769128466) (lf 11006165028) (lf 168228769128466) (lf 168228769128466)) (lf 12765696389844770185290) (lf 3162451) (lf 891801246435426318)))) (node (node (node (node (lf 1409359877) (lf 1157562553120800788) (lf 1409359877) (lf 1409359877)) (node (lf 1098981675520925860) (lf 9076689887159191650340) (lf 1098981675520925860) (lf 1098981675520925860)) (lf 6241820749) (lf 3252619)) (node (node (lf 25840603750411) (lf 1126015366369067090) (lf 25840603750411) (lf 25840603750411)) (node (lf 499761) (lf 1098987168515063878) (lf 499761) (lf 499761)) (lf 69826438094895) (lf 8043555118842196099096)) (node (node (lf 1252047977019752454) (lf 9002956938666584981512) (lf 1252047977019752454) (lf 1252047977019752454)) (lf 114912724082829) (lf 9372081034555501134010) (lf 900819992307105832)) (node (node (lf 26940786663461) (lf 7748542316153569624078) (lf 26940786663461) (lf 26940786663461)) (lf 14564368533) (lf 3391773) (lf 9298122896727891165262))) (node (node (node (lf 9597689991) (lf 130852689133606) (lf 9597689991) (lf 9597689991)) (node (lf 12416639129) (lf 134151425392676) (lf 12416639129) (lf 12416639129)) (lf 8523603999) (lf 6198790635077291409424)) (node (node (lf 26939175854089) (lf 1157560360137310318) (lf 26939175854089) (lf 26939175854089)) (node (lf 2105505) (lf 16778215532) (lf 2105505) (lf 2105505)) (lf 16577896691) (lf 954863186761908248)) (node (node (lf 14698373277) (lf 81373255860236) (lf 14698373277) (lf 14698373277)) (lf 114912858300559) (lf 115457138711701987074490430) (lf 7379535393577343860780)) (node (node (lf 1417261) (lf 7748371182666264117268) (lf 1417261) (lf 1417261)) (lf 135804116164807) (lf 3457325) (lf 17248092168))) (node (node (node (lf 110512261177481) (lf 141303753916466) (lf 110512261177481) (lf 110512261177481)) (node (lf 4094124061) (lf 884774) (lf 4094124061) (lf 4094124061)) (lf 1810649) (lf 6198808653873847435288)) (node (node (lf 5570453523) (lf 639585921125171208) (lf 5570453523) (lf 5570453523)) (lf 118210990497927) (lf 136905641074869) (lf 6641584557038233780252)) (node (node (lf 14832345229) (lf 108861046964236) (lf 14832345229) (lf 14832345229)) (lf 7583965257) (lf 3219847) (lf 963872587053187130)) (node (node (lf 7583703085) (lf 909808495837659156) (lf 7583703085) (lf 7583703085)) (lf 16711885015) (lf 3227975) (lf 88520082161676))) (node (node (node (lf 42332338626565) (lf 17248632906) (lf 42332338626565) (lf 42332338626565)) (node (lf 16980091053) (lf 884786) (lf 16980091053) (lf 16980091053)) (lf 16577847527) (lf 9297870665461944008728)) (node (node (lf 117108525670547) (lf 9224110701968642834440) (lf 117108525670547) (lf 117108525670547)) (lf 972891882211819656) (lf 9372063017957162926262) (lf 927841589400289310)) (node (node (lf 1319069) (lf 738668406764765198) (lf 1319069) (lf 1319069)) (lf 981902380739747986) (lf 3244301) (lf 1135024766056366166)) (node (node (lf 31339638579237) (lf 1107975676205776932) (lf 31339638579237) (lf 31339638579237)) (lf 138003542139083) (lf 3293523) (lf 17248141326)))) (node (node (node (node (lf 2483200005) (lf 909817295487451172) (lf 2483200005) (lf 2483200005)) (node (lf 135252682408119) (lf 909817291930681380) (lf 135252682408119) (lf 135252682408119)) (lf 14832853205) (lf 3408249)) (node (node (lf 43433863667727) (lf 15973228654) (lf 43433863667727) (lf 43433863667727)) (node (lf 1564849) (lf 130855440597066) (lf 1564849) (lf 1564849)) (lf 131407143362735) (lf 7822203197156533583896)) (node (node (lf 84628054252200188107194376) (lf 135249057988616) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 14027432077) (lf 9372076526007534436538) (lf 981884785599922216)) (node (node (lf 101716168319113) (lf 945833994321805326) (lf 101716168319113) (lf 101716168319113)) (lf 9003002018649834406036) (lf 3359007) (lf 9150666042126304673878))) (node (node (node (lf 1122313) (lf 137449758998566) (lf 1122313) (lf 1122313)) (node (lf 16711622837) (lf 9076870031144286797860) (lf 16711622837) (lf 16711622837)) (lf 14967070879) (lf 819740903752302608)) (node (node (lf 79724190736521) (lf 5239505895649074839560) (lf 79724190736521) (lf 79724190736521)) (node (lf 1671368) (lf 137455329034356) (lf 1671368) (lf 1671368)) (lf 16577880275) (lf 1116992773347541016)) (node (node (lf 14698373267) (lf 90169349013516) (lf 14698373267) (lf 14698373267)) (lf 131405532717255) (lf 9445881518900173848766) (lf 927841590474031150)) (node (node (lf 12684992677) (lf 9224110708565712601108) (lf 12684992677) (lf 12684992677)) (lf 1108007568621101266) (lf 3277107) (lf 725157614727577612))) (node (node (node (lf 900812294115631238) (lf 1157536168196784198) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 8389107765) (lf 16778215462) (lf 8389107765) (lf 8389107765)) (lf 2105561) (lf 8043483061248158040088)) (node (node (lf 1220629) (lf 81372987424776) (lf 1220629) (lf 1220629)) (lf 1035945575865450695) (lf 1135041812513849524) (lf 819749700650762268)) (node (node (lf 6375596047) (lf 115458116829196) (lf 6375596047) (lf 6375596047)) (lf 14027448521) (lf 3318163) (lf 954873084379824200)) (node (node (lf 11879702697) (lf 9932996628) (lf 11879702697) (lf 11879702697)) (lf 14564368537) (lf 3424585) (lf 1157559254048997388))) (node (node (node (lf 112711552868493) (lf 1107996569813041226) (lf 112711552868493) (lf 112711552868493)) (node (lf 8523341855) (lf 16778215474) (lf 8523341855) (lf 8523341855)) (lf 16846282987) (lf 819747501359038488)) (node (node (lf 810733705035423890) (lf 1071931485487153160) (lf 810733705035423890) (lf 810733705035423890)) (lf 1486230763086635018) (lf 136905775554777) (lf 1116992773750194206)) (node (node (lf 3557105701) (lf 90169483231246) (lf 3557105701) (lf 3557105701)) (lf 1744981) (lf 3375377) (lf 1135026965079621722)) (node (node (lf 64324987412517) (lf 945846087204618276) (lf 64324987412517) (lf 64324987412517)) (lf 14967070931) (lf 3359067) (lf 738678859507204116))))) (node (node (node (node (node (lf 90119) (lf 909815645347594260) (lf 90119) (lf 90119)) (node (lf 101716973625493) (lf 1107975676205875236) (lf 101716973625493) (lf 101716973625493)) (lf 14698569931) (lf 3244399)) (node (node (lf 112161730035853) (lf 17248698450) (lf 112161730035853) (lf 112161730035853)) (node (lf 12819292335) (lf 115462009143366) (lf 12819292335) (lf 12819292335)) (lf 1925323) (lf 7822176175558769311768)) (node (node (lf 2080579603) (lf 74774038855688) (lf 2080579603) (lf 2080579603)) (lf 119860593524939) (lf 2056315) (lf 7379481348182792060968)) (node (node (lf 12080971941) (lf 9529769998) (lf 12080971941) (lf 12080971941)) (lf 14832804051) (lf 3277077) (lf 1144050657008795768))) (node (node (node (lf 4764803079) (lf 10804936742) (lf 4764803079) (lf 4764803079)) (node (lf 1515577) (lf 115459727441956) (lf 1515577) (lf 1515577)) (lf 16980353237) (lf 3219847)) (node (node (lf 113811198828687) (lf 17248993398) (lf 113811198828687) (lf 113811198828687)) (node (lf 1548449) (lf 14093746258) (lf 1548449) (lf 1548449)) (lf 9372026984762365821102) (lf 819754098428903448)) (node (node (lf 972878685320454280) (lf 78074720927756) (lf 972878685320454280) (lf 972878685320454280)) (lf 61028197556295) (lf 1153060609606779068) (lf 9150512894450206359592)) (node (node (lf 828759099802157192) (lf 137448483930126) (lf 828759099802157192) (lf 828759099802157192)) (lf 5839151175) (lf 3260711) (lf 738678858701897736))) (node (node (node (lf 22541666230281) (lf 115459526115378) (lf 22541666230281) (lf 22541666230281)) (node (lf 1414197357364871227) (lf 7248166950) (lf 1414197357364871227) (lf 1414197357364871227)) (lf 17114587295) (lf 819747500822167568)) (node (node (lf 7674638256168252833928) (lf 7453115184498247565320) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1468216364308684806) (lf 68727597867061) (lf 8855419023669752184856)) (node (node (lf 119859250970770) (lf 9224110704167666089996) (lf 119859250970770) (lf 119859250970770)) (lf 131406606491847) (lf 1056881) (lf 9298086850338686091310)) (node (node (lf 61026049777679) (lf 945837291111596052) (lf 61026049777679) (lf 61026049777679)) (lf 5973401685) (lf 3391803) (lf 88520081588236))) (node (node (node (lf 5033287691) (lf 1157555959406379078) (lf 5033287691) (lf 5033287691)) (node (lf 12685107373) (lf 1098987168514752562) (lf 12685107373) (lf 12685107373)) (lf 1925351) (lf 7379409281792660979736)) (node (node (lf 46732801155093) (lf 7305649318299359805448) (lf 46732801155093) (lf 46732801155093)) (lf 1646665) (lf 205617131085910) (lf 819747501761691678)) (node (node (lf 122608365592719) (lf 134149814779916) (lf 122608365592719) (lf 122608365592719)) (lf 1728595) (lf 3482023) (lf 1144026467752984652)) (node (node (lf 16174686381) (lf 891802890870767652) (lf 16174686381) (lf 16174686381)) (lf 52232909905995) (lf 3260747) (lf 738678859104550926)))) (node (node (node (node (lf 1204359) (lf 88520619032596) (lf 1204359) (lf 1204359)) (node (lf 134702859460773) (lf 108862657576996) (lf 134702859460773) (lf 134702859460773)) (lf 1810525) (lf 3441009)) (node (node (lf 25840603766799) (lf 1098993768604794962) (lf 25840603766799) (lf 25840603766799)) (node (lf 17114325167) (lf 134153707094086) (lf 17114325167) (lf 17114325167)) (lf 1957999) (lf 9150341748868272947224)) (node (node (lf 5838675975) (lf 9076707886164538376200) (lf 5838675975) (lf 5838675975)) (lf 1679437) (lf 1702428837122097210) (lf 7896017203845363302440)) (node (node (lf 161630893957126) (lf 7453376396575170412558) (lf 161630893957126) (lf 161630893957126)) (lf 14295916693) (lf 3326231) (lf 9150485882748046737466))) (node (node (node (lf 319495) (lf 1318950) (lf 319495) (lf 319495)) (node (lf 8120639513) (lf 9224317882944665042980) (lf 8120639513) (lf 8120639513)) (lf 1826911) (lf 3359103)) (node (node (lf 927837191354310790) (lf 141303619682412) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 2105529) (lf 15972810860) (lf 2105529) (lf 2105529)) (lf 13577380161132188794928) (lf 900819991233363992)) (node (node (lf 14698143901) (lf 666609713215078412) (lf 14698143901) (lf 14698143901)) (lf 61028197523471) (lf 69826975227999) (lf 9372062974519473537064)) (node (node (lf 15704899756) (lf 738671706104954900) (lf 15704899756) (lf 15704899756)) (lf 119311441748167) (lf 3522857) (lf 909815644542287880))) (node (node (node (lf 79790579942186610048679940) (lf 141303216980018) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 16845889723) (lf 14093533222) (lf 16845889723) (lf 16845889723)) (lf 1827025) (lf 963870385479794704)) (node (node (lf 5570207763) (lf 639585916427550728) (lf 5570207763) (lf 5570207763)) (lf 127007486189767) (lf 7852433461) (lf 819742004069253148)) (node (node (lf 10478164998020239958028) (lf 891789696731332620) (lf 10478164998020239958028) (lf 10478164998020239958028)) (lf 8191291231262545068174) (lf 2105585) (lf 963870387895713844)) (node (node (lf 16040583343) (lf 108861583835156) (lf 16040583343) (lf 16040583343)) (lf 8120901705) (lf 3408193) (lf 945844441829752844))) (node (node (node (lf 24740957888523) (lf 1157562556476244038) (lf 24740957888523) (lf 24740957888523)) (node (lf 12685058205) (lf 14093533234) (lf 12685058205) (lf 12685058205)) (lf 958573) (lf 8043492068447412797464)) (node (node (lf 83418980840614172431630340) (lf 8781388844198808289288) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (lf 13490512009) (lf 9372063017957968363702) (lf 819754098831556638)) (node (node (lf 270361) (lf 6051198666989325418510) (lf 270361) (lf 270361)) (lf 1522266157846519826) (lf 3178761) (lf 1144030865799495764)) (node (node (lf 1378133375302656018) (lf 90167201546276) (lf 1378133375302656018) (lf 1378133375302656018)) (lf 121510733439179) (lf 3195219) (lf 909815644944941070)))) (node (node (node (node (lf 2483101701) (lf 90170758316068) (lf 2483101701) (lf 2483101701)) (node (lf 1098981675520925844) (lf 9224263839749136498724) (lf 1098981675520925844) (lf 1098981675520925844)) (lf 8389369941) (lf 3277175)) (node (node (lf 43432789794827) (lf 1157562557281550418) (lf 43432789794827) (lf 43432789794827)) (node (lf 96718788214909369626001440) (lf 115462277578826) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (lf 1648386740299874350) (lf 819750799893970968)) (node (node (lf 1252047977422405638) (lf 9127690248) (lf 1252047977422405638) (lf 1252047977422405638)) (lf 14832738507) (lf 9372081034555501002938) (lf 927841590071377960)) (node (node (lf 22542605918217) (lf 111060204470286) (lf 22542605918217) (lf 22542605918217)) (lf 16443482325) (lf 3440925) (lf 9371909873022863589454))) (node (node (node (lf 13355786375) (lf 134151224066086) (lf 13355786375) (lf 13355786375)) (node (lf 16711622839) (lf 135250937036836) (lf 16711622839) (lf 16711622839)) (lf 14967070935) (lf 819738704729014288)) (node (node (lf 44531361898505) (lf 1157562559160598638) (lf 44531361898505) (lf 44531361898505)) (node (lf 9445588753034933305504) (lf 134156391448686) (lf 9445588753034933305504) (lf 9445588753034933305504)) (lf 16846332147) (lf 963870386016665624)) (node (node (lf 12550660243) (lf 9076464693983683182604) (lf 12550660243) (lf 12550660243)) (lf 131405666967751) (lf 9445881521099734106302) (lf 7822320301741961707564)) (node (node (lf 11068316686594672459788) (lf 90169885884436) (lf 11068316686594672459788) (lf 11068316686594672459788)) (lf 135804653068487) (lf 3162419) (lf 1071945231127920648))) (node (node (node (lf 110512261243017) (lf 137449758998578) (lf 110512261243017) (lf 110512261243017)) (node (lf 8389107771) (lf 15972810790) (lf 8389107771) (lf 8389107771)) (lf 2105565) (lf 6346382606463792283672)) (node (node (lf 1220755) (lf 6051198663690790535176) (lf 1220755) (lf 1220755)) (lf 127007083520135) (lf 1135043461982863572) (lf 819747501627473948)) (node (node (lf 8117414157133615890572) (lf 891789699281633292) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 5436416017) (lf 3227907) (lf 981886985562701882)) (node (node (lf 7583703081) (lf 9076707892761608142868) (lf 7583703081) (lf 7583703081)) (lf 14564384921) (lf 3260743) (lf 141296640294924))) (node (node (node (lf 24740957921293) (lf 111061479817290) (lf 24740957921293) (lf 24740957921293)) (node (lf 4228341791) (lf 15972810802) (lf 4228341791) (lf 4228341791)) (lf 16040911047) (lf 6346436649659320827928)) (node (node (lf 117108525703317) (lf 945830694041731080) (lf 117108525703317) (lf 117108525703317)) (lf 1663051) (lf 9372058511608756486326) (lf 963870386419318814)) (node (node (lf 1319065) (lf 738668407570071566) (lf 1319065) (lf 1319065)) (lf 1089988771796639890) (lf 3211535) (lf 1144031965311123542)) (node (node (lf 33538661834789) (lf 1125990074983694372) (lf 33538661834789) (lf 33538661834789)) (lf 14832853195) (lf 3342675) (lf 88520216379406)))) (node (node (node (node (lf 1105927) (lf 909817293339967524) (lf 1105927) (lf 1105927)) (node (lf 135252682408119) (lf 8781559996377811468324) (lf 135252682408119) (lf 135252682408119)) (lf 14832853197) (lf 3424633)) (node (node (lf 81605370651179753903570950) (lf 17248927854) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 1564833) (lf 134153975529546) (lf 1564833) (lf 1564833)) (lf 140203773255855) (lf 7895990173451506008088)) (node (node (lf 119309428007061) (lf 137448081276936) (lf 119309428007061) (lf 119309428007061)) (lf 14832738445) (lf 68727732084845) (lf 1116992774421282856)) (node (node (lf 101166882300068) (lf 9530343438) (lf 101166882300068) (lf 101166882300068)) (lf 1761367) (lf 3408159) (lf 141300532297761))) (node (node (node (lf 13745036271621) (lf 141304022384678) (lf 13745036271621) (lf 13745036271621)) (node (lf 12416524441) (lf 9224443983734231646244) (lf 12416524441) (lf 12416524441)) (lf 14967038159) (lf 6346391609265000529936)) (node (node (lf 97316511015053) (lf 5460866824533992112136) (lf 97316511015053) (lf 97316511015053)) (node (lf 1736904) (lf 137455463252086) (lf 1736904) (lf 1736904)) (lf 16846315731) (lf 1144014371111813144)) (node (node (lf 102265185861778) (lf 738667311950757900) (lf 102265185861778) (lf 102265185861778)) (lf 113813078204559) (lf 2105473) (lf 963870387493060654)) (node (node (lf 11611185293) (lf 81367216209940) (lf 11611185293) (lf 11611185293)) (lf 1108004270019068102) (lf 3309875) (lf 725160913262510092))) (node (node (node (lf 900812294652502150) (lf 945864784204152902) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 4094009373) (lf 130849266565158) (lf 4094009373) (lf 4094009373)) (lf 1777825) (lf 6198817661073102192664)) (node (node (lf 29139004497941) (lf 9002677715489687502856) (lf 29139004497941) (lf 29139004497941)) (lf 963883583378350214) (lf 1135043461982617780) (lf 900819991501799452)) (node (node (lf 10551960982613844549646) (lf 945832894810177548) (lf 10551960982613844549646) (lf 10551960982613844549646)) (lf 14027432137) (lf 3326211) (lf 963880283634581576)) (node (node (lf 11879702673) (lf 130851816718356) (lf 11879702673) (lf 11879702673)) (lf 16711885001) (lf 3457353) (lf 1107974028415385612))) (node (node (node (lf 112711552966797) (lf 1157560357721391178) (lf 112711552966797) (lf 112711552966797)) (node (lf 12819325111) (lf 130849266565170) (lf 12819325111) (lf 12819325111)) (lf 16040943819) (lf 6862945483724127797272)) (node (node (lf 954848893111279762) (lf 1098953083654029320) (lf 954848893111279762) (lf 954848893111279762)) (lf 1486237360156401674) (lf 136905775554745) (lf 1144014371514466334)) (node (node (lf 2751766533) (lf 738668411462385678) (lf 2751766533) (lf 2751766533)) (lf 64327135158293) (lf 3408145) (lf 1117024661198012528)) (node (node (lf 64324987412501) (lf 11006263332) (lf 64324987412501) (lf 64324987412501)) (lf 138003676356811) (lf 3391835) (lf 1157515274120101908))))))
set_option maxRecDepth 524288 in
private def p19530 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x52c33d84d1010209b40ed8015002e165a1d0c4b708d9052e32a80150026096c0a585930ada18bc1d084d1850e19f21d0c08103b6020c34285b5028604fc21c841f0606036c1a8867d081a126424f821f0a0e1a3434984e10a8e14c20c5c0d70b3104be0958043007e04bc0c582598cce023c34c83a104b10f262e982c883d710e4232418b8a4a00f401f8043025604bc0f58093038a134400b85c50026005405885cf0102010410d818b125d024e04983c88b9f078c2e741eb8b8a13440f9812b008202c404480150026005c00285fd05620acc0f180810b9a24bc0a1824503d624c22fec5cf01021f043df82b704ca050c2e6c35d0b99173e0c1826d085d1716268812f0256010c01f80b1007a035c07f85c50b9e04fc0ee801304ca0e6c2fe82b70fae11bc3ee45fd8faa11bc3ed45cf81260f2406b85cf01fd17ee2288453056d173e06b835d07b215a417a45c58572020a27cc66508620244359835d09f112ce2a784b289f310e427c41b7860606da268c0b1025e104c00b8013002a171426845cd887210c427cc4f9036d171601e82028b6b005400b82670b2f2c6421740938126024433144f98b120f6423244f583ba0692218c41d083e0b02217c7ff0ffa0ada209c0d701f90fae24084a2879319a4047869a87430a1c357418b8316024435941b786ba165c232414d8cca023c34b412f807a2cbc1f083dd057d04ae021803f008202d405b8171011200540098017007a05cc09784f5044e0a6c0b4842f087a11042228447029a04b409581b70d261a2c344867f0a8209e4286867d046e08c4347867b09c6094c16bc531052f173414b41b7889e0abc155829b011208cc35784f9002200ec0e982d7090212cc250414d811205cc14d8169088e110421e844b085e0abc1518171036e1954349868b0d1215042098381029a1a1c2c985950ada158c2fe860308920e841e483eb0d1e141c28484310d2106de0448173053605a42238445088210f4058823309f208cc12084f1047206dc06b84d10d7e16d435b84e30d7916d64dd81bf126d06de11c8145035206da2ccc621002113d627a8289025e00fc020867d09ea149614e85248b2f0bb41a7458986060b022b4c2d10021149601e81a489eb04bc0b9803f0082022401e8169088a1492278c4f108d213d2292c525043619f2292c1a503ba086c27c44d181021f12218c4d10a49096610d86ae8407078c0d241b781022cd2097c17302b2010c02080b5016e05c404480150026005c01e812f044e0a6c11d823f046a090c0b4842f089a10f42208445088e048c06b8203036e03dc38e871b07021c620dbc041040606dc0a242038a82151439741b7848a00fc02080b5016e05c400a8013036e0964101814b0dad080e00a8017000a00042cb85650b8a1c24101811303e20da6572858884b30da436a825903521b421b4c25b0e221c4c3878413079209ee0a684490b2a18b430141b782e206dc1b4825b029616542b185cf052e1c8413d870486d31b6c04986d2836f1c0c049870c825f05cc0908b2f078a11341ee83e107c60f5c0b480d705060a2414881b7025e1d741b485410a8a1e421b4c76108220da43af438188220da20dbc1b70e290a4e2b4814a836f040c36f829d0526052c2ca85970b32158c2b285670c0617ec2da81a7030610c420c8381036e1ce439d8545074110c60db873685270a64149825504be1e2c3c6878f0e6a10641d58183098608521b4c43106d12cfe15c808486d30f1c1b4844907022cf63018b3b8c5a17e2338c35d05a20bd2310c2d1007516ce2a5854d0a9e19d43398671082e098426283cb091a0e0c0dc85fb0c4216ca3e1c7c300fe0b022e6c5cd0c6218ba59cc6270b1113e634b80930d650eae2a283830bf2158c301861d08920eac27c4b3787be140a59ac0fd0f8b062449647c383c609b40c187c50f860ada2e8c48508d9166e0bb81208ad3166c14b85690ba11bb621585288cc71bb40938662947729042378a3a95f32be42c44b33861e0bfa598c30f05f9049e0bb83e1024d2cbe0bb8126965b2be42d14b2b8bca17c2594cafb06dd2c9e243846c964b120459045798c2a15e2591c48706190e861d183a108912c8623a846c8aab174c2aa85e305f92c7e23b8a328a6b150429a4b1d871e0de258dc5f10c5318543144b19837e020258bc2110311062e00280010316044c58ac5a70b1718242c54b1388c20ad4159807d01852b8e25e8ae2962318042ec4b0f806a02aa586c46f11451576006855b8aba156a585cad3058d15862b085aa961316ac583c2cb160b15842ed4b038ba60b2a2bbc6270aed2b7e56f819096030b9c15e4aff86de2bf61658afb8ba62be631385ee8bcb18542f24af786320b022c1c6250b051dae24a84930ed52bd62df81f095e707bc574836c95e318042fa4aef8c1217ca576c033031d2bae1b781f115d317d430085be95cf00ac0e3819095cb189c2dc4ae38a9a152415782a109df086c2774ae1831e2b7e2d185550b7207c20f5c1eb0b72189c01785a3031d0e462a6854b0722135a2dec6090b792b7617f8adb801a179430a855695b30c042f4c6010bd12b5e01c801095ab0c041658ad38f36178a568c54d0a920ed427648b988de22e2567c03500212b362aa85a303211e6e31385d28f331e6c24987989597189c2d14ac9864e0b2a563c0330321) (ReplayFast.packedGroup 6 0x1d8c1e783550a961e2429f88af09f6122c31187670ace177c17480f98a9203dc35f81290ec600f4024825b0ca503de13185490a9a1e1c0948763079e152c3c4853f05660aa4116825f0462037407c80f70ea21b9412e822909f605c430e81c30ac605ec102425f84c615242a687870a961e24263875101f208c2116c5490a9e1e0c2a5822d0f1105c603485490a9e1e0c2a6878702521d8c1e7854b0f1214fc12f81710916194c03e8766852715242a787830a961e242a6878702521d8c44d848b0ece123439984c304c60f3c22e82b5055e0e6c149806900fa01fc32986e502e208bc1c042938a92153c3c1880d0a961e2444d848d0e66117422b82b505660abc15481c302ae1b941498381824a1afa149c17b0a92153c3c1854d0f0e04a43b183cf0a7e08bc06f84fb0ea2188c0c185670e4216b40eb804d0331098e09482be845b1ccc246889a825315242a787830a961e2413d82b90a92153c3c1854d0f0e0e04390822d052600f42a587890a7e117415a82af0ede13141e5841709f618742b185f911361234399825b0ca6011c35f812901ba0e0a0b8c54b0a921e24131841b02e215343c3853f09f60eac30e4381852600f415982af03490b5e2a585490f12106c131814e85270e0414982d68757158c2ca814e870315242a6878708ba0abc1178381165e1afa16bc7b50a9215343c3876f0796152c3c484c50a7e13ec31185670b5a187c2b285810a9e1e0c44d848b0ece123439982b305520b5c05d81c302f6228c0cc84df03061c8205dc06900fa194c0b880ba870308b4117872100ae1afa16bc1d703b21c8402a8652852715242a787830a961e2415c827b8ece122c44d40bb86b202ea12fc263083613ec290861d0c5a18aa12dc461056a0acc03e80c684b312e41c684d6848712a423384a68463117415a82af0249048625f8120844f019c17e41eb90de0c9c45b41b781aa2baa0a6c36f029700342f986090ab104be2a7854b0a9211f425084690a2904ae23b82e4824718942b741218a961524204851281eb16ac58282c8816f036c00840b587d20db2049c54908861192021c043007e010405a80b702e2022400a803d025604bc0ba8093044e0abc09080f50cbe1a04047815b02ba024433c868507c6048c343825f078a113422a83d307be1a2434783810cfa1a2c118867b09960eac20a81b70d05048e1ae82af02ea10a41ec846503d6110c21f868b0d261a2433e823704621a3c33d84e304b619fc310823481eb04840b880b1011208cc0a5824302b6057404886af048208cc11c82af044e03d412c814d02461ada12cc1750d6a1acc35386bd0796132c1d58545081e105420c86b1087206da07ac23307b203d40a6827b0d6d053611986b281eb0f642148241046608e415782a302ea1acc35386bd06ba07ac23286b908861afc271825b0d5a053407a8598848708cc3324235826200420a6c42902ea055c0d48b3e829708cc090814c82470f4c13d412182e208fc11a812102ba024438a8243046a08fc11d82af044e05d41f0812301ee1c5c1ae81eb02960964387872d0e521cac2a283cb09961044269414b8e3a1c2438c871f08220f2c26583aa824308d411f86e6812704ac021803f008200f404981210cbe023c33c814b0cf9097e343835d03d6096434583810d1109661ae8175087e0a4a090c1270dd2023c383814b0e29024e097812b008600fc01e812104b200f400b8013002a02dc05a803f008604ac097812104be0b5c1e383d307be0f6427a808f02e20224049869f0d461a742a2838109621a821e3c4f5078d106635a83810d710f1e0ae808f02e202c4049827b0d3e106434e83c709a214fc2a5854d0d4a1a8c262841709a7112459e838289a30d740f586a10702150c2a286a50d46134c28242d789ea05c4058808901260b5c1e983df07b219b4339866b0a8a0e0433784b18266166216bc35d04f619b416b86730a8a106433583810cde07ac15085b30f86198220cc26f02ea10a407d81570426060c59f42d786ba153428284d503d6134c335866f0cea150c1c041eb82ea07aa149c2c1085a11920f5c42303d508162e1820484b708a42a2825a84f70d7416682f484bf00f40d281e30312068a12dc2530a1a0b5a12ac39b0317035c080412182ea048409380f7057d052e143821a825f04ac021803f008202d40b88015002604bc113814b04aa1a0437486d90476090c0ad870b03161c9212ac227047208fc12086a90cce196c12d86c2829704bc113812b007e010405a8171002a004c01e814b04f6197c32a808f02b6024433c868507c60a4c12a825f0cfe06a433b43e386ba0abc15585410a8e1a4c346849f096109ee15782ad044e05c404483e1047608d412181230dce056c048827b01ae17340a0427b8e1a1c9c0c586da829704bc15782ad025600fc04480150026005c11c8233047e052c0a683e3125a09ec0c443e3847e08cc15782ad01620224040827b835213e40a1425b82b6062e12d85450525052e097823f0472104a097c12b008600fc02080b702e20054009803d025e052c34086e90db22cbc0ae83c507ba0f8c39187250832151413d414b825e04ac01f804102e202c404480150026005c01e81270cbe023c0ad815d012219e4342818b02961f0449687bf030e06142e6826d03b6050c14082b6829700f4093868506ba)) (q (ReplayFast.packedGroup 6 0xa84159812903a611d4453809b08ce03ec04482a1056604a40e9847708ea12740e2854d055e087443280f9082e0ca42488874882f1234225425b8dfa02443284129882e04a423c88a6825320c412d8467013603ec044854b0a92118422880db08320d4c24881290e921d1c07d81290136119c090889f115621d428480670602129e2f186270b462b9a12dc831094e096c23d44a78136036c20cc0fb0112153c2a4846108ba114423a824308320d3a20bc09b08ce105c2548121094d12a62708198894f11dc44f84a911551246203830c891b138c3b6441789c203ec044854f0a921184228847b0486105c1a744198782132c04d441789c2106404d42e9859613942eb82d98c12185a04dc0fb0112026c15082b308ee074c16c839f08f20abc20b82e910610b6604d847908ba11441de82d901f6022404d82a1056611dc0e9854f0a92105c14a874b09221d3220bc09b08ee227a16cc0fb0112026c15082b308ee074c23c845d08a20b641de84a7113d0b6607d808905420acc23b81d308f20abc16c8831113e0ba645381c7095d09ee263827a856b152c2a487970f2a129c427888d0a8a22da04dc3ab0135096e07d8475038e227a04dc09b08f504be437825b1175026e20b82a1055e087422e8451077203ec04482b502d213d405d80fb0112119c2a7854b0e7e1dcc3ba86f7093a1da4048809b0c9e12340d8812f0eaa2c4c28582e90ec9123639f854b0eea153c3b9824503521cc4246884d1066222c06a8ade882f03ec044854f0a92118422881c504860d3c27a80fb0112114415a82a102d2119c0e281b3048a06bc157821d08ba0ee420b8b1306160f9427c457f8922227a094c57f0252219a2bfc32b065e217220bc64f011e1bda12dc3a5112d04a6194887881f711a4233854b0a9203ec09442198a5a213c446857f10f104a610c812915ae1fd2094c219001e1fd420b81390afa0cfc05580db08ce15f41848479055e003c15a845d08a2075c09e812503620ef403e825b05be04a402f457d88ae114406d840c882f15f406d847708f2160415082af043a032405d8417107e14b441d441785420abc10e88ab0176153c2968855112621fc01783e9082e1de4122849315bd105e2a580bb082e142c3be458185420abc10e88b7116a213c43c857f01b622322bfc0bb0a9a152c1f4877d0ef6142c27181b68afb0cfc591421988d2119c2a5854901f608622b7c30f057915b6586889a8ad71854303450d8a9e152445a887f11260c9c1f4850c8acf2b6c1804563817612443b9450d8f321d1210cc2190a190eae2a6854908ba11441d5421990ca11d42a68549043213c41cf8831113e212c019856301a2091456f81f1052a2c1c2e045658322156e006855b0b51158e05d839f08ce06cc0e2854f0a9600cc0c885a90c02176416584910eb21e0428588aa8a1b143423d444b8066112a2a3c2a1055e08742a588b7116a213c44683a501761dd428585458a1206da2a1c2a1055e0874433886f095221b229fc52d0c2a181c24b450d8fea119c2a7854903a2090c0d98323048a14fa27ac4f50a1a21b227ac3ad09e914fe41888a7109603440f885b90c4e219401983ad160514c62a78530894f153c2a484a70e8514c656f876b017514960e28ade8a43153c3b9450d8752218227dc3a9036d13e64258865114e12c444344f5874e224a269c51116360dba268c6010bea0dba265c469080e0dea20cc4070831131616584c3801a174c31385528793189c1e444b1874a06da257c223092912b62968496892b153424a44a98a5a02ea253c79709261e4a24ac7410176138c39f448b8a5a03e2225cb0903211066234845d08a2036c1e0837a882f152c05d87570a121d6a14ac49502e1053e0f280c28173057c2ce86310afa164c05c8295029d10561af841f08c9103e2a384ac82af05d40ab43eb8896113c19043e387a610fc1ae8464840307f410089c2879712ec28a40f581ea063a1e3c479097a2b421e2c31901050eae1dd8391843213c21c0c2ef057908b625a822d06fa135a1aac4b508d9017e177805e85d3122c45842d7806e004207cc2af054203e2149c4b9072109662a6854b04b109ee412881103f62142131c54f0a9211dc1f5426182a203fa0b8c2af054205c212fc0d701fd09761be82c08463139c2dc822f8c4e184a116c0d50a9a152c2a484b509da13641cf81f304530dac57481ec84330abc150821a840b169c2de81ec83af035c00841d588d6135a0dcc39b0581066615782a1043d05c610d80ba8253118415a82b300aa031a07dc2510a2903e610e80ba81ef159c30840bb8a9e15342a585490a7e1e243c1878702521d8c1aa83cf01761ccc0ea848d095e183c2b285dd05d203e4034854901ee1afc094876308c20ad4159803d0092031c32940f98a92153c3c181290ec60d542a687870a961e2405d8733091a14fc0ea84af0c1a158c2d88595052622bc263875104c203dc35f816f04c60abc15481b902f6086407d82d70dc902ee2a4854f0f06152c3c4827b0a9203dc35f816f0a9e1e0c07c817100d201fc03e86e50ca6076405d857f0ac6165416b417181f215242a687870a961e240b884c70ea203dc35f822f0a9e1e0c0948763079e0d5415982a9038605ec0c182e90e4217840eb81990ad616ba0b8c5490a9a1e1c07b86bf045e0a4c2a787830252) (ReplayFast.packedGroup 6 0x152c26f884b03e61892116c09b0a9a152c116425b802202ee05d883082430eb407a40bb81f2118415980370072031409082d105aa02ea10ec6e70e36043433e40bb855e0a841c8822308a205a42a687f5114e087405d848d09c6096a090c03910ea0a4c1e38391073e1fd4443812100ce034c45583e906de17c42f2856f05fd0a4e01b803910ea117422885df073e0ef43fa889b0f6a019c2d5880d05262c322efc03908a2007c43a809b08c20b7419183510fea098c03381c5032216a42f485de8d0f03440f64685871e0b02341c3e5028d1a062428654872315342a4839089df026c2a6854908ba114415782a101b613bc1de467f95de0db233cc15101ae040a33bc159038a02ba33ac407061519ce1738329005a2c2c113466d837e0612335c45d08a212ec25f83bc8cd30354579461183261842333c09b0a9e152419e84a08cc7071c015818c8cc300dc171465b807202da32ac251036513a635d810d0df501ee031807a833313a40cc465381aa15fe031857e825f04bc4554651893e142a318c3930c5f0bb415f4225897e102411244c389860b1a316c0af015618ae0ef80c68c4f0c9c17e462581aa07b21fdc02307f5176620480db0bb1188e06881f08c4309b40ed82b68c3f11dc170461d8fa21f3c15b461788de2a3a1b0c3610965185623789668c270f74092461183e6061a2b9c02d0ae5171606983a90b890a5e1d285b482df0a5c0b7460f88de2aaa306c2390349182609b80ae8c0f0df41b6460588de268a301c209030d18061b1814e8bff0ea42d545fd81aa033c4df45f985ce0e7c17145f58b7a07aa2f9c3370a3116ae06585aa8a271474289826b0a1915ce1948572844b036c1bc4221844a0a6c11045738ae60b1a2f0c38d057d164e2378a2a87f7032c2c943f187e20fec23245df96620af22eec38d0581176625f837a8ba702fc04045cf804600540f545cb864e12722e4c47d074105560a0817502aa11922e3c14b06d5171601781168b8700bc0c845c185de0afa28cc2eb05c1145e28c846b0a2d0b1619382c482db0b640b6458f8646163a2a9c5530b9116d601982c88b670afc15e83d1084a11922d8c36b0b5f0b9c1be82be8b5b0af416082e706fa0b2457d83aa8b57046c00a80230b4704542c581ea8b4300842ae459f8aba16fc0f6459d86fa0eaa2ccc46f14f1165e0f680e70755083610681888b2b0c7c1604593802a157203dc0b300f5163e29584aa8b1b0e7c19182e48b0f09d4286458187a20afa114c0d506fe07fc114457f804202cc00981290a7201ea2bdc47d08ee0e822bac4af059115ce17e857185ce15ba2b1c03105910f261e4816a86d311bc52c40eb81ae05440a240e5800203ac07281ed06d204522afc2ef0ab300dc02d455786220bf2299c47114a905b6273836f0a560f9428e40b982da02e224ec031093908ce119821a82df1504299411d82de04722a9c6050b4114c62e585308aa3172c2e045478b96163a2a2c6010b19150e30085728a7b18b42ff453b8c12161a29cc6150ae914de31385708893180c224400d8aa20032298c55f001905ae2a9800c82bf05ac0af4121890a0482294c54d166d053e0bc814e8a4f152c37640c782f2031a062c1790189030e0bc80c282d305cc0b4412582ee0492286c54b0a5114162a685048a17152429e45038a9a140a284c5490a7513e62a4853889eb152429b44c78a96149a131c26301f1128e2388a98892b11c454d448b94ea11c44ff425d86da0c3c12e43cb805e063a004c3a507d20f2c003800908330c0420bcb2b06dd0f2e1d283e90796002c57f43cb874a0fa456a43b98632070a07ac03301e90eae06a836a856b12f42364295827602ba07cc0f91061095e25f846c843b10643b44219805a2b520f5c559001903e607c809b15c60eaa090c2510a9615241e540f98946153c2a6846108a20abc1508121090a121c2a1834d043a086444188b7117607ac07c876b082d04be29688a6824304bc09088ab0433086424588a68433128c44f412f8946095c2428543052a0a84157821d08c2128c2288487069a121422e83b9043204bc44181eb0ed10a560e282b484af117422883b90946152c15982af05420a5410e81b3038a074c044802f09ea02ec0c887550eea16a413c850b04ae1804123858d0b8e18b42cf82b510ce21b43cf8861108614bc0af80d5022d0ad615082af043a117422883b909ea153c3b980bb0afe131a14ac45d08a20ee4251854f055e0a8410e82510a86151c14a81c509ea158c26342958946094422e84510772150c2a3803305420abc10e824509f20ad414a84951126215406a8530856b150c22e84510772151c27c84f5056913e615082af043a117422883b90a9e0c8c27a84c70176124c3b9421988ae114420682a1055e087428682190175132e05980a08947128c41844af8f3616e2251c8650a92026c2a7848109420c8c25181c5099612bc25a856c899720c443284610a92026c2a784810942114425181d1069e151427c84071156132c45382a1055e08742a6854b0176138c3bd85090f0915162a5854904a2102c28c44f989ea132e04d85490a9e120425181c509420c8c22544c789ea112a257c09b0a9a1524276839f089512a6300857a893b0eb4165448d8dee024432744198a9a123405d41298aae003207dc3190611026e41880fb0112))) (q (q (ReplayFast.packedGroup 6 0x5dc00580070f7e1b5c3e3464382ea05e458c889908e2208a2c4c58900c6019c3e645898fde01943de425b96020b1a038c071056a0f94366832304b60df4181800b000e0af417382c70cfe175a12dc5890d9901c63668303060a05e40ba88630d361b4c3668303060a1a6c158829f067a074c15a82ad02f205cc0ba817707ca18a40d986ad048a086c36a87bd036e196412d810d00e201ac321465982ea05dc35880710cb11b5603186d50fb11b663df80630fc91b5e0c885a90b4e2bc42de836f06da07b4074825a8dab002c00381c715bd1b4e3f4806301061f1a366c6cd02f205cc055864d10c6003c15a83e502e605d409f88490da3091432246cd82f205d43f98063078a1f4a365c7cb00c61fb235dc3a7045119161d381b6811b05e40b980950132023432246ad8f92018c3f546a982f205cc58742b5856a101c44246a582f205dc02c464d82f205cc2f1c039067e02aa2ddc2ad054e0ac414f84070c3914460bc817501010ad615a817902ea14443f780630f9a2c643524511856a019403387bd02f205d458c87e708e21fda15ac2ad02f205cc0ba82a705620a7c00583e50bc616ec24081d1036602a4056824500720c8c041851100ca1f2c30e884903e216e415a879b093a1f7a288c17902e602a40d9824510e2195428845bb88a605e40b9817508c6002c003864d069a02b405581c5001e16ec354882a8b7705cc0ba80650b7604fa326c5e3055a05e40b98175054e0ac414f800b000e00e405481c50d5a019431487c70c3a036c09f82450c9918a60bc81750105178e0bc81730c5202ac19180a9038a0c3c1f286ad0bc602dc35d46c383f607ba35dc17902ea1ad658c882108e222222f1c065000e1f1c17d8acd0bc51ab60e2817302ea002c00388711056036c354c13f048a2b7c42246a5903a11c443b4629861e003c0ba8173027e0914229817908b2002c1f28251081a144403285bb015a0c8c17d85e70b7a07c442445bb848a05e40ba81c50352020435142b588ea0ad2288c29f055a086c01c845302f205cc231800b000e20ac42d8881108a2b7c0f881c50b7216ec056879b0c520c8c1a682cb093a14441cf887d0a5611d425e84f68d47002c00387c70c9b2b7c3e445f581a2200a207c5f503e10f0e0bc81770e2a1abc023864c86b304fc211815683b307641ac840e877f0f0c22683be8d3f0c6415e469d87b20f44171469b867e0c2234cc47f068a0c2234bc3a706d51a4e0f28184884310842634691898e13722d9c1bf035e06c415b85b284d710ac135468f890e1a2e147828503650f6e1ef83db057d09fe243828704fe06ca2e6c28f0a9916062438239031206140d882650b9909ae1c884c704d606c2255c48709431a2c18441e1894212ac0f084b287a710dc12c83d30b011a36149843f057e0f4412c468b85820c2c15e83d9087210741ae82588cd7121c1848b2305c20b94150c437054116ce0df866d0ade16cc0c44667838a06ba2d9c2650b65194624081ae8c4311dc25245df84a205122e6c487091206bc14085b383ba03e2216c42d02ad08e60c48239030906760ce81848afb06740c3456f837e19b411c81888adb061413681868a9f0fa41b7426f837a2c6413781888887110c284454d88861942028c11b00a110661f484188a9706cc13381ae85430f4c150454986560c02290c31705da096228fc1b308ca06ba277c44102d10a0e14181688913121c0d8446583c6099c07c4461822e0b2c2a385da88bb10fc12c4457880a0c2a228c0d10ab6063a20ac0c703be06ba1f8c3d50a050f8e1208504878f121c0d981af04ce07940e1439184ea131a1c5c4bb16410ade0d7828103610316043808303ca0312081c38b020603fc11d8b2e8137026c31042af813616ca0aac09b02a90aa604d83f08543026c20a429381360f8a13dc09b0b99096604d846481f30adc04dc0f9013612dc2b6412f87ca0c8c18640f9913603e413d812e81f303e412c889e84f7026c25a8b0c81770f94591409b8176026c5934259817611fc33341998326061a099c33f061902ee07c889b033202ec04d82930022096417182ef0f6a11741578b2f026615342a581d7101a046c24486cc84b319ac27741998a9a02ec14982590a9e04cc380809b08ba0abc0eb81250d9604343ce877f0332174212dc6cf021a1962099c0bb016e04ca116c4bf0ba104ce04d8133052605c625d85d082670abc150821f08a211741de889b045a152c099889711760ea43ba84890a4104ce05d809b08a211741de813302e2226c2a582af0552174424284b703ae094410b81b1037e22e4271877504f61d3a099c09b08c2117422b832104b604cc2e884b7097e035c1ce82c08267118422b8321045a21d43f180650266096c2be80c9072208b406b814310b2205412283c715e9123606d8409028104ce14980bb0a96152409982350a2d04ce05d813300210f1e11680f907f60e043dd439181760a4c12cc25900210ace05e805a852708b44554263890a09440d842598a96152409c81370a2d08b644d8b0d04b221d4283845708a2103444383e904c60a4c116812f825e05c2116c80d1136152c15782a9109608b445182170a3e07fc3a942938176075a131c875110e0fa42a4889f0136153c24084a10646098c0e887f500ce0c042f38aef0b7a226c05d801101920db41be8b0d0a9a) (ReplayFast.packedGroup 6 0xd321ccc3950b2a18bc12c4395872a0e6412c453d819a1caa08fc11f02011196120820287c70f6c1f1871d030d0e76212839c8337066c34980608893061c2328188818f07a406343ed889214f41f6415782ae10b421482c090a3035c567484f837e06b2426c1bb033606123c5c02b0f161d0e015874290970ea41b548338d2e16bc2b142898512050a1c4c38910651c560c4818503e6064c2bb46098c12004228ec3a501e9107620e843b04b1073e242851c8397073c0e5445d8e2a1172421c487035d1d1e3a3813e907f11541e0483b8972003c4088376906712e41bc4831896e137426b83df047a140a077c11b002a03ba412c4b9071a0dda410c46908ce0c2c1bc837b084a11761e8845c886f10741e8843704b1204640882be902b19fc049830c85430a8418b82930619204616082a106f11c7e031879083b7076c38f44cb8af2132a406c44506a517362e6873a8fff08440c347f583e606660cc84508fd326a4031896c8fc716a42df87878f0e06423efc479146d1f762ed85f7025d173624285cc8433019c10c4051802a01423b3c0cd0ecd0d2601c83488e3f051c14681d2862b0c54200871e8fb7054409f47d987ca09143ec43158e3e0fdc18a47d982b2051a3eac1150faa07b20e5c1cb01f104ae19e812a8faf00bc3c2c55b081e1e140c847d583e6046408047d1805e167a384c33f00721c22335c0390cd51f2e24287788f8b08242be47c386461cc23dac5d70bb616f42b087b48e23120c388473b89061cea3e0c3a506d617bc2fb8acb0aa21ed63da86248f7707b43dac1f3030e064c576479f87d212c218dc3e9064e0c6a05dc0bb06dd1e7623f8702852b121c14a4799896a2c922e6c5cd0d011e5e2d486628ec70ea43b1479581ae2722292c52503611e4e25b85d08f23156c573476387d21bb43b1836e8f1f008c08d8114881f00bc207478d87d2195603386548f1716a40c7425788fa095a384c2e10e120b92145c28b09d91e263088624818b10a4062420d837a0832384c64d067e1c2434d478783e21e160e282450e1916ce3ba85b28f0706fc0c4478181ae26f23bfc4850365136606b8808884f136c21384d88efb03e42a9824b03591dee1fb83068b6712042d94051804601423bcc5b30eeb06fc28843f189ba135c11e83f08c3f11fc30f4565805e15923b7c47902e11db60ff8a128ed709140f84769838a2b323b3c1ff03d91c2e06d898886930edc1a482e480bb1c2c02e4761805e1d82388c40b061517362e6840b0e211d960ed829903a5182600786d503a20d2c3044525835e0914292476395e2186238fc30d0e3e0c2a335c33f0c9a19aa3b0c0c90ebb16a42df87398e72064214ac00f068a0a52145c4f30516110a3adc3b105c51d662238142846f08dc2824219865208623abc2f906dd1d5606d8a268ea709340d9475181ae26da3a7c0d713b90bf658582fc8e9b17ac313474b895e07ba3a4c2450da916de2c185b68e8f09cc0d841e783ce12ca3a2c37f0d2d1d0e031855c8aef08140c7409f8aee027a159c3d907ba0aca3a0c3ad08c11cee205830c8e731c3c0f84737838a1a0214ac29506191cd60e2852b092d171658a85c48e671c9408b809d158d1cc657e836a8ccf199c050472f874e2ca42b1472d874a0b2214ac6d503a20a52395c1ff01dd1ca60078303027202aa391c0310e451c9e05e800f05660496092805c8a4f149c28d4725874e00c41654723874e2bf434b4563874e158a2fdc0f90bf6117c1dd4721832e234a18ac31504b20cc4184471f86760c5238ec23d0a090f5e11d83d7165d1bbe069831b874e00c457f4315862a0c6a22ec30d0cfe1172353c74f0dde04343534719851a05a207ec17702ea03f238bcaf902291a5e06986968c3f0cf4186861f06111c5620e842506151a1e0fe8686825f0b2c097836e8e270ed41bb471184a21472387c245038a06ca05dc32301750c6e18d82588e130a84186414b82960db22b9c0670ae51146017845088c300c423040e5819a0392290c2eb0a41173e06585ce8dcb0d6c384407b802601ea1c5c47d071510560f2841488af0f7437241a387360afa0d0c1a305560682143c48308ad017e01b805e84670a1c11946db890e0c2a223c2730db50a46148844687c70f7c1f1439188560e42386c48703651c2e008805b01ae049611f8124884f09d421384c68e130d7415e4591853a0aac10d438388ce0c4c15e835d0611047608e838316761642303c60701fd153628d851709761532383c17302ea050a382c0290acd1c0e23a83548e0312f41da837a8df70d1415a46ed8a5a139a374c10d0c9d105e20b82fe8dcb03cc0924555863203ec185869b04f60af2162c327057e0b04173830f0aaa0b120e1c1db03851b7e24383088db701fc21641e583ca031a36bc393072e096236ac48103a206ca369c0d50299187e09582a10c3d1b3601985308d5b0b8c1ae82e484db09b4109467f86160d6c1864661883e0c8232cc2ef0cc11956010832b0acd111e22384f88c87036c248840708d60dea2a9c1cd039203e2289c319060d143e2418512856b11fc1864277819e0fa41b68b1b0a1d091e01c80aa82bf09dc123855302bd01c6005800707ca05dc14f845902ea05cc1568453056a0d9c038840d0c86121412888490caa04fc0e280d704361964032882b0dae201a32cc17302ea)) (q (ReplayFast.packedGroup 6 0x5d40bc8061078a01d4044845308c605dc2af834f00e605cc323814107ca193c40c832904320434359464f8c7a0074238880e8c8f18f433e817502f201841e280750112114c23181770306157c1a7807302e6193c00e8647100919f6039817502f201841e2881d003a201a327c1731032191e19486f4885f01cc42c407580ea10bc03988810c7b05e40ba8061078a189e0cf80d710b910be030817502f20f1412381d10f6e191c0078183033e21720c1c07303061e9c00e87a4830701cc15682a705620a7c00b8015085d01d6030817502f20f1403a85110082060c0d483c28307114c0bc817308c61a4a03ac07300c205d40bc83c50c520c3c00181770fce22043f787f9002e067c3d187f10abe1fb4432872515a6189a039c77500c31f4c31e81830fa601d4030807283071f4c00c819f101501d63e9801b104501ce00c80130f4a05dc0bc855f100a117c22982ad053e20241dd83a7043601ca030c5cf02ee05d420980d701fe0df40f9819f0026117c229817902e61cf409f83e5048a03f42af83bb00ea01cc030810d05721ac2039c17902ea1b84039864e81fb1ec433487aa80c305dc0bc855f00c219f40c180fc8d0f15a436f885c83ff07fc353463d82f205cc0ba85cf0c79060e0c1800500021a1c1d3882d0e2a211a343c005000220a438a88408b9f0ab414f821a81db173c29d80ec8cfb05e40bb800f00b5192601780230f51191e0bc8173006a02a231ec6cf00e619022e8c1f30b3d16c601180290f45156623f83088aaf012c42f4525805e00c441444eb86461312116c1ff06aa223a083c17902ea03441164079855a0a7c10d810700f2209c265802f15b5132e42b84cb05fd041e0b981770de6041c35844cb82e605d41f283e90282036c423410b82e605d41f283e90282036c416407981a205cc0bb81f10de61ac42df810b0ab901d60bc817500f201d431e43c388a605cc0ba845910d90f0629687768593132c094422d81061f22025c0db009508562d8872c833f036443c404b82e605d42038140807f088c0258849007e088c0248485055a05d415382b102ee067c172800f006e06940c3822d042e03fc15c830910b9067e417803f00920b44068817902ea2c643e9868103ae018c0e2880b0032159201fc2ad053e086c1118173054e05dc10a803f106e205c41381fd00961a9a01fc22300960ab4158819f054e0854014829f043605e40b9817502ee1a9c34081c5032216a42d385bd04a21c1c09f80710192003c06b80590aba0b2401f87aa8593228434381ff0ff9088e02082b1053e11dc0e986808097117c2298171044501260bc8177009601843d982c9009621f4156829f043601221b8c4790ba101260bc81770786191c024867c85930af40bc81751632118c22c83c10641012e1568179056205dc2ac81a4808305e40bb804b006a1aa402082c9059e016a164c17902e6012c01a80a9038a1aa419181770d4a064c02d82e7105e00bc0c685a916220b1c431404189d60104417804b02f200d40b98acf01921edc0548485059206a41b84041809600d40bc817702e213ac352819300b60b9c020882689d7012c0bc81770abd0f06128837188161c1a164c02f0a49088e11683bc809705e40b98761009600e432680a90156088c43e82ad05620694156817902e60a7c0bb821b0cfa1b9c323810d00921c6c16683c2844720bc011817902ea2c640e288730fa6019400982230b520642111c0230aba0324008404d80ca155a025c76110c60f04111886702e6117c22982ad02ea0ac40d2804b009a208c1648371074e22142f0847311410dc60bc817709d50136433817902ea118c22c817716320afc15e818702e20c840268371110a0e9c275c64900921a221b8c2ad054e0e3c1c68216809b12ec22f845308b20dc2025c04b009a1aba1b8c3bb06e213ac43b46af82f205dc156829f043618da1e0c867055a0a7c1e0821b0d5d0f0622f845302e605d4164c48d0775088e3b0886308be114c1e082c90b5216fc30c84850a0e05cc156829f0446009c04486b7048a06cc36a81c50322209c41c883501a20eb427381ed0dee14bc129815e8d6f0ab414f82230d6e188c42946b7804e05e40bb83ad0c46193c35b8827008e063a164c76116220ab414f822310c2009c0bc81770c9e1adc02482c890c305cc0ba848d0d791d860b98175091a1d823dbc45302f205cc23180ab110602a23b0c76104a21c1a3b0c7a9090a0f94038840b0d021eac3d7885d03a2003c3db886115b21d82441c1d1069922063f3801d0fc921fe3f083e90f9d21f6417819710450d2e0bc8173069521ee00f801090f305d40bb838f01fd21de1c6850e90eb1f940fd87e690df0354369855d07ca16fc3b587068ebf0c9c17e46f187ca1c1a357c17302ee1abc3af810d0de11afe422880703fe21ea35ec3a7075a2242090c7af0236201a022c6bd0d6e138c35f404190820484429403f82f205dc0208647007e19f2020c17902ee011402086368e7b05cc0ba81408c97064c0c7434b8e7a192c04886ea848f05e40b9834b048d21b6383840d01b604fa433c45f08c60bd2432c32706561fb2430c17902e60c8c19580ab0f452176229817302ea11640a0813f04a210321dcc2a705620ee242cc2ad0562067c3524855874e1b4a395c0d10fa11c7606980cb10111a4e05480ad0072) (q (ReplayFast.packedGroup 6 0x50c122800b02f2023404085890d9606dc2438090811b05cc0ba8071008e050c122800b0356023418c81b70d9602460f883a70016001c2a887dc811b05cc0ba8071028606a40238453055a118c14f834f0b1206fc10d817302ea01c40a082ad054e035c109845301b6117c02383bb02ee1a9c43a808d069501be048845302e605d4038814101b6117c02383bb02f21ba40bc817302ea18ec037863e812305e40bb863702ea05dc036806b0cad022e023817302ea01c40a08073801e1eda023c17302ea01c40a0800f028605e42318459008e02ac054833f0b9e06a40408321009305dc0bc855f01ae0ab415382b1034a0614109810f059a0af2023c071008e18a436d8588808f01cc161803f008e05dc0bc855f02e605d4038814101ae0ab415382b1009216240df88490426069c10e867b0cbe18d404588748093012418c87d280e701240ba817901021f4a024c0630fe5011e0bb81790abe05cc0ba83e50282035c38380470092046c039812107d20944409407382f205d41e2864d0db101260bb81790abe05d402487af078a19343d080630f4501261f2870707d209443dc404781b6136408d87b0807f012401f807102e60ab414f8047021a086c37c404780e20ab414f817704361ae201fc049007e011c06980cb10be067c4024047809200fc420807300c214c4024803f0bee03a440280df10b617ac1cf81050122042442f837f008d042640282ad02e60a9c14f817701b60ddc41284bd10d2085c10f81fe81230124039803f01d2201403081eb0a7602441cf853d06da21a442f80db104904160248073007e03a4402806103d614ec048837d0a7a0db4434838d10bd03a60ba8177033e035c303885e81bf012401f817502ee155c1b6837d04be012401f8061100a037c3e8882881bf012401f8557075221ac1bf8869096a0df4048817502ee07cc07481fb09ba197440c840b03120e441604091809201cc01f806102ea05dc08488410122155c298859f0bee07cc1b6837d01ce04144024091809201cc01f81091082018442d86270a62157440285f70bd616fc3b3804790d22ccc16085dd06fa0db442f403f82ee05e42af839f055a05cc14f803f021a086c32082ad053e086c15881a50432011c3d94045859e0af201fc091073e00fc022812b05620a7c06f81d30e190116243817502f205dc2af839f055a05cc23182b1053e003c0a0813f0436069410c821d030a12cc0d48183022211e423b804482230ab414f821b030605dc0bc855f021e003c0258175054e044416886870c420ae407f821706aa0112088c2dd06060af201fc17702f2157c1cf82ad054e0a7c313803f001e217410d8825042e043e15682b1034a08640c3821c807f043c1118485074200fc3f9410f8786037e156829f02ee086c008813d0d7102460bb81790abe0e7c15681730562193401c80a90082173c1e181a5035208640c2821c80e701240bc817302ee008c088810f0cca01cc2af87b280e700a400f817902e601cc3f686a5046602a2024c049009605d40bc806102ee023c0ae855f01be024407e80d1048e046c0ad85d10825091e03085a281fb018407e8846836f012c0ba8179078a1fc403187ce81bf19340ba8179078a01c439e80d70db21c1c12281770abe012c156829f04361b8c06f86b882bb0124047804b055a0a9c158829f0bf606dc03884e2811f05e40bb815d0c9101260bc8177011e010402481d9805216c42af87ec8093189c0b9808f02ea1234128870700e2056c38e848500c20ab40bc82a702ee05ac0db85370abe088c024809107420b9c10b80510326061c43e41b780c2217c369884082bb157c292415b82f205dc402815b0abe008c3d2415b80c220243698802812301843d586d30f61023e03b819f011e024442d87ed100a019c06580610786210412280f7881e20a2048c077033e036c39e807101220f0c12280db0e7a05dc0bc855f00c201c406580f70f56103c3d440f780e216aa048c3c3048a018440180d1081e2002047c07701b6067c0bc817302ee1cf4038808f0122157c01c812101560c8c18085e501c3018432481290173032c2fa4091900a046c56787ac811f01dc06d873d00e2067c030808f100a032c29285a2811f196c03bc45f08a60ab40bc817302ea0a9c22c82b1053e05dc2068707048a13a41dd80e10cde197431c808f011200e405580a9048e189c16681a90a121b0404086950d920d5c15f807704fa10d405c837d0f7e1f343f0861d083609da047c0e102ee05e4229845f09d20eec2af8459081a0ef415681750b62023c0db85890c4e212458c851104da21d4355408f82f205dc31c81730cde1384229846302ba056c048808f0d8a1a841a8848f0932127c36386c90a6a18cc07b81d8836f01843f880fd81a60532070c17702f2114c22f84e90776157c22c840d0e0e0914313849302361ec40db87aa81bf046c06f80e101f913a62298459081a0ab414f84e384361dc2249c809036e200a1dec45f08a60ab414f83bd043e1dc2217c4bf06e5087643e87b2843305cc0bb821c808b0a7c229850b008a1ddc39f84931139011622f82ad0a060a7c229850b02e6011437586ff0dfa124c27188b2808b117c156850302ee043402288a4830705cc0bb84e90ee501d61f482fe80e700c401187ac80c30ab414f821b0c7a19f40c1842f001e) (ReplayFast.packedGroup 6 0x2ce0338548813f018c01080b3013e05aa18ac43906b601b2185c1bb0d1601aa070c1dd05560a7424280e0860710fc03c430181a2162c2de87d485a307b42db80ee859f032c0c4818503e6064c07785af00a10b3624e84af0c450ab61c78b1d08d60c2c15682be8563101c18c8313062e0e3c1c2806d04d20abe22084450c8509a60a3814104d210b2156c2b906f20dd423581088223101c0888011055a0ae416a8374855b0c4c18b82bf070a01b41d9833b05b90aa611f81a4847308e40ae8650854f0af415f835b02b50a0e0a0828302890a8612886d48183102c2ef40838182020a14fc38f0e250a4e1c7822480df0b94356806e84fb12741d685d705b21bb213dc32b00ce1c12136c28f09f1099e012819703fd097e21d840c84b70904035425983861a02126c267049a01aa093c053024d01061b18040834314140d081a503c62c5a123c265050201aa11dc38500d908ce243873b0d02102c128854c821b2bdc086851284630c64046422d875a0452090c38d0241088e1528299036206b424081d2843f08c4311421d876e0b9210dc363057908664ff8197148908561f486448427056c15f41ff819a07ec2bb41ef866e01b20f2c3b300d9076606a81ee83970a941558216836f08ec2cd41a981b20e3c01f41a7805e064458a8116833f09243a34183819e16e42f7859682f30e9406485b90b7e1e6c578821481f72bdc07d837d0f8505de25c838d007d05d606a80670652106201fc03f06ed05ce16082bf061e19ca01fc03f1021057601f81ca82b700fc1ca4155807e0e6209ec03f08b904ae01f8814824300fc41d4111807e2082087c03f0839043601f8436821700fc2244109807e0a82083c03f0629041601f877c81fb00fc30f40f9807e1b5a07bc03f0aa903a601f855281c300fc28f40df807e0f4a05cc03f0d19026e01f8580812700fc255408f807e1482046c03f0941022e01f809a80f300fc1574077807e0aa2039c03f052501c601f827a80df00fc049406d807e0962035c03f01f1018617583130579012e01f803905be10dc186404987d2105a023c0d30b862cb41b5404180fa079201fc46302ea05cc0bc845308be0184023804101060c3c025808f007e036c0aa83e50a6217ac17f804102f205d4041830f078a02040b9803f091a0184047804b008e036c29885eb009215742df813f048a189c0df88070d86207201fc08f02ea05e402083c50096020c187804700c214c42f5803f0092094438383e505fe211201fc04b008e0184047855d0b7e01ac43781f1074e0914378803e80d705d40bc86b500830104025c0b9033e01aa024c04700d9010622c804108c60c840248031008e01842ae85bf0b520104025806f048a1c1c1f2808b00e212241dc87bb105901be025804700c201bc416840f108d01be02483a7009600c4023806100e20f942758b228093023c020846308b20124190406d89962112024c17302ea00fc1f281430fa60104187804700c205e40bb855d025216fc29c85791646121c19180490abe178c3b587ab0fd601ec05981b50ccd01260b98175007e0f940a18245008e018407b884080830104024803f006201b4037804b00e216ea037c0410f92041c023806102e605d4037813f048a103c3e3406f80821f34024803f00620b0c00780db0f6e01e43de406d809200fc018804102e605d40a080db00e21f3a024c04102e605d41f2814302821b6c12880db10fe1f32020c17902e605d403685cf008200fc1f281430e7a01cc00780ab015206a4024404180da023c020806f00d6011c030845308b20b0c03983e5081a022c03887d7105901ce39e86db00e501c61d3804700c21b4c045406d80de011c030806d00e21fac3f8807702e605d41f281430db609443f783e90ff501c6036806f00d6011c030817302ea01c403c803f07ca050c1228251011a0fa442b840f107902360b98175007e0f940a18251048a01bc035804700c2211c44a840f021501e6030806b008e14c42ed832904b501c6036804700c201c412887110e0e21c442283e500ef215401f407180d6011c030817302ea01c401f83e502861b6c122807880e301b4035804700c214c42fb807107ca1b6c438884505820e9c2ce4071858601b4229846300e21b7c243832306a601dc045c047108e0e9c07e407780c201ac02384c502ea05dc35e83a708ea01dc0f9822d0826202203bc06b008e01843e8882c80e321c41d3807680df011c030817302ea012c0cf80db0e7a04fc1f28245007e00c405c855d0a6201c42df85eb00de023404581ef0bba1afa045c0db0e7a0f9401f8031008e01840cf80b90a6217ac0454091897a2c92046c03f008e2114045c329060101c60b980db02ea04fc122804b008e01840388079908a103c4154071808e036c39e83e5007e067c02582c30f6e00d407085e502e605d4246813f048a018403c831106021cf41f2803f02e605e41918327015a0744456406f81b61cf41f2803f0062067c025804700c21fac3f787e5019a14c42f582ff06221fda036c17902ee00c40ec406b81a60344423404782e605d4038814100d618a4023800f0db61edc2c4406b82e605d40388141001e050c0bc808d015206a42e7808b00de01b403586dc811702340b9817500e2050400781790152022c18c81c502860914351408d9092011c0b9817500e2))))) (q (q (q (ReplayFast.packedGroup 6 0xe94097450380b211b212fc26d04bd130e0198b01098513e62388a7489df0e2c53b43d196222bc41e8835689db11c44c6412b86261094202812a83bf077c0d744eb88e2267a0b6c3a902d913a62388a8a87ff0cec1cec3ff16450426084839c850b142c14c82850a4d104e0cb84130f2d138e2388a7082db170c2d3846908ce2bbc0b644e1871a170226bc3df05e90bf61cd81a305820b9c18782fc858b0c9c398837d0589012602485710871131e1d4854e89670fa42b344a581a60fa413d4493890211b2220c6cd0e9910ee069884a860700dc18143c7878e0b92211c17d0b3d107e29f85a487df1d5c16543ed86fa0c02077c5ed0b0603ba16ec2dd0dd9015e10881a300ae09521ecc4b507360f0a07ac3a701e901e623c82ef006e01e2171c479001e01e6171845f076e01e21aec7b506ba0f462d78296879b033c1d4878f162a0f2a1e4c5c70b5e0f2218ac59f0aba07cc2d4864b030d08b608d822c85cb04841ce85dd09b20c5417243c7876a0ecc1d7838d063e0a4403643c580561e421c8c0cb0f1d0de6103857c84eb0bcc13a414d871a177415f830f05ce1d7a092c58d02990146012818f0b52150c2a280510bf21e3a02dc12500b50cf61ee83d900b504ae25f8321071a0e14241812b0a1d0cd60198b0915d904f625e8379027a0dea11bc4ed046e13da087c38708f212f4276810f07210cce19984b281570cd40554307880e0cf4183407180e21b7a1c8c479097a0dec276800f00dd0aee1c282ed05750ae615f80db07220d7c15c82ed08820dd211dc42504750a8e03b842e847b11a41dc8503054608f434843b988d20ee41e284d68723107c212837484e30e44263827103110f1613884c687630e3c06c8374873b0e3425c837286c30c6406d82ad04d10116022801080f706d403d433d867e0f42198c38f0b810c7e25c83f108561772182c31d05790bc61c3831e85bb18642a2878e85230bac15f427585e201b2084c5dd02121782136c3170789097e36f83310db5096e20883ec848f12f40d4422f85de068a114c0190036004c46b41e187f20fba0e0c22903c106c619e82b5038206c419e847708fe107c2008061011e01b40f082dd076208a613684f9094a0a741b041c988760f320e0c33d0ab106c619e873a834f0afc1ce82bc830711c4553413b83c6096a09cc5d50be220ca045c1c9039a022c12381b08233019c2ae410d871e05ca07ec40b028d02760e0822280fb01f4300409984ea070a04bc6fb0d320d1436a81d10276194402080ac812b00a404a81a7022e11842c5809903d5025604a85db0596027404b855b158d02562b086cd012a2b1a062c291027e051c211825e808b003c18c8af70d3e03f41838381008a1a74175833f0676031403640fd801e03dc2338305021902ae1a1806c80b31d5423380ab0192283c3a883a700621f7407d85470ac227b40558a0f0062003c06483cb032204543c78193038a046447583c700b102ae3aa800f01fa032451987510306119c1c180f713da24f400c845912fa04cc19f8493027202aa0c1c75113fe13841d48229146a003c07e8a3301920e8451c86ed0c3208bc2a28183022a19ac014897c89c3003c3ef8a3708be087419f8437077601c603886da843b003c25782e1043a023c3bd806c89bb060c08a43a189060e8226cc2ed075e0b8a265c01511c5131600a88ee89670d0403644ab805e12aa257c2ed0eb503ce079855e895700a401188ce863f0c7c15d44a186321c4224fc3a9022d12761bf8668893316e4312449385de012c2e043ef87de01b2246c3b105b9043e1ec810e88cb00bc08a8b150321118e1d58ae90c490c0e32c82ef08be0c0c170445f8dca1462168c0cd05a11176068856488b300ac38f43e788120f9a1e8c0db07a1027e009809e861706f418541a184820682116c02f0459012e19f804a88a700e4304443981a61cba088c0db02210ac606d82b0823f081c08f40ef819603ba156c4070559103e23b85f2862b107c18a434988f20d221fac0d10f750d7606a87c08437034420740ab801e02bc055835d043618aa1aec00f06ba18b215bc5b312950a06188806507d22b720efc1df056e074a100c50d050107f6238891683eb07d4533820113f107de07c84d683eb07d40fd81fd13a107d63b689b082df07d40fb816e85030a3c140851487a723741e989b6866310e41fa833100d9113e23c83b505b911261de844187fa01b206fc2f3057e0f7402d40b981260c4c18b80df01722c8a21bc00f06060b8a1bdc4bd06f510d62438778879b113c23f83cc81db005408d80cb01d910ce01380130ab90f462038675060e11ac19d833106f20dec14183d1085201b220ec5230641106e19d833102b60a9c04782c0882f06c428b842b0b0d104e00b85a087cf09443408011028e028c14684ee87a7065c4e043cd868207820b7c54102dd0f16189806c8637034c18d42ad81b60ab21e1c211162e1ffc23284da877b0dec1bc83b3070e01b21ddc31706260cec04784790eb601b21dcc46909b504761e6811c808f0ea4023421d88f208721b2c2eb00d90d761ae836501550e7e1f3843306dd029e22280a70e310e661c782be868f036c1bb41ef868e07ba1cac36307010dae01281fe86af0e941b5435191da11bc478434f865e09f21a5c24703110cde58885e90ae5043617285190219) (ReplayFast.packedGroup 6 0x5fc0c08205079504664f6806f002e02dc01b8121023106a6037829f07560a8c0d48477020626dc00a83508547036c23b8011006e040c285429f87560eba0d4c477006e0bbc26c82e105e207ba08cc47311fd043e302899e80df06a423c811906d60d9c151806f00ca249438581bf05ae091c1e381850312072c306406f8546043c1b58119035211e4017806f0192032c14f897085470344087836b023206a423c83c7054501be1e3806e83530b4c08c81a901a2032c1498970835304644c582d302320dac08781a905450b4e08c82d301a2032c0f2897085a7043c08c836b04ae262c151c02f07121c54032820284af12e42ee838d078e09c431783f106e610c411e4203837e080a119c1bf0e29080e494846f125506a62ee838d078e0afc317835f05a60a8a0ccc1870406062208cc10f03320dac08c80d1019608ca08cc06700560b0c08c83c50b5206a412b41e583ca040a0d4c59f0c22063a0ccc199094e043c0d4836b07f60f8c06480cb0e020f94207829f13990f8e033802b00dd06a6253819907c606a40874199821e019c39581f303320daa253c3ab07c7043c1b583e308bb166453a43e380ce0e263fa872a86d705b41b540e5940e039451e4387871a0f1c4128389070d0dae1f1836b07f711e41da82e486d70dac1fd84ed12ed0fee1b583e3021e11740d4c067097229dc53d8a7d0656071c27081a9095a24141fd89c888bb0f8c1d5c4b908ee048426c83aa86d70f8c22e897d0972043c27081a911a61c841b5897288bb043c16184a709c62c7c22e851089c7019c20144a7878e0f8a22eca39083f0cac0e3841f15cd103e25380b287c7043c1f183af13fe25f40688067078a28ca1f1c481021e0ebc4ff821b00ce25f210dc21b0e1e11721d7c47108e62ac21d5c40f08910e1e1d7823c83cb11a40d441038606040a087c10f03ca11a40d483aa83cb043c18183ab02070e3c34281030c5e0a440f282b886f711bc4cf42bb88de2af2087c4e3130d01be25e83b508f2043c1f2837b06e6003c34e838700de08da087c5310bd60ed42b382ff06460c3c22782c105760f8c175810e89c700a403385310bd6138c52c83c70bba11dc187822714ad138e2378a5488ab11ac3bc42dd81960b72081c4550205038e06980e2809f008c027428583620a12075c0d701d51376069876280e301c415e431f871a0c7a24fc0d3093d087623c821c87b3015c1ec426181ae0982215c313058109c62158270853f12f414f4361880e0d8202bc0570ffd134618b82c0895f035c3ed430788f212ba088c111060d011e0bd8046882f121420b449381a21f5a224c0db08910eae06883aa88c711dc249444b8a6627b2224c44907e60ef21c4c0db0711040e06d8153020510a603680db07e60dd4214828287130fcc1c443fb87f6182a1d5c0cb137d03960e3845c81c7000407284630756038c38b433986721462159c00f05650f9e2eb879b0b1613720fcc1f902bd039e1d4802f0e56168c07385c681e703cc2e041278416049a19ac4ff09b5011e017804705260cd2023c04702db036c1f3404782da011c4ec80cd03f61a040e2854282db05b402384d0809f046c027416d82da004409084a0866b011c0c14233852627220b6c04709c5058e1d3802f064e2b2419a85d702fa14fa023c163008e035c34081c5005e06442d385bd08e218940fd89dc808f14dc119804704a21a040e286d5074e29dc193844a808f058c064879504a21a0453181c50ede29ec023816d06fe1e4c53c44ef89de29ea2a4caf11065058e1198acf02c6005c0fe41638a9a14dc27c80d50a92065c0b145498a9208ca2a6c233002200e42744549959e07f22a1c20503210ace1598726880711440be872a82c70e9c17c84508283100c0b181408a77033c4e2451788e6237a119c23301b6145c4cd80d70a7613b22a0c01d12e514ee4b981fb005e18942dc87690d01145e1198517003a11c43a745178182145c03384948a2f0304119853b005629ac03385168a7f16f4312453d88e2272a28bc0c90aba16a434081c50b85134606d84e2846713ac29e823309a203ac1f3801d13b1134600e801b09a20a4c4ae44d187ce24ca119c53d018213441198517003a03ac4e945178036256c119c3290d02071411944d18a7a134400880eb002e0074274803711b9134600d80110a2e00dc4aa42f995da0cd42d482f909a114f6275853700ce13e429dc681038a117229bc0c1092914d60ac868287cf0f9c2ec449b8936073a1acc359028d03ae128868101d61f6c201871883b7094434081db04c5149e23884731581025606983a70129095e531825714ed149623b83028a4717141e542278656089a12bc47704ad14862b085510e71108e0b58acb0846063a28bc01700362322287c15d0ea601aa250c47314f11016238847315490c36238890c85c711cc555428788e6268a039c4bf080a120c1438073061904ae068874080e704ac18b82bf00e60dca060c4a1013101fe38880c100fe098a147c3a70fba1f8c2a3856116221cca119c3a70895026620582510d02098c04c8233051e145a142c7110e760cec047831706b6102c241843705c60afc23480f9050a143a28fc0d705ad145623c8708825f04bc3f1425f87fe097a289c93b03622502288c7df141d14364a080191371142e11488c1002a24b2097caf11622)) (q (ReplayFast.packedGroup 6 0x18bc2ca834906c907364fe8a0911ca1e344bb41c7935a17fc4fa419f85de0c0c2e08061033d070e50589b303be0054474405f93620054473405d806e01841778045057e0af402e805b0186069c0f483dd00bd067e233804a827b0bc447a4139899626b2021c04301b605dc088413781b6101c09e40fb890e101c24886750cfe0d4c157836081430f541dc4043946627fc0218a27014200c409c83a70b5a17942b5830f14360c9c17d83e504a21a040e284970a56105c25b81ce8143071c11b4043808608dc07d8487019200c41d387dd0ac21544050878713dd02860508487096a140a07dc0c101f604dc5168a2f069e25ea09bc97d146e0cbc39283a70062032413e83e70f0103ee16183bf0062121c06480fb044200c424383a70fba15842a881f1048a1c340e281cd032213d44fa83c113ed02a609b80a88087010c0cf8a27097603040e187250dde17541f2856b04a21a0439a81ce833f08dc0cf81c794360c6c51c41c3864e286a0cfc0d10062067c191872516221f8c225419f890e1b7c1358b230dbe0c4c198840100fe04420afc0650026159a062c48705320a940e9854a8133031416d846f11da25fc04c893e818b26044f9894311e202660e38063059101fe25a84fd03ed010e03f80430132141c0688031145a28641d683270b960ba423082cd0baa175c12285e50b7a0b640f684e70992094c295852f145612dc0e783e50166057a04cc0d1006202645118327058a1bbc03383e51306094434081470146004204cc3a7090a141c068803101320c9c1968325103e206c4f485210bb617dc30d85630d2e0dbc27283cf04b50266166824501a21bbc29a87408087010c51783051459010e1108099074e03440218a25064e1bbc3a087d90599010e16183bf0a5a010c3bb824501890266521831b144501fe03f848701a200c404c80fb945e28b44f583ad0dda148430d4099890e034401883a70fba15842a881f1048a1c340e2819113ea00c41d3848701a21f742a885470c46127c12281590e1a122407d819f038501fe03f8098825f00cc097436386fa05ca1a8c97f12f226141408922867b0c9c259433980c62512097c0d5090e04ba198c6df164610041364043875a010a170c2e113fa033c4d74049874e034c1f480488593004c16442c5874e0b12182ca19064e09f2178c01513790bae1c9839701f202ac1ce42e5874a0f22170c0cd01aa26d216dc46f13dd0b5606680330ac60e9c1f342b9819e00641e442b380321d0a003c44b04ae0bdc0ef82d5000e007c01c891d0566019c4d242b3802e011c06a85310bee17ac55f809f816a0fa41be82b2800f0b5422582f703be027c003891d032e075c0ff89e2813f027c15c42d58896011c12b80d505ee077c16a82db003e00e41398721134e01940ff83e90a4613ec493897302b2091425742db88960b6c0cb802503fe11c40eb89dc85b7095c22582d505ee077c46982db08a6137448c42db808e247a16ac0d500ce00ac13942d388e22aca15cc2f703be2472159cb3305810aae1d482dc824b04942b3429f8bee153a145c593145109ce0908422813f065c00b845080430194010809f0a6a159a114c0d5075200a40f583ed0b8d077e29282ef006e08a4177803706060afc1c0846700ba01f40ef422983ae004415e82bf056610941144257800208da02ec33d00b908de0c18a2680b70bbc01b822f0726016c1b180c3055607a4309805e84530c8422d836300b9039e00c80e6844b15743ae40e38752038c073421f81d21dfa101c02b0f1618442cf41ef8aa215843c4818e83cb0ebc4db4181875e044651880a188de28d203bc36914a9000632d800080df00e419c40438a5a087a000c11102da010c00080688087010c06d838680d32a7c2378a9a80370bac1824001803601bc000806900ee0a4c002c005002a0064462400591b6004c498400180de006c25f806900ee0a4c05b80050002036c11284090bb20e141de83b305d60af405082830e2a09cc2164119925e004c46c4077806e0cc417785c1070a016c1ca8385097e01dc06183bd055607a422b805e816f142c1148017003a22fa034c01b097e036c11284090bb202dc1c283bd05aa0c1200dc01b008711e41da82e5097a036c380837707e60ff41c28429046e0bac22781ef0a120a2c14d85048037010c00d84e1021d006e00d804300de00140008119030201a412b898b04061c520c0c1e5030222f400a89208303006400988ca8233010c4c3401b808601bc00d83310a8225f200dc04300de006c0c081038206233400e88ca8207005c00a896e8037040c00b801b1179040e46680131245010e081804304ae1172081c0430232040c01b806f000a000417785c106620e041c2805b00fa1c52081c119008601bc0818005000208ca081c06f053e040a01fc4b9071a036c01f410383ca040a14fc06f002600540f289348233046401b82ef060617041c08469071e0e1402d83630891046603780a1023206a600a88f8823306044e0410391ba006446440a180de252c00988f8808701bc0d481190916000c0008121020628fc19581c715ce16a425485e90142089c021830f070223d2081c0b7006e040c14f8181054723cc00a89ba853f040c0c089b7002a107c4774181871e1a1433c826107ae0ae2081c0db0a160e3c342801105720b6c0814121800a) (ReplayFast.packedGroup 6 0x2ea0e4c60501ef015c07b41558c1e181415d80690392166442880d508de185c01981548393077c56b806901921664237802f02ab08cc0aa41a180ca10ca044c089034206040dc831703460e6c0168a0f00861e741a281c9077208f428085288487025c14a8ace83c309140f042298b1e134a0d0c089030204f411b8a1b03460b9c1f48439141d022601680458072075a00dc089005a006c02281a082bb0d040ae8242834308a402b81a0829f11bc0a7422981ee06862378599029f183c30b835d1575011600d8089005a068401b81df05ae0114030809b029e03ca0d0c0f7045206820f1c57f1235068607b806901ee130423182bb08de2adc20f8aba81ef2c5c3ff80f703c60aa200dc089005a006c0d083d9041a0954426837900d601a404980b904fe1a3c10984f1089a141212ac0690453024c04d830f063206d423785991556259c329891a84270c5c1898275042507e62d485bf07e906861ec82bb07b2166430781750c2d006e044802d0342006c03c83d908de1664034891b12ce024c04d830f036a03442bf41a1811200b41ec81f90c1e006c03c83d9005611bc53c80d502ab246c1088966803701e423c866d00361de43c181550c1a11ac22683b70b220684279421d82ba120411c81b3043306ec125806a8423004c14041f987b20aea09ec13d1471078601882ae80ff113403f41cd839a0a8a027c015009d05ae030821c80b3010c02c400782f6001a088c17b04ad03de108825480a3032c028400b80160be2075c0d107cd028624084b90e060282048c0d5074a148414f405f81aa1482016c97d0122017c01682571419017e02f844a81330e6c317821880bf00b4507805f013202de07d8a328133026402f80eb03c1026602f802d0122044417080fb02d602640fc850d016e077a04cca030452121c07b80990a2508a60158a1f0383019c04f4111838204440d182ed1436086620d8330838304440d181b906be0bdc06b8259064219841f5821880bf04442bd805f0362286a02fc111012208a40d881df00be068c0dc835f09021c0c23b81b101ae09642b483eb038108a6033802b04520b8412e409f8a6217ac2fb809e845312040dc8703061e019c01580d701a614c42f582ff07d228241148a4284bb14c42fb85eb04ba0fa451c425d84ba0bfa12cc12703ad078613186810eca09620afc32b02bd00b60488a270896044404881e105960b7c0338329005a0bf417042df853228da16dc3e504a2126c34042cb812204440f082cb008611f438181108597019c194802d05fa0b8416542a580ce0a92165c067054a28e205dcaf1162202ec16541e193fe010c240811105b600b406a81e1051e288a0f0c0430902078216dc0430f3a286a147c52104f9078606a802d051d05b62268341066102460008a0f01220304021809108fe0444084c4b9071a0424236842b09a207841dc83df0bc104361a08b228123010c086809102da2874021848108de288425c80a0821b27fc08682df05b627b216fc0cd136d0b6e0218481005a0cdc3ae42d9890a143a15ac3e90871072623f82b50612072418981c0859b034c26342c9887a05a2157c3ad0aea188a152c3290549017e02f88ea85330ca40168298854b0e9c20c4175874e05d214cc3a506c61cc2141c47113b90496069812484fb176c2fb825a84f714ec534425b8e5a16bc1ab41278736068c33c812704c1094e1f082f484430ea4376421982a60a0a0fcc0fb098a07de07d89b883d7035412b414d829a29fa0e7c4f90085073600e801711c10286050846c838f11cc2388ac2814312e41c68347071a0c7c050823c83870ea41c8416b81f628fa09ec471156904e61c881fb16721262092c0d10196271a02cc0591421041e2388aae820707ec31240fb891e0162072c0150ca9031657c8390816f00dc0224059808601640008a0e80b3016405b81f70182077a05bc9ff03ee031405b805911d625f402f806704ae12143b7821b038d031602c80c1143502de4ff805903ee0b844f688eb04ae26dc04485070d020714012811b15be064423285a90b4e0e8c2a285bd022607e40f6405980b200040fb408f800203ea02fc015136d016602c81f700bb077c025c48700ba0bbc030804b057d016602c81f700be04f405b825707d204e4062840f0205017e0fb805905c2017c50481cd11ca279401289fd05c22804140893901ca1374503405f80b207dc12b82e100be031408383e9011d041e4fb898500ce0f12062c25714720314072c03908f20d240e7845f01f20442062c4dd146d023e047827b1199023e12b83e90caa25f202fc8eb04ae28e41f482f70caa017c4ba802506a1017e51c8039127a27b4032825707d200940f5816b024a16f456584670e7101660218059038602dc047805e80b307dc170822100b226bc4fd88e512ee27940478939056616a410c866280b3289c11081f705c2286c047805911c62334460809980c6124a047c48701ed016608384ab018a018404780e506460cec02c83f7084201b403f809881cb11e419882ed0919023e04789f513060ce4072408f811e0aac4d684591259023e155896e80b30cec03086db011e10b41418059086d041e243898513ee11644a381070c6228ea110c1f7143600e42438061067e1a6c3358515066209ac23482ed05be012c1f8811083ef010c50741cf857e))) (q (q (ReplayFast.packedGroup 6 0x1a400d80010126026c01b830f008206d406189671556033c0f189a280fb01f40678057000201a400d8093013600dc18781b50082030c08081530afe0dea061c48702661ca456b405780ae01f422e805300d1027615987e280fb01f403480b9013a024a05ec3f90219027606d840705620dd2034c06900361e0c2b7866d0396085c1378265013a02f43064069818601a2002c0050032077c4a7411180ca0442061c45d01860e24032810082bb000415f82c107d60d7c3308321107e10ba0a8c0cd04f5037e0c48151030d030e00c8100806f00dc03082ef033e17040d380df07ba066c061415b87d202d459582fa82ab006c4ee846f13c1054e48d846f122d05462138241033103be1bf80ef0e89051e00c8146829f10c42064147802a231a0a0c28114f904d616082bf05e609b208fc0630405044600c838881fb00cc07e410b80ca0c9c220830f0985040630a896281ff271c1168a7281d70e9c075872481fb0e9c075854903f103ce00a838881b300bc57040d3837606140ee81ac818306f41248222817703a40d98219035d02ce015817303be263a052c1df1201028e4ca895900c6086a04cc06700ca249a044c24d043d014e06a8033017500ee06b80fc8037006c149801b008e014c016804500a600ec00d8047141d014e00d808900a61172044c0890036014c06b868103ae071400f81910b52169c578807d07520fb421d40898036014c0448abb08de2aca045c06302a9022600d817108f2014c01d805680fb183c55340578c2e2a2a01dc0570076006c02389fe80af006c029845d007700ec03e8056810700cc147407d80360b0c06b8acf02a2050403e815b04c2094c15f407d863a020a02bc01b008e015c1cd81a30372014c1af80c10086107423e87031061015e01d801b008e015c150804280af00ec06b8acf03ae00cc00d807d04a21a0410681c5014603a40688147040e0f940c38193047e063408085a906fa2bc41b6805680fb075c06b840b09061c4439d867f062e0c8c1a180a501560a9c0ad814705ce047c0688245049e01f202bca9701a2015c0fc407d82160b1c0f9874a80af015c23789610342245202bc95f0342244a01dc01b008e00b4029803b08b9014e25b80568077035c00d8047005a0b0c1068263037601f4029803b029e26ac1ae899c80a7035c205808b03b500ee00d8047005a035c1068263037601f401d805280fb1a0424284bb0716076c0e984310401015e1cd8057078500ee00d8047007600b2029c01b008e00b4550835d152d00ee19b81f88037006c342807d071e0afc1af838f01b200441308053007501f600d838f057e1a141af824701320004044807c81330ab400d407d87321a141af807c81130fac41f832080fb1a1433083b0807700041298398803700ec07b803b00fa05ec00d809901662a9c55a804515362a2c04480d30ade258a069c08912c6054433681bf0ba60692059c093062602cc1038187047e062c093815a8167026c0dd820d01d201ac125870c8133214403e408980ca012203ec03b02f6006c553803b02f6006c4cf809900fa022401d817b003601a455a80d300560fa4059845d0466258a059caaf02be245a04cc07d007605ec00d899f03be00ec0bd801b00d22a2c04c8ab4811300ec0bd801b133e00ec2d9808900fa05ec00d802b1536019c0698ab512c6027c009891681330a9406a845c811300ec1068379043901f601d817b00362a9c01d80930632026c03e8089036a0c3c0bd801b12c6034c48b857f133d022e0498313041a035c0b6821d04da056c08f408981260c4c04d81e7037602e4243820d06f2022c109830b00d6113413f815d022100ee01d81830111022e07982d6807702cc243808903020e6c0d181b908560b9c135803b008a214417a83e107be137c0f9820b01161c3412280d703ae03fc00f813516460c8c0a9403b8132058c01d81d682c702640dc831703460b9c1cd82f304ea035c0eb83310802007c0298323088a04040a381f3048a054e0a982c709d1054e2eb85bd03b213e2093c44d06860cc2088c50509e2130423d8b26816702cc24a8088820f022c0d740b382a60224059810703720c3c0d182e7155204442388a8900661d7c03281d7024e2572083c1b9061e068c1738107045e05bc0b183e902fd058e549816314f905be55c83e9031d041e0dc830f03460b9c083813d07d205bc0bfc4e9006605fa0b7c0d3008a11c448b816f09d5063e21c8a8c82ff0c9c1638ad305f502ce05981e082df019c20940b382de054c044847108e6071c0598527050e011418d8a9481670fa42398ab7016617ac2b0866302fe12920b7c2e30111054e044816f094602240b7823d0f320e6c5358aa1005e0ea406b81d70602049c2d38153031e09560cb890a847b05bc0f0c405011106564688743118d05ce015802511a105be044823d03020e6c0b7817303460b9c3cc8a6f155a266c0f086d482df068c17382b503460b9c3cc848f02dd054e0d181b906be0e6c06b81d700a603fc0a9832082df29f44548abf01aa0e9428e83d1052e06542df86190bae18940f884e715de09e41cf816e847b0224274823d01121e6400384f8847b0ebc04441c9832e243a036c349007211e4183806f00d905560098202811328c400dc01b011203dc0aa81c9008a1664068802f0c1e185c05dc7e3074e) (ReplayFast.packedGroup 6 0x15c0de87c5109a01ac13f84870616006c05c809302ae13c427e806e806b006c00280370f3a014424384b5164e00d4046809b0706111c0444051800a01b401b4025806e001403f8069000a01cc01b805b00e60144012802b000a00dc4698061890e1a6c138809880a3001403f803700d2027402880cd000a026c0da8487011a0c3c039803700b6018420a80c3000201fc00c80a9014a02ac29084590c3608844d340ab923a15fc4d240a5800a01cc01b8487011a016c0308415018606c402880cd0fc60acc4d0409d800a01cc01b809d01470ffc03080a2813b02740028073006e016c0d8807f12ca23244b482ab12d50276039800112b901fe0028073006e12d423c8b2680e70144002803700e6121c00980a500fe006401b8005012609c4066809d0132047c4c8409d800a014c01b8005012609c40668033013202744cd40a9933615fc48840a58f2611ec25b809b037a06ec049831706260b6410486030482136c1c980f906660e7203fc005006e121c009807300a203344aa895d010625a203ec0f9077101be037826c806b026c0de81bb01260c5c189807d00da09c43e2807f00d600d4136405181420142051c25f01f218ba050c01b006e001402d8061090e024c20a80c3013606d41878001024a25444c5857f1209016e1c085c1033e016a028ca63000a024c01b848700260144019807308f60e84138895114de006406780991316018c1728a7a8133026c0de80930626121c09380bb01f209b410483db09bd01ce002809b0036024c2238313006e0144039807d0113094439d840b101a050a03ec4b501260c4c175808904120cd2039c005013606f40dd801b0126111c189803704e201fc136806d0f8a01ac037c40102ca092c0a14035806a02ac0b380e9015d01b6049831304e201fc04d81bd037602e424380a105ea082415f830b00d6135413f84f080a3001401b879d00a201a625b85cc80a300dc002809304e2026c0de8093062608740b6829b0412180c07c813b09bd004e0398108800b001400d89d30026014406880ea802701a40ef8051000a01b403283890036004c46e4069800a006c4e78051003600140348037006601b4032806f06ba03544f18799058a277a037c01b13b101b600d893480a3001401cc01b1391001601c801b00fa0004002815100a206fc3368193005e1c5405283cd14d1014603e806d090a0144002801b00020544017875d0a8a0264002807d007200040e18a9680db00e4028807d00020014017806d152e07bc30d8a9d04422a8a036c07d03be00140a38039006e006c0008151005e1c540de84530902028c3ae821d032a180c0c983cc8073014400d807d000200140a880eb00fa001401b8039096e0dc4550403980a20014550807d006e077c00d80a103e6083c0ab8039000a01f416180b3006e11e41aa8099003601f4000800502a2046c16881ed0e2a0df42dc81ab05820a4459c8661022605640a14039841e055c104847906aa00e40378ad700da10c407480df030a06b406380a881bf06ec0d5806b02c2050a04cc07d000a077c485405194d600160288005019a03aa028c07d03be0014066800100a2037c03288c9013225a44ae84530752046c4b282dd08ca1cdc4b540df80a201f40ef8005000203cc066891d1192039c488405180fa00040ef8005006e12d41b880f100ca038423c8355003602644ae896b00720d241f4811b00a2064c06f814f030a15b430181b7037606ac0ab86b9051201aa078c037096a0dc400080f301c3033446489171222247c00c802f0501001603e800503be038403381bf0f0619b430681e901a6020411a8039131503860df87830cda07cc30681e9010205240768904800b006c03e82c3000a077c00080e1120a29bc4a88a7b00ca17fa070c01b0002049401b847906aa12140008905004a29bc4a8814114e901f603e80e11505028625a818901420662070c0e1006e00fc03e810081c329ac03ec07d0f960384066807d01d700bc11940e194c601f401b87830b6619b4107819301c203ac4c583370b52198c53b40eb909a15bc0df810481c303ac03e85b3006603c448280151316019c07040f180fa1e0c336860d01a61de40f48b19003606fc11a8085061e052409681dd053a03ac0f984670b66115401980ad024a1644191844306b60d34226843f0ce213dc15f837d01fa005407885850b061e6c59c85ed01fe096c53d40fd9212056c48140eb80fa00dc33687830c1a07a40698b19026205da070ca6f14fa29dc067833c814313fc213407d80fa028454280a100fa29b403480fd1531028603e80a112ae019400c838914c90286050807d01fa00cc067803712a60064032810b05ca29fc3cc8a80814301f405080e1006e00fc54440e18066033401b80e10032019418a40e1807e257a050c07d14ca00dc4a98065006629c4050814c80fb01f40758a8280fb01f4075811112a902863cc838d02ba0282044c0e1011103ae03e806901d6040607e8a9681c306ec07081848113121408081bd011103ae0758065006601f4066801906290406083818881d701a403e8033020225744b2832701d5040601b879912ba0d744b4407d94c625440348a6b003200cc0328a6f019e0504172810b09dd01a601f803680af21344218489033a0d2a020c313047604d201bc15500d2121c3bc807d00ae)) (q (ReplayFast.packedGroup 6 0x144056401580ee003c3e5805504e20c741878a5d0ef2004407b85fd001a0b0c0008a4d002a01d42f38aef016a0df415f84d703a9003e0008a4d001e01944a5400f80ee03dc007801900e1003e008807701ee17f40258001149a14c400785eb06fa0b0415f830f06be01d433080a88033004403b80f70bfa21343e280150062297406082510d0201ac146807e802b00440068001149a00c4152898680230284527400f80022934025814b07ca0fa452e826304a206f401d400d88962924006806f138100360008a4d001e033c011898700ce003403480110f96007c52e81a9013d00360008a4d001e008c4c38067019e011406e81df005200540388129001a14e4091858300322534072878d07ca01e452e4019819e0004526801914be0c4403d82ce80330004526832b0f1a010401040158002003c01181df130e033c0228a4d002a013400c806111f901360ef88c2802b0004526830f070223ec18888c2801f003c011808c801f02840078949003200045268065008a294c01180cb130e14c419585eb009a2942007c0450142294c0008a4d037e003c01180cb002200544c3801f00ce00340918061061e013a022c04508a6028401385b30606252447b805d0196015a02ec0a1000229341888a5080af261c05085b3129215fc0da80c10471011606e80cf0b660284013830300e200045268453130e019c0608011043a055c00f829b013e0204020c25114b900ee0ab80628003011400080570076025c01f83ae807700ec020804480af00ec0438045090e00c43bc8057037a101c33a808f043a01cc05e829b02d100ee04580870076121c3bc805d0111022e04380450002121c0458a4b026e101c33a849114c201cc1918a4702b204aa045c0a30089021e1568044801f003c0484081801e027203fc00f06b10086007802080f3003c0ed4073801e09a2034c00f05ad0046007801080c7003c0a24045949e00ee522800f00d200ec02280d5090e026c3bc81b514922b5c16b8063130d01a6187809280c7252c2bf88f8808b14cc0168243012e0114039405d88e201dc01f8a508097003c43d4035811600d2024c51f009500f606880e28063003c567402395ae003e01e8063149a00c4043804914b601e447c802308f2017400780c902e2295452e821112961e0c0df866d0c1a034c0f482350101018e01e80310092296c007816b0776024a02ec03d0895012601e844b009200c401e808714ba01740ef8a4d11f2035c4e085ff00ca1f2c4a5405d850a00c2024c087075200c401e80d7138201240ef8a4d11f203141664049807a021c1d480d7138200c41b381b10096295c16e88f8806300f40188a48807b00f4002803109d2283a01ec04900ba029c01e81fc80bb006c002802d08a602da024c00500fe1d4201ec08706ce006c02e4031809202940028087074e00c4064801b00d20df415f82e705aa03d42da843907a6175c208803d0b1616f408a81ed0456133c08e4049810e0124526803b889601dc07b8031014a0e9c2d683191382252c15c8063130e121c01d826b0131012604383670156009c02485c900ed0126055844b010e29740248065056d02ae52b8087014a0b0c19386ef07ca1c8c1be83a700620c6c17b85ad057e0d7c299809700ee02a652e848504a21f2c25b841d0a35029e13380a480d302940178087001e03241d386970e4617bc2fb832316722b2c2a88117158e19dc03440a589160014522408781b6293c00280db046d021601f8180810700b41218058809f021404380b10292013c30880ec80e304640418070814700fc1b440a1807e01da038c019118501562b781bf0cda0af404281e900aa0692020c0bd04860104038409d828a0b2409f40978086279a048c00505ae23da046c029005e261a045c005008e00b2044c02d012e01ca041c03d002a046203ec033016501ce07d89f080d30014016862502fa2bb201cc039008e001402182a1005900e60348039008e001403980d7016d01ce002804715ae00b2034c005008e00b422980398a0e01a201ac0050279009e036802700e600e401a807d010611d4169408383f6033c31283d10b7d01f60138005005a01f41218a1a80fb009c002802d006a01cc019806d08ea11a42338a370daa091404884b105b628e201ac035004d00e6036807308ea009c03e803880ff006c141407d8036278c06a8467010501ce013801b08ee273c013806d08ee11d403e8073152211dc023803503f618945498a830b7e2bc4166407d804e001403e8243005901f623b84e880e711dc0138005141d009e2258027149a01cc233816d07060234136831707b601f403b4073804e293423a84690b99009e013806d148a035423a847714b6292414c8987159e00c40bc874903e1009e0368a4508ea01cc06a8a5b11f20e94013827d0a8e01dc07b8391138101ce23b8a4880df03dc03b406d806e293a034c005141e011c549403b8e22102c39d82510d02098c053803b0eb10186033802915b6089a028c3230ddd00de0028236806b13e401a4017802e007428b4035800a27fa009c181000b001421a8012804b03544ed4013802600dc002805b002600dc00280a3000a004c01b8061006a006c0128973126a2374068808a806b0284009c005006e121c01a80250036004c4e48005003627644e7812f13c500d601a8005006e) (q (ReplayFast.packedGroup 5 0x2e000810f00ce00ac000801b000a00ec0f581df0016011c0e3400b802e027a004c001003600ec011807d000e000c0ef8a6b0012120438184048013000400d803b04aa07fc006400780060004002802d0052004c0008005005a006c018804309020e2c381828b000200140048007141226f435d8a4080130004002802d003e27ec4d986bb1441001e0008005005a010c36a824507d2001c4d788e5140a0dfc07784cd04ed001e0008005005a010c36886d48007000400d8007000629ea003c0090006000400380210016011c00880150002006400e805313ad00660008053012a266200ac471135605d456240118002002c0038021000600640048005003e00c40e68011001a00040028031039a007c00c8015004f00cc20183a70082040a00ac3a70272243a008c03100021b5412280d9039200cc20183a7008207c2005c007004200240018001000a00b407d8a3d003e0a8436a8a231486091410a4007800600040028007005a03ec2298a3c800f00ec00180071541002600180131559000e0098001006e000400580030012048401e80148013002400e853c8017002c052400980260004002802d01f60b8400f8a0313f6009c24082a108a61b540e88a09004209141f48009074a08a2005c001001600bc0008005005a01240088001000a00b406a848108a61b541128021048a0e940f88041143500560008005005a01244d9800d0072114c36a89bd004209143cf400b80920354000804b0016077c010827d0aa2017c08180148017000406a8273009201140cb826708e227540038021074a002a022c049008a0c32024c001007604bc010404580020354139800700ce00841d28041020607c40068749119501062dc85bf0f362bc41f7403f802601b201dc1b1001d00a60118020804b00ac0e0402189d20084000801b000a00b40418a0b13f201644d886d5007212041228a1707d2009438181f5093a284a012c001000a006c0418a0b004227e401c8a1707d2016401686d5048a13ec50a402180262a1a00fc243001d006600980cd00490056240800c8027000400280848023008c02c400f801a000400780a70002001405b400f802200040028015005a11c400780130942241c02d8a64802b00c448b847101f623ba009c00d00220004002802d011e11c400780131326012446a4013800200ac002802d03f611c400e80cd0f0a1fa41028ae68023004c01f8011000200140c180428027004c00040118002014c0008005039d003e2438230801b0004002828303ed00062258077002200340008a4d001e06fc3e5856f0f06297410783e9002a019c4c380e9020a213c2e980bf025a) (ReplayFast.packedGroup 2 0x709f20014001803f00120084003800100361e64006801d001e0354019802703fe02544cb803104a9001601f800100120084029803f00120084000800701aa006c002840503ca007401340098002001412b800709f20024011800100360014001800703d6002c25a8463001a00d400e802509d5))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19530 : (runProg 6 (evenMask 217) (s19530,get4 s19530 0) p19530).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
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
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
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
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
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
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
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
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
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
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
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
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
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
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5918 := (m.poolC false [34] [15, 63] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [15] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [15] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6369 := (m.poolC false [17, 36] [15] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 36] [63] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6634 := (m.poolC false [40, 53] [15] 1 0 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [15] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [15] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [15] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [15] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6669 := (m.poolC false [51, 60] [15] 0 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [15] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [15] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 60] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 60] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 60] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  intro h11 h27 h50 h52 h66 h69 h75 h77 h83 h85 h89 h98 h116 h118
  have u11 := posOk (f:=f) (i:=11) ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mpr h11)
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u13 := (R u77 Z618 77)
  have u21 := (R u85 Z1042 85)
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
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s19530 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z6182 u83 83),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1327,(R (R Z7517 u89 89) u118 118),Z1327,Z1327⟩,(R u77 Z2336 77),Z3756⟩,⟨⟨(R (R Z294 u66 66) u69 69),Z6626,(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,⟨(R u96 Z1600 96),(R (R Z7725 u89 89) u118 118),(R u96 Z1600 96),(R u96 Z1600 96)⟩,(R u113 (R u85 Z2720 85) 113),Z4942⟩,⟨⟨(R Z509 u66 66),(R Z6831 u89 89),(R Z509 u66 66),(R Z509 u66 66)⟩,(R (R Z1897 u33 33) u53 53),Z3094,Z5307⟩,⟨⟨(R u50 Z903 50),Z7092,(R u50 Z903 50),(R u50 Z903 50)⟩,(R Z2158 u34 34),Z3394,(R Z5703 u27 27)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z6374,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R (R (R Z1410 u75 75) u83 83) u89 89),Z7543,(R (R (R Z1410 u75 75) u83 83) u89 89),(R (R (R Z1410 u75 75) u83 83) u89 89)⟩,(R u112 Z2377 112),Z3861⟩,⟨⟨Z323,(R (R Z6662 u52 52) u116 116),Z323,Z323⟩,⟨(R u96 Z1647 96),(R (R Z7806 u52 52) u116 116),(R u96 Z1647 96),(R u96 Z1647 96)⟩,Z2834,Z4974⟩,⟨⟨(R Z612 u75 75),Z6884,(R Z612 u75 75),(R Z612 u75 75)⟩,(R Z1974 u118 118),Z3184,(R Z5362 u27 27)⟩,⟨⟨(R (R Z1038 u83 83) u116 116),(R (R Z7159 u52 52) u116 116),(R (R Z1038 u83 83) u116 116),(R (R Z1038 u83 83) u116 116)⟩,(R u11 Z2193 11),Z3465,Z5954⟩⟩,⟨⟨⟨Z153,(R Z6498 u89 89),Z153,Z153⟩,⟨(R u96 Z1457 96),Z7565,(R u96 Z1457 96),(R u96 Z1457 96)⟩,(R u112 Z2434 112),(R Z4772 u27 27)⟩,⟨⟨Z383,Z6717,Z383,Z383⟩,⟨(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114),(R Z7843 u118 118),(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114)⟩,(R Z2942 u89 89),Z5016⟩,⟨⟨(R u77 (R Z666 u69 69) 77),Z6955,(R u77 (R Z666 u69 69) 77),(R u77 (R Z666 u69 69) 77)⟩,Z2017,(R u48 (R u32 Z3274 32) 48),(R Z5529 u27 27)⟩,⟨⟨(R u85 Z1129 85),(R (R (R Z7221 u52 52) u83 83) u116 116),(R u85 Z1129 85),(R u85 Z1129 85)⟩,(R Z2240 u75 75),Z3561,Z6036⟩⟩,⟨⟨⟨(R Z193 u66 66),Z6576,(R Z193 u66 66),(R Z193 u66 66)⟩,⟨(R u32 Z1534 32),(R (R Z7625 u83 83) u118 118),(R u32 Z1534 32),(R u32 Z1534 32)⟩,(R u112 Z2484 112),Z4922⟩,⟨⟨Z472,Z6762,Z472,Z472⟩,(R Z1814 u97 97),Z2999,(R Z5132 u27 27)⟩,⟨⟨(R u77 Z764 77),Z7019,(R u77 Z764 77),(R u77 Z764 77)⟩,(R u112 Z2070 112),Z3328,(R Z5667 u27 27)⟩,⟨⟨(R u96 Z1236 96),(R (R Z7280 u52 52) u116 116),(R u96 Z1236 96),(R u96 Z1236 96)⟩,(R u112 Z2286 112),Z3660,Z6098⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z6206,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1348,(R Z7521 u89 89),Z1348,Z1348⟩,(R u77 Z2340 77),Z3823⟩,⟨⟨Z300,(R Z6634 u118 118),Z300,Z300⟩,⟨(R u96 Z1604 96),(R Z7777 u118 118),(R u96 Z1604 96),(R u96 Z1604 96)⟩,(R u50 Z2745 50),Z4946⟩,⟨⟨(R u11 Z516 11),(R Z6838 u89 89),(R u11 Z516 11),(R u11 Z516 11)⟩,(R (R Z1920 u69 69) u97 97),Z3108,(R Z5340 u27 27)⟩,⟨⟨(R (R (R Z934 u66 66) u81 81) u114 114),(R Z7121 u89 89),(R (R (R Z934 u66 66) u81 81) u114 114),(R (R (R Z934 u66 66) u81 81) u114 114)⟩,Z2168,Z3424,(R Z5707 u27 27)⟩⟩,⟨⟨⟨(R u11 (R u1 Z99 1) 11),(R Z6414 u83 83),(R u11 (R u1 Z99 1) 11),(R u11 (R u1 Z99 1) 11)⟩,⟨(R u32 Z1426 32),(R Z7547 u118 118),(R u32 Z1426 32),(R u32 Z1426 32)⟩,(R u112 Z2387 112),Z3869⟩,⟨⟨(R Z347 u69 69),(R (R Z6669 u52 52) u116 116),(R Z347 u69 69),(R Z347 u69 69)⟩,⟨(R u96 Z1651 96),(R (R Z7819 u52 52) u116 116),(R u96 Z1651 96),(R u96 Z1651 96)⟩,Z2838,Z4981⟩,⟨⟨Z617,(R Z6896 u118 118),Z617,Z617⟩,Z1990,(R Z3210 u118 118),Z5397⟩,⟨⟨(R u85 Z1070 85),(R Z7163 u118 118),(R u85 Z1070 85),(R u85 Z1070 85)⟩,(R u11 Z2205 11),Z3505,(R Z5978 u83 83)⟩⟩,⟨⟨⟨Z159,(R (R (R Z6510 u52 52) u89 89) u116 116),Z159,Z159⟩,⟨(R u85 (R u77 Z1500 77) 85),(R (R (R Z7599 u52 52) u83 83) u116 116),(R u85 (R u77 Z1500 77) 85),(R u85 (R u77 Z1500 77) 85)⟩,(R u48 Z2471 48),Z4793⟩,⟨⟨Z406,(R (R Z6725 u52 52) u116 116),Z406,Z406⟩,(R (R Z1789 u33 33) u51 51),(R u50 Z2961 50),Z5050⟩,⟨⟨Z671,(R Z6964 u83 83),Z671,Z671⟩,Z2021,(R u112 (R u96 Z3300 96) 112),Z5565⟩,⟨⟨(R u85 Z1177 85),(R (R (R Z7242 u52 52) u89 89) u116 116),(R u85 Z1177 85),(R u85 Z1177 85)⟩,(R u48 Z2248 48),Z3595,(R Z6058 u89 89)⟩⟩,⟨⟨⟨Z247,Z6590,Z247,Z247⟩,⟨(R u96 Z1548 96),(R Z7705 u89 89),(R u96 Z1548 96),(R u96 Z1548 96)⟩,(R u113 Z2512 113),Z4929⟩,⟨⟨Z478,Z6798,Z478,Z478⟩,(R (R Z1844 u34 34) u52 52),Z3041,Z5198⟩,⟨⟨(R Z775 u75 75),(R (R Z7025 u52 52) u116 116),(R Z775 u75 75),(R Z775 u75 75)⟩,Z2084,Z3337,(R Z5681 u27 27)⟩,⟨⟨(R u96 Z1244 96),(R Z7493 u83 83),(R u96 Z1244 96),(R u96 Z1244 96)⟩,Z2312,Z3668,(R Z6118 u83 83)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81) u97 97),Z6224,(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81) u97 97),(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81) u97 97)⟩,⟨Z1353,Z7535,Z1353,Z1353⟩,(R u48 Z2349 48),Z3829⟩,⟨⟨Z309,Z6646,Z309,Z309⟩,⟨(R u96 Z1608 96),(R (R Z7785 u52 52) u116 116),(R u96 Z1608 96),(R u96 Z1608 96)⟩,Z2795,Z4950⟩,⟨⟨(R u11 Z530 11),(R (R Z6863 u52 52) u116 116),(R u11 Z530 11),(R u11 Z530 11)⟩,Z1934,(R (R Z3131 u53 53) u57 57),Z5347⟩,⟨⟨(R (R (R Z962 u17 17) u27 27) u51 51),(R (R Z7139 u52 52) u116 116),(R (R (R Z962 u17 17) u27 27) u51 51),(R (R (R Z962 u17 17) u27 27) u51 51)⟩,Z2172,Z3433,Z5787⟩⟩,⟨⟨⟨(R u11 (R u1 Z103 1) 11),(R (R (R Z6428 u52 52) u83 83) u116 116),(R u11 (R u1 Z103 1) 11),(R u11 (R u1 Z103 1) 11)⟩,⟨(R u96 Z1440 96),(R (R (R Z7552 u52 52) u116 116) u118 118),(R u96 Z1440 96),(R u96 Z1440 96)⟩,(R u48 Z2402 48),Z3881⟩,⟨⟨Z353,(R Z6688 u118 118),Z353,Z353⟩,⟨(R u96 Z1655 96),(R (R (R Z7834 u52 52) u116 116) u118 118),(R u96 Z1655 96),(R u96 Z1655 96)⟩,(R Z2891 u116 116),(R Z4993 u27 27)⟩,⟨⟨(R u77 Z650 77),(R Z6906 u89 89),(R u77 Z650 77),(R u77 Z650 77)⟩,Z2004,Z3234,(R Z5448 u27 27)⟩,⟨⟨(R u85 (R (R Z1093 u69 69) u81 81) 85),Z7206,(R u85 (R (R Z1093 u69 69) u81 81) 85),(R u85 (R (R Z1093 u69 69) u81 81) 85)⟩,Z2223,Z3528,Z6002⟩⟩,⟨⟨⟨Z165,(R Z6524 u89 89),Z165,Z165⟩,⟨(R u85 (R u77 Z1512 77) 85),(R (R Z7613 u83 83) u118 118),(R u85 (R u77 Z1512 77) 85),(R u85 (R u77 Z1512 77) 85)⟩,(R u112 Z2475 112),(R Z4846 u27 27)⟩,⟨⟨(R u11 (R u1 Z420 1) 11),Z6740,(R u11 (R u1 Z420 1) 11),(R u11 (R u1 Z420 1) 11)⟩,Z1798,Z2984,Z5073⟩,⟨⟨(R u77 Z702 77),(R (R (R Z6986 u52 52) u89 89) u116 116),(R u77 Z702 77),(R u77 Z702 77)⟩,Z2027,Z3317,(R Z5597 u27 27)⟩,⟨⟨(R u85 Z1190 85),Z7262,(R u85 Z1190 85),(R u85 Z1190 85)⟩,(R u112 Z2269 112),Z3618,Z6076⟩⟩,⟨⟨⟨Z256,Z6602,Z256,Z256⟩,⟨(R u96 Z1558 96),(R (R Z7713 u89 89) u118 118),(R u96 Z1558 96),(R u96 Z1558 96)⟩,(R u50 (R u49 Z2529 49) 50),Z4933⟩,⟨⟨Z484,Z6803,Z484,Z484⟩,(R u98 Z1857 98),Z3048,(R Z5248 u27 27)⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R Z7042 u89 89),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,Z2110,Z3352,(R Z5693 u27 27)⟩,⟨⟨(R (R (R Z1280 u17 17) u27 27) u57 57),(R Z7497 u83 83),(R (R (R Z1280 u17 17) u27 27) u57 57),(R (R (R Z1280 u17 17) u27 27) u57 57)⟩,Z2327,Z3701,Z6142⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z6366,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1359,Z7539,Z1359,Z1359⟩,(R u48 Z2361 48),Z3856⟩,⟨⟨Z316,(R (R (R Z6654 u52 52) u116 116) u118 118),Z316,Z316⟩,⟨(R u96 Z1643 96),(R Z7798 u118 118),(R u96 Z1643 96),(R u96 Z1643 96)⟩,Z2823,Z4969⟩,⟨⟨Z565,(R (R Z6870 u52 52) u116 116),Z565,Z565⟩,(R u98 Z1957 98),Z3155,(R Z5356 u27 27)⟩,⟨⟨(R Z1015 u52 52),Z7150,(R Z1015 u52 52),(R Z1015 u52 52)⟩,(R u98 Z2180 98),Z3455,Z5828⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z6442 u83 83),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u96 Z1450 96),(R (R Z7556 u52 52) u116 116),(R u96 Z1450 96),(R u96 Z1450 96)⟩,(R u112 Z2429 112),Z4746⟩,⟨⟨Z377,Z6704,Z377,Z377⟩,⟨(R u98 Z1749 98),(R (R Z7839 u52 52) u116 116),(R u98 Z1749 98),(R u98 Z1749 98)⟩,(R u113 Z2927 113),(R Z4997 u27 27)⟩,⟨⟨(R u77 Z657 77),(R Z6948 u89 89),(R u77 Z657 77),(R u77 Z657 77)⟩,Z2010,Z3260,Z5467⟩,⟨⟨Z1121,Z7211,Z1121,Z1121⟩,Z2236,Z3555,Z6026⟩⟩,⟨⟨⟨(R Z188 u66 66),(R Z6532 u89 89),(R Z188 u66 66),(R Z188 u66 66)⟩,⟨(R u32 Z1530 32),(R (R (R Z7620 u52 52) u83 83) u116 116),(R u32 Z1530 32),(R u32 Z1530 32)⟩,(R u112 Z2480 112),(R Z4909 u27 27)⟩,⟨⟨(R u65 Z441 65),(R Z6751 u83 83),(R u65 Z441 65),(R u65 Z441 65)⟩,Z1808,(R Z2994 u114 114),Z5078⟩,⟨⟨Z724,Z7009,Z724,Z724⟩,(R u48 Z2050 48),Z3323,(R Z5659 u27 27)⟩,⟨⟨(R u32 Z1221 32),(R (R Z7272 u52 52) u116 116),(R u32 Z1221 32),(R u32 Z1221 32)⟩,(R u112 Z2279 112),Z3649,Z6086⟩⟩,⟨⟨⟨Z265,Z6616,Z265,Z265⟩,⟨(R u32 Z1576 32),(R (R (R Z7720 u52 52) u89 89) u116 116),(R u32 Z1576 32),(R u32 Z1576 32)⟩,(R u113 Z2615 113),Z4938⟩,⟨⟨Z501,(R (R (R Z6812 u52 52) u83 83) u116 116),Z501,Z501⟩,Z1886,Z3075,(R Z5253 u27 27)⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z7087,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,(R Z2134 u97 97),Z3385,(R Z5698 u27 27)⟩,⟨⟨Z1313,(R Z7513 u89 89),Z1313,Z1313⟩,Z2332,Z3708,Z6154⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z6190 u89 89),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1328,(R Z7518 u89 89),Z1328,Z1328⟩,(R u77 Z2337 77),Z3759⟩,⟨⟨(R (R Z295 u66 66) u69 69),Z6628,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨(R u96 Z1601 96),(R (R Z7770 u52 52) u116 116),(R u96 Z1601 96),(R u96 Z1601 96)⟩,(R u113 Z2724 113),Z4943⟩,⟨⟨(R Z510 u66 66),(R Z6832 u89 89),(R Z510 u66 66),(R Z510 u66 66)⟩,Z1899,(R Z3103 u116 116),Z5327⟩,⟨⟨Z920,Z7093,Z920,Z920⟩,(R Z2162 u34 34),Z3412,(R Z5704 u27 27)⟩⟩,⟨⟨⟨(R u11 (R u1 Z90 1) 11),(R (R Z6378 u52 52) u116 116),(R u11 (R u1 Z90 1) 11),(R u11 (R u1 Z90 1) 11)⟩,⟨(R (R Z1411 u75 75) u83 83),Z7544,(R (R Z1411 u75 75) u83 83),(R (R Z1411 u75 75) u83 83)⟩,(R u112 Z2378 112),Z3862⟩,⟨⟨Z343,(R (R Z6664 u52 52) u116 116),Z343,Z343⟩,⟨(R u96 Z1648 96),(R (R Z7807 u52 52) u116 116),(R u96 Z1648 96),(R u96 Z1648 96)⟩,Z2835,Z4976⟩,⟨⟨(R Z613 u75 75),Z6887,(R Z613 u75 75),(R Z613 u75 75)⟩,Z1977,Z3190,Z5375⟩,⟨⟨(R (R Z1039 u83 83) u116 116),(R (R Z7160 u52 52) u116 116),(R (R Z1039 u83 83) u116 116),(R (R Z1039 u83 83) u116 116)⟩,(R u11 Z2202 11),Z3500,Z5958⟩⟩,⟨⟨⟨Z154,(R Z6500 u89 89),Z154,Z154⟩,⟨(R u96 Z1458 96),Z7566,(R u96 Z1458 96),(R u96 Z1458 96)⟩,(R u112 Z2435 112),Z4775⟩,⟨⟨Z403,(R Z6718 u83 83),Z403,Z403⟩,⟨Z1765,(R Z7847 u118 118),Z1765,Z1765⟩,Z2946,Z5018⟩,⟨⟨(R u77 (R Z668 u69 69) 77),Z6956,(R u77 (R Z668 u69 69) 77),(R u77 (R Z668 u69 69) 77)⟩,Z2018,(R u48 (R u32 Z3280 32) 48),Z5560⟩,⟨⟨(R Z1147 u118 118),(R Z7239 u89 89),(R Z1147 u118 118),(R Z1147 u118 118)⟩,(R Z2241 u75 75),Z3564,Z6046⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R Z6578 u52 52) u116 116),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u32 Z1535 32),(R (R (R Z7699 u52 52) u89 89) u116 116),(R u32 Z1535 32),(R u32 Z1535 32)⟩,(R u112 Z2485 112),Z4923⟩,⟨⟨Z473,(R Z6793 u83 83),Z473,Z473⟩,(R Z1815 u97 97),Z3005,(R Z5133 u27 27)⟩,⟨⟨(R u77 Z765 77),(R (R (R Z7022 u52 52) u116 116) u118 118),(R u77 Z765 77),(R u77 Z765 77)⟩,(R u112 Z2071 112),Z3331,(R Z5671 u27 27)⟩,⟨⟨(R u96 Z1238 96),(R (R Z7281 u52 52) u116 116),(R u96 Z1238 96),(R u96 Z1238 96)⟩,(R u112 Z2287 112),Z3663,Z6100⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z6210 u52 52) u116 116),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1349,Z7531,Z1349,Z1349⟩,(R u77 Z2341 77),Z3824⟩,⟨⟨Z302,(R Z6636 u118 118),Z302,Z302⟩,⟨(R u96 Z1605 96),(R (R (R Z7782 u52 52) u116 116) u118 118),(R u96 Z1605 96),(R u96 Z1605 96)⟩,Z2748,Z4947⟩,⟨⟨(R u11 Z517 11),(R (R Z6857 u52 52) u116 116),(R u11 Z517 11),(R u11 Z517 11)⟩,(R (R Z1922 u69 69) u97 97),Z3109,Z5342⟩,⟨⟨(R (R Z957 u17 17) u27 27),(R (R (R Z7122 u52 52) u89 89) u116 116),(R (R Z957 u17 17) u27 27),(R (R Z957 u17 17) u27 27)⟩,Z2169,Z3427,Z5710⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z6418 u83 83),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u32 Z1430 32),Z7549,(R u32 Z1430 32),(R u32 Z1430 32)⟩,(R u112 Z2388 112),Z3874⟩,⟨⟨(R Z348 u69 69),(R (R Z6672 u52 52) u116 116),(R Z348 u69 69),(R Z348 u69 69)⟩,⟨(R u96 Z1652 96),(R (R Z7820 u52 52) u116 116),(R u96 Z1652 96),(R u96 Z1652 96)⟩,Z2839,Z4986⟩,⟨⟨(R u77 Z645 77),Z6898,(R u77 Z645 77),(R u77 Z645 77)⟩,Z1993,Z3211,Z5403⟩,⟨⟨(R u85 Z1077 85),(R Z7165 u118 118),(R u85 Z1077 85),(R u85 Z1077 85)⟩,(R u11 Z2208 11),Z3506,(R Z5986 u89 89)⟩⟩,⟨⟨⟨Z160,(R (R (R Z6512 u52 52) u89 89) u116 116),Z160,Z160⟩,⟨(R u85 (R u77 Z1506 77) 85),(R (R Z7600 u83 83) u118 118),(R u85 (R u77 Z1506 77) 85),(R u85 (R u77 Z1506 77) 85)⟩,(R u112 Z2472 112),(R Z4814 u27 27)⟩,⟨⟨(R u11 (R u1 Z408 1) 11),Z6731,(R u11 (R u1 Z408 1) 11),(R u11 (R u1 Z408 1) 11)⟩,(R (R Z1791 u33 33) u51 51),Z2962,Z5051⟩,⟨⟨(R Z692 u13 13),(R (R (R Z6965 u52 52) u83 83) u116 116),(R Z692 u13 13),(R Z692 u13 13)⟩,Z2022,(R u112 (R u96 Z3306 96) 112),Z5573⟩,⟨⟨(R u85 Z1178 85),(R (R Z7243 u89 89) u118 118),(R u85 Z1178 85),(R u85 Z1178 85)⟩,(R u48 Z2254 48),Z3613,Z6066⟩⟩,⟨⟨⟨Z249,Z6594,Z249,Z249⟩,⟨(R u96 Z1549 96),(R (R (R Z7706 u52 52) u89 89) u116 116),(R u96 Z1549 96),(R u96 Z1549 96)⟩,(R u113 Z2515 113),Z4930⟩,⟨⟨Z479,(R (R Z6800 u52 52) u116 116),Z479,Z479⟩,(R u98 Z1845 98),Z3042,(R Z5223 u27 27)⟩,⟨⟨(R u48 (R u32 Z787 32) 48),(R (R Z7026 u52 52) u116 116),(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,(R (R Z2107 u33 33) u57 57),Z3339,(R Z5683 u27 27)⟩,⟨⟨(R (R Z1275 u17 17) u27 27),(R Z7494 u83 83),(R (R Z1275 u17 17) u27 27),(R (R Z1275 u17 17) u27 27)⟩,(R Z2318 u13 13),Z3670,(R Z6126 u89 89)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z6230,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1354 u89 89),Z7536,(R Z1354 u89 89),(R Z1354 u89 89)⟩,(R u48 Z2352 48),Z3852⟩,⟨⟨Z310,Z6648,Z310,Z310⟩,⟨(R u32 Z1632 32),(R (R Z7786 u52 52) u116 116),(R u32 Z1632 32),(R u32 Z1632 32)⟩,Z2796,Z4951⟩,⟨⟨(R (R u11 Z533 11) u27 27),(R Z6864 u118 118),(R (R u11 Z533 11) u27 27),(R (R u11 Z533 11) u27 27)⟩,(R u98 Z1951 98),Z3152,Z5349⟩,⟨⟨Z989,(R Z7140 u118 118),Z989,Z989⟩,(R u98 Z2176 98),Z3451,Z5824⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z6432 u83 83) u118 118),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u96 Z1444 96),(R (R Z7553 u52 52) u116 116),(R u96 Z1444 96),(R u96 Z1444 96)⟩,(R u48 Z2407 48),Z3884⟩,⟨⟨Z354,Z6694,Z354,Z354⟩,⟨(R u96 Z1656 96),(R (R (R Z7835 u52 52) u116 116) u118 118),(R u96 Z1656 96),(R u96 Z1656 96)⟩,(R (R Z2892 u116 116) u118 118),(R Z4994 u27 27)⟩,⟨⟨(R u77 Z651 77),Z6910,(R u77 Z651 77),(R u77 Z651 77)⟩,Z2006,Z3235,(R Z5453 u27 27)⟩,⟨⟨(R u85 (R (R Z1094 u69 69) u81 81) 85),Z7207,(R u85 (R (R Z1094 u69 69) u81 81) 85),(R u85 (R (R Z1094 u69 69) u81 81) 85)⟩,Z2226,Z3530,(R (R Z6006 u52 52) u116 116)⟩⟩,⟨⟨⟨Z176,(R Z6526 u89 89),Z176,Z176⟩,⟨(R u32 Z1520 32),(R Z7614 u83 83),(R u32 Z1520 32),(R u32 Z1520 32)⟩,(R u112 Z2476 112),(R Z4848 u27 27)⟩,⟨⟨(R u11 (R u1 Z421 1) 11),(R (R Z6742 u52 52) u116 116),(R u11 (R u1 Z421 1) 11),(R u11 (R u1 Z421 1) 11)⟩,Z1799,Z2985,Z5074⟩,⟨⟨(R u77 Z704 77),(R (R Z6987 u89 89) u118 118),(R u77 Z704 77),(R u77 Z704 77)⟩,Z2028,Z3319,Z5645⟩,⟨⟨(R Z1199 u83 83),(R (R Z7266 u52 52) u116 116),(R Z1199 u83 83),(R Z1199 u83 83)⟩,(R u112 Z2273 112),Z3644,(R (R Z6078 u52 52) u116 116)⟩⟩,⟨⟨⟨Z258,(R (R Z6606 u52 52) u116 116),Z258,Z258⟩,⟨(R u96 Z1559 96),(R Z7716 u89 89),(R u96 Z1559 96),(R u96 Z1559 96)⟩,(R u50 (R u49 Z2531 49) 50),Z4934⟩,⟨⟨Z489,Z6804,Z489,Z489⟩,(R u98 Z1859 98),Z3049,(R Z5249 u27 27)⟩,⟨⟨(R u112 (R u96 Z813 96) 112),(R (R Z7047 u52 52) u116 116),(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,(R Z2130 u97 97),Z3357,(R Z5694 u27 27)⟩,⟨⟨Z1307,(R Z7498 u83 83),Z1307,Z1307⟩,(R u77 Z2328 77),Z3703,(R (R Z6146 u52 52) u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z6369,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R (R Z1407 u75 75) u83 83) u89 89),(R (R Z7540 u52 52) u116 116),(R (R (R Z1407 u75 75) u83 83) u89 89),(R (R (R Z1407 u75 75) u83 83) u89 89)⟩,(R u48 Z2364 48),Z3857⟩,⟨⟨Z318,(R (R (R Z6656 u52 52) u116 116) u118 118),Z318,Z318⟩,⟨(R u96 Z1644 96),(R (R (R Z7803 u52 52) u116 116) u118 118),(R u96 Z1644 96),(R u96 Z1644 96)⟩,Z2831,Z4971⟩,⟨⟨(R u11 Z567 11),(R (R Z6871 u52 52) u116 116),(R u11 Z567 11),(R u11 Z567 11)⟩,Z1959,Z3156,(R Z5357 u27 27)⟩,⟨⟨Z1027,(R (R Z7152 u52 52) u116 116),Z1027,Z1027⟩,(R u98 Z2182 98),Z3456,Z5831⟩⟩,⟨⟨⟨(R (R Z139 u75 75) u83 83),(R Z6444 u83 83),(R (R Z139 u75 75) u83 83),(R (R Z139 u75 75) u83 83)⟩,⟨(R u96 Z1451 96),(R Z7560 u118 118),(R u96 Z1451 96),(R u96 Z1451 96)⟩,(R u112 Z2430 112),Z4751⟩,⟨⟨Z379,Z6712,Z379,Z379⟩,⟨(R (R u98 (R Z1759 u97 97) 98) u114 114),(R (R Z7840 u52 52) u116 116),(R (R u98 (R Z1759 u97 97) 98) u114 114),(R (R u98 (R Z1759 u97 97) 98) u114 114)⟩,(R u113 Z2930 113),(R Z4998 u27 27)⟩,⟨⟨(R u77 Z660 77),Z6950,(R u77 Z660 77),(R u77 Z660 77)⟩,Z2014,Z3261,Z5470⟩,⟨⟨(R u85 Z1122 85),Z7213,(R u85 Z1122 85),(R u85 Z1122 85)⟩,(R Z2237 u75 75),Z3557,Z6028⟩⟩,⟨⟨⟨(R Z189 u66 66),Z6570,(R Z189 u66 66),(R Z189 u66 66)⟩,⟨(R u32 Z1531 32),(R (R (R Z7621 u52 52) u83 83) u116 116),(R u32 Z1531 32),(R u32 Z1531 32)⟩,(R u112 Z2481 112),Z4911⟩,⟨⟨(R u77 (R u65 Z450 65) 77),(R Z6753 u89 89),(R u77 (R u65 Z450 65) 77),(R u77 (R u65 Z450 65) 77)⟩,Z1811,(R Z2996 u114 114),Z5080⟩,⟨⟨(R u11 Z741 11),(R (R Z7010 u52 52) u116 116),(R u11 Z741 11),(R u11 Z741 11)⟩,(R u112 Z2058 112),Z3325,(R Z5661 u27 27)⟩,⟨⟨(R u96 Z1229 96),Z7276,(R u96 Z1229 96),(R u96 Z1229 96)⟩,(R u112 Z2280 112),Z3651,Z6090⟩⟩,⟨⟨⟨Z270,Z6618,Z270,Z270⟩,⟨(R u32 Z1581 32),(R (R (R Z7721 u52 52) u89 89) u116 116),(R u32 Z1581 32),(R u32 Z1581 32)⟩,(R (R Z2626 u83 83) u116 116),Z4939⟩,⟨⟨Z504,(R (R Z6813 u83 83) u118 118),Z504,Z504⟩,(R (R Z1892 u33 33) u53 53),(R Z3078 u52 52),(R Z5254 u27 27)⟩,⟨⟨Z883,Z7088,Z883,Z883⟩,(R Z2135 u97 97),Z3388,(R Z5699 u27 27)⟩,⟨⟨Z1315,(R Z7514 u89 89),Z1315,Z1315⟩,Z2333,Z3710,Z6166⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z6198,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1333,(R Z7519 u89 89),Z1333,Z1333⟩,Z2338,Z3763⟩,⟨⟨(R (R Z296 u66 66) u69 69),(R (R Z6630 u52 52) u116 116),(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,⟨(R u96 Z1602 96),(R Z7771 u118 118),(R u96 Z1602 96),(R u96 Z1602 96)⟩,(R u113 (R u85 Z2725 85) 113),Z4944⟩,⟨⟨(R Z511 u66 66),(R (R (R Z6833 u52 52) u89 89) u116 116),(R Z511 u66 66),(R Z511 u66 66)⟩,Z1911,(R Z3104 u116 116),(R Z5328 u27 27)⟩,⟨⟨(R (R (R Z932 u66 66) u81 81) u114 114),Z7094,(R (R (R Z932 u66 66) u81 81) u114 114),(R (R (R Z932 u66 66) u81 81) u114 114)⟩,(R u98 Z2164 98),Z3413,(R Z5705 u27 27)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z6392,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R (R Z1412 u75 75) u83 83) u89 89),Z7545,(R (R (R Z1412 u75 75) u83 83) u89 89),(R (R (R Z1412 u75 75) u83 83) u89 89)⟩,(R u112 Z2385 112),Z3866⟩,⟨⟨Z344,(R (R Z6666 u52 52) u116 116),Z344,Z344⟩,⟨(R u96 Z1649 96),(R Z7809 u118 118),(R u96 Z1649 96),(R u96 Z1649 96)⟩,Z2836,Z4977⟩,⟨⟨(R Z614 u75 75),(R Z6890 u89 89),(R Z614 u75 75),(R Z614 u75 75)⟩,Z1983,Z3207,Z5379⟩,⟨⟨(R (R Z1040 u83 83) u116 116),(R (R Z7161 u52 52) u116 116),(R (R Z1040 u83 83) u116 116),(R (R Z1040 u83 83) u116 116)⟩,Z2203,Z3501,Z5962⟩⟩,⟨⟨⟨Z155,(R Z6502 u89 89),Z155,Z155⟩,⟨Z1466,(R (R (R (R Z7582 u52 52) u83 83) u89 89) u116 116),Z1466,Z1466⟩,(R u112 Z2436 112),Z4776⟩,⟨⟨Z404,(R Z6720 u89 89),Z404,Z404⟩,⟨(R (R Z1786 u33 33) u51 51),(R Z7848 u118 118),(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,Z2958,Z5031⟩,⟨⟨(R u77 (R Z669 u69 69) 77),Z6957,(R u77 (R Z669 u69 69) 77),(R u77 (R Z669 u69 69) 77)⟩,Z2019,(R u48 (R u32 Z3283 32) 48),Z5561⟩,⟨⟨Z1148,(R Z7240 u89 89),Z1148,Z1148⟩,Z2242,Z3566,Z6048⟩⟩,⟨⟨⟨(R u1 Z201 1),(R (R Z6580 u52 52) u116 116),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u96 Z1546 96),(R (R Z7700 u89 89) u118 118),(R u96 Z1546 96),(R u96 Z1546 96)⟩,(R u112 Z2487 112),(R Z4925 u27 27)⟩,⟨⟨Z474,(R Z6795 u89 89),Z474,Z474⟩,(R Z1817 u97 97),(R (R (R Z3023 u27 27) u51 51) u57 57),(R Z5137 u27 27)⟩,⟨⟨(R u77 Z766 77),(R (R Z7023 u52 52) u116 116),(R u77 Z766 77),(R u77 Z766 77)⟩,(R u112 Z2074 112),Z3333,(R Z5674 u27 27)⟩,⟨⟨(R u96 Z1241 96),(R (R Z7490 u83 83) u89 89),(R u96 Z1241 96),(R u96 Z1241 96)⟩,Z2295,Z3665,Z6102⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),(R (R Z6212 u52 52) u116 116),(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨Z1350,Z7532,Z1350,Z1350⟩,Z2342,Z3827⟩,⟨⟨Z303,Z6640,Z303,Z303⟩,⟨(R u96 Z1606 96),(R (R Z7783 u52 52) u116 116),(R u96 Z1606 96),(R u96 Z1606 96)⟩,Z2749,Z4948⟩,⟨⟨(R u11 Z519 11),(R Z6858 u118 118),(R u11 Z519 11),(R u11 Z519 11)⟩,(R (R Z1923 u69 69) u97 97),Z3121,Z5344⟩,⟨⟨(R (R Z959 u17 17) u51 51),(R (R Z7123 u89 89) u118 118),(R (R Z959 u17 17) u51 51),(R (R Z959 u17 17) u51 51)⟩,(R u98 Z2170 98),Z3428,Z5711⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z6422 u83 83),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u32 Z1431 32),Z7550,(R u32 Z1431 32),(R u32 Z1431 32)⟩,(R u112 Z2389 112),Z3875⟩,⟨⟨(R Z350 u69 69),(R Z6674 u118 118),(R Z350 u69 69),(R Z350 u69 69)⟩,⟨(R u96 Z1653 96),(R (R Z7821 u52 52) u116 116),(R u96 Z1653 96),(R u96 Z1653 96)⟩,(R Z2865 u52 52),(R Z4991 u27 27)⟩,⟨⟨(R u77 Z647 77),Z6903,(R u77 Z647 77),(R u77 Z647 77)⟩,Z1994,Z3222,Z5405⟩,⟨⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),(R Z7202 u83 83),(R u85 (R (R Z1089 u69 69) u81 81) 85),(R u85 (R (R Z1089 u69 69) u81 81) 85)⟩,(R u11 Z2209 11),Z3512,Z5994⟩⟩,⟨⟨⟨Z161,(R (R Z6516 u89 89) u118 118),Z161,Z161⟩,⟨(R u85 Z1507 85),(R (R (R Z7606 u52 52) u83 83) u116 116),(R u85 Z1507 85),(R u85 Z1507 85)⟩,(R u112 Z2473 112),(R Z4839 u27 27)⟩,⟨⟨(R u1 Z414 1),Z6734,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1796,(R u50 Z2964 50),Z5054⟩,⟨⟨(R Z693 u13 13),(R Z6967 u83 83),(R Z693 u13 13),(R Z693 u13 13)⟩,Z2024,(R u112 (R u96 Z3309 96) 112),Z5576⟩,⟨⟨(R u85 Z1188 85),(R Z7244 u89 89),(R u85 Z1188 85),(R u85 Z1188 85)⟩,(R u48 Z2255 48),Z3614,Z6070⟩⟩,⟨⟨⟨Z250,Z6596,Z250,Z250⟩,⟨(R u96 Z1556 96),(R (R Z7707 u89 89) u118 118),(R u96 Z1556 96),(R u96 Z1556 96)⟩,(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114),Z4931⟩,⟨⟨Z480,(R Z6801 u118 118),Z480,Z480⟩,(R u98 Z1846 98),Z3046,Z5225⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R Z7027 u118 118),(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,(R (R Z2108 u33 33) u57 57),Z3341,(R Z5684 u27 27)⟩,⟨⟨(R (R (R Z1278 u17 17) u27 27) u57 57),(R (R (R Z7495 u52 52) u83 83) u116 116),(R (R (R Z1278 u17 17) u27 27) u57 57),(R (R (R Z1278 u17 17) u27 27) u57 57)⟩,(R Z2319 u13 13),Z3697,Z6134⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z6232,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1355 u89 89),Z7537,(R Z1355 u89 89),(R Z1355 u89 89)⟩,(R u48 Z2359 48),Z3854⟩,⟨⟨Z314,Z6650,Z314,Z314⟩,⟨(R u32 Z1633 32),(R Z7788 u118 118),(R u32 Z1633 32),(R u32 Z1633 32)⟩,Z2807,Z4961⟩,⟨⟨(R (R u11 Z536 11) u27 27),Z6866,(R (R u11 Z536 11) u27 27),(R (R u11 Z536 11) u27 27)⟩,Z1954,Z3153,(R Z5353 u27 27)⟩,⟨⟨Z990,Z7145,Z990,Z990⟩,(R u98 Z2177 98),Z3452,Z5826⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z6434 u83 83),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u96 Z1445 96),(R (R Z7554 u52 52) u116 116),(R u96 Z1445 96),(R u96 Z1445 96)⟩,(R u48 Z2411 48),Z4735⟩,⟨⟨Z359,Z6696,Z359,Z359⟩,⟨(R u96 Z1657 96),(R (R (R Z7836 u52 52) u116 116) u118 118),(R u96 Z1657 96),(R u96 Z1657 96)⟩,(R u113 Z2921 113),(R Z4995 u27 27)⟩,⟨⟨(R u77 Z654 77),(R (R Z6911 u52 52) u116 116),(R u77 Z654 77),(R u77 Z654 77)⟩,Z2007,Z3236,Z5454⟩,⟨⟨Z1095,Z7208,Z1095,Z1095⟩,Z2229,Z3531,(R (R Z6008 u52 52) u116 116)⟩⟩,⟨⟨⟨Z186,(R Z6528 u89 89),Z186,Z186⟩,⟨(R u32 Z1522 32),(R (R (R (R Z7618 u52 52) u83 83) u116 116) u118 118),(R u32 Z1522 32),(R u32 Z1522 32)⟩,(R u112 Z2477 112),Z4905⟩,⟨⟨(R u1 Z426 1),(R Z6743 u118 118),(R u1 Z426 1),(R u1 Z426 1)⟩,Z1800,Z2988,Z5075⟩,⟨⟨(R u77 Z706 77),(R (R Z7003 u52 52) u116 116),(R u77 Z706 77),(R u77 Z706 77)⟩,(R u48 Z2047 48),Z3320,(R Z5657 u27 27)⟩,⟨⟨(R u32 Z1216 32),(R Z7267 u118 118),(R u32 Z1216 32),(R u32 Z1216 32)⟩,(R u112 Z2274 112),Z3645,(R Z6082 u118 118)⟩⟩,⟨⟨⟨Z260,(R (R Z6608 u52 52) u116 116),Z260,Z260⟩,⟨(R u96 Z1560 96),(R (R (R (R Z7718 u52 52) u89 89) u116 116) u118 118),(R u96 Z1560 96),(R u96 Z1560 96)⟩,(R u113 Z2612 113),Z4935⟩,⟨⟨Z492,Z6805,Z492,Z492⟩,(R Z1869 u116 116),Z3050,(R Z5250 u27 27)⟩,⟨⟨(R u112 (R u96 Z819 96) 112),(R Z7082 u83 83),(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,(R Z2131 u97 97),Z3375,(R Z5696 u27 27)⟩,⟨⟨Z1309,(R Z7499 u83 83),Z1309,Z1309⟩,Z2329,Z3704,(R (R Z6148 u52 52) u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z6370,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z1408 u83 83) u89 89),(R Z7541 u118 118),(R (R Z1408 u83 83) u89 89),(R (R Z1408 u83 83) u89 89)⟩,(R u112 Z2375 112),Z3859⟩,⟨⟨Z320,(R (R Z6658 u52 52) u116 116),Z320,Z320⟩,⟨(R u96 Z1645 96),(R (R Z7804 u52 52) u116 116),(R u96 Z1645 96),(R u96 Z1645 96)⟩,Z2832,Z4972⟩,⟨⟨Z591,(R (R Z6872 u52 52) u116 116),Z591,Z591⟩,(R u98 Z1963 98),Z3157,(R Z5358 u27 27)⟩,⟨⟨Z1029,(R Z7153 u118 118),Z1029,Z1029⟩,Z2185,Z3460,Z5857⟩⟩,⟨⟨⟨Z141,(R Z6446 u83 83),Z141,Z141⟩,⟨(R u96 Z1452 96),Z7562,(R u96 Z1452 96),(R u96 Z1452 96)⟩,(R u112 Z2431 112),(R Z4756 u27 27)⟩,⟨⟨Z380,Z6713,Z380,Z380⟩,⟨(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114),(R (R Z7841 u52 52) u116 116),(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114)⟩,(R u113 Z2933 113),(R Z4999 u27 27)⟩,⟨⟨(R u77 Z663 77),(R (R Z6953 u52 52) u116 116),(R u77 Z663 77),(R u77 Z663 77)⟩,Z2015,Z3262,(R Z5524 u27 27)⟩,⟨⟨(R u85 Z1126 85),Z7214,(R u85 Z1126 85),(R u85 Z1126 85)⟩,(R Z2238 u75 75),Z3559,Z6030⟩⟩,⟨⟨⟨(R Z190 u66 66),Z6572,(R Z190 u66 66),(R Z190 u66 66)⟩,⟨(R u32 Z1532 32),(R (R (R Z7622 u52 52) u83 83) u116 116),(R u32 Z1532 32),(R u32 Z1532 32)⟩,(R u112 Z2482 112),Z4916⟩,⟨⟨Z459,(R (R Z6758 u52 52) u116 116),Z459,Z459⟩,(R Z1812 u97 97),(R Z2997 u114 114),(R Z5090 u27 27)⟩,⟨⟨(R u11 Z742 11),(R (R Z7016 u52 52) u116 116),(R u11 Z742 11),(R u11 Z742 11)⟩,(R u112 Z2061 112),Z3326,(R Z5665 u27 27)⟩,⟨⟨(R u96 Z1232 96),(R (R (R Z7278 u52 52) u116 116) u118 118),(R u96 Z1232 96),(R u96 Z1232 96)⟩,(R u112 Z2281 112),Z3654,Z6092⟩⟩,⟨⟨⟨Z289,Z6622,Z289,Z289⟩,⟨(R u32 Z1582 32),(R (R (R Z7722 u52 52) u89 89) u116 116),(R u32 Z1582 32),(R u32 Z1582 32)⟩,(R u113 Z2718 113),(R Z4940 u27 27)⟩,⟨⟨(R Z506 u66 66),(R Z6814 u83 83),(R Z506 u66 66),(R Z506 u66 66)⟩,(R (R Z1894 u33 33) u53 53),Z3081,(R Z5255 u27 27)⟩,⟨⟨(R u50 Z898 50),(R (R Z7089 u52 52) u116 116),(R u50 Z898 50),(R u50 Z898 50)⟩,Z2136,Z3392,(R Z5700 u27 27)⟩,⟨⟨Z1316,(R Z7515 u89 89),Z1316,Z1316⟩,(R u77 Z2334 77),Z3733,Z6178⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z6202,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1347,(R Z7520 u89 89),Z1347,Z1347⟩,(R u77 Z2339 77),Z3821⟩,⟨⟨(R (R Z298 u66 66) u69 69),(R (R Z6632 u52 52) u116 116),(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨(R u96 Z1603 96),(R (R Z7776 u52 52) u116 116),(R u96 Z1603 96),(R u96 Z1603 96)⟩,(R u113 (R u85 Z2726 85) 113),Z4945⟩,⟨⟨(R u11 Z513 11),(R (R Z6834 u89 89) u118 118),(R u11 Z513 11),(R u11 Z513 11)⟩,(R (R Z1919 u69 69) u97 97),Z3105,Z5330⟩,⟨⟨(R (R (R Z933 u66 66) u81 81) u114 114),(R (R (R Z7101 u52 52) u83 83) u116 116),(R (R (R Z933 u66 66) u81 81) u114 114),(R (R (R Z933 u66 66) u81 81) u114 114)⟩,(R u98 Z2167 98),Z3417,(R Z5706 u27 27)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z6406 u83 83) u89 89),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1413,(R (R Z7546 u52 52) u116 116),Z1413,Z1413⟩,(R u112 Z2386 112),Z3868⟩,⟨⟨Z346,(R (R Z6668 u52 52) u116 116),Z346,Z346⟩,⟨(R u96 Z1650 96),(R (R (R Z7818 u52 52) u116 116) u118 118),(R u96 Z1650 96),(R u96 Z1650 96)⟩,Z2837,(R Z4979 u27 27)⟩,⟨⟨(R Z616 u75 75),(R (R Z6895 u52 52) u116 116),(R Z616 u75 75),(R Z616 u75 75)⟩,Z1989,(R Z3208 u118 118),Z5394⟩,⟨⟨(R Z1041 u116 116),(R (R Z7162 u52 52) u116 116),(R Z1041 u116 116),(R Z1041 u116 116)⟩,(R u11 Z2204 11),Z3503,Z5974⟩⟩,⟨⟨⟨Z158,(R Z6506 u89 89),Z158,Z158⟩,⟨(R (R Z1490 u13 13) u21 21),(R (R (R Z7583 u83 83) u89 89) u118 118),(R (R Z1490 u13 13) u21 21),(R (R Z1490 u13 13) u21 21)⟩,(R u112 Z2437 112),(R Z4787 u27 27)⟩,⟨⟨Z405,Z6723,Z405,Z405⟩,(R (R Z1788 u33 33) u51 51),Z2959,Z5047⟩,⟨⟨(R u77 (R Z670 u69 69) 77),Z6958,(R u77 (R Z670 u69 69) 77),(R u77 (R Z670 u69 69) 77)⟩,Z2020,(R u48 (R u32 Z3284 32) 48),Z5564⟩,⟨⟨Z1167,(R Z7241 u89 89),Z1167,Z1167⟩,(R u48 Z2243 48),Z3591,(R Z6050 u83 83)⟩⟩,⟨⟨⟨(R u1 Z207 1),Z6588,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u96 Z1547 96),(R Z7702 u89 89),(R u96 Z1547 96),(R u96 Z1547 96)⟩,(R u113 Z2511 113),Z4927⟩,⟨⟨Z475,Z6797,Z475,Z475⟩,Z1818,(R (R (R Z3025 u27 27) u51 51) u57 57),(R Z5196 u27 27)⟩,⟨⟨Z770,(R (R Z7024 u52 52) u116 116),Z770,Z770⟩,Z2083,Z3335,(R Z5679 u27 27)⟩,⟨⟨(R u96 Z1242 96),(R Z7492 u83 83),(R u96 Z1242 96),(R u96 Z1242 96)⟩,Z2306,Z3666,Z6114⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z6214 u118 118),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1351,(R (R Z7533 u52 52) u116 116),Z1351,Z1351⟩,Z2348,Z3828⟩,⟨⟨Z308,Z6642,Z308,Z308⟩,⟨(R u96 Z1607 96),(R (R Z7784 u52 52) u116 116),(R u96 Z1607 96),(R u96 Z1607 96)⟩,Z2787,Z4949⟩,⟨⟨(R u11 Z521 11),Z6861,(R u11 Z521 11),(R u11 Z521 11)⟩,Z1924,(R (R Z3130 u53 53) u57 57),Z5346⟩,⟨⟨(R (R (R Z960 u17 17) u27 27) u51 51),Z7137,(R (R (R Z960 u17 17) u27 27) u51 51),(R (R (R Z960 u17 17) u27 27) u51 51)⟩,(R u98 Z2171 98),Z3430,Z5714⟩⟩,⟨⟨⟨(R u11 (R u1 Z102 1) 11),(R (R (R Z6426 u52 52) u83 83) u116 116),(R u11 (R u1 Z102 1) 11),(R u11 (R u1 Z102 1) 11)⟩,⟨(R u32 Z1432 32),Z7551,(R u32 Z1432 32),(R u32 Z1432 32)⟩,Z2401,Z3880⟩,⟨⟨(R Z352 u69 69),(R Z6680 u118 118),(R Z352 u69 69),(R Z352 u69 69)⟩,⟨(R u96 Z1654 96),(R (R (R Z7833 u52 52) u116 116) u118 118),(R u96 Z1654 96),(R u96 Z1654 96)⟩,(R Z2866 u52 52),(R Z4992 u27 27)⟩,⟨⟨(R u77 Z648 77),(R Z6904 u83 83),(R u77 Z648 77),(R u77 Z648 77)⟩,Z1996,Z3228,Z5416⟩,⟨⟨(R u85 (R (R Z1091 u69 69) u81 81) 85),(R Z7204 u89 89),(R u85 (R (R Z1091 u69 69) u81 81) 85),(R u85 (R (R Z1091 u69 69) u81 81) 85)⟩,Z2217,Z3515,Z5998⟩⟩,⟨⟨⟨Z162,(R Z6520 u89 89),Z162,Z162⟩,⟨(R u77 Z1508 77),(R (R (R Z7612 u52 52) u83 83) u116 116),(R u77 Z1508 77),(R u77 Z1508 77)⟩,(R u112 Z2474 112),(R Z4843 u27 27)⟩,⟨⟨(R u1 Z415 1),(R Z6735 u83 83),(R u1 Z415 1),(R u1 Z415 1)⟩,Z1797,(R u50 Z2966 50),(R Z5061 u27 27)⟩,⟨⟨(R Z695 u13 13),(R Z6983 u89 89),(R Z695 u13 13),(R Z695 u13 13)⟩,Z2025,(R u112 (R u96 Z3310 96) 112),(R Z5592 u27 27)⟩,⟨⟨(R u85 Z1189 85),(R (R Z7259 u52 52) u116 116),(R u85 Z1189 85),(R u85 Z1189 85)⟩,(R u48 Z2259 48),Z3615,Z6074⟩⟩,⟨⟨⟨Z255,Z6600,Z255,Z255⟩,⟨(R u96 Z1557 96),(R (R (R Z7712 u52 52) u89 89) u116 116),(R u96 Z1557 96),(R u96 Z1557 96)⟩,(R u50 (R u49 Z2527 49) 50),Z4932⟩,⟨⟨Z483,Z6802,Z483,Z483⟩,(R u98 Z1848 98),Z3047,(R Z5235 u27 27)⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z7039,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,(R (R Z2109 u33 33) u57 57),Z3351,(R Z5692 u27 27)⟩,⟨⟨(R (R Z1279 u17 17) u57 57),(R (R Z7496 u83 83) u118 118),(R (R Z1279 u17 17) u57 57),(R (R Z1279 u17 17) u57 57)⟩,Z2326,Z3699,Z6138⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z6350 u83 83),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1356 u89 89),Z7538,(R Z1356 u89 89),(R Z1356 u89 89)⟩,(R u48 Z2360 48),Z3855⟩,⟨⟨Z315,Z6652,Z315,Z315⟩,⟨(R u32 Z1642 32),(R (R Z7797 u52 52) u116 116),(R u32 Z1642 32),(R u32 Z1642 32)⟩,(R (R Z2813 u51 51) u53 53),(R Z4967 u27 27)⟩,⟨⟨(R (R u11 Z538 11) u27 27),(R (R (R Z6869 u52 52) u116 116) u118 118),(R (R u11 Z538 11) u27 27),(R (R u11 Z538 11) u27 27)⟩,(R u98 Z1955 98),Z3154,(R Z5355 u27 27)⟩,⟨⟨Z992,(R (R Z7146 u52 52) u116 116),Z992,Z992⟩,(R u98 Z2179 98),Z3454,Z5827⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z6438 u83 83),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u96 Z1446 96),(R (R Z7555 u52 52) u116 116),(R u96 Z1446 96),(R u96 Z1446 96)⟩,(R u112 Z2428 112),(R Z4739 u27 27)⟩,⟨⟨Z360,Z6700,Z360,Z360⟩,⟨(R u96 Z1658 96),(R (R Z7837 u52 52) u116 116),(R u96 Z1658 96),(R u96 Z1658 96)⟩,(R u113 Z2924 113),(R Z4996 u27 27)⟩,⟨⟨(R u77 Z656 77),Z6915,(R u77 Z656 77),(R u77 Z656 77)⟩,Z2009,Z3259,Z5466⟩,⟨⟨(R Z1116 u21 21),(R (R Z7209 u52 52) u116 116),(R Z1116 u21 21),(R Z1116 u21 21)⟩,Z2232,Z3553,Z6014⟩⟩,⟨⟨⟨Z187,(R Z6530 u89 89),Z187,Z187⟩,⟨(R u32 Z1523 32),(R (R (R Z7619 u52 52) u83 83) u116 116),(R u32 Z1523 32),(R u32 Z1523 32)⟩,(R u112 Z2479 112),Z4906⟩,⟨⟨(R u77 (R u65 Z437 65) 77),Z6750,(R u77 (R u65 Z437 65) 77),(R u77 (R u65 Z437 65) 77)⟩,Z1801,(R Z2993 u114 114),(R Z5076 u27 27)⟩,⟨⟨Z723,(R Z7004 u118 118),Z723,Z723⟩,(R u48 Z2048 48),Z3321,(R Z5658 u27 27)⟩,⟨⟨(R u32 Z1219 32),Z7270,(R u32 Z1219 32),(R u32 Z1219 32)⟩,(R u112 Z2275 112),Z3647,(R Z6084 u118 118)⟩⟩,⟨⟨⟨Z261,(R Z6610 u118 118),Z261,Z261⟩,⟨(R u32 Z1575 32),(R (R (R Z7719 u52 52) u89 89) u116 116),(R u32 Z1575 32),(R u32 Z1575 32)⟩,(R u113 Z2613 113),Z4937⟩,⟨⟨Z498,(R Z6811 u83 83),Z498,Z498⟩,Z1871,Z3051,(R Z5252 u27 27)⟩,⟨⟨(R u112 (R u96 Z822 96) 112),(R Z7084 u89 89),(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,(R Z2133 u97 97),Z3384,(R Z5697 u27 27)⟩,⟨⟨Z1312,(R Z7500 u83 83),Z1312,Z1312⟩,(R u77 Z2330 77),Z3706,(R Z6150 u118 118)⟩⟩⟩,⟨⟨⟨⟨Z88,Z6371,Z88,Z88⟩,⟨(R (R Z1409 u75 75) u89 89),Z7542,(R (R Z1409 u75 75) u89 89),(R (R Z1409 u75 75) u89 89)⟩,(R u112 Z2376 112),Z3860⟩,⟨⟨Z322,(R (R Z6660 u52 52) u116 116),Z322,Z322⟩,⟨(R u96 Z1646 96),(R (R Z7805 u52 52) u116 116),(R u96 Z1646 96),(R u96 Z1646 96)⟩,Z2833,Z4973⟩,⟨⟨Z607,(R (R Z6873 u52 52) u116 116),Z607,Z607⟩,(R u98 Z1968 98),Z3163,(R Z5360 u27 27)⟩,⟨⟨(R (R Z1037 u83 83) u116 116),(R (R (R Z7158 u52 52) u116 116) u118 118),(R (R Z1037 u83 83) u116 116),(R (R Z1037 u83 83) u116 116)⟩,Z2189,Z3462,Z5918⟩⟩,⟨⟨⟨Z152,(R Z6448 u83 83),Z152,Z152⟩,⟨(R u96 Z1456 96),Z7563,(R u96 Z1456 96),(R u96 Z1456 96)⟩,(R u112 Z2432 112),Z4769⟩,⟨⟨Z382,Z6714,Z382,Z382⟩,⟨(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114),(R (R Z7842 u52 52) u116 116),(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114)⟩,(R u113 Z2936 113),(R Z5001 u27 27)⟩,⟨⟨(R u77 (R Z665 u69 69) 77),(R Z6954 u118 118),(R u77 (R Z665 u69 69) 77),(R u77 (R Z665 u69 69) 77)⟩,Z2016,Z3264,(R Z5526 u27 27)⟩,⟨⟨(R u85 Z1127 85),(R (R Z7216 u83 83) u89 89),(R u85 Z1127 85),(R u85 Z1127 85)⟩,(R Z2239 u75 75),Z3560,Z6034⟩⟩,⟨⟨⟨(R Z191 u66 66),Z6574,(R Z191 u66 66),(R Z191 u66 66)⟩,⟨(R u32 Z1533 32),(R (R Z7623 u83 83) u118 118),(R u32 Z1533 32),(R u32 Z1533 32)⟩,(R u112 Z2483 112),Z4921⟩,⟨⟨Z471,Z6761,Z471,Z471⟩,(R Z1813 u97 97),(R Z2998 u114 114),(R Z5128 u27 27)⟩,⟨⟨(R Z748 u13 13),(R Z7017 u118 118),(R Z748 u13 13),(R Z748 u13 13)⟩,(R u112 Z2067 112),Z3327,(R Z5666 u27 27)⟩,⟨⟨(R u96 Z1235 96),(R (R Z7279 u52 52) u116 116),(R u96 Z1235 96),(R u96 Z1235 96)⟩,(R u112 Z2285 112),Z3656,Z6094⟩⟩,⟨⟨⟨Z293,Z6624,Z293,Z293⟩,⟨(R u96 Z1599 96),(R (R Z7723 u89 89) u118 118),(R u96 Z1599 96),(R u96 Z1599 96)⟩,(R u113 Z2719 113),Z4941⟩,⟨⟨(R Z507 u66 66),(R Z6815 u83 83),(R Z507 u66 66),(R Z507 u66 66)⟩,(R (R Z1896 u33 33) u53 53),Z3082,(R Z5257 u27 27)⟩,⟨⟨(R u50 Z899 50),(R Z7090 u118 118),(R u50 Z899 50),(R u50 Z899 50)⟩,Z2146,Z3393,(R Z5702 u27 27)⟩,⟨⟨Z1317,(R (R (R Z7516 u52 52) u89 89) u116 116),Z1317,Z1317⟩,Z2335,Z3735,Z6180⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19530 ok19530)
