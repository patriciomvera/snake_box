import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1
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
private def s37946 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 9445881518900173848766) (lf 9002650693891923230728) (lf 57349)) (node (lf 999903581619609750) (lf 1117005970372755534) (lf 1062931982679687190) (lf 999903581619609750)) (node (lf 1468220762757857351) (lf 8043537107742221467678) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 16980353243) (lf 1125988426656464904) (lf 16980353243) (lf 16980353243))) (node (node (lf 900812294652559497) (lf 3227943) (lf 8781713103371979554824) (lf 900812294652559497)) (node (lf 15906218125) (lf 7600959357463881646096) (lf 1071986461069115418) (lf 15906218125)) (node (lf 130306960629901) (lf 7896107275837910876200) (lf 130306960629901) (lf 130306960629901)) (node (lf 892997) (lf 945837291111456788) (lf 892997) (lf 892997))) (node (node (lf 44533509398537) (lf 3195219) (lf 9224038647673139658766) (lf 44533509398537)) (node (lf 65424633258023) (lf 9371729699350954491928) (lf 1098993765584617522) (lf 65424633258023)) (node (lf 133605092925651) (lf 7822320306140008218676) (lf 133605092925651) (lf 133605092925651)) (node (lf 111225898279995991998988336) (lf 11141390374) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 100615985488019) (lf 1135014318145765392) (lf 9932324884) (lf 100615985488019)) (node (lf 16980091061) (lf 7526983236581629083676) (lf 130855977467986) (lf 16980091061)) (node (lf 8191327264458147414166) (lf 9298140907827865796680) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 9372063017957968363702) (lf 1098989370558283850) (lf 9372063017957968363702) (lf 9372063017957968363702)))) (node (node (node (lf 1006706695) (lf 3293443) (lf 82472499068936) (lf 1006706695)) (node (lf 1474728) (lf 6420151563962208682000) (lf 9002956946363166375958) (lf 1474728)) (node (lf 8486466157489704943750) (lf 7896017198347805163550) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 8523604047) (lf 17248124940) (lf 8523604047) (lf 8523604047))) (node (node (lf 95118293049483) (lf 3457325) (lf 9002677717688710758412) (lf 95118293049483)) (node (lf 131403384938639) (lf 7379400274593406222360) (lf 11140628518) (lf 131403384938639)) (node (lf 131405666967755) (lf 9371927866530652176424) (lf 131405666967755) (lf 131405666967755)) (node (lf 1941613) (lf 891801246972297238) (lf 1941613) (lf 1941613))) (node (node (lf 7674638256168252833928) (lf 3473761) (lf 747675608032788494) (lf 7674638256168252833928)) (node (lf 1107989974287311014) (lf 8855256894083166552088) (lf 1126035154961088562) (lf 1107989974287311014)) (node (lf 64327672045637) (lf 8043735278220454035508) (lf 64327672045637) (lf 64327672045637)) (node (lf 16846315731) (lf 115459526115378) (lf 16846315731) (lf 16846315731))) (node (node (lf 101715094462613) (lf 900827138327379996) (lf 9932521492) (lf 101715094462613)) (node (lf 12819292319) (lf 8043555121041219354652) (lf 135255903092846) (lf 12819292319)) (node (lf 14564384969) (lf 9150566958536455831630) (lf 14564384969) (lf 14564384969)) (node (lf 8523849851) (lf 1126015363751493665) (lf 8523849851) (lf 8523849851)))) (node (node (node (lf 13355835527) (lf 3293455) (lf 91268592222216) (lf 13355835527)) (node (lf 100617059360903) (lf 9371648630159615164432) (lf 108856349179930) (lf 100617059360903)) (node (lf 181424653697099) (lf 9150485867354883948574) (lf 181424653697099) (lf 181424653697099)) (node (lf 761945) (lf 78068681285646) (lf 761945) (lf 761945))) (node (node (lf 43432789811215) (lf 3375425) (lf 8781397853597086302220) (lf 43432789811215)) (node (lf 7583703081) (lf 7822131139562495524888) (lf 8781596026274342125606) (lf 7583703081)) (node (lf 8191291231262545068174) (lf 9297978763947629002798) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 139104127393965) (lf 17247387674) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 86321931657363) (lf 3277175) (lf 945833992576860174) (lf 86321931657363)) (node (lf 12416639129) (lf 8043699234030272217112) (lf 16375513156) (lf 12416639129)) (node (lf 9003002018649834406036) (lf 7822320307239519846454) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 139104933028021) (lf 111061479538756) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 15944730714125) (lf 954870334929666092) (lf 115458653700116) (lf 15944730714125)) (node (lf 1564861) (lf 9297978754052024352796) (lf 1564861) (lf 1564861)) (node (lf 50033349713947) (lf 9371927891819419615318) (lf 50033349713947) (lf 50033349713947)) (node (lf 68727329366109) (lf 1157560360003092588) (lf 68727329366109) (lf 68727329366109)))) (node (node (node (lf 79791760605864921497911300) (lf 3424537) (lf 1062924286098440200) (lf 79791760605864921497911300)) (node (lf 97318121824393) (lf 7895963147455695224848) (lf 909835981346619418) (lf 97318121824393)) (node (lf 1679437) (lf 9372080983420424912926) (lf 1679437) (lf 1679437)) (node (lf 2105565) (lf 1125988427059118094) (lf 2105565) (lf 2105565))) (node (node (lf 113810124955787) (lf 3490121) (lf 111060070252556) (lf 113810124955787)) (node (lf 64324987412501) (lf 8043537104443686584344) (lf 130849266237490) (lf 64324987412501)) (node (lf 14027448521) (lf 9298113871936450363438) (lf 14027448521) (lf 14027448521)) (node (lf 140203907735759) (lf 130852689133594) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 30238650343447) (lf 3506557) (lf 134149948997646) (lf 30238650343447)) (node (lf 8254808091) (lf 8855401009271242670104) (lf 137452242026566) (lf 8254808091)) (node (lf 119311441748167) (lf 9372062982216054931510) (lf 119311441748167) (lf 119311441748167)) (node (lf 140204444672243) (lf 13288874054) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 52228882915343) (lf 1135014320695902262) (lf 1062931982679490582) (lf 52228882915343)) (node (lf 1630403) (lf 8043735265026314502172) (lf 1630403) (lf 1630403)) (node (lf 1126021967399051466) (lf 725160912994074632) (lf 1126021967399051466) (lf 1126021967399051466)) (node (lf 2089087) (lf 7748263089678137262088) (lf 2089087) (lf 2089087))))) (node (node (node (node (lf 1597575) (lf 1056889) (lf 666607514997129224) (lf 1597575)) (node (lf 270367) (lf 1135023667417153620) (lf 1125982378402398230) (lf 270367)) (node (lf 118211393167559) (lf 8043555122140730982430) (lf 118211393167559) (lf 118211393167559)) (node (lf 14832803997) (lf 725160913262510092) (lf 14832803997) (lf 14832803997))) (node (node (lf 111060205011083) (lf 3375401) (lf 9076897037348888281096) (lf 111060205011083)) (node (lf 3288719375) (lf 9371846788543219826704) (lf 1126030756914511898) (lf 3288719375)) (node (lf 8707854109071898132620) (lf 9298059825442386935848) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16040911015) (lf 17248190484) (lf 16040911015) (lf 16040911015))) (node (node (lf 82209907429036952849072136) (lf 3342675) (lf 675618013994729486) (lf 82209907429036952849072136)) (node (lf 65424633159703) (lf 7600869289869380583448) (lf 15972810802) (lf 65424633159703)) (node (lf 133605361377491) (lf 9298059832039456702516) (lf 133605361377491) (lf 133605361377491)) (node (lf 132507192107185) (lf 1071947981584711718) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 6715326495144419672198) (lf 878294296514854936) (lf 747678905359712276) (lf 6715326495144419672198)) (node (lf 1564735) (lf 8043492070646436053020) (lf 8781713144053909782610) (lf 1564735)) (node (lf 9076798001593970114710) (lf 9298276015816687157320) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 9372058511608756486326) (lf 1126010965704917025) (lf 9372058511608756486326) (lf 9372058511608756486326)))) (node (node (node (lf 1543626759) (lf 3416479) (lf 9224047651573859532808) (lf 1543626759)) (node (lf 30239724199943) (lf 7822104113566684741648) (lf 137449020801046) (lf 30239724199943)) (node (lf 12101460473106039095304) (lf 7379517371482252951582) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 14967070927) (lf 1157559254048997388) (lf 14967070927) (lf 14967070927))) (node (node (lf 112710479126669) (lf 3195187) (lf 8707538819708075819020) (lf 112710479126669)) (node (lf 1071953480082833550) (lf 7895909108658213191704) (lf 1125991174495567910) (lf 1071953480082833550)) (node (lf 131405666967695) (lf 9371729710346070769708) (lf 131405666967695) (lf 131405666967695)) (node (lf 68727060930637) (lf 945844442500841494) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 115458788458643) (lf 3211631) (lf 78069889384462) (lf 115458788458643)) (node (lf 1107989974220062870) (lf 7527172385566955733016) (lf 945866977925742660) (lf 1107989974220062870)) (node (lf 102762089264516544363790356) (lf 8043744285419708792884) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 68727597867093) (lf 2105394) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 101715094446217) (lf 1135014318951071772) (lf 1107966880112853012) (lf 101715094446217)) (node (lf 17114325151) (lf 6715425576528734748700) (lf 137455463252086) (lf 17114325151)) (node (lf 16711885013) (lf 9298276019115222040654) (lf 16711885013) (lf 16711885013)) (node (lf 140204713140459) (lf 15972966510) (lf 140204713140459) (lf 140204713140459)))) (node (node (node (lf 7305658333200028598407) (lf 3440913) (lf 9224119709167897591816) (lf 7305658333200028598407)) (node (lf 1035923583082487942) (lf 7379409277394614468624) (lf 130849266090010) (lf 1035923583082487942)) (node (lf 129206509478091) (lf 7896134291938117009438) (lf 129206509478091) (lf 129206509478091)) (node (lf 729169) (lf 891801246435426318) (lf 729169) (lf 729169))) (node (node (lf 9961448981879765196806) (lf 3506497) (lf 945832893065084940) (lf 9961448981879765196806)) (node (lf 11879702673) (lf 9150296712871999160344) (lf 129753513033766) (lf 11879702673)) (node (lf 8781650092016033906830) (lf 7822320302841473335342) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1135037413930401964) (lf 17247535130) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 117108525670547) (lf 3424633) (lf 1125977980356034574) (lf 117108525670547)) (node (lf 16711622837) (lf 7896134288639582126104) (lf 1108016358136594500) (lf 16711622837)) (node (lf 1761367) (lf 9371846809433940754486) (lf 1761367) (lf 1761367)) (node (lf 1135043461982863540) (lf 115457378631748) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 85837127663781805736280076) (lf 954870335063883822) (lf 134150351650836) (lf 85837127663781805736280076)) (node (lf 2105535) (lf 7822320292945868685340) (lf 2105535) (lf 2105535)) (node (lf 104575551798932480008470554) (lf 9372081016405773746266) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 114852675792889672121417788) (lf 1126030759531855982) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 110510650499207) (lf 3195163) (lf 7453376393276635529224) (lf 110510650499207)) (node (lf 828759099802173576) (lf 9371720687753653223440) (lf 1107994367903711258) (lf 828759099802173576)) (node (lf 44535388872717) (lf 7600869298665473605672) (lf 44535388872717) (lf 44535388872717)) (node (lf 1777825) (lf 141297176494100) (lf 1777825) (lf 1777825))) (node (node (lf 6420178585566483398790) (lf 3244363) (lf 8707809035685718540300) (lf 6420178585566483398790)) (node (lf 11363716799950966136852) (lf 9371702677753190219800) (lf 909835981346619442) (lf 11363716799950966136852)) (node (lf 16174948557) (lf 9371927869829187059758) (lf 16174948557) (lf 16174948557)) (node (lf 140203773485231) (lf 135250735710234) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 10256632915856673923078) (lf 3408255) (lf 9076897040647423164430) (lf 10256632915856673923078)) (node (lf 499765) (lf 9298140881439586730008) (lf 9076897071433748742214) (lf 499765)) (node (lf 119311441649815) (lf 7896134315027861192776) (lf 119311441649815) (lf 119311441649815)) (node (lf 140204444672215) (lf 1098987171535028294) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 52231030431759) (lf 954873085252239432) (lf 1125982378402201622) (lf 52231030431759)) (node (lf 5167980613) (lf 8855419025868775440412) (lf 5167980613) (lf 5167980613)) (node (lf 6241869909) (lf 88519813251080) (lf 6241869909) (lf 6241869909)) (node (lf 115457138711704186097745982) (lf 9224002615577585745928) (lf 115457138711704186097745982) (lf 115457138711704186097745982))))) (node (node (node (node (lf 106662426919046) (lf 2105593) (lf 8707529810309797806088) (lf 106662426919046)) (node (lf 1319071) (lf 1144031966183538774) (lf 1062931982679834646) (lf 1319071)) (node (lf 127008023109831) (lf 7600842271570151194654) (lf 127008023109831) (lf 127008023109831)) (node (lf 1826911) (lf 88520081489932) (lf 1826911) (lf 1826911))) (node (node (lf 42333143965709) (lf 3522857) (lf 9002650696090946486284) (lf 42333143965709)) (node (lf 7449468943) (lf 9372026932528314974224) (lf 91264028917798) (lf 7449468943)) (node (lf 61028197556295) (lf 9150512894450206359592) (lf 61028197556295) (lf 61028197556295)) (node (lf 1108016365720617126) (lf 1107974028952256532) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 114908697059469) (lf 3424599) (lf 8781325797102559870990) (lf 114908697059469)) (node (lf 101717107859607) (lf 9297969744653746339864) (lf 1071986461069115442) (lf 101717107859607)) (node (lf 8929188018558074372242) (lf 8043699249423435006004) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 9445818464107209818288) (lf 4563812385) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 7896026205551489900678) (lf 927848735823216664) (lf 8781397857995132813332) (lf 7896026205551489900678)) (node (lf 1040447) (lf 9371657643955939688476) (lf 9224444009022999085138) (lf 1040447)) (node (lf 8120901719) (lf 9371900864724097204300) (lf 8120901719) (lf 8120901719)) (node (lf 13872528070710125068344) (lf 17248698450) (lf 13872528070710125068344) (lf 13872528070710125068344)))) (node (node (node (lf 4764917767) (lf 3547567) (lf 891787497707880456) (lf 4764917767)) (node (lf 1324087979945549830) (lf 5829873768000938803216) (lf 91264028819482) (lf 1324087979945549830)) (node (lf 118761216090310) (lf 8855256897381701435422) (lf 118761216090310) (lf 118761216090310)) (node (lf 17114587351) (lf 725162012908371982) (lf 17114587351) (lf 17114587351))) (node (node (lf 918820095555379338) (lf 3391797) (lf 76970377560076) (lf 918820095555379338)) (node (lf 3288719405) (lf 6198817661073102192664) (lf 8781541983078813581350) (lf 3288719405)) (node (lf 131406606491851) (lf 9371927868729675431980) (lf 131406606491851) (lf 131406606491851)) (node (lf 7315497005) (lf 1157555956185153558) (lf 7315497005) (lf 7315497005))) (node (node (lf 46731190542357) (lf 3342703) (lf 9529868302) (lf 46731190542357)) (node (lf 8120639543) (lf 8043681219631762702360) (lf 1126010965704917060) (lf 8120639543)) (node (lf 134704738771155) (lf 9150566944242804670516) (lf 134704738771155) (lf 134704738771155)) (node (lf 68727329169461) (lf 134149076582450) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 7969822190145161576584) (lf 900827138461597726) (lf 9932668948) (lf 7969822190145161576584)) (node (lf 516145) (lf 7896017197248293535772) (lf 516145) (lf 516145)) (node (lf 16711884953) (lf 9371909876321398472788) (lf 16711884953) (lf 16711884953)) (node (lf 140204578791643) (lf 16510099574) (lf 140204578791643) (lf 140204578791643)))) (node (node (node (lf 40133315338245) (lf 3277077) (lf 9127215112) (lf 40133315338245)) (node (lf 26940786663433) (lf 7895918111459421437968) (lf 108856349327386) (lf 26940786663433)) (node (lf 129207314800843) (lf 9298113863140357341214) (lf 129207314800843) (lf 129207314800843)) (node (lf 106390194915959185433296928) (lf 10805690382) (lf 106390194915959185433296928) (lf 106390194915959185433296928))) (node (node (lf 87420906365067) (lf 3195205) (lf 945832893065232396) (lf 87420906365067)) (node (lf 16174686381) (lf 6420223625954293252120) (lf 137450094542886) (lf 16174686381)) (node (lf 5436465169) (lf 9150485876150976970798) (lf 5436465169) (lf 5436465169)) (node (lf 69826572574767) (lf 111055640731674) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 117110136316053) (lf 3539321) (lf 111060204470286) (lf 117110136316053)) (node (lf 499763) (lf 9298086838244058185752) (lf 111063962566726) (lf 499763)) (node (lf 65427317907539) (lf 8855364996966898057270) (lf 65427317907539) (lf 65427317907539)) (node (lf 1135043461982617780) (lf 141303216980036) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 121508719730837) (lf 918841538447507508) (lf 9076861015148939018260) (lf 121508719730837)) (node (lf 2105533) (lf 9371846795140289593372) (lf 2105533) (lf 2105533)) (node (lf 138003542139083) (lf 88520216551438) (lf 138003542139083) (lf 138003542139083)) (node (lf 139105067245757) (lf 1157562559697469558) (lf 139105067245757) (lf 139105067245757)))) (node (node (node (lf 92919001391241) (lf 3440925) (lf 9224281838754483224584) (lf 92919001391241)) (node (lf 4094009357) (lf 8855220860888101011472) (lf 1062964968028782618) (lf 4094009357)) (node (lf 100344237589254090412032012) (lf 7822239234749645635624) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1925351) (lf 81372517908500) (lf 1925351) (lf 1925351))) (node (node (lf 7600842271574581174406) (lf 3391821) (lf 134149814779916) (lf 7600842271574581174406)) (node (lf 16443220149) (lf 7379481339386699038744) (lf 1126008766681628722) (lf 16443220149)) (node (lf 16174948497) (lf 9372080992216517935150) (lf 16174948497) (lf 16174948497)) (node (lf 131407143362735) (lf 91270270042150) (lf 131407143362735) (lf 131407143362735))) (node (node (lf 100615582834835) (lf 878285499884830736) (lf 7305586274501646270484) (lf 100615582834835)) (node (lf 4094074925) (lf 9372062965723380514840) (lf 9002956974950468698186) (lf 4094074925)) (node (lf 135804116164807) (lf 8043735289215570313288) (lf 135804116164807) (lf 135804116164807)) (node (lf 140204310421719) (lf 13557309514) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 86441664369572614550798350) (lf 1144024269602144328) (lf 91269531746326) (lf 86441664369572614550798350)) (node (lf 5704884293) (lf 9372026939125384740892) (lf 5704884293) (lf 5704884293)) (node (lf 6241820749) (lf 945844441561317384) (lf 6241820749) (lf 6241820749)) (node (lf 140204578889919) (lf 639585917232857096) (lf 140204578889919) (lf 140204578889919))))) (node (node (node (node (lf 1409392645) (lf 3219847) (lf 675614715459846152) (lf 1409392645)) (node (lf 12148121769) (lf 1144052856904466556) (lf 1125982378402545686) (lf 12148121769)) (node (lf 8486466157489772093634) (lf 7379508364282998194206) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 6376087583) (lf 891801246301208588) (lf 6376087583) (lf 6376087583))) (node (node (lf 9887797121270329483268) (lf 3309867) (lf 666609715228344332) (lf 9887797121270329483268)) (node (lf 131403519221927) (lf 6346382606463792283672) (lf 1071947978161668134) (lf 131403519221927)) (node (lf 61028197523471) (lf 8043744278822639026216) (lf 61028197523471) (lf 61028197523471)) (node (lf 16846282987) (lf 88520752775190) (lf 16846282987) (lf 16846282987))) (node (node (lf 114908697043081) (lf 3318163) (lf 945833992576516110) (lf 114908697043081)) (node (lf 135802505322663) (lf 7600878297068635340824) (lf 1099009158747635762) (lf 135802505322663)) (node (lf 51132995625029) (lf 7822347327737772490804) (lf 51132995625029) (lf 51132995625029)) (node (lf 16846332147) (lf 141300532297778) (lf 16846332147) (lf 16846332147))) (node (node (lf 84628054252200188107210772) (lf 1135014318682636312) (lf 81368424267796) (lf 84628054252200188107210772)) (node (lf 4228243487) (lf 7895963154052764991516) (lf 134156257230956) (lf 4228243487)) (node (lf 5973385241) (lf 9372081008709192351820) (lf 5973385241) (lf 5973385241)) (node (lf 1153058410315055288) (lf 1098993765584617505) (lf 1153058410315055288) (lf 1153058410315055288)))) (node (node (node (lf 11208302727) (lf 3244301) (lf 1098953083653931016) (lf 11208302727)) (node (lf 127005338443943) (lf 7600761199080276983824) (lf 1098969576328445978) (lf 127005338443943)) (node (lf 972891882211819656) (lf 7822320294045380313118) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 17114587295) (lf 78073982828558) (lf 17114587295) (lf 17114587295))) (node (node (lf 1171471) (lf 3424567) (lf 1098955282677186572) (lf 1171471)) (node (lf 3288703017) (lf 6715326495137909162008) (lf 8781559997477323096102) (lf 3288703017)) (node (lf 122609439662223) (lf 7600878309163263246382) (lf 122609439662223) (lf 122609439662223)) (node (lf 130307900154029) (lf 1125988427595989014) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 10182836931263069331460) (lf 3482023) (lf 1107963581577969678) (lf 10182836931263069331460)) (node (lf 8120639529) (lf 9371846792941266337816) (lf 1108000964973576260) (lf 8120639529)) (node (lf 134704738771093) (lf 9298239976024551850036) (lf 134704738771093) (lf 134704738771093)) (node (lf 139104664576213) (lf 141303753916466) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 6107144219) (lf 963877533244899358) (lf 108861583835156) (lf 6107144219)) (node (lf 466993) (lf 7379517370382741323804) (lf 466993) (lf 466993)) (node (lf 52232909905995) (lf 9372026969911710318676) (lf 52232909905995) (lf 52232909905995)) (node (lf 1144052860663447770) (lf 1071986461069115425) (lf 1144052860663447770) (lf 1144052860663447770)))) (node (node (node (lf 40133852274697) (lf 3277079) (lf 1107960283043086344) (lf 40133852274697)) (node (lf 1333096279248805896) (lf 6420223621556246741008) (lf 130849266237466) (lf 1333096279248805896)) (node (lf 8043708269824413548682) (lf 9150566932148176764958) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 2105567) (lf 1157555955648282638) (lf 2105567) (lf 2105567))) (node (node (lf 96217938927759) (lf 3260743) (lf 1125976880844406796) (lf 96217938927759)) (node (lf 3691421747) (lf 7527028270378879615000) (lf 111055641018418) (lf 3691421747)) (node (lf 7583965257) (lf 9298086850338686091310) (lf 7583965257) (lf 7583965257)) (node (lf 1648379043718479918) (lf 1318938) (lf 1648379043718479918) (lf 1648379043718479918))) (node (node (lf 954862087250813074) (lf 3391869) (lf 9002956941965119864846) (lf 954862087250813074)) (node (lf 516147) (lf 8855392002071987912728) (lf 9224317901636362715206) (lf 516147)) (node (lf 52232641372183) (lf 8855401025763917086774) (lf 52232641372183) (lf 52232641372183)) (node (lf 66528440148023) (lf 141303753916484) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 990895282853224588) (lf 918841538581725238) (lf 747680004065935382) (lf 990895282853224588)) (node (lf 1450145) (lf 9298077833243826683932) (lf 1450145) (lf 1450145)) (node (lf 138003407855819) (lf 725156514947497992) (lf 138003407855819) (lf 138003407855819)) (node (lf 9445872513900345131196) (lf 630578716367486984) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 756688309946753158) (lf 3359007) (lf 130851011411976) (lf 756688309946753158)) (node (lf 15906250925) (lf 9371756716550672252944) (lf 15972810778) (lf 15906250925)) (node (lf 130306960629963) (lf 9371765736944066543656) (lf 130306960629963) (lf 130306960629963)) (node (lf 1925315) (lf 81372518055956) (lf 1925315) (lf 1925315))) (node (node (lf 26939175854093) (lf 3440975) (lf 9224479999337111142412) (lf 26939175854093)) (node (lf 31339772796951) (lf 7895990173451506008088) (lf 1107996566926999602) (lf 31339772796951)) (node (lf 185823237144659) (lf 7896026217641687826484) (lf 185823237144659) (lf 185823237144659)) (node (lf 8855513644349823500462) (lf 909818389160312865) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 118208171548823) (lf 918841536031588368) (lf 747678904554307604) (lf 118208171548823)) (node (lf 8389107757) (lf 6420178592157042720796) (lf 135253487173706) (lf 8389107757)) (node (lf 122609976533143) (lf 8855401035659521736776) (lf 122609976533143) (lf 122609976533143)) (node (lf 140204310323383) (lf 1062960571391770698) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 122608365592727) (lf 1144026468625399884) (lf 891795194289471510) (lf 122608365592727)) (node (lf 1630279) (lf 6715371534432717832222) (lf 1630279) (lf 1630279)) (node (lf 6241755165) (lf 1157554855733985288) (lf 6241755165) (lf 6241755165)) (node (lf 140204310388927) (lf 7748272096877392019464) (lf 140204310388927) (lf 140204310388927)))))) (node (node (node (node (node (lf 17314136068) (lf 2105473) (lf 9076437670186895654920) (lf 17314136068)) (node (lf 999903581619609742) (lf 1144027568137027662) (lf 1071939182068645910) (lf 999903581619609742)) (node (lf 1468216364308684806) (lf 9150341752166807830558) (lf 1468216364308684806) (lf 1468216364308684806)) (node (lf 14832853149) (lf 639588115115261964) (lf 14832853149) (lf 14832853149))) (node (node (lf 9597722763) (lf 3260711) (lf 9003074032256896827400) (lf 9597722763)) (node (lf 130304812884109) (lf 7822320286348798918672) (lf 1099008059235991578) (lf 130304812884109)) (node (lf 1062970472298815690) (lf 8043681228427855724584) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 958533) (lf 945844442366623764) (lf 958533) (lf 958533))) (node (node (lf 82208726765350394861289480) (lf 3227987) (lf 675618011176157198) (lf 82208726765350394861289480)) (node (lf 65424633258007) (lf 6715425574329711493144) (lf 1108000964973576242) (lf 65424633258007)) (node (lf 118211795902611) (lf 7896107282434980642868) (lf 118211795902611) (lf 118211795902611)) (node (lf 13577380161132323012656) (lf 17248337958) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 118208171532435) (lf 1144021517400522768) (lf 1062930883167862804) (lf 118208171532435)) (node (lf 12684992669) (lf 7600770212876601507868) (lf 134154512400466) (lf 12684992669)) (node (lf 9076798002144061571222) (lf 9371927884122838220872) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 9372063017957968232630) (lf 1098989368410800202) (lf 9372063017957968232630) (lf 9372063017957968232630)))) (node (node (node (lf 1543577607) (lf 3318163) (lf 8707538817509052563464) (lf 1543577607)) (node (lf 1474732) (lf 6715299469142098378768) (lf 129752439291926) (lf 1474732)) (node (lf 1646665) (lf 8043591150937750011934) (lf 1646665) (lf 1646665)) (node (lf 6375989279) (lf 1157554856002420748) (lf 6375989279) (lf 6375989279))) (node (node (lf 112710479093899) (lf 3506477) (lf 9224038646573628030988) (lf 112710479093899)) (node (lf 131404458745999) (lf 7526974227183351070744) (lf 1071947978161815590) (lf 131404458745999)) (node (lf 114912858300559) (lf 9298239969427482083368) (lf 114912858300559) (lf 114912858300559)) (node (lf 8389533805) (lf 1157533965952270358) (lf 8389533805) (lf 8389533805))) (node (node (lf 10134659219) (lf 3490145) (lf 7453232281387094294542) (lf 10134659219)) (node (lf 1107989974287310998) (lf 9150404799263056248856) (lf 13288128580) (lf 1107989974287310998)) (node (lf 64327672045589) (lf 9150539922645040398388) (lf 64327672045589) (lf 64327672045589)) (node (lf 1126035163149394130) (lf 115457378631730) (lf 1126035163149394130) (lf 1126035163149394130))) (node (node (lf 119307280507029) (lf 954870333855924252) (lf 1062930883168059412) (lf 119307280507029)) (node (lf 17114325175) (lf 9371720694350722990108) (lf 137454926381166) (lf 17114325175)) (node (lf 16711885015) (lf 9298140911126400680014) (lf 16711885015) (lf 16711885015)) (node (lf 8389615707) (lf 15839010924) (lf 8389615707) (lf 8389615707)))) (node (node (node (lf 11208417415) (lf 3326223) (lf 8781397851398063046664) (lf 11208417415)) (node (lf 127005875364007) (lf 6346391609265000529936) (lf 115454224252954) (lf 127005875364007)) (node (lf 181425459003467) (lf 9298059819944828796958) (lf 181425459003467) (lf 181425459003467)) (node (lf 761937) (lf 88520215904270) (lf 761937) (lf 761937))) (node (node (lf 43433863553039) (lf 3408193) (lf 76970377756684) (lf 43433863553039)) (node (lf 7583703057) (lf 7895918115857467949080) (lf 9002956955159259398182) (lf 7583703057)) (node (lf 8781587041621250719886) (lf 9371765740242601426990) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 1135039063399416012) (lf 4563673114) (lf 1135039063399416012) (lf 1135039063399416012))) (node (node (lf 99516071190675) (lf 3342711) (lf 9530015758) (lf 99516071190675)) (node (lf 16711622839) (lf 9298077831044803428376) (lf 16509747268) (lf 16711622839)) (node (lf 1098997070630109332) (lf 7896107283534492270646) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 136905641074869) (lf 141300800766020) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 85835946946058649289785356) (lf 900827139535339566) (lf 8707809040083765051412) (lf 85835946946058649289785356)) (node (lf 1564857) (lf 9371765730346996776988) (lf 1564857) (lf 1564857)) (node (lf 67626072694811) (lf 9372026971011221946454) (lf 67626072694811) (lf 67626072694811)) (node (lf 114852675792889672658419804) (lf 1126029660020228204) (lf 114852675792889672658419804) (lf 114852675792889672658419804)))) (node (node (node (lf 79791760605869319544422404) (lf 3473689) (lf 1071931485487398920) (lf 79791760605869319544422404)) (node (lf 101716168335497) (lf 9297915697060171284496) (lf 945864778902454298) (lf 101716168335497)) (node (lf 51132458688581) (lf 7379481348182792060968) (lf 51132458688581) (lf 51132458688581)) (node (lf 1810593) (lf 1157562552718147598) (lf 1810593) (lf 1810593))) (node (node (lf 113811198697611) (lf 3539273) (lf 8707773006888699510796) (lf 113811198697611)) (node (lf 11363464596172608782356) (lf 8855193843688383250456) (lf 134148203774002) (lf 11363464596172608782356)) (node (lf 16174948559) (lf 9371900848231422787630) (lf 16174948559) (lf 16174948559)) (node (lf 140203907735727) (lf 141303216979994) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 47830836387863) (lf 3539325) (lf 135249460641806) (lf 47830836387863)) (node (lf 1007643) (lf 9150548914451132366872) (lf 9003074066341757288518) (lf 1007643)) (node (lf 135804250415315) (lf 9372080996614564446262) (lf 135804250415315) (lf 135804250415315)) (node (lf 136905775538391) (lf 17248600134) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 34636696838159) (lf 1144021519950659638) (lf 1071939182068449302) (lf 34636696838159)) (node (lf 1663171) (lf 9298113862040845713436) (lf 1663171) (lf 1663171)) (node (lf 1126020867820241098) (lf 725162012505718792) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 69827243729007) (lf 76974940848136) (lf 69827243729007) (lf 69827243729007))))) (node (node (node (node (lf 1204363) (lf 1056881) (lf 666607516205088776) (lf 1204363)) (node (lf 270365) (lf 1144030866671910996) (lf 891795194289618966) (lf 270365)) (node (lf 127007486189767) (lf 9371720695450234617886) (lf 127007486189767) (lf 127007486189767)) (node (lf 16980353229) (lf 1157506477490077708) (lf 16980353229) (lf 16980353229))) (node (node (lf 1155085) (lf 3424553) (lf 5460875833932270125068) (lf 1155085)) (node (lf 3154436111) (lf 7896134284241535614992) (lf 1108019656671526938) (lf 3154436111)) (node (lf 1062970472097464460) (lf 9371846801737359360040) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 16577781959) (lf 1157555956050935828) (lf 16577781959) (lf 16577781959))) (node (node (lf 82209907429036952849055752) (lf 3391829) (lf 7305586271203111387150) (lf 82209907429036952849055752)) (node (lf 93694038668630720082395158) (lf 7822230218754297856024) (lf 16375513138) (lf 93694038668630720082395158)) (node (lf 120410953375891) (lf 9371846808334429126708) (lf 120410953375891) (lf 120410953375891)) (node (lf 132507191877809) (lf 1157555957258895398) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 7895918115861830975622) (lf 878296495538143256) (lf 747678906567671828) (lf 7895918115861830975622)) (node (lf 516151) (lf 8855148809891132719132) (lf 9003074072938827055186) (lf 516151)) (node (lf 1777753) (lf 9372081006510169096264) (lf 1777753) (lf 1777753)) (node (lf 2039929) (lf 14093533217) (lf 2039929) (lf 2039929)))) (node (node (node (lf 2617368583) (lf 3449251) (lf 747672307484540936) (lf 2617368583)) (node (lf 10846928735012546469894) (lf 7895891089861657165840) (lf 8781713111068560949270) (lf 10846928735012546469894)) (node (lf 12101460473106039078920) (lf 7600878300367170224158) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 17114587355) (lf 1125988426924900364) (lf 17114587355) (lf 17114587355))) (node (node (lf 112711552868493) (lf 3277107) (lf 9224047653772882788364) (lf 112711552868493)) (node (lf 1071961176731410574) (lf 8043483061248158040088) (lf 7453376409769309945894) (lf 1071961176731410574)) (node (lf 122609439695047) (lf 9371765739143089799212) (lf 122609439695047) (lf 122609439695047)) (node (lf 68727060930605) (lf 10805755926) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 1220629) (lf 3244399) (lf 891790796242960398) (lf 1220629)) (node (lf 1515577) (lf 7600959361861928157208) (lf 13556596804) (lf 1515577)) (node (lf 102762974726248130400632852) (lf 9150548929844295155764) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 68727597867061) (lf 141303082745906) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 6789122479188201341064) (lf 1144021518205829148) (lf 1125981278890770452) (lf 6789122479188201341064)) (node (lf 1144019320927797406) (lf 7379508363183486566428) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 14564368537) (lf 9372081009808703979598) (lf 14564368537) (lf 14564368537)) (node (lf 139105067229403) (lf 17248927854) (lf 139105067229403) (lf 139105067229403)))) (node (node (node (lf 1122313) (lf 3457297) (lf 74771354501128) (lf 1122313)) (node (lf 1035927981128999046) (lf 7526983229984559317008) (lf 134148203626522) (lf 1035927981128999046)) (node (lf 113813212455051) (lf 8043708244528061857822) (lf 113813212455051) (lf 113813212455051)) (node (lf 1056857) (lf 909815644944941070) (lf 1056857) (lf 1056857))) (node (node (lf 9961593097067841052678) (lf 3522881) (lf 9395650572) (lf 9961593097067841052678)) (node (lf 16174686383) (lf 9297870665461944008728) (lf 130853024677926) (lf 16174686383)) (node (lf 5436465229) (lf 7896107279136445759534) (lf 5436465229) (lf 5436465229)) (node (lf 1135039063399170220) (lf 108856349040666) (lf 1135039063399170220) (lf 1135039063399170220))) (node (node (lf 117110136283283) (lf 3449251) (lf 108861181181966) (lf 117110136283283)) (node (lf 12416524441) (lf 8043708241229526974488) (lf 1126030756914511940) (lf 12416524441)) (node (lf 48934106587207) (lf 9298077847537477845046) (lf 48934106587207) (lf 48934106587207)) (node (lf 9298276040563618382004) (lf 1318980) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 85837127663781805736230924) (lf 963877534318641198) (lf 135249863294996) (lf 85837127663781805736230924)) (node (lf 1548473) (lf 7896107269240841109532) (lf 1548473) (lf 1548473)) (node (lf 104576584825608357357895706) (lf 9372063014101892137072) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 114852675792886373586534460) (lf 1157562559160598638) (lf 114852675792886373586534460) (lf 114852675792886373586534460)))) (node (node (node (lf 92919001325703) (lf 3277083) (lf 8707754990291166740488) (lf 92919001325703)) (node (lf 385069) (lf 7379481334988652527632) (lf 1126008766681628698) (lf 385069)) (node (lf 51132458639373) (lf 7896017203845363302440) (lf 51132458639373) (lf 51132458639373)) (node (lf 2105553) (lf 747686058761961492) (lf 2105553) (lf 2105553))) (node (node (lf 7600770206283894702214) (lf 3260747) (lf 9002956940865608237068) (lf 7600770206283894702214)) (node (lf 12416622741) (lf 7379472332187444281368) (lf 945864778902454322) (lf 12416622741)) (node (lf 14027432081) (lf 9298239972726016966702) (lf 14027432081) (lf 14027432081)) (node (lf 131407411798191) (lf 141303753916442) (lf 131407411798191) (lf 131407411798191))) (node (node (lf 10256777044238889312262) (lf 3441023) (lf 675621309711040532) (lf 10256777044238889312262)) (node (lf 499757) (lf 9371927857734559154200) (lf 9224480031222948347974) (lf 499757)) (node (lf 122609976631495) (lf 8855365006862502707272) (lf 122609976631495) (lf 122609976631495)) (node (lf 140204444672183) (lf 1107994370789785670) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 86440483642843358226989070) (lf 963880284506996808) (lf 747680006079299606) (lf 86440483642843358226989070)) (node (lf 42336097181701) (lf 9150566931048665137180) (lf 42336097181701) (lf 42336097181701)) (node (lf 6241869901) (lf 88519813398536) (lf 6241869901) (lf 6241869901)) (node (lf 115457138711701987074490430) (lf 5534662808028219293704) (lf 115457138711701987074490430) (lf 115457138711701987074490430))))) (node (node (node (node (lf 872488965) (lf 2105585) (lf 675614712641273864) (lf 872488965)) (node (lf 1319069) (lf 1135026965952036954) (lf 1071939182068793366) (lf 1319069)) (node (lf 118211393151111) (lf 8043564129339985739806) (lf 118211393151111) (lf 118211393151111)) (node (lf 6376087639) (lf 141296639623180) (lf 6376087639) (lf 6376087639))) (node (node (lf 42334217707533) (lf 3195179) (lf 5534689831825006821388) (lf 42334217707533)) (node (lf 61026049777679) (lf 9372080975723843518480) (lf 891803990382493734) (lf 61026049777679)) (node (lf 43435743043599) (lf 9298086847040151207976) (lf 43435743043599) (lf 43435743043599)) (node (lf 16040960235) (lf 1125988427461771284) (lf 16040960235) (lf 16040960235))) (node (node (lf 97316511015049) (lf 3359067) (lf 747675606019424270) (lf 97316511015049)) (node (lf 135802102669479) (lf 9371756720948718764056) (lf 1099008059235991602) (lf 135802102669479)) (node (lf 8929206032956583854226) (lf 9150503893848021368884) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 1153054011731607728) (lf 10805084210) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 7896026205551422750854) (lf 954870333587488792) (lf 9002758786880050085908) (lf 7896026205551422750854)) (node (lf 4228309039) (lf 7379454319987958022172) (lf 9076897078030818508882) (lf 4228309039)) (node (lf 5973401625) (lf 9298122895628379537484) (lf 5973401625) (lf 5973401625)) (node (lf 136905775554777) (lf 1062964968028782625) (lf 136905775554777) (lf 136905775554777)))) (node (node (node (lf 4765048839) (lf 3383707) (lf 945830694041632776) (lf 4765048839)) (node (lf 1324087980348203014) (lf 6198808649475800924176) (lf 909818389160312858) (lf 1324087980348203014)) (node (lf 972891882211819656) (lf 9371765731446508404766) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 14967038111) (lf 1157507577135939598) (lf 14967038111) (lf 14967038111))) (node (node (lf 918828891648401546) (lf 3424565) (lf 9395453964) (lf 918828891648401546)) (node (lf 3288719401) (lf 6346391613663047041048) (lf 9076689888258703278118) (lf 3288719401)) (node (lf 122609439694991) (lf 9372026947921477763116) (lf 122609439694991) (lf 122609439694991)) (node (lf 68726792233005) (lf 1157559254720086038) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 29138736029701) (lf 3408241) (lf 1062927584633176078) (lf 29138736029701)) (node (lf 3825639449) (lf 8855337958876459368472) (lf 14093533252) (lf 3825639449)) (node (lf 119311307530389) (lf 9298140896832749518900) (lf 119311307530389) (lf 119311307530389)) (node (lf 139104933028083) (lf 141303619682354) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 7969822190145161560200) (lf 918841536971112478) (lf 1071938082557165588) (lf 7969822190145161560200)) (node (lf 516129) (lf 8043591149838238384156) (lf 516129) (lf 516129)) (node (lf 1794139) (lf 9150566961834990714964) (lf 1794139) (lf 1794139)) (node (lf 9372081034555501134042) (lf 17248993398) (lf 9372081034555501134042) (lf 9372081034555501134042)))) (node (node (node (lf 22541666164741) (lf 3293461) (lf 1062924286098292744) (lf 22541666164741)) (node (lf 31338833174537) (lf 8043492064049366286352) (lf 111055641018394) (lf 31338833174537)) (node (lf 120410416439435) (lf 8043744273325080887326) (lf 120410416439435) (lf 120410416439435)) (node (lf 1827037) (lf 17248141326) (lf 1827037) (lf 1827037))) (node (node (lf 96216999387275) (lf 3342661) (lf 9395798028) (lf 96216999387275)) (node (lf 11879653521) (lf 6641584554839210524696) (lf 8781713119864653971494) (lf 11879653521)) (node (lf 5436448841) (lf 9371846805035894243374) (lf 5436448841) (lf 5436448841)) (node (lf 62129856700463) (lf 115454224113690) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 117110136348821) (lf 3187075) (lf 9224281842053018107918) (lf 117110136348821)) (node (lf 4094058523) (lf 9371873814539030609944) (lf 9224281872839343685702) (lf 4094058523)) (node (lf 65426781003847) (lf 9150539923744552026166) (lf 65426781003847) (lf 65426781003847)) (node (lf 2023543) (lf 134148203773985) (lf 2023543) (lf 2023543))) (node (node (lf 846764701413179532) (lf 981891933230809140) (lf 9224434967738883866644) (lf 846764701413179532)) (node (lf 1515697) (lf 7822338307344378200092) (lf 1515697) (lf 1515697)) (node (lf 122610245066955) (lf 88520619204628) (lf 122610245066955) (lf 122610245066955)) (node (lf 139105067180221) (lf 5239505895649074839560) (lf 139105067180221) (lf 139105067180221)))) (node (node (node (lf 110511187435657) (lf 3473693) (lf 115457848393736) (lf 110511187435657)) (node (lf 7315234829) (lf 9371729694952907980816) (lf 1098993765584617498) (lf 7315234829)) (node (lf 100344827939109294114897932) (lf 7896026211044618059816) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1990887) (lf 141297176690708) (lf 1990887) (lf 1990887))) (node (node (lf 7600842271574514024582) (lf 3457357) (lf 135249326424076) (lf 7600842271574514024582)) (node (lf 16443154581) (lf 7527055291976643887128) (lf 945866977925742642) (lf 16443154581)) (node (lf 8855378520966094717072) (lf 7379517383576880857140) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 140203773255855) (lf 141298384650278) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 118207768879251) (lf 878287698908119056) (lf 7748308132271480815636) (lf 118207768879251)) (node (lf 4094074909) (lf 9372080980121890029592) (lf 129755928952906) (lf 4094074909)) (node (lf 118211661586583) (lf 8855392028460266979400) (lf 118211661586583) (lf 118211661586583)) (node (lf 140204310421687) (lf 17248632906) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 86441664369572614550765582) (lf 954875284275494988) (lf 9076545764274534137878) (lf 86441664369572614550765582)) (node (lf 5167947781) (lf 9372062967922403770396) (lf 5167947781) (lf 5167947781)) (node (lf 8389369941) (lf 10805641224) (lf 8389369941) (lf 8389369941)) (node (lf 140204578824415) (lf 639585918440816648) (lf 140204578824415) (lf 140204578824415))))) (node (node (node (node (lf 4630618117) (lf 3227907) (lf 7305586267904576503816) (lf 4630618117)) (node (lf 12081004712) (lf 5756068777307456864272) (lf 111060741341206) (lf 12081004712)) (node (lf 7896134315035445444742) (lf 7527082316872943042590) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 6376054863) (lf 945844441829752844) (lf 6376054863) (lf 6376054863))) (node (node (lf 86321394720907) (lf 3326251) (lf 7453151215494289850380) (lf 86321394720907)) (node (lf 131403519221903) (lf 6420169582758764707864) (lf 1125991174495420454) (lf 131403519221903)) (node (lf 100949364644900102929465358) (lf 8855401018067335692328) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16040943819) (lf 141297310908438) (lf 16040943819) (lf 16040943819))) (node (node (lf 7674566190327676371080) (lf 3375457) (lf 9529671694) (lf 7674566190327676371080)) (node (lf 135802505322647) (lf 7822239225953552613400) (lf 1108016358136594482) (lf 135802505322647)) (node (lf 64327135158341) (lf 9150512901047276126260) (lf 64327135158341) (lf 64327135158341)) (node (lf 16443662547) (lf 111055640870945) (lf 16443662547) (lf 16443662547))) (node (node (lf 84628054252200188107210760) (lf 1144021517937393688) (lf 891794094777843732) (lf 84628054252200188107210760)) (node (lf 8523341871) (lf 9297915703657241051164) (lf 135255768875116) (lf 8523341871)) (node (lf 8120901705) (lf 8043735292514105196622) (lf 8120901705) (lf 8120901705)) (node (lf 1153058410180837560) (lf 1098993768604794962) (lf 1153058410180837560) (lf 1153058410180837560)))) (node (node (node (lf 13355786375) (lf 3326221) (lf 1125974681820807176) (lf 13355786375)) (node (lf 100616656707719) (lf 7822122127965194256400) (lf 1107976775717404698) (lf 100616656707719)) (node (lf 118761216090248) (lf 7896107270340352737310) (lf 118761216090248) (lf 118761216090248)) (node (lf 778329) (lf 141296773840910) (lf 778329) (lf 778329))) (node (node (lf 17043571204103) (lf 3522871) (lf 1125976880844062732) (lf 17043571204103)) (node (lf 3288702993) (lf 7379409281792660979736) (lf 9224281855247157641254) (lf 3288702993)) (node (lf 131405532684431) (lf 7896026214343152943150) (lf 131405532684431) (lf 131405532684431)) (node (lf 139104396091597) (lf 91270269943834) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 10182981046451145187332) (lf 3506545) (lf 1125977980355887118) (lf 10182981046451145187332)) (node (lf 8120639513) (lf 7600977376260437671960) (lf 1126015363751493700) (lf 8120639513)) (node (lf 134705007206549) (lf 9372026952319524274228) (lf 134705007206549) (lf 134705007206549)) (node (lf 139104664576181) (lf 137449758998578) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 6107160603) (lf 981891931754414110) (lf 111060607123476) (lf 6107160603)) (node (lf 466977) (lf 7527091322972686172188) (lf 466977) (lf 466977)) (node (lf 52232909905947) (lf 9298276022413756923988) (lf 52232909905947) (lf 52232909905947)) (node (lf 1135045111048913114) (lf 1071986462344200300) (lf 1135045111048913114) (lf 1135045111048913114)))) (node (node (node (lf 40134926016521) (lf 3326231) (lf 1125974681821003784) (lf 40134926016521)) (node (lf 11879653543) (lf 6715371526736136437776) (lf 134148203773978) (lf 11879653543)) (node (lf 8634004080183119200394) (lf 9298140884738121613342) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1826977) (lf 1098966829294845966) (lf 1826977) (lf 1826977))) (node (node (lf 113810124972175) (lf 3293511) (lf 108861046964236) (lf 113810124972175)) (node (lf 168228903354419) (lf 7600815246673852039192) (lf 115454224400434) (lf 168228903354419)) (node (lf 5436416017) (lf 9371873826633658515502) (lf 5436416017) (lf 5436416017)) (node (lf 1648386740299874350) (lf 2105370) (lf 1648386740299874350) (lf 1648386740299874350))) (node (node (lf 954862087519248530) (lf 3416479) (lf 9224317870850037137422) (lf 954862087519248530)) (node (lf 1007679) (lf 9298113859841822457880) (lf 129755660517446) (lf 1007679)) (node (lf 65427317907479) (lf 9371909859828724056118) (lf 65427317907479) (lf 65427317907479)) (node (lf 69826975031351) (lf 137447141310497) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 8117414157133615890572) (lf 927848737836482614) (lf 82466727739414) (lf 8117414157133615890572)) (node (lf 2105521) (lf 9371864809538799108124) (lf 2105521) (lf 2105521)) (node (lf 9224371956933029675210) (lf 1157502079175065608) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 9445872513900345000124) (lf 6124949611188743929864) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 900803498022609030) (lf 3408159) (lf 134149546344456) (lf 900803498022609030)) (node (lf 130304007577741) (lf 7896026197850478526480) (lf 16375513114) (lf 130304007577741)) (node (lf 121509793849485) (lf 7527172394363048755240) (lf 121509793849485) (lf 121509793849485)) (node (lf 1990851) (lf 141297176838164) (lf 1990851) (lf 1990851))) (node (node (lf 44531361898509) (lf 3457359) (lf 666610813532012558) (lf 44531361898509)) (node (lf 31339772698647) (lf 8043564126041450856472) (lf 14093533234) (lf 31339772698647)) (node (lf 185823505580115) (lf 9150404814656219037748) (lf 185823505580115) (lf 185823505580115)) (node (lf 9372026984762365821102) (lf 909818394999078950) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 100615582834823) (lf 927848735286345744) (lf 81367216111636) (lf 100615582834823)) (node (lf 8389107741) (lf 6641539521041959993372) (lf 137452510462026) (lf 8389107741)) (node (lf 135804653068439) (lf 9150548940839411433544) (lf 135804653068439) (lf 135804653068439)) (node (lf 140204310192311) (lf 1157554860163170378) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 122608365592719) (lf 963883583041880142) (lf 909809593067388950) (lf 122608365592719)) (node (lf 47834058006599) (lf 7379454321087469649950) (lf 47834058006599) (lf 47834058006599)) (node (lf 8389369885) (lf 1157555955245629448) (lf 8389369885) (lf 8389369885)) (node (lf 9445881521099734106334) (lf 78074452492296) (lf 9445881521099734106334) (lf 9445881521099734106334)))))) (node (node (node (node (node (lf 1138823) (lf 1056895) (lf 9224011622776840503304) (lf 1138823)) (node (lf 8191210140627843072142) (lf 981901280086278228) (lf 1098960780235522070) (lf 8191210140627843072142)) (node (lf 1468220762355195910) (lf 7379472335485979164702) (lf 1468220762355195910) (lf 1468220762355195910)) (node (lf 14832804045) (lf 725157614727577612) (lf 14832804045) (lf 14832804045))) (node (node (lf 13624254603) (lf 3309863) (lf 9076861008551869251592) (lf 13624254603)) (node (lf 1062952877965025420) (lf 7896107262643771342864) (lf 1126029657402867738) (lf 1062952877965025420)) (node (lf 990906280989769868) (lf 8855337967672552390696) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 16577847527) (lf 1157540562887917588) (lf 16577847527) (lf 16577847527))) (node (node (lf 82209907356971112272592904) (lf 3277139) (lf 6124994650483552600078) (lf 82209907356971112272592904)) (node (lf 34638307581975) (lf 7379508360984463310872) (lf 1126015363751493682) (lf 34638307581975)) (node (lf 133605361361107) (lf 8043681235024925491252) (lf 133605361361107) (lf 133605361361107)) (node (lf 13577380161132188794928) (lf 1157554857747251238) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 118209782145171) (lf 878287699444989976) (lf 1107966880112656404) (lf 118209782145171)) (node (lf 16980091053) (lf 7822131141761518780444) (lf 135254024044626) (lf 16980091053)) (node (lf 9076770979996205891734) (lf 9298239987019668127816) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 9150697582724241866934) (lf 1107996569813041226) (lf 9150697582724241866934) (lf 9150697582724241866934)))) (node (node (node (lf 2617319431) (lf 3326211) (lf 9002686722688942260232) (lf 2617319431)) (node (lf 1368103) (lf 7379382255796850196496) (lf 130851950936086) (lf 1368103)) (node (lf 40136939708425) (lf 9150395795362336374814) (lf 40136939708425) (lf 40136939708425)) (node (lf 8523603999) (lf 1071945231396356108) (lf 8523603999) (lf 8523603999))) (node (node (lf 112711552835723) (lf 3359023) (lf 675616911664529420) (lf 112711552835723)) (node (lf 855780697969049742) (lf 7600761203478323494936) (lf 1098969576328691750) (lf 855780697969049742)) (node (lf 131405666967751) (lf 9372026945722454507560) (lf 131405666967751) (lf 131405666967751)) (node (lf 7584194637) (lf 909815645481811990) (lf 7584194637) (lf 7584194637))) (node (node (lf 14161191059) (lf 3514795) (lf 7748380186566983991310) (lf 14161191059)) (node (lf 1107986675685179542) (lf 9297978751853001097240) (lf 1071965570347876420) (lf 1107986675685179542)) (node (lf 64327135043605) (lf 9298113875234985246772) (lf 64327135043605) (lf 64327135043605)) (node (lf 2007157) (lf 141301337702450) (lf 2007157) (lf 2007157))) (node (node (lf 101715094462601) (lf 963877533110681628) (lf 1071938082557018132) (lf 101715094462601)) (node (lf 12819226783) (lf 7600842270470639566876) (lf 135256305746036) (lf 12819226783)) (node (lf 14564384921) (lf 9371927887421373104206) (lf 14564384921) (lf 14564384921)) (node (lf 8523833435) (lf 17248911468) (lf 8523833435) (lf 8523833435)))) (node (node (node (lf 13355901063) (lf 3375377) (lf 9002758780282980319240) (lf 13355901063)) (node (lf 819750800968704134) (lf 6420178585559972954128) (lf 409626) (lf 819750800968704134)) (node (lf 181425459019851) (lf 7896125284738862252062) (lf 181425459019851) (lf 181425459019851)) (node (lf 1056861) (lf 141296774037518) (lf 1056861) (lf 1056861))) (node (node (lf 25840603750407) (lf 3440961) (lf 891789696731332620) (lf 25840603750407)) (node (lf 11879702701) (lf 8043492068447412797464) (lf 9076743931454231822374) (lf 11879702701)) (node (lf 8781650092566125297806) (lf 7527172397661583638574) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1135039063399415980) (lf 10805084186) (lf 1135039063399415980) (lf 1135039063399415980))) (node (node (lf 117108257235091) (lf 3375481) (lf 1071934784022282254) (lf 117108257235091)) (node (lf 12416622761) (lf 9371864807339775852568) (lf 16778215492) (lf 12416622761)) (node (lf 1098999269653364884) (lf 8043681236124437119030) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 139104664330421) (lf 115454224400417) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 85837127537679366701088780) (lf 918841538044854318) (lf 9224317874148572020756) (lf 85837127537679366701088780)) (node (lf 1564849) (lf 7527172387765978988572) (lf 1564849) (lf 1564849)) (node (lf 67626072629275) (lf 9372081014206750490710) (lf 67626072629275) (lf 67626072629275)) (node (lf 114852675792889672658419772) (lf 1157562559026380908) (lf 114852675792889672658419772) (lf 114852675792889672658419772)))) (node (node (node (lf 84122371432583) (lf 3490073) (lf 1107960283043233800) (lf 84122371432583)) (node (lf 11879653513) (lf 9371702673355143708688) (lf 13288128538) (lf 11879653513)) (node (lf 59928551710789) (lf 6715425583125804515368) (lf 59928551710789) (lf 59928551710789)) (node (lf 1777873) (lf 725162013311025172) (lf 1777873) (lf 1777873))) (node (node (lf 113810124955783) (lf 3162443) (lf 9002920912068589207564) (lf 113810124955783)) (node (lf 11363716799950966136882) (lf 9150341748868272947224) (lf 135247849619506) (lf 11363716799950966136882)) (node (lf 14027448465) (lf 9150548926545760272430) (lf 14027448465) (lf 14027448465)) (node (lf 132507191861423) (lf 134151224066074) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 47832447000599) (lf 3359103) (lf 137448483930126) (lf 47832447000599)) (node (lf 11585104751533025017882) (lf 9298122867041077215256) (lf 9076861042636729712710) (lf 11585104751533025017882)) (node (lf 119311441748119) (lf 9298077857433082495048) (lf 119311441748119) (lf 119311441748119)) (node (lf 136905775538359) (lf 1157554859894734918) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 52228882882575) (lf 918844288233209928) (lf 1098960780235325462) (lf 52228882882575)) (node (lf 1728707) (lf 9371900838335818137628) (lf 1728707) (lf 1728707)) (node (lf 1126021967331868874) (lf 88519813054472) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 115457138711704186634747966) (lf 9002641686692668473352) (lf 115457138711704186634747966) (lf 115457138711704186634747966))))) (node (node (node (node (lf 1597579) (lf 2105599) (lf 7748299118475156291592) (lf 1597579)) (node (lf 270361) (lf 981902379597906006) (lf 945838390623371286) (lf 270361)) (node (lf 113812943986823) (lf 6715398556030482104350) (lf 113812943986823) (lf 113812943986823)) (node (lf 14832738461) (lf 725162012774154252) (lf 14832738461) (lf 14832738461))) (node (node (lf 15944059559941) (lf 3457321) (lf 639588116256112652) (lf 15944059559941)) (node (lf 7449468967) (lf 8043735258429244735504) (lf 1126034055449444378) (lf 7449468967)) (node (lf 1062970472298815628) (lf 7896134297435675148328) (lf 1062970472298815628) (lf 1062970472298815628)) (node (lf 16577781927) (lf 1098959680723755028) (lf 16577781927) (lf 16577781927))) (node (node (lf 79724190736521) (lf 3424597) (lf 82472901722126) (lf 79724190736521)) (node (lf 93696104730989123407855638) (lf 7896017195049270280216) (lf 16509747250) (lf 93696104730989123407855638)) (node (lf 8929206034056162730178) (lf 7822338320538517733428) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 1153054011731837136) (lf 1157560355305472038) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 7896026205551489900690) (lf 878297595049787416) (lf 7748380189865518874644) (lf 7896026205551489900690)) (node (lf 516143) (lf 9150296715071022415900) (lf 9076861049233799479378) (lf 516143)) (node (lf 5973401685) (lf 8043735291414593568844) (lf 5973401685) (lf 5973401685)) (node (lf 113643749955258445950812216) (lf 14094180434) (lf 113643749955258445950812216) (lf 113643749955258445950812216)))) (node (node (node (lf 4764852231) (lf 3482023) (lf 74770146344968) (lf 4764852231)) (node (lf 1324087980348211239) (lf 9297843639466133225488) (lf 9076870023447705403414) (lf 1324087980348211239)) (node (lf 114912455614601) (lf 7896026205547059920926) (lf 114912455614601) (lf 114912455614601)) (node (lf 14967070879) (lf 1157562552583929868) (lf 14967070879) (lf 14967070879))) (node (node (lf 112711552966797) (lf 3309875) (lf 747674506507796492) (lf 112711552966797)) (node (lf 8781505959783715618958) (lf 9297861658262689251352) (lf 7748524314949199642662) (lf 8781505959783715618958)) (node (lf 131405532717255) (lf 7527172396562072010796) (lf 131405532717255) (lf 131405532717255)) (node (lf 62129722466349) (lf 17248206870) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 15944596496389) (lf 3285391) (lf 909805195020877838) (lf 15944596496389)) (node (lf 3825655861) (lf 7822320290746845429784) (lf 1098989367538040900) (lf 3825655861)) (node (lf 102762974726246480931749908) (lf 9298122882434240004148) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 8121131093) (lf 130852689133618) (lf 8121131093) (lf 8121131093))) (node (node (lf 7969714099905612644488) (lf 878296495940796446) (lf 909808493555908628) (lf 7969714099905612644488)) (node (lf 516157) (lf 7527082315773431414812) (lf 516157) (lf 516157)) (node (lf 16711885001) (lf 8043744303011894837332) (lf 16711885001) (lf 16711885001)) (node (lf 139105067163867) (lf 16375881844) (lf 139105067163867) (lf 139105067163867)))) (node (node (node (lf 13745036271621) (lf 3490065) (lf 891787497708077064) (lf 13745036271621)) (node (lf 1035927981531652230) (lf 7600770206279531741200) (lf 135247849472026) (lf 1035927981531652230)) (node (lf 120410282221707) (lf 7896161313535881281566) (lf 120410282221707) (lf 120410282221707)) (node (lf 729121) (lf 945844441963970574) (lf 729121) (lf 729121))) (node (node (lf 9961593105863934074886) (lf 3547567) (lf 1071933684510507020) (lf 9961593105863934074886)) (node (lf 11879686313) (lf 9371657641756916432920) (lf 134151559610406) (lf 11879686313)) (node (lf 5436465225) (lf 8043681231726390607918) (lf 5436465225) (lf 5436465225)) (node (lf 1957999) (lf 108862456250394) (lf 1957999) (lf 1957999))) (node (node (lf 99516339658901) (lf 3473785) (lf 8707754993589701623822) (lf 99516339658901)) (node (lf 16711622825) (lf 8855364980474223640600) (lf 1108019656671526980) (lf 16711622825)) (node (lf 48934106587159) (lf 9371864823832450269238) (lf 48934106587159) (lf 48934106587159)) (node (lf 1117027414004367540) (lf 2105412) (lf 1117027414004367540) (lf 1117027414004367540))) (node (node (lf 103914386137229) (lf 981891932828155950) (lf 137448886583316) (lf 103914386137229)) (node (lf 1548465) (lf 8855337961075482624028) (lf 1548465) (lf 1548465)) (node (lf 121510733439179) (lf 9372081028500401651824) (lf 121510733439179) (lf 121510733439179)) (node (lf 139105067245805) (lf 1108019659557224564) (lf 139105067245805) (lf 139105067245805)))) (node (node (node (lf 110511187370119) (lf 3375389) (lf 8781541966586139164680) (lf 110511187370119)) (node (lf 19998818348) (lf 7600842263873569800208) (lf 13556596762) (lf 19998818348)) (node (lf 59928551661581) (lf 7379517376979811090472) (lf 59928551661581) (lf 59928551661581)) (node (lf 1712289) (lf 1157516373631746068) (lf 1712289) (lf 1712289))) (node (node (lf 7600842263877932630150) (lf 3293515) (lf 129751768203276) (lf 7600842263877932630150)) (node (lf 16443187381) (lf 6641611576436974796824) (lf 13288128562) (lf 16443187381)) (node (lf 16174948553) (lf 9372026949020989390894) (lf 16174948553) (lf 16174948553)) (node (lf 140203773452495) (lf 137449758998554) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 10256777044239291965446) (lf 3506559) (lf 675621311321653268) (lf 10256777044239291965446)) (node (lf 499741) (lf 9298239960631389061144) (lf 115462277578826) (lf 499741)) (node (lf 135804653068499) (lf 9371873840927309676616) (lf 135804653068499) (lf 135804653068499)) (node (lf 136905775440087) (lf 945866977925742625) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 86441664234464075638292494) (lf 981894683016511560) (lf 7305658333195195957270) (lf 86441664234464075638292494)) (node (lf 5704851525) (lf 9298140883638609985564) (lf 5704851525) (lf 5704851525)) (node (lf 8389369947) (lf 891801246032773128) (lf 8389369947) (lf 8389369947)) (node (lf 140204578889967) (lf 639585915622244360) (lf 140204578889967) (lf 140204578889967))))) (node (node (node (node (lf 1409359877) (lf 3162371) (lf 6124994647185017716744) (lf 1409359877)) (node (lf 1319065) (lf 1144034165206794330) (lf 1098960780235669526) (lf 1319065)) (node (lf 127007486173319) (lf 8855220868584682405918) (lf 127007486173319) (lf 127007486173319)) (node (lf 6376087631) (lf 747686058225090572) (lf 6376087631) (lf 6376087631))) (node (node (lf 42334217805837) (lf 3244331) (lf 666609712409772044) (lf 42334217805837)) (node (lf 91277957943850287122137102) (lf 5829873772398985314328) (lf 909818389160411174) (lf 91277957943850287122137102)) (node (lf 61028197556239) (lf 7896161319033439420456) (lf 61028197556239) (lf 61028197556239)) (node (lf 16846266603) (lf 747686058896179222) (lf 16846266603) (lf 16846266603))) (node (node (lf 114908697059465) (lf 3391835) (lf 78068681228302) (lf 114908697059465)) (node (lf 135802102669463) (lf 7379517368183718068248) (lf 1108015258624950322) (lf 135802102669463)) (node (lf 8929206034056095482002) (lf 9298077846437966217268) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 1153054011597390000) (lf 108856349179937) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 1253401) (lf 963877532842246168) (lf 9076545763175022510100) (lf 1253401)) (node (lf 4228309023) (lf 7600815248872875294748) (lf 9224480037820018114642) (lf 4228309023)) (node (lf 5973385289) (lf 9298140910026889052236) (lf 5973385289) (lf 5973385289)) (node (lf 1153058410315284664) (lf 1157554860700041298) (lf 1153058410315284664) (lf 1153058410315284664)))) (node (node (node (lf 9597689991) (lf 3178761) (lf 9127018504) (lf 9597689991)) (node (lf 100617059377319) (lf 6420169578360718196752) (lf 945847186716147738) (lf 100617059377319)) (node (lf 114362699792520) (lf 7527172388865490616350) (lf 114362699792520) (lf 114362699792520)) (node (lf 17114587343) (lf 78067540377614) (lf 17114587343) (lf 17114587343))) (node (node (lf 918828892453707914) (lf 3506485) (lf 1062926485121351692) (lf 918828892453707914)) (node (lf 3288719377) (lf 6420178589958019465240) (lf 7748542329347709157414) (lf 3288719377)) (node (lf 131405532717199) (lf 9372080991117006307372) (lf 131405532717199) (lf 131405532717199)) (node (lf 139104396091627) (lf 1107974029086474262) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 46732801155093) (lf 3441009) (lf 1071934784022134798) (lf 46732801155093)) (node (lf 8120639541) (lf 9150485864056349065240) (lf 1062964968028782660) (lf 8120639541)) (node (lf 134705007206611) (lf 9371927873127721943092) (lf 134705007206611) (lf 134705007206611)) (node (lf 136905641320661) (lf 135250735710258) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 2080612379) (lf 927848736225869854) (lf 1107966880113000468) (lf 2080612379)) (node (lf 499769) (lf 9297969746852769595420) (lf 499769) (lf 499769)) (node (lf 51133398278219) (lf 9298140914424935563348) (lf 51133398278219) (lf 51133398278219)) (node (lf 1144052860663513322) (lf 16778535034) (lf 1144052860663513322) (lf 1144052860663513322)))) (node (node (node (lf 40133852209157) (lf 3326229) (lf 1071931485487251464) (lf 40133852209157)) (node (lf 10920724719606218145800) (lf 8855148803294062952464) (lf 115454224400410) (lf 10920724719606218145800)) (node (lf 129207314768011) (lf 9371909846634584522782) (lf 129207314768011) (lf 129207314768011)) (node (lf 1827033) (lf 1157554856136638478) (lf 1827033) (lf 1827033))) (node (node (lf 113809185431691) (lf 3211591) (lf 1071933684510654476) (lf 113809185431691)) (node (lf 16174686377) (lf 6715371531134182948888) (lf 9076870032243798425638) (lf 16174686377)) (node (lf 7583965261) (lf 9298077843139431333934) (lf 7583965261) (lf 7583965261)) (node (lf 69826438094895) (lf 115459526115354) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 810733705035423890) (lf 3219847) (lf 115458251046926) (lf 810733705035423890)) (node (lf 499739) (lf 7896161310237346398232) (lf 115462009143366) (lf 499739)) (node (lf 47834326425623) (lf 9298113876334496874550) (lf 47834326425623) (lf 47834326425623)) (node (lf 69827109511255) (lf 134151224066116) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 990879889489035404) (lf 1135014320561684532) (lf 9224443974938138624020) (lf 990879889489035404)) (node (lf 1515681) (lf 7896125283639350624284) (lf 1515681) (lf 1515681)) (node (lf 138003676356819) (lf 91270270689318) (lf 138003676356819) (lf 138003676356819)) (node (lf 139104664527069) (lf 5460866824533992112136) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 110512261177481) (lf 3490077) (lf 8707809033486695284744) (lf 110512261177481)) (node (lf 11068532865974057410572) (lf 7379508356586416799760) (lf 1126015363751493658) (lf 11068532865974057410572)) (node (lf 130306155323595) (lf 8043600163634562908200) (lf 130306155323595) (lf 130306155323595)) (node (lf 1892547) (lf 81368424128532) (lf 1892547) (lf 1892547))) (node (node (lf 1187857) (lf 3490125) (lf 137448349712396) (lf 1187857)) (node (lf 1098981675520925844) (lf 7600842268271616311320) (lf 13556596786) (lf 1098981675520925844)) (node (lf 1728595) (lf 7527091336166825705524) (lf 1728595) (lf 1728595)) (node (lf 9372026984762366017742) (lf 141298384797734) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 87421443301511) (lf 878288798419763216) (lf 82473304375316) (lf 87421443301511)) (node (lf 8389107765) (lf 6198817663272125448220) (lf 130855440597066) (lf 8389107765)) (node (lf 135804116164759) (lf 9150539933640156676168) (lf 135804116164759) (lf 135804116164759)) (node (lf 135805995245751) (lf 1062960569982205985) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 105014031999119) (lf 981896882039767116) (lf 9224119716864478986262) (lf 105014031999119)) (node (lf 5704818693) (lf 9372080982320913285148) (lf 5704818693) (lf 5704818693)) (node (lf 6241820701) (lf 17248092168) (lf 6241820701) (lf 6241820701)) (node (lf 140204578824383) (lf 7305550239107557474312) (lf 140204578824383) (lf 140204578824383))))) (node (node (node (node (lf 4630683653) (lf 3260675) (lf 7453160220494521352200) (lf 4630683653)) (node (lf 12081004712) (lf 5829855753602429288464) (lf 9076707893861119770646) (lf 12081004712)) (node (lf 8486430125394151096454) (lf 7600869293167915466782) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 8523604055) (lf 1157540562351046668) (lf 8523604055) (lf 8523604055))) (node (node (lf 95117487743115) (lf 3391789) (lf 7748299120674179547148) (lf 95117487743115)) (node (lf 105015105872015) (lf 6641530511643681980440) (lf 909818389160558630) (lf 105015105872015)) (node (lf 100949364644900102929432590) (lf 9150548923247225389096) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16846250187) (lf 88520752922646) (lf 16846250187) (lf 16846250187))) (node (node (lf 7674638256168252850316) (lf 3408225) (lf 1098956382188814350) (lf 7674638256168252850316)) (node (lf 135801968320663) (lf 7896026202248525037592) (lf 1108019656671526962) (lf 135801968320663)) (node (lf 46734814781461) (lf 9298086853637220974644) (lf 46734814781461) (lf 46734814781461)) (node (lf 16846348531) (lf 111061479538738) (lf 16846348531) (lf 16846348531))) (node (node (lf 84628054252200188107194376) (lf 878288799225069596) (lf 909808493555761172) (lf 84628054252200188107194376)) (node (lf 8523341855) (lf 7379472334386467536924) (lf 137454792163436) (lf 8523341855)) (node (lf 8120901657) (lf 9150539936938691559502) (lf 8120901657) (lf 8120901657)) (node (lf 2056315) (lf 1157559258746617938) (lf 2056315) (lf 2056315)))) (node (node (node (lf 10134610055) (lf 3211535) (lf 747672308289945608) (lf 10134610055)) (node (lf 127005875314855) (lf 7895909104260166680592) (lf 1125991174495322138) (lf 127005875314855)) (node (lf 1663051) (lf 8043681222930297585694) (lf 1663051) (lf 1663051)) (node (lf 778321) (lf 747686058359308302) (lf 778321) (lf 778321))) (node (node (lf 25839664226311) (lf 3359035) (lf 747674508521160716) (lf 25839664226311)) (node (lf 7583703085) (lf 7526983234382605828120) (lf 115459861659686) (lf 7583703085)) (node (lf 131406606491791) (lf 8043600166933097791534) (lf 131406606491791) (lf 131406606491791)) (node (lf 139104396091565) (lf 141298384551962) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 10182981059645284720644) (lf 3539313) (lf 891790796243107854) (lf 10182981059645284720644)) (node (lf 12416639157) (lf 7822338305145354944536) (lf 15838576708) (lf 12416639157)) (node (lf 1098999269854716114) (lf 9298276004821570879540) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 134706483601589) (lf 137447611514930) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 1270064574955225115) (lf 900827139132686376) (lf 8707773011286746021908) (lf 1270064574955225115)) (node (lf 401441) (lf 7822239228152575868956) (lf 401441) (lf 401441)) (node (lf 52232909840411) (lf 9372081013107238862932) (lf 52232909840411) (lf 52232909840411)) (node (lf 1144052310303654106) (lf 1157555961956515948) (lf 1144052310303654106) (lf 1144052310303654106)))) (node (node (node (lf 40134926082057) (lf 3375385) (lf 909801896486141960) (lf 40134926082057)) (node (lf 12416524455) (lf 7379454313390888255504) (lf 135247849619482) (lf 12416524455)) (node (lf 8634058123378647646346) (lf 9371927861033094037534) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 1810649) (lf 1107974028549603342) (lf 1810649) (lf 1810649))) (node (node (lf 113811198713999) (lf 3342663) (lf 9002902897670079692812) (lf 113811198713999)) (node (lf 1482805) (lf 7822176175558769311768) (lf 557106) (lf 1482805)) (node (lf 7583965201) (lf 8043735274921919152174) (lf 7583965201) (lf 7583965201)) (node (lf 140203907735783) (lf 129753177489434) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 954862087519273109) (lf 3441021) (lf 129751902421006) (lf 954862087519273109)) (node (lf 417819) (lf 9371900836136794882072) (lf 130855172161606) (lf 417819)) (node (lf 65426780905495) (lf 9372026953419035902006) (lf 65426780905495) (lf 65426780905495)) (node (lf 1684412239320891446) (lf 909835987185123398) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 1302559) (lf 954870335600754742) (lf 82467935698966) (lf 1302559)) (node (lf 2105505) (lf 9371873816738053865500) (lf 2105505) (lf 2105505)) (node (lf 999920078253867210) (lf 725157614459142152) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 9445872513899808129212) (lf 630578717978099720) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 900812294115631238) (lf 3522847) (lf 135249057988616) (lf 900812294115631238)) (node (lf 12684992653) (lf 9371765723749927010320) (lf 16509747226) (lf 12684992653)) (node (lf 130305886871693) (lf 7600959370658021179432) (lf 130305886871693) (lf 130305886871693)) (node (lf 133056612319426) (lf 909808493555621908) (lf 133056612319426) (lf 133056612319426))) (node (node (lf 26939175854089) (lf 3539279) (lf 666610814739972110) (lf 26939175854089)) (node (lf 65424767508503) (lf 9150368770466037219352) (lf 1062964968028782642) (lf 65424767508503)) (node (lf 185823505596499) (lf 9297978767246163886132) (lf 185823505596499) (lf 185823505596499)) (node (lf 9372026984762097385646) (lf 945847192018108454) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 118207768879239) (lf 963877532305375248) (lf 81368424071188) (lf 118207768879239)) (node (lf 12685058221) (lf 6715326497336932417564) (lf 9076897073632771997770) (lf 12685058221)) (node (lf 135804116066455) (lf 9298122893429356281928) (lf 135804116066455) (lf 135804116066455)) (node (lf 135805189939383) (lf 1071967772794011722) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 855771900802154638) (lf 981897981551394894) (lf 945838390623223830) (lf 855771900802154638)) (node (lf 43435608825863) (lf 7822176178857304195102) (lf 43435608825863) (lf 43435608825863)) (node (lf 14832853205) (lf 1107974028146950152) (lf 14832853205) (lf 14832853205)) (node (lf 9445881521099733975230) (lf 8707502788712033533960) (lf 9445881521099733975230) (lf 9445881521099733975230)))))) (node (node (node (node (node (lf 1204359) (lf 1056893) (lf 5534689829625983565832) (lf 1204359)) (node (lf 1318945) (lf 1117009268907638868) (lf 1107967979624480790) (lf 1318945)) (node (lf 1468220762757849094) (lf 7527046288075924013086) (lf 1468220762757849094) (lf 1468220762757849094)) (node (lf 16980353237) (lf 1157503178955145228) (lf 16980353237) (lf 16980353237))) (node (node (lf 13624270987) (lf 3326247) (lf 9224434961141814099976) (lf 13624270987)) (node (lf 1433647) (lf 8855337954478412857360) (lf 1108016358136594458) (lf 1433647)) (node (lf 1062963875027697804) (lf 9150485872852442087464) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 16040911047) (lf 10805739540) (lf 16040911047) (lf 16040911047))) (node (node (lf 82209907429036952849072140) (lf 3293523) (lf 675618012786769934) (lf 82209907429036952849072140)) (node (lf 65425170161687) (lf 7527082313574408159256) (lf 15838576690) (lf 65425170161687)) (node (lf 120410819158163) (lf 9150485879449511854132) (lf 120410819158163) (lf 120410819158163)) (node (lf 132507192107217) (lf 1071947978161569825) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 118209782210711) (lf 878288798956634136) (lf 1125981278890573844) (lf 118209782210711)) (node (lf 16980091037) (lf 7895918118056491204636) (lf 137453047332946) (lf 16980091037)) (node (lf 9076798002144061472918) (lf 9372026963314640552008) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 9372063017957162926262) (lf 1157560357721391178) (lf 9372063017957162926262) (lf 9372063017957162926262)))) (node (node (node (lf 4764803079) (lf 3350935) (lf 9076473698983914684424) (lf 4764803079)) (node (lf 30239724216359) (lf 7600743184681767469072) (lf 134150485868566) (lf 30239724216359)) (node (lf 44535120437257) (lf 9297969747952281223198) (lf 44535120437257) (lf 44535120437257)) (node (lf 14967070935) (lf 1157555955514064908) (lf 14967070935) (lf 14967070935))) (node (node (lf 95118293082253) (lf 3522863) (lf 675616914483101708) (lf 95118293082253)) (node (lf 1071961176731410598) (lf 7822122132363240767512) (lf 1107976775717650470) (lf 1071961176731410598)) (node (lf 114912858267791) (lf 9372080988917983051816) (lf 114912858267791) (lf 114912858267791)) (node (lf 7584194605) (lf 1157536164975558678) (lf 7584194605) (lf 7584194605))) (node (node (lf 14161207443) (lf 3539297) (lf 91268994875406) (lf 14161207443)) (node (lf 9076653869361651826838) (lf 9371765728147973521432) (lf 1098987168514752580) (lf 9076653869361651826838)) (node (lf 102762974726248130400632900) (lf 9371900851529957670964) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 8389599349) (lf 1318962) (lf 8389599349) (lf 8389599349))) (node (node (lf 119307280507017) (lf 981891931620196380) (lf 1098959680723894292) (lf 119307280507017)) (node (lf 17114325167) (lf 9371729701549977747484) (lf 137455329034356) (lf 17114325167)) (node (lf 14564368585) (lf 9372026966613175435342) (lf 14564368585) (lf 14564368585)) (node (lf 140204713140467) (lf 15972810785) (lf 140204713140467) (lf 140204713140467)))) (node (node (node (lf 13356032135) (lf 3408145) (lf 9076545756577952743432) (lf 13356032135)) (node (lf 1035927981531660455) (lf 6641539514444890226704) (lf 129749620244506) (lf 1035927981531660455)) (node (lf 120410416455883) (lf 8043699237328807100446) (lf 120410416455883) (lf 120410416455883)) (node (lf 761889) (lf 88520216051726) (lf 761889) (lf 761889))) (node (node (lf 43433863667727) (lf 3473729) (lf 909804095509250060) (lf 43433863667727)) (node (lf 11879702697) (lf 8855148807692109463576) (lf 9224317884044176670758) (lf 11879702697)) (node (lf 8781650092566125265038) (lf 7600959373956556062766) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1080994218401956012) (lf 8657600538) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 99516339626131) (lf 3408249) (lf 1098956382189158414) (lf 99516339626131)) (node (lf 12416622745) (lf 7822347312344609701912) (lf 1108015258624950340) (lf 12416622745)) (node (lf 1098999269854716052) (lf 9150485880549023481910) (lf 1098999269854716052) (lf 1098999269854716052)) (node (lf 1135043461982863572) (lf 115459526115396) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 85837127663781805736280084) (lf 927848737299611694) (lf 129752305074196) (lf 85837127663781805736280084)) (node (lf 1564833) (lf 7600959364060951412764) (lf 1564833) (lf 1564833)) (node (lf 104576584825608357357961290) (lf 9372026973210245202010) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 114852675792889672658288700) (lf 1157559260625666158) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 92918464454791) (lf 3522841) (lf 1125974681821151240) (lf 92918464454791)) (node (lf 12416524425) (lf 7379472327789397770256) (lf 1071965570347876378) (lf 12416524425)) (node (lf 42336231399437) (lf 7379508369780556333096) (lf 42336231399437) (lf 42336231399437)) (node (lf 2105561) (lf 88520618360852) (lf 2105561) (lf 2105561))) (node (node (lf 113811198828687) (lf 3195211) (lf 115458116829196) (lf 113811198828687)) (node (lf 93091568025198314593337364) (lf 9297915701458217795608) (lf 137447141310514) (lf 93091568025198314593337364)) (node (lf 14027432137) (lf 9371909855430677545006) (lf 14027432137) (lf 14027432137)) (node (lf 140203773485263) (lf 141303619682330) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 47832447049751) (lf 3383707) (lf 9224443971639603740686) (lf 47832447049751)) (node (lf 1548349) (lf 9371909843336049639448) (lf 9224434995226674561094) (lf 1548349)) (node (lf 135804250415303) (lf 7822347338732888768584) (lf 135804250415303) (lf 135804250415303)) (node (lf 140204444672231) (lf 1071965573770756166) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 52231030431767) (lf 927851487487967304) (lf 1107967979624284182) (lf 52231030431767)) (node (lf 46734412161093) (lf 9298122869240100470812) (lf 46734412161093) (lf 46734412161093)) (node (lf 1810525) (lf 747686057956655112) (lf 1810525) (lf 1810525)) (node (lf 115457138711704186634616894) (lf 9076428662987640897544) (lf 115457138711704186634616894) (lf 115457138711704186634616894))))) (node (node (node (node (lf 1597587) (lf 2105597) (lf 81372987424776) (lf 1597587)) (node (lf 270353) (lf 1135024766928781398) (lf 10066886678) (lf 270353)) (node (lf 118210990497927) (lf 7379481342685233922078) (lf 118210990497927) (lf 118210990497927)) (node (lf 16980353181) (lf 1157507577001721868) (lf 16980353181) (lf 16980353181))) (node (node (lf 24740957921293) (lf 3506473) (lf 639588117464072204) (lf 24740957921293)) (node (lf 4228243471) (lf 9298113855443775946768) (lf 1126035154961088538) (lf 4228243471)) (node (lf 1695823) (lf 8855364989270316662824) (lf 1695823) (lf 1695823)) (node (lf 15503777959) (lf 1157559254585868308) (lf 15503777959) (lf 15503777959))) (node (node (lf 97316511015053) (lf 3539285) (lf 8707538820807587446798) (lf 97316511015053)) (node (lf 93696104730989123407757334) (lf 8043591147639215128600) (lf 16778215474) (lf 93696104730989123407757334)) (node (lf 8043744303020015894674) (lf 7896125296833490157620) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1153054011731837104) (lf 1157562554328760358) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 7896026202252887867526) (lf 918841536568459288) (lf 91269397528596) (lf 7896026202252887867526)) (node (lf 516127) (lf 9297870667660967264284) (lf 9003083080138081812562) (lf 516127)) (node (lf 5973401673) (lf 9298113888429124780108) (lf 5973401673) (lf 5973401673)) (node (lf 13872528070710259286072) (lf 14093918290) (lf 13872528070710259286072) (lf 13872528070710259286072)))) (node (node (node (lf 2617434119) (lf 3514795) (lf 74771354304520) (lf 2617434119)) (node (lf 1324083581899038726) (lf 9371630615761105649680) (lf 91262820859930) (lf 1324083581899038726)) (node (lf 119310502125705) (lf 8043600158137004769310) (lf 119310502125705) (lf 119310502125705)) (node (lf 14967038159) (lf 725160913396727822) (lf 14967038159) (lf 14967038159))) (node (node (lf 774704907479523466) (lf 3326259) (lf 76969169600524) (lf 774704907479523466)) (node (lf 1071961176664227982) (lf 9371648634557661675544) (lf 108862791794726) (lf 1071961176664227982)) (node (lf 113813078204559) (lf 9371873825534146887724) (lf 113813078204559) (lf 113813078204559)) (node (lf 8389501005) (lf 1157554856673509398) (lf 8389501005) (lf 8389501005))) (node (node (lf 29139004497941) (lf 3309935) (lf 945833992576712718) (lf 29139004497941)) (node (lf 3825655833) (lf 7896107267041817853976) (lf 1107996566926999620) (lf 3825655833)) (node (lf 102762974726248130400518164) (lf 9371909858729212428340) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 66528305913909) (lf 141303216980018) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 7969822190145161576596) (lf 878297595452440606) (lf 945837291111743508) (lf 7969822190145161576596)) (node (lf 516153) (lf 7822230220953321111580) (lf 516153) (lf 516153)) (node (lf 14564270233) (lf 9298122900026426048596) (lf 14564270233) (lf 14564270233)) (node (lf 140204578857179) (lf 17248977012) (lf 140204578857179) (lf 140204578857179)))) (node (node (node (lf 22541129293829) (lf 3178773) (lf 909801896485994504) (lf 22541129293829)) (node (lf 1384489) (lf 7822131135164449013776) (lf 137447141163034) (lf 1384489)) (node (lf 129206375243915) (lf 8043735266125826129950) (lf 129206375243915) (lf 129206375243915)) (node (lf 663585) (lf 9529729038) (lf 663585) (lf 663585))) (node (node (lf 9961593105864873598982) (lf 3178821) (lf 1125976880844259340) (lf 9961593105864873598982)) (node (lf 11879686289) (lf 6346436649659320827928) (lf 135251071254566) (lf 11879686289)) (node (lf 7583965263) (lf 8855337970971087274030) (lf 7583965263) (lf 7583965263)) (node (lf 69826572574799) (lf 141300532297754) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 117108525703317) (lf 3506553) (lf 9224263827654508593166) (lf 117108525703317)) (node (lf 16711622809) (lf 9150512885654113337368) (lf 7748542346939895201862) (lf 16711622809)) (node (lf 48934106488855) (lf 7896134305132256542774) (lf 48934106488855) (lf 48934106488855)) (node (lf 1135041812513849524) (lf 141303082745924) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 121506572181645) (lf 900827139937992756) (lf 8781713109969049321492) (lf 121506572181645)) (node (lf 1548449) (lf 9298059818845317169180) (lf 1548449) (lf 1548449)) (node (lf 138003542139091) (lf 9372081032898448162936) (lf 138003542139091) (lf 138003542139091)) (node (lf 139105067245789) (lf 1157560360539963508) (lf 139105067245789) (lf 139105067245789)))) (node (node (node (lf 110512261111943) (lf 3391773) (lf 111059801817096) (lf 110512261111943)) (node (lf 1417261) (lf 7895990169053459496976) (lf 14093533210) (lf 1417261)) (node (lf 100344827939109294114947140) (lf 7600878305864728363048) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 9445732885817342951584) (lf 88520618557460) (lf 9445732885817342951584) (lf 9445732885817342951584))) (node (node (lf 7600842271574581174410) (lf 3342667) (lf 130851279847436) (lf 7600842271574581174410)) (node (lf 12685058197) (lf 6715398552731947221016) (lf 1071965570347876402) (lf 12685058197)) (node (lf 14027399313) (lf 9372062977818008420398) (lf 14027399313) (lf 14027399313)) (node (lf 140203773452463) (lf 141304022384666) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 87421443301523) (lf 3539327) (lf 675621312529612820) (lf 87421443301523)) (node (lf 1024061) (lf 9372026936926361485336) (lf 8707809069770579001418) (lf 1024061)) (node (lf 122609976631447) (lf 7896161336625625464904) (lf 122609976631447) (lf 122609976631447)) (node (lf 136905775308983) (lf 945866983227408458) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 86441664369572614550798358) (lf 1135017070347386952) (lf 7748380190965030502422) (lf 86441664369572614550798358)) (node (lf 4899512325) (lf 9371927859933582409756) (lf 4899512325) (lf 4899512325)) (node (lf 6241869853) (lf 909815644542287880) (lf 6241869853) (lf 6241869853)) (node (lf 140204578889951) (lf 6124958618387998687240) (lf 140204578889951) (lf 140204578889951))))) (node (node (node (node (lf 4630585349) (lf 3195139) (lf 675614714251886600) (lf 4630585349)) (node (lf 1319057) (lf 1144046259834699888) (lf 1107967979624628246) (lf 1319057)) (node (lf 127008023044231) (lf 6715425577628246376478) (lf 127008023044231) (lf 127008023044231)) (node (lf 8523604059) (lf 88520081686540) (lf 8523604059) (lf 8523604059))) (node (node (lf 9887797112474236461060) (lf 3260715) (lf 666609714020384780) (lf 9887797112474236461060)) (node (lf 97318524477583) (lf 6198808653873847435288) (lf 11140481062) (lf 97318524477583)) (node (lf 52232104501263) (lf 9298113868637915480104) (lf 52232104501263) (lf 52232104501263)) (node (lf 15906726091) (lf 1157516373765963798) (lf 15906726091) (lf 15906726091))) (node (node (lf 97316510998665) (lf 3539291) (lf 78069889187854) (lf 97316510998665)) (node (lf 105015642742935) (lf 7527091320773662916632) (lf 1126029657402867762) (lf 105015642742935)) (node (lf 1744981) (lf 9371864822732938641460) (lf 1744981) (lf 1744981)) (node (lf 16577896691) (lf 108862456250418) (lf 16577896691) (lf 16577896691))) (node (node (lf 13745439023113) (lf 981891931351760920) (lf 9224119715764967358484) (lf 13745439023113)) (node (lf 8523341879) (lf 7822176177757792567324) (lf 130857722298476) (lf 8523341879)) (node (lf 8120901717) (lf 9372026965513663807564) (lf 8120901717) (lf 8120901717)) (node (lf 9445854497302812229816) (lf 1071972170840522834) (lf 9445854497302812229816) (lf 9445854497302812229816)))) (node (node (node (lf 10134560903) (lf 3211529) (lf 1062924286098096136) (lf 10134560903)) (node (lf 96218610196615) (lf 7379400270195359711248) (lf 11140382746) (lf 96218610196615)) (node (lf 118760746303624) (lf 7600959365160463040542) (lf 118760746303624) (lf 118760746303624)) (node (lf 14966972575) (lf 88520215707662) (lf 14966972575) (lf 14966972575))) (node (node (lf 918828892453732493) (lf 3359031) (lf 1071933684510310412) (lf 918828892453732493)) (node (lf 7583703087) (lf 6641539518842936737816) (lf 111061815083046) (lf 7583703087)) (node (lf 131406606491847) (lf 7379508373079091216430) (lf 131406606491847) (lf 131406606491847)) (node (lf 139104127639725) (lf 1157560354231730198) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 46732801187861) (lf 3457393) (lf 1098956382189010958) (lf 46732801187861)) (node (lf 3825541145) (lf 9298059816646293913624) (lf 1098993765584617540) (lf 3825541145)) (node (lf 134704470319253) (lf 9150666023434607001652) (lf 134704470319253) (lf 134704470319253)) (node (lf 136905641320629) (lf 135248588226610) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 50029859676187) (lf 954870333990141982) (lf 1125981278890917908) (lf 50029859676187)) (node (lf 499745) (lf 9371756723147742019612) (lf 499745) (lf 499745)) (node (lf 51133398278171) (lf 9371927890719907987540) (lf 51133398278171) (lf 51133398278171)) (node (lf 1144052860663513306) (lf 17249026170) (lf 1144052860663513306) (lf 1144052860663513306)))) (node (node (node (lf 22541666230281) (lf 3211543) (lf 1098953083654127624) (lf 22541666230281)) (node (lf 10920724719606218145800) (lf 9297870661063897497616) (lf 557082) (lf 10920724719606218145800)) (node (lf 8634058124478226456770) (lf 8855419026968287068190) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 1827025) (lf 1071945231530573838) (lf 1827025) (lf 1827025))) (node (node (lf 113809185431687) (lf 3227975) (lf 1107962482066489356) (lf 113809185431687)) (node (lf 16174686353) (lf 7379454317788934766616) (lf 108856349327410) (lf 16174686353)) (node (lf 5436448785) (lf 7822347324439237607470) (lf 5436448785) (lf 5436448785)) (node (lf 1648386740367253550) (lf 141301337702426) (lf 1648386740367253550) (lf 1648386740367253550))) (node (node (lf 954848893111279762) (lf 3375485) (lf 8707809036785230168078) (lf 954848893111279762)) (node (lf 8254890011) (lf 8043735262827291246616) (lf 9002956972751445442630) (lf 8254890011)) (node (lf 65426781003799) (lf 9371900852629469298742) (lf 65426781003799) (lf 65426781003799)) (node (lf 69827109511223) (lf 135250735710276) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 990895282853224596) (lf 1144021519816441908) (lf 9076897043945958047764) (lf 990895282853224596)) (node (lf 2105529) (lf 8043699236229295472668) (lf 2105529) (lf 2105529)) (node (lf 138003676356811) (lf 141303619682337) (lf 138003676356811) (lf 138003676356811)) (node (lf 139104664527037) (lf 5534653800828964536328) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 110512261243017) (lf 3522845) (lf 129751499767816) (lf 110512261243017)) (node (lf 11879686285) (lf 7822230214356251344912) (lf 15838576666) (lf 11879686285)) (node (lf 114912724082829) (lf 9150404808059149271080) (lf 114912724082829) (lf 114912724082829)) (node (lf 1990891) (lf 88520618704916) (lf 1990891) (lf 1990891))) (node (node (lf 9346855575561) (lf 3359055) (lf 9076897039547911536652) (lf 9346855575561)) (node (lf 1499191) (lf 7822203197156533583896) (lf 1071967769371164722) (lf 1499191)) (node (lf 50033618231379) (lf 7822239241346715402292) (lf 50033618231379) (lf 50033618231379)) (node (lf 9372026984762366017710) (lf 891803996489564198) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 100615985504407) (lf 900827137522073616) (lf 9224047658170929299476) (lf 100615985504407)) (node (lf 4094009373) (lf 6346391615862070296604) (lf 134153975529546) (lf 4094009373)) (node (lf 135804653068487) (lf 9298113886230101524552) (lf 135804653068487) (lf 135804653068487)) (node (lf 140204310323415) (lf 1062960573539254346) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 122606218043535) (lf 1135019269370642508) (lf 82467935895574) (lf 122606218043535)) (node (lf 11953868503918762827780) (lf 6641584558137745408030) (lf 11953868503918762827780) (lf 11953868503918762827780)) (node (lf 8389369933) (lf 1062938031873163272) (lf 8389369933) (lf 8389369933)) (node (lf 140204310388959) (lf 7453124191697502322696) (lf 140204310388959) (lf 140204310388959))))) (node (node (node (node (lf 1105927) (lf 3285391) (lf 7748308125674411048968) (lf 1105927)) (node (lf 1409192) (lf 6346364587667236257808) (lf 8707809041183276679190) (lf 1409192)) (node (lf 8486466154191170060422) (lf 7822230222052832739358) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 6376054815) (lf 10805673996) (lf 6376054815) (lf 6376054815))) (node (node (lf 112709673787531) (lf 3440941) (lf 81373255860236) (lf 112709673787531)) (node (lf 131404458746023) (lf 6715317487938654404632) (lf 945847186716393510) (lf 131404458746023)) (node (lf 114912858300615) (lf 9298122875837170237480) (lf 114912858300615) (lf 114912858300615)) (node (lf 1126030764565946570) (lf 141297311055894) (lf 1126030764565946570) (lf 1126030764565946570))) (node (node (lf 7674638256168252850312) (lf 3440993) (lf 1125977980355690510) (lf 7674638256168252850312)) (node (lf 855785096552431766) (lf 8043600154838469885976) (lf 1126034055449444402) (lf 855785096552431766)) (node (lf 64327135158293) (lf 7896161325630509187124) (lf 64327135158293) (lf 64327135158293)) (node (lf 16577880275) (lf 115454224252961) (lf 16577880275) (lf 16577880275))) (node (node (lf 84122774184073) (lf 878300893853155356) (lf 945837291111596052) (lf 84122774184073)) (node (lf 12819292335) (lf 7527046286976412385308) (lf 134156391448686) (lf 12819292335)) (node (lf 14564384981) (lf 9298113889528636407886) (lf 14564384981) (lf 14564384981)) (node (lf 69827377979483) (lf 1108000967859552338) (lf 69827377979483) (lf 69827377979483)))) (node (node (node (lf 11208351879) (lf 3244303) (lf 747672309497905160) (lf 11208351879)) (node (lf 127004935774343) (lf 8043483056850111528976) (lf 4563812378) (lf 127004935774343)) (node (lf 50033081294923) (lf 8855337962174994251806) (lf 50033081294923) (lf 50033081294923)) (node (lf 778273) (lf 1157516373229092878) (lf 778273) (lf 778273))) (node (node (lf 25840603766799) (lf 3350935) (lf 91268860657676) (lf 25840603766799)) (node (lf 3288670225) (lf 7600770210677578252312) (lf 8707809049979369701414) (lf 3288670225)) (node (lf 8781650092566125297862) (lf 9150404811357684154414) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 132507057627309) (lf 10804936730) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 10182981059645553156100) (lf 3252619) (lf 909805195021025294) (lf 10182981059645553156100)) (node (lf 12416639145) (lf 7896125281440327368728) (lf 15972810820) (lf 12416639145)) (node (lf 990910679573217428) (lf 9372080995515052818484) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 139104933028053) (lf 108862456250436) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 1286173) (lf 954870334661230632) (lf 9002920916466635718676) (lf 1286173)) (node (lf 96718788214909369626001440) (lf 8043600157037493141532) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 67626072694859) (lf 9298140915524447191126) (lf 67626072694859) (lf 67626072694859)) (node (lf 2072701) (lf 1157559260491448428) (lf 2072701) (lf 2072701)))) (node (node (node (lf 79791760533807327459983364) (lf 3408153) (lf 9127362568) (lf 79791760533807327459983364)) (node (lf 11342766217) (lf 7600815242275805528080) (lf 137447141310490) (lf 11342766217)) (node (lf 8634058124478159274122) (lf 9372026940224896368670) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1810641) (lf 1157560353694859278) (lf 1810641) (lf 1810641))) (node (node (lf 96217938911371) (lf 3457353) (lf 9076689873965052117004) (lf 96217938911371)) (node (lf 31339638579221) (lf 7895963151853741735960) (lf 129749620391986) (lf 31339638579221)) (node (lf 14027448525) (lf 8855392014166615818286) (lf 14027448525) (lf 14027448525)) (node (lf 132507192058063) (lf 141303082745882) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 1237015) (lf 3473789) (lf 130851414065166) (lf 1237015)) (node (lf 1007667) (lf 8043744270026546003992) (lf 134153707094086) (lf 1007667)) (node (lf 103367511432038939215151126) (lf 9298276005921082507318) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1684415537855774774) (lf 945864784204152902) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 17044242358287) (lf 963877534855512118) (lf 10066542614) (lf 17044242358287)) (node (lf 9445588753034933305504) (lf 7896161312436369653788) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 1126021967399051474) (lf 1157503178686709768) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 9445872510601273245884) (lf 630578719186059272) (lf 9445872510601273245884) (lf 9445872510601273245884)))) (node (node (node (lf 900812294652502150) (lf 3211559) (lf 137448081276936) (lf 900812294652502150)) (node (lf 15906349229) (lf 7527172381168909221904) (lf 16778215450) (lf 15906349229)) (node (lf 130306155323533) (lf 7822320299542938452008) (lf 130306155323533) (lf 130306155323533)) (node (lf 958573) (lf 909815645347594260) (lf 958573) (lf 958573))) (node (node (lf 44531361898505) (lf 3162451) (lf 81373390077966) (lf 44531361898505)) (node (lf 30239992635415) (lf 9297942723055982067736) (lf 1071972167417741362) (lf 30239992635415)) (node (lf 120410953392339) (lf 9371765743541136310324) (lf 120410953392339) (lf 120410953392339)) (node (lf 9372022478413690945710) (lf 11140382753) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 118209782161559) (lf 981891930814890000) (lf 891794094777647124) (lf 118209782161559)) (node (lf 12685058205) (lf 7379409283991684235292) (lf 129756465823826) (lf 12685058205)) (node (lf 9076798002144061571270) (lf 9371909869724328706120) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 9372063017957968363734) (lf 1098989367538040865) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 999887088878010510) (lf 1080977173353726030) (lf 10066739222) (lf 999887088878010510)) (node (lf 47834057990151) (lf 7895963155152276619294) (lf 47834057990151) (lf 47834057990151)) (node (lf 14832853197) (lf 1157560353292206088) (lf 14832853197) (lf 14832853197)) (node (lf 9445881521099197104318) (lf 8781289765007005958152) (lf 9445881521099197104318) (lf 9445881521099197104318)))))))
set_option maxRecDepth 524288 in
private def p37946 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1cc4a248acaa8e306fca385469835650c4a3481430b5e0dcc60c5473842a50c433383de9ce706fc1b6946915622aec7399471843251be273815d0b4e10eaa34c215035650c40a181450b5e16c460c8c3918820cd42fa872f28cf072c174887128c7252c459545d8e3a19f2a28c0b9042251740fe422b83be057c026804f01fa083c05c8015002608aca22c32b0786516c1b6946915620d1419f8ab728ce2ae2115c22b037e077c0af8051009a013c07e820f01ea02e400a80170026012ca2883c728c651745588abb28de5112a35c7af0bc151760dc945ca8c706fc0d594310caa197433285ab0b5e07fc0ad8bfb187217d410c80b7015e3014042837728d551460df815f28b6518c5588abb28de39cca2880b69ce70b3413e8e72a8df055c0aa946d8b4e515e10c9457016d518e0df8215035650c4a31865d0cca16ac2d780b7015e301461c808506ee17d4a35c48303961a8443a8275105e228aa34c36d06560d1c1a5834117ee2fe4a33c2d90716191632282e2a8cb1a3c33e5463842a50c433385ab0b5e056c5fd946186fa0b341ef5451a8be516c1b6945115662ac455d825b09ce39cc1e8822307022b2c2fd81cb10e620b445082750d421aac38a8ac6a8bf08540d5545d878e02e40ff83a50caa18b431b943115f6030c5a5545b842207f2a2cc5a728af139c21d54558d2a19f2a29c6710f7951461ae91889ce70d747378e7307bd513e43a83bf105e2322736ce6b1cda0f7aa26c62d0bb9512e1a58220a893182c3ef544795ce50cc644544586ba4662a21c015235951061f08047002150fe175943d84ba0882a1ac155286a056aa1dcc0f28662ad2a1cc68f049950de1d387b4912f24b444b54358b5650c2a19c2150b5e06c2a18c215036120f641e895511cd50be33a868d0d160124008542d91d2240a46bd42311ad50ae9d988e6a8531a1c33e541786f6505aa13c0cf284b2204a11c93f107d1fae402861d0fd55086342867ca83f1fb43428788a83b0494008541b8d3219f220cc3e10831506640287eaa82f201c2fd83bf0396230c4ad886e9ce3202c381887f877e24dc49c88c6845708ac027828b00020bee798826c8457013c02681df051608ac18282fb05fe03f41078015002609bc1bb887f039621bc4398829105a230c45083bf04ea19fc00a8e709e634f244494e719e6239c4a0ac2f3044521fe0ef804d0002013c145822b05fe004c13781bf01ea005c2f785f9045e21fc40c88e70886432c057808525b1191645888b3105220ac4618871077e19140e5422b800208ac0b49413910621664968858a823198432c83dd0792177c0938200a81f0f6c1e4869b054d503633583dd07b602ac08e53fda7fa100a44dc91911b5209e413889aa8172264a04c0031043208c4104ceb99d6100aa03c827110d501644384071253209c46e481f903e1a64407880d1252500e38e87b4a803255441e53ef8ae601140c94929903e1a64409880f101a4fbc40f8699101e203449487b8a7fb236c48c88849253123c494881f27fa17642568f631f6600cc34c8813101e203418087b50ce61bdc1438233110a208c46d840727ff154c7c853fd903e1a64407880d0cc219649f385dc9253207c34c880f101a24a49f38f249e33049c00849299e72207c9fe892909ea198432c85b31e3217729fec6991026203c40693efa7de1bd278cc48f096a12b47228f1900564fee2a9840709fa4fde46a8955120124a640f8699101e20343dc48e9927e23a240fc80f101a24a43dc881f1e514fc64a9884ea7df19cc3da4d518daa1b446a853e9806e0042483c919120d4f7e4968904903f4fa449493ef0e321c747c88faf27e208941e483d7064216cc9ef881f112e19fc3418f5127ee3e929fcc03304614fde409880f0d8a09bc9fac28d04d94f7e408880f1156241416d93df09f54fc618093f11f9d4fce0918010a7e31a0c7ac53ef9252203c40687b4a7db241c48c88aca7d700ac1498232a7d324a4407880d27cf1c843da53e592aa22a29f1c50700214f860e08019027d4f7e39787311abd4f764548955005e21fc11853db85fe3ada9ecce2308ce3d3a9ebc14700214f56408880f0a6e1d1a9e9c92d11554f4622193cf800623a49e6c93f103501a6034811ea797043401a808301d94f269d9822e99df1d6c67753c781064f12476c91911d94f1602080109253203c40686770d2a1a743db89291dbe0d747954f4389223b3e222840719d74ef447348cf92a6233a494cf43044a0f241ed82a712521a047a84cd5902220342b8877e9253198432c85dd0b6619e433b86711022203414693c5103221fc46a8929278e1e0466a8ceb1d9e0d7478c4ceb8066124411986db080e1d6c7d94cd58cc219642ee88110b66203c66a84ff0e8e19fc7d74cd5851a19ac333865919aa00ec02084c50876106266ad3c5103224a4407866b0cc2108424784450db223b4411889904da33ac355848319a94f1e14693c5103221fc33b8671044a0f5c1e482f704660c84408880d0efe15d42b893b8a78b224c473826d088633ae409880f0d5a1acc6754f439ef61a047a153c3807a00429e0c083006a00429dfc08300214ef64aa88d4912b24fc44a53bb8ae614529dcc02f00663a8a9dbc233276b224c9d9c95510fd4ec624884069d630a3475853af851a3eaa9d6c03304654eae26c82c10e05) (ReplayFast.packedGroup 6 0x2014238837103fe195432b8633293e310c45ec78324b907fe108815f017207fa207c783285e1e0433d871f0022103c2c043658c6e07fa17ccaa116722c54402836d038621b44378833105222f446183bf06620be459a83650f3a1e943d08b31166e1d0430087daa92f525c59c54a5842207faa51c3e1081a0042a50c4c1098e1a6c37b478782be02e4a2d47838f0619cc3c3519585fe4652a4fc79b08721e6439b949d8d161e22a4dd48110d92dc6402880916e152664188926a92f2014a475495846a0c7aa47cb1508e22c126a2c15f0172012c6a293e58786516a42bd3e510ad522e4158948a90f0714a27c65110de256c48e4d458422057ca18865503fd11ce6a285e908e6340c1718d429a8b34141718d4497fb35d46808d4110120b8a183c5e908e508aea2781c283fb057c028804d009e03f410780b9002a077c11581fd0786516c1838ab1068a0cfc1a68ab71572228e5648869901211c2294c5e70c0618245628ac108e7184c294447187160b8a183c3d50656057c00a804b068e0d2c1a0834f16ea2fec5fc8bf7180616bc0d6814f17fa1cbc2cb836910120ba445888291186251c1df83070f1907f611581df00a2013402780fd01fe083c00a80170026012c14781fd152a2ac455d821311460f041e283c908e221a40eb86090c1a183c5608abd15960864559837908e521a623888a307920f140ef804d0096004c00b8015041e03fc07e804f00a208ac14781fd152a2aec5588153158208645598869157a521c239c5f129222b1c27687150d4211caa43c04b002e01340288015041e03fc07e804f03be08ac14781fd1562521c238486983be01340258017002a083c07f80fd009e0144115828f03fa2a5455888a3078211c40a382131576261c0af860d03b2028c0088869157e103402584e7086921a61e280c3287608dc134452d8426183405681d888e3228c1e081df009a012c0098017002a083c07f80fd009e0144115828f03fa2a541098ab70a5a075c2f386030c1218343078ac508e22b02296c04b002e005410780ff01fa013c026805103be08ac14781fd156e088c45183c103be01340258013002e005410780ff01fa013c028822b051e07f454a821329162b0443481d90bce180c306860f158a11c655e8acb06d2201c39887a30f8e25744af882b105a2434479852d0b8211c2434c1df009a07f40258017002a083c07f80fd009e0144115828f29162b0455d815f11465224a1d80c3157e13841e48a95042600040e780ad157a17c4a478acd0756201417b816910ae206443481bd0c2e14a456185a10c5e19ba294c58d09ee19442949493923a242e4ad890aa91f13841e48389074618d455c866f05c616b44048ac8924720bc4918650a917228c1e483c103be01340258017002a083c07f80fd009e0144115828f03fa2a541098abb1562261c0af80b90c12169c0a481d901420044a44943b01862afc270948b0cde08ec31a83aaa9130e241cf83a715722b34a3ec80505c5228e0ef804d0096004c00b8015041e03fc07e804f00a208ac14781fd152a084c558947d06fe52240eb860d0c1e086455e8acb15660de4451548983be01340258013002e005410780ff01fa013c028822b051e07f454a947d06fe084c55d8ab1130e057c0a3815315820864559889f07be0b541638ac72876030c55f948929222af4306948f03b152462f886ad08e5523e27080a30022103421a548d8caa1302a45c40d00915226026804f1562521e10c836b1565227e407881110262b2c5648ac70be60de439485970d5614bc13a890d1296227aa3ec1df009a012c00b8015041e03fc07e804f00a208ac14781fd152a51f4a42c383044523d62c585a10b5a169c5618ac915820cd439785f30ab5228e2fb86b308e709d423988a3124a23d2a3ec20f01fa01340ef822b0096005c00a80ff009e014414781fd156e51f454a82131562057c1ef82cd058e2acc135943aa8ff084c0e7947ea9072304a40c96712c951fe2708ab70cde162c2d085ad0b4e2b0c564815915820cd400581250e5e156c05985e9158a111c2ee547d802a200c406880f10222b345658ac906ea1cac19a82e9116220a44618391077d51ee401880d101e20445668acb15920e6c620c375066a1caca3c41fd8096005c00a820f01fe03f4027804d00a2077c115828f02be02e410881fd03fe0e9432a86570c6e3104a3bcaf101862caa621c7570eb62d8a620c04b08750b8e1b4832d05b20efca3b82e2986b256c4584b019602030c5a94c1995de030c58c4c0584d2011c21c437195da030c584428f82be02e410a81ab2862162c32a865d0cce16ac2d785b10b4a07fc5fd8c3b187231045bf8809029a30643978335051e156c2f885f3186a310c1c383df03b20e240568c0506e251e617483bf28ef22c44ad88c28ab72024297890b105224744a386510ab61e32147c2cd058e3014a1d837105d222c441488c3051e0efaa3ac5ad0f3150e60239438a8df51bc05854718cba10eaa25c347289551a633e87190a79514627687148457004c00b822b21a5511634a86c89ce72b2c3958ac88457077c0af8051009a013c07e820f0172005400b8013009608aca2280f5037e002c05880af041e514473983c728d22ac455d83c9078251c409484f504322adc1b9828128b22b042fa81cb10e220ac486852d0e4a)) (q (ReplayFast.packedGroup 6 0x2c2658488a119972c340b38cc516052bce27082c710221e6c47a88a10f3210e438b83a7073e5272576c0bf02be083c1b88aed09c232dc2c5865d0b4216b42d38af915fa2bdc40483350e5e0c1c2ad8afb0be22bcc2238485015a088a1b2c33510120d92171c04b002e005407f80fd009e013402881ff04560a3c1078ab705c60b1ca448cc51572332c47a8ac8999703f4107801510d13316163823504d123d61098811290a0f7a171cab70426057c10780f506e250ec1718cb70cba23d4565838703ad32de270843a952f1f9c3e389c392ca259c4ab45298426075a1cdc2cd04450b8e55b947b04260b8c56483350736162c32a865d0b42169c47a8ac315822b2c397838703b2156ca3f85f10a5a2af21cdc213156e51ec1718ac9101213844508ac3073614a4337439b866a202430886290c6a2b14566875507360d961b487a506c9228627088a085c713842d6843a851f084c0af820f035650c4a19814d029e05042c586550cba16c42d2828f017e078c4e18bfd152e0b8c19683351a8d2ff61cf949485c72a5c17188091af6059c6a342e385c62ff41b48d470e5e51e254bccf302ce340a4e1c20f1602332466589c3196e334439783351012156c18385f1199a331417ec44705f330dc2ee428f837e0a3a115c1ff03fa0144026804f01fa083c00a801305f20cac11582fd15ae2fec5c98347069e078c6339459190d0bf6195834506960d345828abb154251ac59a422b85f20f4c1e1832b03fe07f40af804d009e03f410780b9002a004c02582fd060a2ac454b80bf03c603045688adb28da08ac1b98ad3067a0d2456a82a50556059c34486f315be092c2d0862f0812161c0028007081d51b627083d707a620144058ae915c61bcc3894305868e088217ec2f903fe07f402680fd002a004c17e8304a8d7078ca2cc373101208aa322c0c301822ad2182c34b067e0d141e983c30656083c05c825d22f20a94145878715362bb417f830506e6191217ec2f906960d140fe80f5002e004c025815502ba002ca2c80b121610be60ff81fd02be0144026804f01fe083c00a801300960be417e8ad717f62e4ca1881e50b1616ac2d88c7f190e17d4404948685fb0be40ff81fd02be013402780fd041e03d400a80170026012ca198ab1017e03045688adb05fa45f2a2bc7190cf90bf60af943315620bf48584acf858a0a1217ec15f28660bf4270839f15aa059c56f85a11143102421942fd82be50cc54b836d038621cc41688a1159e002c17e80ae959f057ca198a9706da13840ab9457010a0bf456780b704ea1814a30c6a10905515e2d384e1294610ca17ec2c505f9514646a8404a85f18a4337437186e2399a9f2c6270cdd42b640994509d8f196432d83de98331c7419147158c5213842238c1888e3204c38a437181860304a1d42f986e207fc0fe8051009a03f410780f5002a005c00982f9001611c455d80bf15e250bc1118ec71d930e9c1cf94969d8f0b1c17e447185f211c400581fd002642cc07a93e49ccf2afc05f8af488e307f400a801708e245f26a2c8c3077d11c60fe801308e2005c858447186e20be407a800b009651ba17ecec921623b1423842f986e207fc0fe8051009a03f4107801500260bf41c483c10792351455d80bf15e20e9c1cf82f9292d35160fe8015002e45f41b88d4503fa004c02590b302ae169c07a94569a8b0dc40fe8015002e05548be4c1984d20a7c262447382ce2c6217ec37103fe07f4028804d01fa083c05c8015002611cc55d8aa1017e078c0f280c115e22cac1638c1905fa2bae10c8aea85fb0b1c1bb81c310da21bc419882912ca230c15282ab046a1b343798b1516722014a0c82fd077d30660aa8e671cd242541ef8aef84fa088a239c37103fe07f40268015002e004c025847322fa057c07a815728da384470982ef07be42bc163825b215a0c7c17f8787957202fc577447382aa399c734909504460b34238c27d07bd0dc60ff81fd02be014407e80ff002a005c009804b042a06aca1886550cba199433385ab0b5e16c42d2837108e202e43c38005001600348588085247e30dc92a8c1908e530de28785110e4217823c3c3c102be03d4a1794350446001c0078125247e42c492a80b10502120c239844708920d7c92f87bd0f721c643ef44739602106c1cf92510f06155492e83031a8511c6025815f03fe07f40288017002650c42d785ab042a06ac07a80b90f0e35140ad847116010dc60af820f01ea02e41b88d4507120e8ca1885a50b5e199432a8473000a003461b90b088e750c42d285b10b5e16ac332865d285e088c8588ec701620a04241844708e62ff2a17d0b127cb08640574d45a86216942d785ab0cce199432a821503561e1c0ad9461216202bc002800d186f021460cc4c1098a1a1c20f437182be50c42d780f516020e9c1b84b019602030c0608c0e960330dc05f8cc686e3057ca1885ab042a06ac3c3815b06e211c616384708f0f08540d5814304460b34a39827d21610dc60af94310b4a16bc2d586670cba195410a81ab02b6518485880af000a0034042841b08e20dc4287946b0a2111c610a81ab05de51ca1b8c25b24aa494491885550516332a0ffc15f01724f940ff43658fce520c1df41ff8422057c05c83650f0e0ea41d283a1079235140fe8051009a03f41078015002e012c60c94771602) (q (ReplayFast.packedGroup 6 0x86a1b2c04504350bf62df84fa85c7203431a866e851f180c0ec422b90121644309865084370f8421041ff89ce10ca0fed44f039506b61cd82688357196440694a080a30f2432c820280930144026804f01fa03fc1078015002e012c0ff822b00920cac1eb81ab035a2ac456b80bf03c607940608ad115b651b427081fd15ba0b8c2c5865d0b4216b456f8ae502ce0c1c56a8ae1067a2b4c397855b0be22b642238485015a086a0fec4e107ae084c30485a70cde1c5431a862f15c22ba456f816715aa0d0c19e8ae515a61d541b241ad835a02e41e983c304ba0a920d6c33f035619143c38e67035a02fc0b38af115f2168445041ad83560cfc3c3834d068a083c4518ab68357083c1a3834b06820d3c0d581e5018206b46338c6d10d2321a0d6c34f06820d2c1a383d70656084c0af85af035a053c0fe84e10e2a0a3c4508c6b193a325464c88090b2e1cbc2f48964851f059c63a8c6518e231dc2f485970e5e156a0fecc9118d221a463741ab869e0d041a5834717ee2fe44348c02809308ac0ff815f00a2013402780fd01fe083c07a80b9002a005c025804903562ac456b80bf03c607940608ad115b607f41478803101e2044a238ae505fa2ae456e42fd82a639ea147c37f1312084c14788f515ba0b8c32a865d0b422b7c0b3830715aa2b841cf8b0907be0b1410982f903b2114c22380b283fb057c56981fd1006203c408944718822b920fecad315ae1384109815f051e07f456e82e30b1619542d085ad15be2b940b38307066a1cbc56a8ae10ab60e7c2f985f115ce2b641c3844707be131414c831e85c72b74270871511422b841838ade83fb2b5c2d381fc851f1384402880b15d22b8c37982cb0e2507f656b84e104261824337862f15be059c56a839f03fa0f7c162821a83fb0e0c10d41ab8426057c10781ab286250cc0a6814f0282162c32a865d0b6216945fd89bd18ce31fc6438c8101821cbc4048335060e31f42ad8c830be20bf463d40498456084c0ff81fd02be0144026804f01fa03fc10780b9002a005c009804b051e012455d80bf03c607940608af116560b1c171837f08e60f7c1b883a7073e2ce458a8167165e168c59a87570cca195491f925d05fe159c918829f098d11ce401880f10222cdc59a8e6902a62ae4596437186fe0b1c10983df074e0e7c59c8b1506e22cd43ab88f5165a165c6a38b310e2a138c26f8b3316522bac1b5949086e345f4179879a85c70b1c1098b051d920b8c1ef8803101e204459b8c4116690b8e1c38b37100e2ff4a4740498096004c00b801501fe03f4027804d00a207fc115828f042607f40af82e306fe227c23986550cba199c2d085ad0b4e012416383df074e0e7c3c18371163a2d9c621925c86e30e9c1cf8783152d012605f815f041e02e41b8898d15f22bf457b816710121e1c1838afb16120122239c0c103ca078c10788bd08e6200c40788110e6e2b1c4508b4f16a22d1c55cc59715712b1e6628811101a1e0c5638b1d16ce310c7754ac79022203454bc167164e2c8c3aa925c8e6f054c7344473858e0dfc10983df074e0e7c39b8b7108e622845a98b19169e1d5c19888f5168e165c6a38b4b0c06189c33784e7167617c4328891f105625243c7447386fe084c16383df074e0e7c39b8b7108e6138438a88f5152e2c745b18b6716aa2d7c2cb8c431a8d2a5e0b38b1b060e2c7a39bc79b0e861cdc3cc87250e8222843a98b5116a62d1c4038a96917b079405f815f041e0dc44508af911ea2bdc2c688bd1006203c4088aff15fa2ae639485f312cb1944a49852e917b138438a8afb060e201c4048aff15fa1d043cd489f86fe084c107889f058e331455c89650cce16842d683df15862b241d38759117925964b28cb7157d25966628ab9164a200c406880f1022204c5668acb15922b1c310839706621d5c367941912ca20cc46083bf06f22bca592ccc515720b1c1bf821307be0e241d38acd0c42332c6688ac90eae23d45608597164a351c562860327c9351e40285e90f4a2bb63288aed0fcd3346402879b0e861e64392874115821d4c5658a9786de1e842f98a9699970dfc10982c707be0e9c5668cc515722b0c3ad873711792c96310880509ce13b455e8ac70be21b3c58bc65128322bb6a40891a8e6f0b1c3cd87370f3209a411c8788913f083c07a8371113e195432e85a10b5a169c5618ac9158220241838aed15890126024845305f12bb6584898715d92c261bf8213028e075a576c37f0426076417c8085088e0864059489f89c222845618aed1592202447a8ac1060e2b1438a889f15e7086455948f586fe084c47a4049a946004411d804895db1384408879b0e861c543a08ac1158a2b2c403830691eb18240a981d68e2b084c66842e38096005c00a80ff01fa013c026805103fe08ac14781fd041e02e417181e303ca030457688f50b16199c2d085ad0b4e332c2398cc51af60b1c109816716462c6c4048335164a1cbc18383df0ab62c7c2f88715162d11ce5a48cc508e523d61638b0911ea138457988a1198a351aa17c3e50b01351e6a38d7b963a21a45b14d4782ce2c8c5928d47101a2c9c3c187551dd5351e10983df074e2c9c3aa8365163e3346301942e964b0cd44048367070e0efc59288c30e56333641488b105d123d61638cc51632333447a8869169d33361d3947d16a5) (ReplayFast.packedGroup 6 0x204440786670cc21d243a8871b0a7d2b96105946695c716740ce4ae18cd6199c1ed83d700de301256ec04704d12b5e33583dd07b601d40904ad39e0a0c84564c30103cd24a6494880d1026365c4078d990d463e9255cc5910f2124a6409880f12521b0a53ec8131022203c3a486770d8526f6437895b10bd24ce416893691bf24e446f48a185021b121dcc13502622eda033c06700210af601f801083cf204c408880f101a200c33386611ac635746b089bd1a9213642cd8ad715a62284593820d0676079c65582bd0d561c1449a882b10c20ee4393819c87730ee4045880d11422c9c4de8d490cd60f741ed804b00b2048453e43b9901a204c6ae89bd1a9213644078d6303ce32ac3558803057a1c144998829113a0de413a41e7901a204c6ae83b9101e358c0f38ac88e4f04ac2a341e7901a20446b088a1164e0cec10689bd1a92166c4098d5d09b22ae456e80ad01562f0c53e82c30e4e2124425882b105a2184463892103ce066a56ec3b90cd619842464adb9062224255cc80d11422c9c4de8d490096016455c8a7c91432b5c40688111ac226f46a4859b101e358c4018add114204ac0a88cff06ea0cd43c88ccd128d228640688131aba203c6b18ad307722b747df86a91a9a2b6c56b89e30cce19841ee83d70a8206bc44f8127002202944504add95a62b5c40688111ac2203c6b186670cc21cac67f81510a8d2b6e40688131aba0ee44078add1ac52b4e392880d102635744088d61137a35242cd83b9101e358c33586611f4a1aac3548cab1a9a123404580ab015a29f45e18adb15a52b7665586ab1f492b5e4068d570cc219ac1dc880d101e358c4098d5d137a352456e8d4d091a022c4088d611f4a1aac65580ab015a29f45e18adb15ad2b7635483e71e9d26f64de804b0cd62b66333843a95a7203c4068d6306f617ec4098d5d09ba0b0c10788111ac2200c1ee8ad295af203c4068d6306f617ec4098d5d09ba0b0c10788111ac2200c1ee87290b2e2b4e3c88947129220a4415886f1092247c0e481070ca2078405c80511865079e0af880f101a358c401865907ba0f242fd837b0ca20efc0f38201186526f61dc880d102235844098d5d101e358c4f1866b0cce19841ee83d715b21aac3548cab1a9a2b7456b8483091a021404580ab015a29f45e1820f058617ec1bd8727108e20a443781c9039604ac4de853f0b2216746ad8b270a062b4c9f481ae95bb20344098d5d101e358c3558cab1022358456dc339066a31e410c8cfe95af37d440688111ac2355c2cb880f1ac61ca44018791129a20b444688131aba2b643558cab15ae3ebc12c8751043231e2393c08b015629f4107872695b30ee47d24ad785820b0c63c807514f92b4e1dc880d102635744078d6313c619ac333866107ba0f5c0d99431086637e40a280450d561aa40088cab1a9a02942464ac99a9a2b1e3548fa4937b0ee440688111ac2204c6ae880f1ac6200c33586670cc20f741e8812b0a8e075c3928bc30f2226f40e089490d561aa44158cab1a9a212424680ab14fa0b0c393c4dd02150ee649486a1101a20446b088131aba203c6b188030cce198432c86c50d861c9c1dc86410c9216442cb859d1ab6355c593853d0a7e1c940a7815117861d241bd87170f96160c4ac819f10522ae44998a7d05861c121dcc727101e20344088d611ac6199c33083b90e4a1ca429e8d5687732b1c09586a1101a20446b088131aba203c6b188030cd60f741ed8ac91786082c2fd837b137a1f2c1dc8339067625644b08c79164e20a4417893310ea1c140e584d909ba022c6a48a7d00ee0482564cac70256204c40789290d861b14350880d102235846ae880315921e444a38949129e20a4415882f12b224d44328ad3164e08340ce804b157229f416184dd0e092b4e407880d1ac6200c0a7814d1aae33fc2f983750f952b2619d8335164e053467f4ac78e4e204c40789290d861b14406866107ba0f445638ac9178602b40ed4ac98d4220344088d61102635744078d631006199c1ee83d70bf60dec3e589bd12b20ee419c833b105231e4593893303661c1403b84d91a912b1e40688111ac2203c6b186670cc21c9439485411aad26f61bd85fb0f221f2c4a3890b92b62562393c813101e24a436186c50d4220344088d611aba358c401866107ba0f445638c7906720b04485812b0e4e2b243c88947129220a44158959126a1c1432184dd0f9629f41bd80ab13792b26485812b101a20446b0866b0cce0f741eb85910b3616746ad8d49164e06bc2b984308e4f203c40688111ac21c9c6b14ab98cd60f741ed8ac89217200c407880d1ac620446b084f5158e31e419c890b15712b26055812092171ca42cb85f30f2214ac48589469573203c40688111ac2358c6ab8e890a6e2ae2563c813101e24a43628811158e1c6c10c8748958f20344088d61101e358c55cc7271f5d2a5e4188866937b076c5e1498985821c12494c695120b3ca41af8fb691eb19dc45ec811101e0bcc3a448a3890a1b2a37ec1b90f463bba37dc6fd0ce21bea450c80d07a219841ee81db178638a474781c11dcd227e33383dd07ae06bc01b81b2910f19841ee83d103b121a60918200906b13f43c3c003120a24b440e47378d0a1bd238ac6870435156e44a890288e73f141b18ede8843254c41a439b910e24a420243718ae6)))) (q (q (ReplayFast.packedGroup 6 0x6d40e4886d10ea20cc417887912c207bc3e386190f3a17846e34cc592ce22da65bc80d10260f740288c5f036a3b9a655c80d1026203c6e688111b960f5c1e887250e560bd469d4c67901e20344098dcd1022372c44f814f18ce36e43948caa83d30f6c1eb83d1079207a4a394cab901a20444098dcb02f605f40f387831b861d647e74c9d8cc20f741e8814103ad321e407880d102637344088dcb0cc20f741e880a30142075c49486cb047632cc0a786b31b721ca47df41e98116204c4068a1703d2321c0088175006a326662f8c959d5a32467298c8b83be3b6a643c3dd07ae199c0d7812b101e20344098dcd1022372c40186610cb20f240928145028605041008db91a761d445f88c5f0be61ca41ba8dd703963b9c43a81b7105e371c4b085df0f3a1f1a0f4c3dd07ae199c0d7812b101e20344098dcd1022372c32c83c90106081462f81e917e2053c63380a3014236e449486cb19661ca4641c6b31f7d07a6104808b101e20344098dcd1022372c40185fb06f6072c43788291186320c65981e9194a0ce415c838f077d07a640688111026372c03b80711b0e2a4415d81e89907203c40688131b9a17ec104808b039621bc41488470106012c1ed83c9013a0294548892909ae042c15a82bf19da329412f82a483d3204c406880f1b9a17ec26d88030b36082c48e86510c3e370c461884706f6199c1eb810b020e012c02c81e916de0efca18833102fe079a63fc80f101a204c6e688030cd6198432c83dd18ee022c05280a30106027c0428cb317e20144548848306f217ec62f84db18fe371c2f086950d8931fe10581b70c3231e6a2781c898ef204c406866b0cc20f741ed83d1090a1134043844b1b8e04740ec80511b4e2a445f88c5f018206dc71d4c758d421232638c33b0f1a06744a7892510c931be9d78f0298db3d441468ef4857b021c15e4c6b82960042579c17f2861072e1bd81ca95d304942884a898cce19ac219880d15d2086459a8a8915e6322a634c651020e2d4c4904c6595fa246a62ac65110c2252c48f4bf7810601425a9c82d10952d4601a820482eb19641ee83c902ea080257ec96710f128be0ce89bd039508ee11d88bd901e2044239c2f30ea108ee4948813101e203433386590a2e14dc11d83e10cea19e450b8a190d861aa47b28f951e5628bc2bf8fc10aa6284211dc8bd08e608ec39e8a7d84be0882517c811101e203438b877f0f021d242a482f705ba23d627c93ed05b508ee47a853708e608ec4948813101e19841ee83d1169e079c45e86770e2e1cf43618a2f15f22bf40cf8a7c95fb199c32c858315fa2c625a7c811101a0f5c1e4831f06421c5c345857d0efd2c96118888327a60b6a58fc19f0246063a47ac53708e624a4408880f0cce19641eb83c911ea0bcc110874904be1c5c190857f145e079c7d98afd902620444068bf688e724a42398f4d163e23d4333866b0866204440782f30ea21d2429b871715f92c7e5928df495fb1964333857f101a2bf46bf8f651f2a154c7e04afd9026203c4068d8b0d52361a57cc813101e203457e8b511b992b4e33b8746945f3cac7e083d707922b4a239c23b125219ac333843b11ea28bc2398ac785e60882239c3db07920f441eb947318ce0f84392812b1022203c330865904d20bcc111868f0ea21d2420f85370e3205fc0f382850116177c56385f715f21aa42394af9902620444068dcb17e234ec198837b15c92b1e408880f101a373c69f8dc917ea0cc41b985ef15c928be335866708760f84408880f0cc219641ee83db07ae0f44517826905e6088c34787510e92107c29b87170b0629f6091801102aa02840ec4a2f8cd6199c21d880f101a2c8c7d286a91b162dcc58f8ca691eb0bcc53e423b925219ac33383db07ae2d3c57c8c650876319c47a823b008e09a4563423b85e608ea47ac813101e1b0c33b8b528477002457c8b4f18ce28bc63280051252204c408880f0cd6199c32c83dd07b60f5c1e48a7d0ea214dc6348269047e08dc11d88f5008600fc33e81ab03ce1604102871708b631547e08f5908ca3e1a634c66b0cce10ec563cac7164528be3358667087628bc5744c679022203c0a7814d0ea12ba633586670876203459a8b38945f2034335866707ba0f6c1eb8041008e011408f8269286228bc5748b3900b637d262ac813101a31a462a8dc302c2319a634c813102220343ac81651b96319e3548eae98cb203c406866b0cce0f741ed83d718660104022811f28622a4c5b98c43901e203433586670876362c620c0591be930ce407880d0cd630163338c0388662fee59a8d8a95f300dc01d8039169e24a44098811101e2034333865907ae0f245a986770e2e1c6c361857f064e2be40f38b1917ef2d8c3548dcb16e31d646e14b639022203c4068dcf0eb237125a9c811101e1d240a9874696a31ab465a4b4f969e2d2e00382f3169605525a7c00707b60f5c17994350442010c1344b4b80d6088257ec813101a2bf259dc3db07ae0f441e48039008651ca59acdf51e9a2c962128f629647204c4068b6f194a361c58fc05d1be92c6679c93db1e192bfe335866708612bf635486b319652bee408880f0292051c3a84af99e560f5c1e48039006e3c1418f8eaf05fe079a57bc037063d2bce02b8df495d70f6c1eb83d107920a9c155803f010600440a582f495cf) (q (ReplayFast.packedGroup 6 0x5bc080807f1645054e082816f10262034346824b02f6317c4088dcb02022dbc4078dcd142e0a040a981631b861dd433e87c11b721ca47d747c182de0414409880d049204ac65288111b9604045b7833b0b3a022c50b814b15d60044375809d014a369c54889290996015c15f8cb682a7203c40688131b9a3acc0a987c11d5d0de6095880d102605ec62f816f1022372c0808b6f06761674106880f1b9a285c401815f024606640088861105623141b7838f077e0afc15c8a91013a32ca13ac80d102605ec62f810502de20446e5810116de0cec2ce820d101e37344018b7102560864659837904ea057c09181990312218411a882b19da23141cc82b1077d09d65fb8219020a097c13a43b987ae0f2419181e702c23ab213ac80d102632cc082816f101e373450b88111b9619ac333866107ae0f2421d82751b0e1ca459a8db90d1e107c20e853d077215c41914bf785e62dc608283d707a20bd412f82190e4a09d256ec80d1022204c6e586670cb23adc2c18b70913b1c6c3a34275901e20344098dcd19660de40bd8c5f020a05bc4088dcb02022dbc19d859d041a022c50b88030cd6199c1eb83c90876361c59a868f083a107c1dc823519da0e6415883bf11862314414882b113a252413a878d15f21d4c494832318fe061400843b9901e20344098dcd06f205ec62f810502de20446e5810116de0cec2ce820d1006079c1268161072a0ee454882bb00b225161df819b118a236e4a58860877319ac1ee83db01ba047a0bdc1ab02de204c4068a1707ae0f240bd83b9064622de0c08010904714fc3a843b9879219641ee817b020a0c74100417b83ce06ac0b7880d1026285c0bd801083d32fc42fd812f039626f40cc4183918a0efa0bdc80d1022204c6e5865907ba0f240bd87591b86060c10041ab87ba2fda0bdc65907ba0f24100815f020a089440688111026372c0808b6f0676167440181ab0e4a1e344a28833116e0e2c187410582de204c4068a171022372c082817b002207a462f81810306079c6e187830eb23bac7868f39103e0d847e841e9901a204c082816f142e05ec008810116de06ac39288111b960cec2ce880303d220a44a3879083d3203c40688131b9a0f44082816f142e05ec008866107ba048c0eb8bf106f617ec0808b6f03561c94093820d0116200c32c886f12b207243e381b70f3a177c6e3417b9026203c40683dd07b60f2404181e9054a01446768c5f017e2a4404f809d12521b2c57c817b1e0906ae407880d102637344088dcb0cce19841ee83d707a2048c09382f50a82075c69d8db907721cac747410582020414406881316de204c406865907ba0f5c1e48201035507a6407880d1026373433086590106021471f881f0bc2398c3d18dc68357317c0b0831f03cd04160828e97102620340bd8e33035633b475884bb0df506ae74b817b1c66203440983db07920a9c25d86870dea1a4ca078ea71d5e19ac3308e9f09061194494417b902620341ed83c9017205ea082ce97102620341ed83c9020a38cc0bdc2a502f5041674b8ea3277204040d5828718ce02e40b7880d1022204c6e5810116de0cec2ce820d0116012c086819b152201e403d8861049e108c415822f10922214082882309a2236c20141ab901a204c0808ced18ce02e440688111026372c0808b6f06761674106808b009604340cd8a9110c20ad44158849020505be0b78101190e2034409866b0cb20f741ed83c9023e00dc1028c9882f70a2c676416f901a204c548816f0cb200d41e483dd006e081462f8039007604045b783db054a33b405f817b1c7e38cc14681e90d0a39620bdc813101a05bc01c83db079200d41528ced007631bc409880d0cd606ac37d416f82de20344098add02f62b840b74add87b60f5c56e416f901a204c5488007000a04045b7820d0116329402b82bf19962c8c666882b1092042c08184d10172369ca51816e999b015c40688111026372c19d859d041a19ac33388610336057c21c8007000a204c406865907ba0f24a5180411b4e377c10280c118bd332e080866b0cce00ec2188080996f08340ce810b195721844a5884883c708344a4894f105620bc42488c510ca041c1df81e30331321e0208035007e319e335866707b60f5c1348439164507a6409880d0cce19641eb83c90b0e0c9c6e1816503cd054e095880d1022204c6e5810116de0cec2ce820d0116203c6e68eb303321ca4395885f1b7234ec414815310de072c5f8417b966a361a0b7c80d102619ac1ed83dd023e2a4433384db0866361a080c08b101e20344098dcd1022372c401866b07ba0f6c0f4816f113e05d401b817b02fa00f4633812b18be079c3c18dc3023e2fc41048331072a164430f8759152217ec1bd941703fa04046ff416f811607a40b78813101a203c6e68a17100619ac33080111956020c0428c8702562fc410585fb06f6072c43a882f12c2327465b87cb28c208ea64ec80f101a204c6e688111b961ca43958db902a234ea0b7c813101a20446e5816f193a05cc0b88c5f17e2370c0f387830eb206d477548bb906222ea655c1e902be022c409880d142e0f740088083010a321c0288bf118be32ac66581e702fe370c30f81b5101e20344098dcd06f617ec10581c910da20cc43c838f03dd332e407880d102637341bd85fb0416200c3308659072a) (ReplayFast.packedGroup 6 0x1f1c4ae882b121a14ac095813102dd07ae40688111026372c2cb880f1b9a1ca408280f902be0dec2fd820b0202200c33586670cc20f741eb81eb16de06bc09581c710e221d4415882f121a258429787cb090a24a411d846d1c5107ae2cb820b067604c40f4c19d137a071a0bdc3d707920c7c346832282df06bc5b74105887a03e40af8813101e203432c83dd07ae0f241008c5f020a371c0db816f16de05840f3817b1dde1a7460c87b282f7203c40688130f4637320b7c80d10260f2432c80f902be0f741008c5f0c3206dc4078dcd06f617ec105866707ae06bc09581c710da20cc48987a30b95041607c815f101e20344098dcd06f617ec1058101100619ac333866107ba0f5c0a4810516de06bc0958c9d038e3b9c43a823b105e258463a87ca820b052440688130792196407c815f07ba080462f880f1b9a20446e586670cc2058c0b08dc303ce04146dc84ff0bbe160c34e87750f69041619d859d06f617ec105880307ae0f243948131038e21bc08283228293203440983c90cb203e40af83dd040206d462f410590521d4c4a3878c81ff198424240f9902620344078dcd1022372c1bd80f9105225642fd880301fe1a843e587291b721f24392886f0416199c330854702560d8c0e340ff820219ac330848d102620344078dcd1022372c1eb83d101fe1c943958d3b020a04ac17a4105901a204c4078dcd01f220a4494886f0bf6082c08083db07a2072c04a8285196503fe407880d10263734494837b01f220a44ac85fb10061abc3e540fd8e560cd417440fb8cce198439340f9901a204c10581011022372c335866707ba0f6c42f80f916de167419d819b0096048454880590876361a07cc80d102603e469d89471022372c407866707ba0f5c1e480fb035e32740a88eb31b72165c07e833103ce0c8c38b874681fb0f741eb8667035e327475983c9101a20444098dcb10061e343a9832303ce2b7438d93d481f7251c080880d1022204c6e588030cd60f741ed80fd1b86164407d8a910242067c0388ca506723884744878f038205ea07dc80d1022204c6e580fd1b86164407c8d3b123a21ec4078dcd0bf6082c0808803020a05bc1d78339066232940f3814902ee067c62f861f0ca207cc07f80fb1bb505be4a3880d102603e469d88111b9603f46e18591020a230c4078dcd06f6082c40183bf02de32743c6875903ce05dc1c78c5e82df230c105880f101a204c6e6837b1006251c08283bf123a227c1eb880d1022204c6e58591142e200c1e881e9002205bc17a87250f1907a640688111026372c2c8880f1b9a17ec1058101100607ac62f861f03d219420f5c1770716079a0a4c3dd07ae199c0d9804b101a20444098dcb0b222474423880f1b9a17ec105880300ee361c26d86510212187c05c805118bd03f6406881301f234ec461880f1b9a0dec10581011022372c401866b07ba0f6c0bc817f18be079c1988395077e05240cf812101fa2a420a4c80d102603e469d887b0416040433583dd07b60414548811d01723a2471081c103d50416409880d01fb0afc15d8ca5043232ca07cc8c310f6217c407880d102637341bd820b020220446e588030cd60f741ed872b066a04145b783790c7616442cb859b1b8636e46c383b1029205e40bf8c5f03ce0e541df81f30172047454880f901f905260808813101a285c33383dd07b60f5c1e883c9035e51cc759823b00da05221d8c66707ba0f5c0b98145035d03e6409880d0cce0f5c1d882bf01f232940f9807718be05e4a1840fd901a204c4088dcb06f2166c6c385911b8618ec42f810516de0cd4461887b101e37341bd820b0202200c707817902fe317c0f38395077e07cc15f80fd194a01dc6ed4379901a204c4088dcb066a203c6e6872b128e07b6401879083d3135c63b892882f7247443d880f101a204c6e685fb041604044088dcb100619ac1ee83db0eb2079c0bb8c5f0c3e19440f680b901f60474548416f901a20444098dcb02e605c46e1875903cd052663b8010820b0cd4105859d025e0662080c80f101a204c6e688111b96022c0808b6f041a167419d81051a7605240f4866107ba0f440eb8149101e20344098dcd1022372c0828d3b0e5605bc50b83790022048c57d8eb28293203c40688131b9a20446e581051a761cac0bd8c5f02022dbc19d859d0116200c1eb83c902be05840f383230ea61e344a3882910de140c0a48bf08a0708342fd812f0395052640688111026372c0808b6f06761674401880f1b9a041469d872b02be05ec62f816103ce0f5c1e483230ea61e344a3882912b222c41ba816f142e19841ee83d103ae04ac173837900222bec0a48ee71b7217cc1b087c686f3203c40688131b9a20446e581051a761cac05080a319661b2c494823b190509d6431815392722232082c2750f8220344098ca5020a05bc4088dcb02022dbc19d859d0116203c6e68a170cd6199c33083db079210ec218804b00f21a3c086824b0492054c3928379043e027405382ab00222fc42fd837b077204c46dc873d0a7e19f428186eb04350ee61068a2e86f3203440888131b9604045b7859d041a200c1eb83c902560de463882b98ea60c8a0a9c80d102609d4652817b18be041411288111b9604045b7833b0b3a08341eb83d105ea04ac1bc819d0772218c0a9882d1966223415c82548f83))) (q (ReplayFast.packedGroup 6 0x814630414b8e2e14dc0a1880f101a19ac333814b18c2140c01b8c0282970f7432c83c9186600dc5a84143815a08ec407880d143220441ee866b0cc219641e488bd0a6e123424286b9029605f438b8143101e203450c93f30a05052e407880d07ba198432c83d10792021c226820303b21ee41ca8bf4828731844348010815b08ec0958725101e20344088dcf143203e41ee86590792022c05280ab015a2a4c5fa82c309ba05d400881250246080463085030e2e052c6de874b0b2e050c5b9833b0759052e09181250a061d4c07c84dd058604ac407880d1022373c401814b028a34fc5b9833506e616740f1878c82fb1d24635874682eb08ec0f880f9101a203c0558a9309ba0b0c0568bf5011604ac4088dcf0dfa10f407c84dd041e203c40688111b9e199c32c8b3b02ea31843938dab088e37242f78619036e0714436887712ce233448989270b9208ac27a8dc5082605f42c0472781f21374161820f101e20341ed83c90182188c083884512ce23dc24d86cd0da60a9c67846fd96e60cec2ce83ad996e012c62141f18dfa08ea0e1c20f0182188c08388451096259c49c887910e607c41d681c28dfb19ac33082810905140e407880d1022373c333865907ae0f242c183231b8a079c3ac81671d6d072e2fd81cb0a061f2a357c573031503fe409880f01fe24a20b7c80f101a2d8c0b78dc48c3f17ec1bd87cb038e140e4b081eb924a21d20e4c7170cf905be0b28eb6829305bc5f781bb172104167108edb03823a22028c66100a20f84408880f0cb204140a485df0e364f8c3a34149820a198402883e11022203c40686590e321ed434e874727c61772082c905101e203438c87b681fb0f84093871b27750146406866107ba0f6c1e881d900a2021c07e8105050a164407d861f03d6072406f850317de2e440dd81488a070f441ed82850b22140a0f5c66107a20f740ec81eb1026203414386fb01f205240dc8da50da6389c0e08e8a83d7204c40682870df603e44078bf517ba2fbc36981ea8c3f021c2c880fb101e2034070850317ea2e445f787a303763bba07dc80f101a03ea2c8c80f101a198432c85e10bba1a549f34503901e203407d8394889f258c0f883b1906221f21cac80d02de0526777835f1d81041602880870cc2204c407866b1146021c3358661091224a457c93d91ef5014633083d107ba0764409880f0cd60f6c1e4811d02920224082844d0896113c19882ab00a21b141ca40518cc20f441ee81d901f2203c406805117ea1aac5d1405187ba014433583db023a03e4407880d07621aac5498cf11b56023c0618e06876303e44068caf1952302c65886d3036e3b8a1cac3db07920aac33583dd023a20347118e551f7a0a445398ba7011e32a2082c813101e24a43658af9020908a643f870482df06e40da8c5c82930f84409880f0cd6199c1ed83d10792022414286970d86112c19882ab02921a3c20e824904be10ea0a4c66107a20f740ec83c907b60224409880f050a1a5c361844d101a1ee42258331055607245a781e70292089c78582911c7d05261e883db169e079c1e4880d050a022434b8813101e1b0c22687b908960cc4155816f0cc20f740ec81c908c2002c1f0881102921d4457382210e92145c0aa8673083a01dc0ca84230451052633583db07ba04744068219029229920e4c80d03922e9a114cc6d00360fdc4688819106e0e54146822900c637ea1cacf0f06c63af20a4c3db07920f4414280890d2e204c40786c308960cc4155880d089a1ee4179821902922d3c1bcc68f04910cc6409880d03db1a1c37a414983ce03e416184dd041e19841e883dd03b20f6c1eb83c9055609140a4816f039207b475e81c11cd907b6407880d044e0a346508ca703d71e8c7e541c9901e203467886fd19d105be71683631c25052607c8811101e20345f98bf517ba2e9c198836f07161b4c7384105901a0f6c1e88e23050a0414520809514d104160488093174504067818fb306023ca207ec66b0cc2121411d40f99026203433083dd07a2040407c81d917e103ee34a87b881f30404407880d102637344088dcb0cd60f741ed83d707a20f2407c815f01f60484a398a9116de03f449480911bb6065c02b8e0b194a08ec714872b1a76086407fc6cb15f2388a07ec66b0202041407f40fb820a0404335866101f6121449440fb8416203c40688131b9a17ec1bd814903d6072408083db07a2025465982850cd60f6c1ee8101101a204c105880f1b9a17ec1bd804b02de36e40a481eb03920244548811d006a0254659846101fa2dbc4088dcb0b3a0cec0f4812f1a7603ec39280f902be200c1eb83c90d421b0c3e582190ce2256441489470f1a1d4c19181e704960c0c1848ef281f7203c40688131b9a17ec1bd804b02de36e40a480fd16de20446e5859d067603ec0f441eb901a204c025816f1b7203f45b7880f1b9a17ec1bd81491022372c2ce833b03d204ac333866103d61c942a341eb90de20a44a3880d1026012c0b78db901fa2dbc4088dcb0b3a0cec0f641e9841607a207ec14901f2057c407880d102637341bd85fb041620446e5866707ba0f5c0d78151025634ec0e38871105622cc07e416f820a03e40af880f101a204c6e6837b0bf620446e588030cce198432c83dd07ae0f24394859703d6080462f81b71b8e17842ee879d09ea) (q (ReplayFast.packedGroup 6 0xf6c1e88121152604146cc8143050a052e36186971ee63d342338e20828720344078d99196a024c07f41058cd60f6c1ee812100d2203c4068a190cce19841e48485091a021c34b8c33008212bc0768331054e1a3c21d841c81f70e6c11840ad8b2203ea037c68b035501a6034880f101a28641ee866b0cc219641ed81d7015a047c549810500de048c00881431ca603dc710817b010a05d47c841438cd602b456c41059bea02b60eb812b101e20344088dcf009604140a180ad00ea01cc6538b7306720784106859d04ea0672056c80d101e2a4c10781050296050c02581d7025620446e780f9100602b43668703126e24f449c88cd10c622440f08ca700ee2dcc19d8ae283c30ce412c40ad9ca6075c034880f101a0f7432c83c9015a097c03c819f040a3ab46458c60815b3eac729880f101a0f6c1e480ad1e050416025810507f201a4028880f101a20446e780f910060f6c1e48d8b09b2166c2148faf11c2249449d8e5303c22a4c03e82c304be1c0c78186cd015b0a4c05641e1901e20346c581d700d20f7433583db023a07840bdc1d7020a01a4407880d143219ac32c812502f6004420d841f010a1a1c26241e1901e203402886670cc23d3429e81e11b7905ee082880f101a075c0348a19024a15cc008817b1d590786407880d14320f9c28d8d991f22027ca0e41d780a23ebc407880d1022373c02886670cc2151c6de83d707a2071639781b185ea34fa0d5c71f19a904163358105101e2034602416f83b22fd20a5c04b00a2203c40688111b9e03e41ee866b0cce19841ed86490c86137426a8a931b32047403a8073015602a40458ca716e632d45fa833906ee0ee4098816e820b2bfc082414381f2203c40682c10586329c03a8a92820b012c028880f101a20446e780f91006362c26c859b00de04145b9819f1f5e394c7b18e89028610ac47089251276052c38193ab0586329c0388a928297203c406866b0cb21b3424c84c71b55050e028880f101a199c330852502950416407880d1022373c401833b1b16166c025806f02be08340cd80f909b2219c466892707ba19641e481050ca2050c1018c608287394c0f08eda820b03e4407880d1b16136402588111b9e166c0af820d0676066c43388cd11c610ac4018865124a253c3c8819500d2014450c83dd0cd6199c33083db0a4236f42a3812300f6004408e809f010a36642318f7280df203c406865907920f740a1406980a2203c40688111b9e03e440183dd0cd6199c32c83c900d2362c26c859b00de012c01d8037040a31847d78e531ec63ab40f281ab16e601940358a93194e0b0c06083391b56131c3668703126e24e44a681050f1d06ae104880f101a20446e7859b01f2136402888030cce198432c833b02c637142c387530f1e25244a7894b124a247c4328651033a148c0b7c12b0297151c6de41058ea61574082406f901e20340348d8b07ba19ac33383db07ae047c549806f008a06c46208b72815b0ab4678406f901a203c5fd80698cd6199c056840d087202b40b786cd081a03e4406880f00d22a4c26e82c3041e20446e7880307ba199c32c83c9009600dc037806d040a329c5b98c6106721674381893712722534431878f03361d4c0a540ad901a203c33586671b5602b40d58045087106ae407880d1b5602b40348a9307ba199c32c83d7079206c41028b7318c203046ef805715c2329a056c0ad01f2133c406880f00d22a4c161820f10060f7432c83c9009600dc1028c6101821c0c084893b02fb2494426406987ba19ac1ed8068815b001c002880f101a03e440886670cb20f6c1e486cd0da633c41568b3b0482010c01c804716e6358c20780ac82df19ac32c840d098d041e16184dd020d052e0b181058b0e3712056c58702dd014605683dd0cc20f440eb8105101e203402883dd0cb20f2401b80350287081464a8c60820b203440780ad00a2227c5b9880f101a0f74335866707b610ec6218d8b15262cd4020811e80a3203440780ad14320f74335866707b60f5c08281b308762dcc6c58c43166a2a4c74481431bea014408f819701063c647564105901e20344088dcf0296167419d804b17ea082c05687251432200c1ee865907923a240a187910262253c6de892510ca066c0af810502f6004428382011db637240db8c6082f7203c40681ab010632446304105901e20345fa80ad0209052e025880f101a2fd410580ad0e4a20446e780f910060f74335866707ae2dcc0d7814b086201cc03b80511526329c04582c309ba0ce40858143109a15cc4928dc5129e2ae20a5c3dd07ae02b4333880d101e2dcc0d7804b02962fd439288111b9e03e44018d8b0b363a247a6801d02861c6c09387470a2e05ec65382c106721e444a68939111a09620bdce89101a203c5b98a1900e200445498edb020a02140d58083027a3dcc6308e53109e06dc060895311ca11120a1c80f101a199c330853f028636f20bacf730bba3b6c2e08dc8829702b416e8ae682873a247a6851d1f2102b6a0a8811101e11cc0a180ad0476203c406881114320f74335866107b614dc24686b902961d2433e815116e605d40bd803d006e0474544417b9022203c40686670cb216040bd8d630f0605ba0bac80f101a011c022868b169e105c0b78d62829714dc0a1880f101a0f7432c83c90e2e052c02280410a06) (ReplayFast.packedGroup 6 0x262638c86990f7a1eec3fa87d107bd259e176943c92b719fc98549598b6205624aac2ef0445254e3f986f4929f1a2414c894b84b609224a4c0152811251e01884049283138c16a8470927f0bdc1264939888a1524247821a926f170420e841f091e1524496c445285a23da495d42d088524a60119408924f0a8412449258a3e0b8447a49218e321f3c3dd491f804203dc009881b1072026248ec0212041246e89889198042414248ac24f050e0922489c69907c21a1ca2b4911833e055a486c26f05ba088a47dc0150c87190c40b48f3805a23ca42bc2db10ae05aa47bc5c109f923ce249840691e31c0449988bc8ebf1d7c27e87e10b661ef2472c5ff0bbd07f610581fc88e71b5423941c389a2070a0e5c20b039523861b98ae491ab0cfc5fe48cd87ca30da30fc20b0c3d19163228e66838b201c0e2479190121e423c7c8090f1d071e10581c68fcf20143f347e9900a1fa23f2c8050fc9040e10781028f1b20243c647c5900e1f12085c20f02151c164058704833b08340ce4199841a06620cdc20d03351f1e40387c68f97201c3e547c3900e1f0a3e4c8070f911c064058700914f23344534877919a21da45fc92511c1209645f8824915f22fc457485b917e216a42ac8bf10a920ee45f883a90a7246442948d1927223ea465c93911e523264a58910918f252c48648b9929622e2462c95b1229230e4ad88f09183259c489486b925a21aa428c92d10a120e649f8838906f255441b4651924e194245ec9210ca122ce48f86509163247432848ab923619421dfc8c9077d205646383be800720540014825904a000a40bc8170005136640984d5101a1bd20f7c20903dd04261078108873713641cd4339901a0ce2408c81128e90e5610b839483cb085c0f2410587c604120a5c3750295041e107810686e301141b848a587ca2ba20ffc5a703fd0a3e109828e9147203ca244121842e048208dc2170235047e10b811e823b085c08e41d5842607520e9c21303a5076610981d888b70f8c22d420584220812100c21104011c4e40987128e23204c388470f90261c3a386c8130e1914461f285108a1f0f94287450d87ca143244fc80b2755107e1f0841e88370f8420d441d87c21072289c3e50a2514561f2851488af0f8c22b445f87c6117a0d9c215036506be10a81ae88b30f8c22c445d87c611723efc80f0fbd1e6e408879a90032034400479990221e623cbc8110f2d1e5640887948407084410147ff901a1ffa3fec80d0ff91fee40687fa8fbb203c3ee47db901e1f6a3ecc80f0fb108ee10b823a81ff085407f48978c062c22296c3830a59224601b8b1e9117252c445488d877e1944a4c88ca910f23041df487f877e2334465487d912e22aa43cc687097621d6020821a90e7020c08680b28993154c2df84c3888a50b427e42af8992195c26142a985520f14157486f938e280c36889fe90d31c6c33e486792ce229207dc03301f52196170851f1a312186390867c90bf00b4767481d903a000a427c043032521362e184fa908722fc421484ba84e08ca420c9191081211e61680c114f520fe01d80109037206c001483380720042418c92d128120be13a8fb2905b3d8c9ff8fb2905700b49fd4829a77a224a410ca7b017e30b239ec73d1cc5103e409880d081d148e01993fd275901460288522903324fc4954803a79e1112291c80f101a148a3e0c2330f07000c41088848b2300cc2c847598aaa1d2e01886fc8c33186474b8b1906063bca39ec3c907ae0c8472c8e3f1cbe39143f18ac88e4f157437e470388be03cca0880108dfb101c324c00311aa255440b464392aa514230ccb1906020c2474d4463901e20342318cda8b371f8c36d45978aba0c0c6a742759022203413a85970eae1d5465d4597901a204413a81e70eb2339a2c8d4050465148e6df87a11b8114862a4840680a31e943d180508a070d8c76d44d58ce619c4407880d0f6a2412239c6cf14e2030460a44638f423362056c0ad1209113e17b8232886f097c10f40f98daa1b4c07c4435887a022220bc0c10186304a207ccc71ada1b446b5440d96022a021eec1df00520ee60678003279a20fa1d6c7390cf90e6e4058988872b0b3c08e43778db21104476892e867318ac40043318c6215fa13accbf19de33920d4c1a902b108ee27882d7023d08ae21a8665086d07ce27385ff0cdd07c6405870283cb13bc08e41db8426076a0f1c2cf0509075e0c9818d006e0d1c0d941c586f61f220d8c5ed100e1864104836f0f4606ec1c7844f0f9103fe0bf834101fd06ae34986fe82f700f407441758ca231940f9416f83761e8c16c924e8297201c2f987310f95050e38d83e5024a14dc2894105810a116207fc5a5035d01a601a811304ca01f2028c069101e2034335866700a200d40208c0280a301440eb80690106203c4068a1907ba198432c83c90022048c092820118c22414281871d0f6a1edc34e85dc80a3198433580ff091a121434b8069010e041401a880f101a28641ee8659079200444438bf500a2048c092820118c22414a01850280a30144407880d0cce19841eb83d10a8e36f40a181370361050e407880d00a2199c33085471b7a20446e783d707a2071474740ff901e20341ee866107b60f446cc8143050a32d407f809502dd050e406880f1b32204c0a54105901e203440983dd0cd6))))) (q (q (q (ReplayFast.packedGroup 6 0x1ac422040519e9a1a0c028406f83be033a028c1e71f5e1a5c02880e50e361e7403786610cb2021c2ef845e80df1a5c26c806f07b60f24155405180de0f6c1e48051095a12bc15540518d2e203c40986c3088e039438b871b0cce19642bf882d00a1079e34b83e31f5e079c7db4275805a1bf2072c69707c603920f3c4d528ad039626a867c80df140c07283e100de135433e86951f6d061648588b080df3d346078813101e19dc36286c301ca33b433586670cb20f5c1e48185000e0104022803b008e5034102943108961c8403783230c321cf40f3847304ea141465c84c5088e104c287450583ce011433383d7007650c40208659079208140238813052635443688e9708261c0c6ac427587920f5c191861903ce1c8440985010a0a09d441082930da23a5c381cb2102c630c213ac1e7101e330465e82750f3e3f42225c0e5030a011c0208c6f181e204c40786770d8633b4406866b0cce198432c853d103e112c4378ce10e06338c262844719ba1e7c7db444b8cc2199c637853d01ca061402283d7007650c40038813101e19dc36286c3089614b40ab481f8cce03940c2804507ae011c0208c0f0cb20f2438e83230b0621bc41741859026203c33b86c3101a22844828185088e1eda225c44b1f3a1474747444b8a3614947424185920a1c840c28c6f181e1984333853d0e06112c28d8f2506ba3b5a381c813101a338c66f86cf19ad112e799835d1dcd061640788130cee1b0c450847d18de303c0728703103e061426a866b0cce21bc12f8ccd0876107c3ba8b350ae61c8a0c2c0e51142203c40986770d8611f4381881f07c21354335866707ae0f2438e8ad7199a0c8c12f843b083e10740c2844a95af21bc607481f89aa021c25780ed15ae1072381c4d504921c0c40f8f028e07135412488a1181e19dc07283e110de021c25787029143203c40986770d8619ac33088a10909112e225801098df1c644824c0f8cee03941f08ced09aa3d4479786831f8e515c1af8fca966b0f5c1e4832290df0a441468e3e88c720a413640f984be103a072cf6301ca19ac6768659097e303c7b984d510262034248886f1e9a03e43418fb71f5e040634a945681f3199c335843119da196407284bf181e03e459a849108c631bc12f8100981f33b47d543d18d2e021423e845a8203135459a840f18dd039607286670cd610c434b83e319da1354409880f0d8a09bc33e83d11f5603e459a840f18de3c0c7a68f6304da1a0c4498faf27661c5c08093ac881f00e412443d184de199c335843107a22cd47d580f99026203420780f9199e1b3c66943d184be093c7b18f0318de00cc17d40e58d2e203c40986c308fa38847a6801b1ec6039424783d104be2cd46fa8523804e32da1e8cf4d19da148c78140e58d2e33b40728c0f09aa09241e88f631e9a148e6378522981f204c40786c28a4700cc23e8e2100361a5c409880f0d8a09bc63243d189aa03941248f0281cb199c33584310cb233b4263848f007e039401e8035166a3c0c33383d728620f6c1e883c91ec632946378c0f0a4605845784ced89aa204c40686930ded33a6379880099cf0d0c3cc4ce5800a047408d82d300fd336e0ea81d906fe056266cc5fd0bc133560738cc699a3021c0084ccd808e0932665c2a90556011c163824a998f0e941014cbf80ee0d2c0d94cbb8b4e167c20c4cb78c92100a65ac2c902411e2e3c5875c996703d404c4cb1804a00bc80d493f850e24fa657c43b0cae160a654c49108810dde146849106ed20c60178830994f18d425f4ca59d5a3aac1ef4ca1892a3276148837699331f1c4858d44903345d400a90208d4b20644748895092a0a44352826c992b008c4a44c918e420f9433e4c8b8c6e080a564c26f1591321e92b8c8386ba4b7263fc2cd050931de40e886b037931d610080f298e30df416283de98db1a1c20e4c6b9c3a386c1ef4c679dae3b541ef4c65a81609b2116c301045931863408a2e98bf0c0416d4c5d89d211c2621c51b232521f6110821f05ba09bc16d887d04d931062d581ae986f0b74110483184421d34127878b04621d744188882986716942bf4c2da9161e4260cc6812665305601782309817109481a4c0589c61072532c02514c9300e111821f021e2ff61a282688f731a048a146d985da0882358c7b911dd1a9622086ad0db10dde1bb86a50d621b64136882712612fee815835d20792fde1ae925897e71eec3da83a306712fc61c087de86530d0c3cb432586520f0c1924bef8c621ef25eec3090602441a5d3c5b30a922d8a5d1c4ed0b4e10c25b8c5cf0baa19ba5b7c7bb0fbe0f044004b638e421452495c92b09f92d46011801510392d3ea1684fa9677009c2024b23a4b6147c8be492d8b8224b258fc84111312c663c384f88d4f0c24017823286ef11041bb88ef0d4e1ee6413826c8f6f1ee433b87b695ff0a441364afb8922100257cc4f90ab7156c1364aeb891e07740794ae98b6611123afc8310ebd2b9e180823295cb0a2c015823295c74edc1364ae180661012468c8d111792b7600c940895b30a2c1364ac9849e087a55cc25f04392a4e143889904d92a4653e825f05e20924125839f07bd2a260cb8015004605ac42c881c94e7502445682da94e32094534c8ef0881299600a882493ff27fc50b4a2f8cfe4d0250bc68125b927fe1ae868124ad) (ReplayFast.packedGroup 6 0x1f7c1088b89071e3ce433683d917d611c45f48f5106a63c9a7a8c213042e28fc161859d067620243928887840e221a5dfc6ef28ad221e43f89510f211efe108821317120e3c79c836f110e2fac3df833b0b3a2efc3db88070426085c51f865b040e19b41ec83c708e22fa416184dd10fe25443c78e710ea61b344004bbf86c63ed2443c7bf06c6221c3db8fb4910f1efc334865b07aa0f1c44388010ffa1e5c34c87190f75221e1b788070422084c5c4838f042e28fc79c8363040e19b41ec82150ea61dac3b48bbf031a05841978eb90fda1c445f482c306ba221c662830c919322cc2afc8c90abd3d3e5f581b518b13d360da85fb18b53ce61088213042a2b140da8aaa9e6719b41ec84709e5f04245a988149e57084410987a50f4218620a2c145035d35663f687811ab2507a794cf050066237420149218bfe24826facef51be92dfe105820f041228c40398b7e9e4b189c2c04f0f868e05442d581b29e1b0b3c0904f0b8e2a35346364f0580662092781c027080d3bae24a84451dd6239c0249401019920f624a829310793bd620f84e104353bce22e84df08bd3bbe34a87190f9a1eea434c3e510d13bae010849510053b9e31c87fc9dc7195432b843b0835338634e87bc95db137c3908aed0e422d8c67085129dbf147427d4edd8d36117a76dc66d0cc6120c74f4ed7854e03a2767c4231cf53b2610b82130162386232cc3d504220f1c10a8045031219640c547378fda1cda760c21704220f641e380ef01d600fc1534ebd83120634022857e9893084410a8abf02ca312275bc03d01d53ace2a985551d693ac67cd86831e8d3abe218807a9d5b085c1088041095e03aa753cec50d023b72751c217042602ba74fc217042602c2357c211042a049c3574e9b80122bf6342871f0cf921b60e381ef15fa21b274bc8db03053a3e1bd87c69d17092c744c6690cb61a3434785869d0b2d246ec4e7b842e0854127805701023762736c3410495037627280dc9cd30d1419e824a9ccf19dc1be83810d9103c6140822281df03bc00280f09cc701e403f84ef0729397e77d83091d49396601684930df9395619e822099570b0c26e81f08b1332ac08445858b1219542c24e5387ca0f841f1862f098219942bf4e4589ae17c44594e3f8caa10c271dc639040938ce01b81929c5b169c2cf841e9c53194c32f84c49c4f09fc13c83de84ef09dc13e83de973b021c257845a8df7086c37c86fb0d322e72602cda5180a1c4a711d0ad180a11c2710c68f008e33b410d8e1d8b4210ea70dc2cb19de36946764927807e1a244934e138d1a5172707c69b096a116a705c043062e0932703c55509f137fe344803904be10dc07c894f04420a7c18280509bf7139431484c69bf311f414080b2860b00e4182807903ca104a6fac43b083d378e1d486390405377e273947109192506344894081bb0b2406e811c9bb711c437b4ce9874e33a26ebc7b70f7a1c643ef4dcf87461ff26e6c6f50dfe372e16584709a9b189c6a64dc786820c7a6e1c633198d076e30681da9b83088c1a2821e9b73099c10f4dab84ce0882676c04719d9369e07b80609b4b13b43894d97870233aa6c3c25f1ad935fe01f8689054209326bdd2ed084a4b726b6c21f06fa08826b1c57d031d122e023821a890f122c32f84869ac30dfc1114d5d80e206ca6adc7810f1235662d1879a9aa318d43ff4ce98c6a33a2131c03904c60912031c19700c524b62a9892c9a9f17645b14d4d8b4207ca6a4c4950889351e67387650cf934ee2ff8484830f0e840c38633040920f6222883d019d33c631b86390dfd215642a8908881310242604b719bc62d2610b82150072097c03c4a8b8d162dc2537c53d282a14fa333c2171516084452880c714de2d240b0884703be057c01083d5078e0c9c11a82410486199c10d805300ba209446e84051d992d2610b8211042a2d2451580c1158533be27186e505961c4a676c68f083933ae33886c90d8a13a43894ce38c66529242dc85b11b933862cf8cdf8c5e19ba66ec6850fda1dfa4a0c6f70dfe25041244cd78bb21172669c2ff199b1e0c1184cc18106043443980b1197b0e0c2944c998b461e62646c59f09fe160a63cc6410c9619343d08391193131c609385750e3e1442637c34d0f3530c6097859303311e360bb81ae866b0cd4395878c973b18c45ce4c0f8c66061c1d08200973b0e8c3bd87fc94cf2e74048809514cd2e765ce8093146d30262d085af031d301e2d881ae96e301142be821a966b16c43cd41918e760e0433e86990fb906360c6800703212c8638e942095db17fc302851295af1a6c042847b08b52a46189824a80a30144638498980a22a42482c051131122860288b7083e701440f9466f80a219ba1efc05107bd21be1af882f86c645ea416c03d034e19aa410c02d0805207e01c843704be02ac03e48138b66123c22f46198c32316a407c4af08bd0e76312839d15d905a642c8168901b0bdc2a489248e7b2e7c0da8c068e072ddc0dc8c088d63030405f80e48cd7043403d466797fe32340608a6080a301447d286811e99198617f82da8cb315f41904619836a2fb2282c5730a29140e023824a89b333ac22044d5808e107a225c09118f1104e01c825f00fd02b60f783b10ca1014602880ac87b709bc13643d78e321d221e4c24f186d079e349867c81cb)) (q (ReplayFast.packedGroup 6 0x3cac1b0873f0e822f845d98333026a1c066a28c3505cd1bbe083864b1db2084c61e8701036a269c3774701842226ec37746f38422084c5f481b518ad1bbe33683d90e2e122438946ed8cb60f1c3ff87fd0ece1a4c0e446a38d463b6230cced90422084c30c46ab836a2eca351c21104263d3a325cfad0d063d2a320c08508b918ee346867c8b7b1a140e444898d0a079a224c71f0ae214521a9c21704220d4a20bc3d9078e0a9434482aa875f0b0c38043ad8d6a19f21a9c00d001203aa19ac2c309ba23c2194c697010a11f422e4191a7ee13e20c1c49505220392083cea70cd20f5410b8211040e084c1e78663042a0d8c0c181bb03722a545188f331716202c26e8191020e1b34194814906a60e443ee87e9171e25a4a4085ed06de242c45587c70b3a1c943cd8b8c8653041c36681910426060c0dd8217042206e45188f3317161374405899d040e0f3c33183af065232ac49d89230bda17a45c78b850fba1f7c3d483ac8653084c10b821114621bbc3768b7901de2e0c0618e50820f08441098183037606e410a8a950cb60f1c083832910021ddc3bc818d170e2df40b28eaa8653041c3388363079e198c6eb8fb4820f064410981830376085c10881b914623ccc5c584dd0586202c4ce8215152a0d8c33483d5079e19b433181070fbe2e3c2f6836f066a05243db83911f863f2435486cf17022e0c19485930b3a2e1c5c687970ec6120c224867c8653084410a8213152a19a410388ab111a5204197833b0fce2df45c6875306510cd61098183037608440dc833516f6198c1e787df171e0dbc2f68191042e28c47998b8b09ba0b0c4058215152a0d8c32d82070cda0f1c40087ff075e1c743dd88b1117a1a744858b530f921aa43558b810e06122404582190216015c5ba43358422060c0dd81b90426198c1e787df171e0dbc2f68191042e28c47998b8b09ba0b0c4058215152a196c10383c70666105c4008753075e22cc446948b07160cd45be8bbf17190ebe1098211042a2a542c9859d170e0ebc5c64417830606ec10882130372198c1e787df171e3ccc5c583630f6e1a8a083c1910426060c0dd8217042206e45188f3317161374161880b042a2a541b182070e4a041c5c785ed06de1f1c4b089230b32164c2ce8b85170e2e343a183af16f605241998c78820f064410981830376085c10881b914623ccc5c584dd0586202c4ce8215152a081c1e786630fba1c6408387410e8a2e345c2867d067616742f487a9124605241c88355077d041e33183cf0fba064410981830376085c10881b914623ccc5c582c31016085454a8363040e19b41ec83c716f60da419984170292375c1c8869d077e21fc0be896f0fd21b445bc82ab0172041c0458489050a2e040498702882f084c1088663079e1f7438c899d0f5219f20c8c1830376084c10881b9133a196c1e386130c2e16f42dd8615170e05245c184170426060c0dc81bb042218545c18617029226741e786630dda18ec1b78369171e2dec0c887de8c77060c0dd81b90422084c30b81490c2a2e0c3798b79071a1b3410a8a950c262e1c1d78b8d0676085c5188f331716137416182071ce1105e40087ff0eee1dc420b869d0cf9105e32d866d097e15c47b74353879e198c34c8dd683070d8c10b8211040e084c79c8353036a0db452981830c76192c32085990b2616746278c5318b207841d78149082e1c443c8887e8e2319a4108833706663004611874318dd105e33483d5042225bc4b187e70ea61e5c392873f0f7d0ebe33483d50ed21e620f0c21104260e2c1c88c2f177e05220c1c21106a606d410b8a5306da3ce41b182070426060c6008057057e0cdc1d78149082e315c40584dd0e220e2c6178bbf18b2218c085884911160782431c337057e015c0e0819d10c6054c0f04711866e0afc02b83bf17d605f47a84417842e084452982070cda0f6438886e112a2312c0778c1309a2105c1c68dd11e5d0ebe79c8337042e08440da8a53057e015c1b682070cda0f64402839117d621fc1df81c112de05f4085863d09ba1fa462b86cd0e21060e1088353036a085c5298f3906c6081c10983cf0cc6374c0c183af065e0cec1998c2f18b2308c7998c5709ba2efc0a48c3d0ea61dbc629861d0fce25b44918f4d0e821f7a61ec66907aa1e625dfc66907aa1dac3cc418386a606d410889bb06c6084c0c1838d07160e446098c2f029208d44a88c57177e316c61e8f5907aa0f1c1904f598fda1a8e3518fc2987b0f641e382a6977f196c1e78663078e1f743ef87a9177e20043bc945692a319b41ec86e30e21060e1a981b5042e084452981830f230b0c61e418386a606d46e9821106da0d8c334820710fe258c0c18c230f22316463787250e823d343dfc7c718b51e461a981b50422081c6e9836d1e66315c43f896312a20f3c3318f590fbe1c943c84183840e0d4c0da8dd306da060c46d8f39025e1efc0ce4f5986a60db40da83630422084c7a68c5b038a1f1c39586ab184608643814f518382042a6e9c211101630f67998c568f7f0d4c10881b51e72085c5298059187a012c334866d08750d4e79c82170422081c10983cf0cc608545c48a3f071e1efc5f687df0e4a0d4c3a0873f176605745f08369066604d46e98f3317d20b0ca3c4e97a8c60ba25f5c057057e3a5c0ce43538cc60f3c10987bf17da) (q (ReplayFast.packedGroup 6 0x493e8c0812524dd3f2e0ef8fcaa3fb47f4091919ea40318dc1004521891e14828c9c7ed0f79381e4a393f71c0d436603d807f05a61d0a849d093003600648b75093a14e007484950a1a142006c00c91b6a143436400e90a2a03f147428d91c8a0370b442384fd18a3a146c8504963952e258a7e4c4231f91032ea0080ca8cd7169c2d5866a9f9f009c01890249f9715740b64f87804e3e1a7e4c0f500f93f1e298850c9f8b226456c4fc3a4be0d749734fc1849a0cfc1244fbf821a01e27dec02d10493dce7b991a69f6f04340574fb584be249a7d9c26705d608727d7c0f500f530f646e890918793eae0ca813c9f4b048c8c04f9da3fe048c8d04f9b824646927cad1a3024648027c8c55308093e1e01890169ef7009c21284029ee7048c9024f6f921213ea7b2c5c117d53d8e42a813c8ec71d8c03e4f598ca6197c25f4f519dd601e27a7c0270062407a451c8a30f753d3616483de9e7300bc79c4f33800e002c7994f39851a3192799c10d279603ac797c3a50401251e2aa89469e57154c2034eeba8be06bc2d7807c9dcf167c29f4ec78ca619742c04ead815e02cc30685289d4f0f7c76386690b013a3e240866e9ce318a466c4e558a92122a722c573083d38ee04284770cde127c22d48e588be116c31388e49c5712ac23b4dff86921e6a6fcc3470b4a50c26ebc299048d374e2cf85469ba300c4a044d45912e02d266fc319053e093266ec3a70f0111ee24180b488ef11dc23d4c23895615ac7714b7b884a2cea355c6ab16f606e461146ab83761aaa66bc45f1de6337a669c6530caa151a60bc7ed0f652c0e67c8c1702c62c0a662c62d294931e663c8c2102c22c3265fd10719570d748814c8d868206ba63cc16702ca2ada37dc0b1070602ca141c51105061452252c4a50e0e1bea62dc21504260552141c5fd0a8d09ee141827b07bd31662128ffa98af170427d4c558b82110a629c4ad08be3c2c22d4c4b8bfa181422e44a1810a128423b845a988f15942884c3d880e204e40984fc95db17644788aed08bd30d62e093d0986315f42a2c045083d150e2a2865d0a8511ee23d866e985f177c0834c2d9a9a117a609c5d919c1301ea1894331803169420c4bed8062155458c4beb8f0e13ea5f4c0211dd50b0e10682c2866b083c19a4bbf805e334a1cec2090739262601c8988860b097c18246fb8d0e1bea482cb491bfd0e3e083890483970dec0e542b7856e0e3a5d0c33f1ca92df609193e896431a645904b53866630c230fc8070c3d1bbe3a086ee8c970d3432543af89ba0eba59ac5fb1d1d05162d581448e6f1a6439b4505824e14124a8c0851bf11e361a0878c928b189c64648f18d3a335a45ec71d283d22ae38e8cdc910f00cc11741c58bf60712379c0430de51abe02286ae90c7021c756448b8d1e122a42ec3a91dcd21261d48e3a89ab1a3c26a47c58b5a31ba3dfc34f16691ea61a78c068f2316bc65f47718b66152428a4763869606ba3a1c4e502391c461f094648bcb0bc410e45e38bca194c2f147018aba1012379c68d063a0932377c38106921f6c32e879a8ddb18043ed46a3858a0a92325c5a90f3518661a3815105e91676140821e871f1b4c0f8436ba296457c248915086ab0b1c1cf823505490c3e0cd830f198a217219dcc5503350b0e2ce833b12890aee38e9454845317ec3e541e1918e14ba083c2bb03c20d543518809020e192c77787251db21a8410b8211040e084c33683d91e7206d41b6833b14a626ec3768149072208a437982c30c323cac7a68e8f12ae258c389948110fe1b3415a87e9182618846778c4a85873b641aa8207020e1a840f086a305760db479c833b042e08440da8a530426192c77789bb0dda05241c882290de61aec35e8c47016e02441b18e2a8453202416184dd04510aee0f083550d462024083864b1dde1c9476c82170422081c1098215134e28fc5558b890b3a0cec37681490c4a0aec1b5836f06d22e845f68bb30d821d145eb8be1185a391215dc6ef0422084c1aa8b891db2041c3258eef134e1bb40a48625071e0784351821515560cec2ce8217147e202439286a1040e1c4415d82c30e022e8437986190d7e1f145eb890b09ae17dc45847119012221a380c213042e28fc76c810705760b0c5d086bd0de51bbe76c83611e4d1bb632d83c70dd90d56083864b1dde3b6432d821104260f1c0dc81bb133a0d543d281490ddb1ffc3fe83578e2e12221aac1070c963bbc7da41e18c9607840838eef0e4a3b64350866907aa084410981b90376267437681490f4a185c1c88355171e0dbc3e2895729021f9c3a9879886ab084410a8213152a1cfc3a0815d170a2dec09a8e9283c319a41ea87991db21bbc379880b1e72041c3258eef0e4a085c108820704260d540da836d14a626ec0f082c30dda05241ab8f2b06c21cfc3a08c4f184604c4199870086af08441098ed9020e3bbc0da89bb0dda05240f0836d0ea63ce439286a1040e0d5c30c8f4d0f96255c4b1948110fe1f9c197861d185e1dbc62943578422084c10a873f0e82057462781311d250d5632587531db21bbc379880b1e72041c77786a1042e084410989a7147e2e2437682c3071e052431283570fce25a44b7890b06aa1c9410382130f8a21fc5f683330e822eca1abc21104263b640838eef134e1bb40a48b89071e3ce4392820706ae) (ReplayFast.packedGroup 6 0x526ea4d9418a6bf1a0c9af54fd87ea13ea31dc7170c7553ee32f8712a9f312ec1ae92eca9ef00cca3d54f58b864d4a25dc4f5097553ce3e686c2a6271a04989524b8d06492a989c683262553c614094149ae3197c66048318b82111225dcd710d161a3c34384bb182a1a0c94b930d26124c2c14683090aae1a9c442890709f2145c28e883123413516194847d0502351407854ef85a6047aa5ec6310ff552a62ab8b189f5f4c3c44bc363248912ee44b84bb29de30547ce8d710ce21a3c922851d003a001c00592f526124a5ca3d94a9004a44c482884af173a117c1e884610b66432c76f81c1120623fc41c93f1119e025c09d8faf07ed35c660a94ef1ae21a0c98594b127fb0d8c9874d71982a491249bc6730f9a3bbc3da8ceb12370f1419c4897a9de305400594f1003a147449b86710d1e49142e08f65169e1a0c230846707d2432c94b930b050203c405a802512361b243a288971ae124de60a94f10a3a0074a778007248a3d94a0b8b4f126e123c2308467043616849fe802512354ff6003800b252e432ca3b8281016613bc21d44bb982a12ec003800b1e4e314c97a44bb89763054a78851d003a1a1ca778007248a3d9449b8b4f004a1184233891ba0a252f486544bb982a12ec48d800700163bc4629929492374ff497a44bba9e2305428e801d248a3d9494b8687000e12eca3b891aa9e330547ce54ef982a53ae3409306a9331f34a4c54e18e9236aca7054e986ba4eda60ad4eb025653a460a54ed8d064e0a60ac35d182a4eda9eec0f10b3a0b7412793dd05b553ae60a835d249d53a60af8128a9ab0ea440054998e9e1d246259498a96f1f5c3a85487801e521aa58c00f02013056a5894d50d1e52dca6d94e906ba19cc33882ff005e0a341af823329ba49fc4418557182a1d7aa74d4d506ba1a1c93c53eb80561e0c9f554e78f9a1d3aa72c1df05263032a71c69d28ad53862d48798a9bf155c27c8c1585fe3052a6ec35d24f90fce1fa83f3169d05ae011819702d5534e23390bea99b1a049cd53738d024dcaa58c6832962534ca5b868129aa1a1ca6d835d24ee49f4180927924f60a341af887d24fe093c777822d0b66533444254db86ba48daa6ac35d0d065354a4e54d9a812221445694910461535e1ae926ca9a71a0c347868129a60d74a6ac00f24f60d7c080927ea9a70d7493b54d18bba041aa67c697039153364838edea9971a0c9bb4f639ec63b7aa64c00728ee531e341907aa98b1a0496447c1805e0bfc14687c0a9871a049cb4929802e24a2a4bc35f292d3a3e1408e8f10e541de340937e98ab1a0483b4b4f8b822d3c62a54c186be4e9a9ccc6830d024e62a5bc35d296d52fe22e810708f219baa5ec00b0502167403a80b2a9771a0c93d54b98d064722a5bd49d0d16528ca5ac35f24fd52ce16e80f0a9630d747d254af8d02488a9c5c683271552b61af9386a9571a0c94654a9805651eaa53c35f230d48863419220a947003c15d52398d0648e2617c663185d5146345800728a152863419226a93f0d7c91452bb8b824aea854c467215152763409276a93316a429f54518246514291dc3032475218634c8860a92f49d40929186a92b00a40ef948fa91e2072903c2f7031930b620e8c2d043535466a8877ea40746a409192069f373e6c9015493833a25be54b896e982b240448493b3115e3054a48c3c918bd20c633982f31061523e42c816ca9171a7422f54898cbe195c27385df08b151de5a49476a90f1a64a2b5485876225baa3dc28d2812221444c947aa8bb1a74a2e4c2d90c612bc6168b9c85f70bcc17d9414a907123c54552f9801e4be459092f6a8ff065c07b8a2885f70884137824f05f551f6146947b84da2b2411754798b8a110a3e7c74d0e921f3c29f54779b0e03e412f843704960884162839f1cd20f7aa3ac35f247951ce2738e20a8e339a40285461a52e3c9c985946120a151be1d1831ea7fb001c0058c53095a4ff2031c02300c551b61788222a8d71d3c3a3945986923262715c69d1c555146a2886f328b22a2c31b8cc698a71a6c629523ba3ce0bfc91d478b8f161d32a33c69d10c1519601782ff0f8150ee24a943aa8c3259c4c4c43701f20b144c454599516514407386f29f8b00ac7e242c390120b0aa28c31d0afa30c412587910319513e0158824a8930bfc539544785c20b6aa1ec41f0f8a1e12747c47f1d1d4f3613793cca8770a441ee54218cde228429a850ca83f043475649398ae2086a253c4b9094e19ba2bbc5770972086a47bc5c1121223bc49c88f6a82f1704222942d1dbd3f16a048fc49c7704340584e2b9c56175c2e88e3aa82300a4a07c29118c9503601488249c57117c715845ca817159c217841ea807008c7fd53ff873e0a929fec66d1692388225dc007001621e41508d7f0976303c07953ed85fe4faa9f4c45f1a9a116a6a8c785074635426a6c44719da353424553e78cba19942418cc0a5fb4bf409291a2a7cb17743de53e38a3e13ea902d205024e4c029edd1fb024646729ecc3430f354f5697d812523414f46921812723b547f68fe8127024a45b242fc49310bd4f362308872a7771f7c3da53b990921ef27d7c19508463eba433c86705294ede937812723bd3e967d291de87ff0ffc47b53afa4e204948c14f8f918e14aa4a3c0310c92251a7c5cf8b1f1e22ca9d5c8ef1951)))) (q (q (ReplayFast.packedGroup 6 0x53c0088a4f00da29241f38ec306ba3c42ab1c20f0412074c14781d9025605340a78a530c1e291c5278a572ac31cc432383bb076e1e8c3e38e979d2e2572aaec20d041e082450e955d2abf0e0c053955b0cbe0762aaec20f0412083450e8ab304d62ad41cf82c9086e0a92aadc0a7072954ce0549532aaab0434aaa5559806e00d4a2d5557806a00dc1d0945a9f1310fc7c4433f80f20cfcaa455558742516c01b88b6aaa750940645551867a36aaaa7c3e7253d553618f83230d1a0922a96c4f12a593d4e0b880109d1b05c47754e8181fe0d040ea865d0c0606bc0b8850e9ceb39d47a28e810a4a3e6273ace8d1cea147c7a94e8d8a361474746554b84ca087aaa4c38307be0b341678078aa8f1a3ca3b5545870602840e94e73841a08247398ab6aa8714d4a934af386822bcaaa0c019102d4cee146822ea58f00fc346894b852e252a961c7cd0d2a3bbc3da862b0bfa177295dc29f1c154ad601b819f1cc52c96111821f05ba093c5924c7982aa056430481d895e716945794b0398f22c0a952c151035d4a7e94f92a50b82170c99852a5a6761714994529fa4be49542df9252a46b010c0c45233a4664b1c91a85c5256948ce94f85c30b7e48ca94fd2bb2479335e6258cd6a31b17fc22385e09887310c94f92a50a3e462a621d2c318864632961c5250a3a4b0aa9fc347031154f62c285830b421072a9dc0e9240348040765539807e0912a9bc4f10e2554d630781d8aa6718340ec5531829a14a2a96c2d70239549e38d8512aa3f0b6c45493bd0e01541e1cf82cb07bd537e38c874f0e8e16b41a4879892a71a1c25b8952a6d3065c00a813ca6cf01142b481b30311335e2cf8cd6982f1a6460b53658bfa167c9b1c6270cdd25664ac874ca583119c22150dd87420c8285bcef305c6117a843c5b1069e1e62840c28b05224b027d2c4bb06ba543c7d2869b0d3a1a5c840950706be1a049b35081802e007400d83e3216e0214008803b210d3e968408fa52a1e0f8ca83801b0d061a041fa94df21b942067d2950f002e0d7425d83e3210202147b980110076421c48986832071421e1af8681210d42e63408ffca103543c00d901186ba42ca7d2c4bb2a1e006c00b835d003a3e948088f732a0e4d6a808d50f00360d7400e90b69f4b0bfc017822507c642dc0428f73002200ec840828d0466220444a826d0d061a041378fa5282a4042840c681210142de01790b7212a0a3434182fb2171437e34581c8a1bb437c34281c921b9437e9b28f7321bd43769b490dd26c5543e5df83c915f550863909420a9131384a44433590160cd21cec8050739519e1f19466a8ef00e4a3b4063802a018a576c69d15d9304e3908c12860b0f4c18241cb900e072aa85c68d2a1d15de0208576a8171a2ca0542b7899e0ada250c69b094130c63458c30a9f3043401a807ca993085410981571cd5526640588050dad30062d78c00a8c315242118418a78f0f849e3545d810a314a8a6c681229951261f1945ca1bb07247b990dca88b1a0c8b054178e321a5438853dd87c22c829edc2cd070a0a1297cc35f26f51ece3e687b2a407021c1f193c4a08b001422d4fe5895a1c527b2cf6507e230d27d2cfe5208a420c7b9c2ff27b920fe1f0883e985b50c432e81d895f700bca244875810e12bc0208c2c857b0f8c15e4813895e21d225dc813248a3dcc409951f2a1612ec901868124da3e9493e92770a3a154ca8c84f9246e240448193bd11d22dec57d92790d1252c4a644afb89222bec1f48440a40712ec409951f2a16003c59086811f4a49dc00e86951c2648dc0199409110a2264a3e92789f3b1f34a224f7390264914409800709ea3dcc095851d0d021a0c25d8f9d240649f493b855309f2240448193bd112a2dec0948ed924f640d44b3825f086e09bc713826d062e0a1c12252039f3a12ec7b9851d102648dca8c927c9f3b12ec34186811ee60074a85869d1026003c709923724ee49ec7828eef1f372424a9344bb902612ea7cac30115c93dce409951f1f49204e3408812925b16ac03f4813925a1474496801d1f3a0894a7c881306ba4bd4a0b8f6509221a0c01394610d124c22496cf9d29f2204c1ae951f2a163e549ed9203125a1a0c2488f731f361a24a584f9da5f214747ce52f9a9f2204c1ae950b1f3a007497c8f6500664a5a97cd295006651ec58c855325f1480e0078f952406215634a8e1290273e7428e812b001e542c34e88131c2653e41ae800b09ea1a0c985930d260e52642a98d4505ba13e442a90ca9a8b002c6a24813aa161a74a7c8f9d003a0d74007952f006654b44098b210aa64c32a97c35d252d54b6019952ba8f64c227cec35d2a3e3e72626cbdf036a313242ac85527c1526634e9498aa531f3436254998e325262a93c5b31dbd54961768daaaa4712444965521806613e49fb8404a9cf1c64a73551f97da547c25d535b8d024d6aa8fcbed29f154761848ae49027002c41286fd1212204aa8dc2dd27c154662a984f9120224249d988af2a1b545c62f550baa1a542c93f551584165452a8bc2dd05b2088412793f8aa2b083409d55138b3e1e12a88c2210446097413b550f86320a74126550daa160d7c92244bb89764992a85c3632a130d749874bed97da541e1fa83ef1c0d2fb65f683ed128d541634d85bcaa07242c3e555018f0e3b7aa7fc01b1049) (q (ReplayFast.packedGroup 6 0x1c4c5c586d31f4d073e104820b170e4ffc5bc81cf1c6a0d7472041cf840e124c24c828b1e0e3be40428ad726c63b720c3ca31030e28f204fc549013e026c035820b041206045bf8b8307f60736765835d1e29060604d8147874205dca2d409f81360d04035803b0836086c24584230d162dfc1d08177064d026e035820d0416082454a83a10136516c035809b041608341048a950742083c50d8985006e0604008809f15320b3c04e86b2813f0834105806b0136083c50d81cd09de027c08e82c9028d027e105820d041e01ac50d8037130a082454a8181013600441d0809f010a080c551862d0c6e2aac552843f1da20d7478d41cd806e0834105806b013601fc1aa814784d62a6a04dc20b041a01ac1078a1b04122a544c2803501a222dc04d41418f9a0f5a04dd551041608340358209152a0e841078a1b01b200d40a3831e80d7026c035814107420604100865303b20dfc1c183cb0685050604d806b0742081c0a0833d06fe0f7c0e681130406194c0ec41cd80d60e841bf8207067a0f7c0e6820d041e073caa48079058e183a0e7c03915ed05061c78ab90d5a05041c781cd00d6083410781cf12e2183c06f8010839f05041c781cd039e01aa356c38f039a026c03583a1041a083c35683cd27fe183c359c11d0cae080a356c1cd0136074e63c81d2839f0364068820d039e0042307ca2104d6287a1c7c1cd00d60e8410395512ab2552219fc6710d850736035809b07420d040bb82010ca607540ec814d07060d0a0a3c25f2a9902a606c954c813701ac04d817707420804035809b02ee0d041d082070caa18dc646814d039a516c1ef93cb058a088a04dc14100d60e84106820f01360434041897100f200440c082010c6e23549e5409b80d60e841038147014e026c08b80a9067e0f7c1c382030c5a18dc0829555041a19e44c78997131626644c886c90d6610fc7ba433f80d6051c04d80a7022e0e84106945b06224ffcaaa81cf931609ac4c64147828201ac1d0820d040e083c19f8079143e0d541358a208283555c03540a3873e3d32036c3e71e8901ae107820900d600d403680a3028e05041c7810d01d2290c14382c50706073a1c7c06b006a01b4051814702820d0410481d303aa0e0c32e89ad1ea606ba0a0c141029a1e8c0388220828f028c036806b006a08341078209130e287455980a70706074c14781d902562b14304860f00222b0456581472ac22ada051c06d00d600d4106820f041209bc051837f071e261c50e810d27ae074a1c7c37f029a54c40e9860d10e5028e036806b006a083410782090146043450e80e90f460d040b8814111aa3baa051c06d00d600d4051838f03aa050435687a3841e08243d1438f8146232c0e886ad071d232e32e80a3068201b40358035041e08240d781710d5a1e8e4ba80108d5b09bc038821c81ff26dc00840a380da01ac01a820d041e082450e8ab7022609ac55a839f01ba028c35686090c1a2b0407f8abc8d5b01b4035820f0412083450e811304d62ad41cf80dd01460f2c4c3826f03aa2df41a1cab9063d03fe104820d070e2b2c39889870c9a191c359814b12ae25744af88c1118e232c07f81d5002204ac29584bb0a5d03fe2308209041a0e1c5658abf0c9e191c31f81d10c061164562843f0f4639f42e3851d08dd028e104820d157e083c50e82072a660a3c0ec83df157a116456286090c1e0d0c21f87511ce63dfa036c06b041a083c104806d01462874069826b1569028e036826f00d6020c051807101fe1ab40e940ff80da028c038826f14a9028e036826f00d6020c1078209071e0dfc1358a450146292c30681d5033e235410e40a38412083c035806d01060e3c1358a4501c629341c38a5706fe021c35980a301fe075452886090c06293c7408a5309ee10fc7b640a38412083c52383bb076e04ac0a780a3149d0e3e1dd83b7041e08240e981d9025605340a7860d0c1e291c5278a4b14ae1acc051c7311d2e052a036c06b01060834107820900da287452183832ac501b603580870106083410382090226035403683830a5a551414781d91742183c1ef83a30f6e028c55f8abd158a2b2c3d18f88814701c40a6822080db08341048ab300e2087a035d55d00da01ac0388a552aba01ac038806500da0d0410480a30136045c1c789af078214a432e81af02e209ac4d68010935f0d0410386ad07bd0e3e03580a3022e026caae8065039e0dfc035955d00e201b410e41cf8682081c104852907be19741cf81af135e3d4a051c1d303aa0f3432f811c80d701b4aae8341041e0824521806b014603fc0e981d514a20f041e6838706fe18243018a57148e293c7408a5304d61cc427b87a3148a3e847cc838f0555028e107820900da290caae814d043a0d541358a4480d7083c104806d12ea55740e78a4b01463a340a68141002201ac10e4e8d841e08240e78a4b014601b452189752aba0d0475683c1079a09ac5228355054a00e47468832839f01b423080b30016083c1048a432aba09ac5228355039e29560a6821c839f08241078a4304d629141aa834101fe073c356c37f0439073e104820f14a2118452182072a0e14a452a86090c06183c3568a4f0a1e294c36584f71f2501b6aae8341041e08241c1852d2abe25d4ab180a100da19740e781af006e3d4a036c20f0412292c4ba85290282) (ReplayFast.packedGroup 6 0xa1435c86630cda1214137846107aa085c10883c7089a002c25d845f01d61b7c2ec8df11c9a247c63546df8dbe38dc1b18e608dbf1b4c48f8e011bca0d846f446d39c2e0d7470846cf85e6316a226c23f0cc619b42e3844d090908fe23085c70cc619b424283cf07b20a1435c86c10c9e08fc359440d842e0844206423f87c60f641e782850cd2198c11f822105ba0bcc367853f10d21b4c36ac5d9020d1b4e33186690a7e145c2e4801f000a196c33694bf09fe1b5436f80470da51b7e2e483d504220f1c10a8321031a191ca0488ad05b63c0417f8eaa8dab172434586d38c1e0fdc41288d28d9f0bcc00383d5079e1b4c36788690e36044c288876d05291b4e1f1866907aa040438c87470f321d9c3da46cf800a19a432d866d0cc6177ca5f423f800e19a41ea866307b209a410c823f0c76316c43487991045193e2e3826f16921b3c368864f006a3c047e28e508c9f1acc2e383cf07b20a1436086b90cc619b4242866907aa085c10a807b00f20864218844d0976193c434871b0d1620443a4444d87c60044226810687770f8c1dd46d1803a006c70446cf8d5a1ace3418fac8d5b19a410b82130cda08541798b4b18b601ec25d81250862193e60a8f208c9b3a4c7008c951d71191e75f83631e7518fe33482130cc6085462d815705e614f2307cdf3084a3d822e4c017003a37822e3c2810d023e8a206cb01081a29ac0638a48881b085c108840c893b196c10b82110cda00fc07480eb054212fa243c5b3020d10ae2158e571c7a0a3424880e48857124c0c180e505163c22207c00115c50f5e0228d62877b0d341668268877700d466843b38c5e160a1c7c259049a0e941ef4343840a06ba169c85b08090ae62d5818c856f021c07942958f3232642d4851084b3092c163824c84af1a545f942058b4a16ac28841f18b564a920e7c2d30241073610c874e83030f141e184ed0f321e6c0bfc71306ae11c20b8c0850bc1051e1d0818f294905161c087da822b0804101803d031d044e44e82f481bb0cb416c82e681ab18743d087e713861f1a068c037031102a626f8485090e182c362409f8bf217d44f9409b81364984a7a934e8137026c9ac85c524c5026e2e085bf24d501ae21f85eb116223142e54065813e0e8404d834102ee0c7c04d809f02ee0e840328035068201ac03880a880d7026c04f81770682083c105806b0742019401a80d501a200440a28a3b01ba3bac0928c0f040228f43168a3f09ee3b4c1ae8f1e81bb026c04f81770742019401a80d1046a4802068c2250136027c0bb83a100ca00d405c834100d6193c1de83b30c7e082c10780df01c2034451a954d1472303c1008a3d00ee18e451b8a4107f61b5424e8295114e23f206ac0350cea25cc03880d90491027e032803501360d04035820b041e08240258a31133a2dfc038810d0226045404f839f01ba034c5c1801102e2035411289270646082c1048b75028e1c4c5c541478ea6082c104864d077a0eec0e68257126a054c44f894d0d9e1e3c5c8876b171903560b8839f1b8d027e105806b0412026c1078a3100e22dd4032811502262dfc4ce80350c9e19341de83bb0096051c5c581810ea6027c0e7817f1706035400881710649073e4938712813f10a404f88e28303073c4ae896b0412082c035804b0136019401a8b7f041e28c4086811500e22dd40a38b8b16f226741a0864f0c9a191c1de83bb076e0ecc31f8181170603540088171028a2e140f8842b09760f9c5c08205024a3e2a102c7a9191a2e3432e848d0d421aec5c787290f9507c60b8834111c62b6c12b8225051a5064a378b908303073c47c896b00d6082c1048b790136083c518807116ea019408a811316fe02e4327864d077a0eec1d9863f00960d0c0f8894d0f1e2e340c088e315b6095c1469419093a2e443b5817e830310a40c083fb0ede2e1a0f8c15311be095c2148181051a0feca0c8b870ef62e420e7c209041601ac025809b041e28c40388b75039b222c0e64181885205fe1fd8b8702fe0c920a3c20b04122de4327864d077a0eec12c888f111622fc49a8429056e227c1fc8b830d9a1b445c883a30c6a1ffc65388010ef25122032c09b00d6193c1de820b041e08240258065030228c45bf80712a5a2dd45c5814717061d0c06e82cf16f22ddc0e6888b126a227c382829104e6380a0e6c3bd077609620a3c20f0412082c518864f0c9a0ef41dd814717220e8c0e682b7113e2de436682c9055507361d18341127624f445f8adb0852095c1fd8225170e05fc3bd8326828f193c1de83bb0d9e07c449e809f95b60962032c09b013e01941d081770c6e0812032c20b00d6082404d820f146201c408b811900ca2dfc04f804b028e08949ff8b790516393a0c3c0850021051e105820916ea2674327864d0c8e0ef41dd863f04ae2224447888b118222fc49a842b08520fe40a382af098e10f4042862900222e2425d85c906c6171a0a3c20b04122dd4366889f17161b9436f82491dfd027e04d806b0416083c104809f030e01940a3807316fe07346368ced05523e9c77f828d16f1073604f81cd04160824035809b041e061c0a38b83170e16940bf807116ea045c08c8341077a0eec1d9863f0096073c112834304ae0e7c15586cd073e22244459481126a227c5c586e317220ae4a0c4343841608245bc840f0d12))) (q (ReplayFast.packedGroup 6 0x124c2ae866700921bf2026c04f169209bc0268dfd1cba3e7c13685550cce22640248dd0809b00c45a4821704220854181855d0b2e0efc58e8a7b108e205c0268ddc8c9b19a432d8587078e0f54191821704223c5c7248f6b1eba3a847af83030aae211c35c42898cb619b4260804f16921934728828909263dc2144c65b0cda13043348587078e0f541918f271d56165c7d840bd87aa0f3c1ec83c7017a329442d804f0512196c33686af09822d2435786690cda1db621c86450d631034728464d8cd219b421c8e49081a183c79f42898512105c1ec83c705560a1c79380bd00160014027826f04220854136864d1c9238c435792350316393417b85490d62229c717464d9132105c1ec83c7055602f40058005009e0f5410882150c9a0c8c1aa818b0d6208841ea83cf05ea014c38c871b116d014e00680528d63152444c8907001a002c10982150d9e055c28b84f91d621404029464d8422085491a824b16e208640108c5b12923992144c0bd07aa0f3c1ec83c7194a002c0028211042a062c2a48287009e09bc14483bfa77a39445a4802d11e610141df8dee817b0f541e3815f06463c9c0af800d001600140278b4904de19a432d83d9078e02f43588e4b1c921a3ca1c876d04960a1c155858304321932358c15f001a002c002804f169209bc334865b07b20f1c3588e890b063a2c1268219050e0aac326cc5b02be09b41af8899020e1934284941a8d6300a40278b49017a1ac43b6835d1d991db6137943909160a1c24786b984da226408388ed15d11ac60af800b000a2d247ae8def0d1e13541258423049e086462d8e7f0eda11ce00a8327906e205a05ec15f0cd2196c10b82110cda0fe42608587017a0c9c2498f850606157442343278cd2057c32d83f90b0e208c2cb8ee8817b19a40af865b07f2161c0058217042a377472e83030aba2c7453d8a8900ae38bc639821918b5013e05e804f0d6102f605e800b000a0f5410883c7042a06240c583210aea216a027c89f07aa0f1c18f8473017a001433483d5042e19b41ec8215009e08847578268809f0b7410c804f1e4d014e193867c809f0bfc10a8005042e01e457d804f06ba3792027c217042a013c52d804d15a9013e10b821500a6013c51146458c1e3d2a215cad9276a2b92193c00d0cb60f3c33183d903ce1a641428171020d02f62158217042202f4193817b0c8a1ae2378cc9110b50c9e19386b19de20d7475d432788e60c9c766835d1e2d0c9e3588107017a00d40048473085619a432d83d50cda198c1ec83c70ef2177434c87210cfa1a141348439064e161c378889f042a15741848b1d18e6350c02e8df28de33cd41ae8ee88d6302f42158217042203a407586458de21bac083865b0cc61de464885dc877f10947a04289912609b2103c033042208549de93b3080e4eb42a49206817b02f47b841b780ba016c51040bd88e60f1c351865b0cda130405e8e3702170d7472140bd84de085c1088213017a124c77b8ad905162264476810b148a28d41038443036e3b32103c4611d3e38642338f3e82172b6444c88ed0516124c108821301822de4243844308c2024476440bd84de227446088cb01ca1104358836d071a0a2c14480bd11ce23a477b93bd0216023440d410b8422085432288211baa085c1088207042a108c02c84db1bce042c040817d04320efc1998c1c9197230410a82110c8a09bc2308e9f0122385470c803315b20a2c44993bd2766100c7678886918308441098ba5017e2e0a44ec2170422084c5368a4d14720a2c0da8eba8f4700dc03d442b913a0a0432d866d08e612fc76083d9078e0a9c13782170426230421587a31ece3c2472b8e2509260a2c46a47a388560f641e382a7042e084c3d188cb1c7a381414688d5974a024453648cb87b20f1c153821704260854148826d174a2bd4536889301224ef49d98e151c32221c73d84231041230632d866d097e3d7477d8f7d1c96126414989c7118122761ec83cf113910ae2158e4903063d9a462c12710b5230610b8211042608547ae8efb1c9612641498fc5174a2bd45368c11081e04b402681611cfe37bc5be8ea488e71de41f0885b0e4211cc343941a88e711cc796835d1dc122de32d86630bb6041a453c35f124a39844898e5a88e7216c35783c70d9a11cc1ec82a704de085c10888a701de123c08385b31e020a34136889911da11147b848a79c7a390c718828d05fe103ca32489f87aa0f3c1ec83c71949227676d8284911f00ec21d447388e61de2445d455050911ce32d866d0d9a02e4262847315160f541e3831f111615c442d488b8e3a1a2c1f0866907aa1e243c2879b28ae1ec408344738cda1b341ec888b0e2611ca445c6af10b5222632d86630bb9216e32d866329a111ce1e3865b0d9a2004148866d017213141ec82a707aa084410a832708e62bd46088cb902c23ad474a83011d3111ce1ea83c7064e085c108849508e63e1472f8cc29047077c1088c4918551f1e334866d0e2210e23d1c491092a39223c7c65b0cc61c84a68477b8d1619f23bcc65b0cc61784083476d9cfe018c7524743808619a432d8211042a0f8400783e5246a062c18e857e8dbf126420346b9842e084475b464f85ba316a226c71d182d105632d866d082a1a14263423f8cda198c2e38485047e111c083423f847e193c1e783d90b8e) (q (ReplayFast.packedGroup 6 0x35a45978bcb18760afc046812d036a070a05dc0530086013c357866d0cd210c42838645020e049c1ea821104260f1c10a8321031a13fc0ab85c901c9014e3368669009e1abc21885070c8a041c0938211042608540c5854909fe055c07285c90c86013c1f28127002219b433486af0862141c04f86450cc6009c0298083009a121405d8dd881cb37ac73b802711f5027e027812701ca014c3578645020e08441098215013e06342a484ff080a055c46e88250b92165a04fc3d9078e013c09380e5013e010c15281070cda19a435784310bb21914099865b1ca210348c680fa82671a6c228849c81f7013c1ea809f00860f1c1908005024e0394357866d0cb6116c74d84c6813f013c09380e500a61abc32281070bb219b4334843107ca196c1ea82110426198c1e38215031606242a4857509fe14241908157002205c422984550cfa090c04f40e5842e08441ec83c7007a0af404380eb02f612d415340bb842e084c5338bc514fe023c656409f880a103446e8e470da22092029c027005a3772027c04f1d62014c01b803d0086105c04f83f9001219a433683d9078e081c05d8b21082a0ab43b6405389b2013c33483d5079e198c02981230976150417a8e770a3e0b840728ec4817702ec1034053813e136407d8417042208540c4831d03160bdc2a4813306a600cc029864f0b9239da099d4c9026639aa327c4871069141e10b82150f4513660278fac8873124426c4417809e027c1fc86690cb6084410a857f031a0bdc20b8123087212ec7aa84390a0e511c73b4507915a241c24385068c9b10e425d859786ba3b12283c4fd09f6154c7e6851f1d2112761ec83c70a0d013e103809f07f219a432d8211042a013c24e84171d791276103809f07f219a432d866d07b20f1c218849d0012010c01e80370c8a2c842638507855a1ac224ec211042a081c027818903161df405dd44910b5013e3348123013e001c38c83f90cb60f5410b82110cda0854218807b0c8a013c2bf8799031a1f3c17b82dd05b622a49de80bb09763e3205dcf471bd63d5c2a98b3a809f0fe40038217042a19b4334843100f612740278df0813f027c05d849d89763d2a05dc0bb1ec1105e334865b07aa08441e382150afe0c84021818a817702ec32c82070d1e0f8408394e311110d4e1a981338a2e193c09940bb8176048c20b4133842208540c4818b05ee152447a40bb81763a1a07dc211042a0624406818a81770f3c1ea82f50cc619a42a0809f042e0844109821501f63b3477282e10a3e2ebc53b8b0b183e04b442d8863020e38dc2d980bb17d503ee33186690a82027c108821501f60b847b48133025e04dc0da8ac082670b8433186690a82084c10a849d154e04cc243821304222e1410b8a3b0cb6198c5f084fb0bba242443188250176396a24ec51d1ea903ee1e783d505ea198c334854101ca147428f8f5481cb08441098baf036a307a04fc211042a3d7c07d80e505ee027c91a443986ba3b52072c0e51d063d1c60a86cf1d61039602280fb01ca3d1c60a8eb107c2004421c8e4d0a0e0b6c16e849c8a0f0074456940900422d246f8449d8cc619a4095853f0cb60f54336810716921e6471087510e9a114c3d585da8873218c42d44178cd2198c29e8353842608540ab42078cb630ba07dc659013f30547a34053842e085403c807b049e108c07d404f82463a0c00a800f000e002c0138b21009e1a34a2488c4809f3e5c10b821107b20f1c77e804f1dae3932027c04f0932081c40b404f8cda0f6414382931f2e1a143f6869906ae376a026c04f009a1a3420b8353013e12742838052813f105c32d866d09820d4c026804f0ef219a45a4866d08721a343a983d5042e084410983cf0cc60f641e3879d16421a643f68737001e0f943a186ff1b9618fc29f86451d4e1afc4f38977134226c44f489f113d6027c268858d07390d4e1ec83c70cb619b420b84bf06a60aac0278b490cd210e42cb86450819165e33684170cb612fc7288353809e0134346821704220f3c1ec803f01d60d4c041877905760a1220bc107082e0134283804f07c21a341e7866303ce1de434c89130fda4eea20bc65b0cda013c026885b0ae2122c262848f0b663dc422288ef104e141c023826f042e08443bc8417001603a4143826c8a0f1c7c38e88b681cb011c108821528a215f40c5404d8ef2216c39083e5009e013401f8b490cb6085c10883cf0cda0f641e3821501ca002c0418417050a02f4a2a8695097e20043e387b501de1b041218239246a3a2c322828916e2383474e859708ce3a92144c211042a0a2458a8abb02ce2cba144c2891a86058c614428982ca058461d40e590b61c841f2804f009a00fc13783d5042e084410983cf07b20f1c10a849d01d203ac34786af082e0a1c247810728aa19f4191850b024a141c14287ad049602c40e6821908c20a2458180e51e3a39fc1708f808b2f085c10a8c7b1652015c53f4417807e0f3c1ec83e10d1e4efc44543bf892a0a442cd40bd8d12079a026c04f017a01343a180431e32216a026c779009e0f541ec83c706460134347943905561a64378428981ca3a92026c3c707aa0c8c3bc804f04de19a432d866d07b213042c38289050e0aac20b8699192219340268b711c623a94754849304da3acc4148f02809b013c5a48031009a3c746f48e431e6a) (ReplayFast.packedGroup 6 0x58c436497385aa05fc63749718fda1a6437b494d836a071a43dc37b03de21b443d812b1216150c3928b348407020c10149498cca168c26a84c6926b0f041e682aa924f2b3c16283c10555249631484c4923f0e9c3fe48fd878a1ff247dc30114e523e634383e10cf91626048812f1fa906762c4819c91eb0d3414448a58e3614dc452422986f608a20e2c20b0bf606140e248f185aa36922cac59507ce25922f7c20b0bde248a471c3e7236d10ce21984b91dc5237e46f88e317a617a45eb48e38bd617c45f048df8bea17e42f78d8c91ab082426880c11189232e27b8613119123163118174918315e4771434f869e16c4a1848b78c720802459c605114f139c1a048a1810621cc1c180b0913f16c41a78796913b227444f8adf02ce2b5244fc16102c631ca44ecbff156205945fc488b8ed232620f0c14b026a17cc39881e112b91cf6199873c91130e0c6b048638ad6049c07e862d0315216e3cd8269059a5052423d0812249208e1cf804c901b17b410681350e621b423f3c30323291f1e3de92328f570c0c17f90468f4735ec828478f86ba40223bec6330afd1dee8cd835d22fd1de68f691f30aa647ba3b6c13103d11d2e1ac862506ba0d7c0f794850fcd0c1e27b8f49060d02ce26f80b2828f051c1014743a65a170492d473d826a067224dc4cb087e126a378c6d5262e0d8c92346d586be0d7494246d38da6433c1ae90ba8da70d8c1af90ae8b8b426c85185c521291b4630984f70b1a3e3c459406b8c2a132c03546cf8b2622c235cc3cd07a60bd2359c6291dc51ac6347848b1dea18a41a041d38016067c0aa80a10706074a357c02b0d4e077ca1346ad8016001410d86730a2119be00c81c1040d08460c581930b560842336c0451c8905b60178233282605b2334c123033e062a333c71d0d32464a331c5111ce2145232dc68324a5196693a864f86be490a326c6812505192634e88748c8f109470346458b66143a31fc00b000e03b2307d405110d172627084ed0e6d171e4f2867c8b2f12842e88340809b0134a3840a3809a028a2a0c04d2a0d141e0268cd689b3013485b44a7809a4d921c7c04d071d12760269510890f01347474477809a2622236c04d1a99115602693e888a70134a104451809a129a20bc04d1c5510560268aec87bf013423b43d9809a51721eac04d18a509ee026827a879f01347854277809a09da1e3c04d1c4d0146026805086a7013445041f3809a07ca0ebc04d03ad0b8e02682e2868301343374289809a0f7a139c04d0082021c20d936508bd08fe0558f0c842f124c109c02d0c922082108c3410365070e1cf80ee80a7014c20e417b8d161dfa09cc69d1a9e1764005845e8267124c220412d8e421432085c00500f503ee2df8442811b15c424540538d16160a027c8ed1951013676c8053009a023423e804f10c63d2c70f8e51003603ec0e08e871e96013411f94150d650236029804d1e9619b4331808c809f014c0268f4b0cda198c027808d811a1232083cb5110a204e2027cf611db205ec0188053009a11f47a5823f009e006c00b8dd91692385c0838e14809f05ec01880530d2e013423e8e1f009e190c7a5881d10a2042a027cf4b02f600c440e88510cda19a421885490aba3ec4027810b8c1e01347a5823f0d660fb43568e872a36088a027cf4b00a60f8c0bd804f07aa0f1c14486b30c760c7a029cf4b0d061de43c78f4b0cc619b4026848509061de434a823f02663eb43e694570d8a1ed433683d900a5041e17f8b2481f704b40bd404d809a165c789404d809a006c108404d82f60134108810b0426070c08385b3040e070410b863f0c9a03ea10bc35d1cdd070e36a81c28427070c02686d5038601340bd810b00520f541e783d9078e319c10b84870425085e0bd869d07c6155c2aa8ee91d9a085638e877a84270f1c1e783d507b220d4633410b838601340bd83d5079e0f641e3810b1c6e021c431840d06a623c4766848f0eb2319a085c04d0426021c0854213838601344788f8d009a0d7410988631c85084e0bd835d0426155478b4213809a070c34e845d0b66116c247817b0e9620d40118215169237b2108c6d3011a01360268ed8825b121c103404d825a08440e1804d0d663e74a0a804d0426085c73f8f77038211b41398b9e842f53fc47784872581084610b821306ba013405b8e16825b070c0bd865b042e084c331802f0046013405b8415020e17740968e851c2904b6108821308ce1cf43908107025a05ec011803106ba09cc20b8b491bda37dc3479454882f05ec0178ef0882b05ec011802f1bde2d2477d440d810e383a1a9c0871d810c9e2ab8834855b1a4ca14421582f600bc0188ef6840f00a40ef8c76811b021404641c38c8e0d741af8eec82f7013c44f4171805a5022099c00d1d4504b632d866307c60f942ee4061864e018207dcf2109763c4a072cc6314b2016456840bb8f9a1d2204fc01d104902362e38ea280a71b74389404f9e4e014c02786af1ec1014e1ea866d0cd2013c35784310a0e0f64029804304d200f400f809f0c8a084410a808d0a92063417b80bb186e29ca05dc3d507b209a405d88a9186e0b6a05dd3bd08063d2c00b8def09263772046c66d0cd2013c35784310a0e027c32d8053007a130402183d507b209a400f8645042e084410982150c8602ec2ba8c81150a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x104c15181ab01b60eac17b876f0ef604ac4e98a13142a283406ac37501a904ae1f283e30b8a4a7c919801b00661e0c9fc4065869a0b54389822308e216a41f08ba30f321ccc325872507ca003c0bf83410a7e04ac0aa806500e203c40e740658d7e1a4c350834d0b8e09fc03240dd87222852032c7f70c221d4c33d86750d261b3435082d505120e240328541074a1e243da8627036203744f0898113aa26a419680910bf2238206ec5f701b91c3604881ca81bb0dbc3e5895712ba5204a31941913ae03744f141b193a227dc4d989f502de2762032c3890fee18443a9867b0cea1a4c36686a119e206ac31786290f120c6413480650e1a27dc4bc89c5136627d405f81b08e1b1c344cf89a7135226944d583750bd60352386c4d30bf21c3404881cb141e28642c785988e1b26044be898306f603522e3c67b0cea171c4d0870d012225da399c3e5001219d41c1860905120d0429f814f097a556c03d8cdf04d112f6004800d097a07ec15180f28e1b26840e589ee8ddf19ec33a8d5b0f291af61ae925682ff1ad40bf82228d6b0b4435e84708c7f1fbc3f9879907a61c4a0bfc17f06921bbc3a0863f0f3619745f886bd043e195432e83e50cf619e41f182d50e261fb49f24599900a2c5a10ec4b11b9905fe10e817e8b2b166439e43ad89a617c42ca421d8d6a0eb431f821d075a1ad431f8a9a8d6b0eb431f82d50fd611c231fc3490e821e5208ac63f02290eb6342871305aa0b4410f417f8d6a05fc38e8733079a0f4c386879b0cba0eb43ef470d82fe1ad43e68b210e191cce0bf86b516421c4a0bfc6b50dde05fc38b87330fd71af4111430da33e469c28d919883330c343f58bdb15462eec09a8198861b2f445dc830d15411fae2f884d307ce0e5c5578bc3026a0b648cc4397900a1874552430d865a1fac1cb816505b225ac45c830c9563082c5968b5d167a134c402861d0bf22a961c88b1695332c2c6868baf19ee349c680820d0bf20e5c4b9c8050c3a134c58b496f92de1faa0ccc7eb12de06623f5c3970fd51f6646d819882ff05fc1d6873388e20f343ec417f8dde1ad43c9817f12e60876168821c8d6b2a943cc87950cba1ccc33e86b508e21c341e6869915312a961e98349069a2a6e23886bd04390c1e26983e7026a0c1a54cc7db0fba1ccc0f34a7f8cae19942c047ad8f5a2b4a53dc69d08ad29de34a87cd29621ed43b387468f671c6434a87b2894f115c253821a89e7011427943bd85e6505456383bd0e991c06018870094db021c20a4a678d363f943438005083222cc22d447f850211fc7ce4a5b8cee1d3252cc6730e99295e27084ef01d50ece20f83b3083929560cf80d0949718141a049018aa613e2387c6810d06420a279c57d1fc9028634180a0830719cc12582210492090410f40a587060a3a050c183001629040508a4b05e614dc0a1871b14a61d3c0ad8387051d028600b907b002e006c7f18a41158e096c0c1800b12ce0bcca0a8083010a1274140809d014202940ad943502aa145c2d5853b14aa0c5c0c180050016005c347868904560abc38784f3068207e40c9854920e6005c00084f912020fbc34093bd080a41aa52aca4105e612744b38183001650540509435062e056c28b827d04de0014705838f050e064c2a48af9002e41ca529c00b282a0bcc29b80a102b5293e2d9885e84b31a3401f950b04b20a220c1c6830305291601f950a869f0a747054183948a29041a78a4b282a060c14080170d0241d20c1ca4114960bcc5229415050209bc24e8a4f002e12eca2081830086294c826835d2061294e00b8a5317da405a529c01707d70d7481a41838976005c008867507c619e44a08a5320f2005c41083eb030641ba529d06b20d232848364941853e25041d1824c949f0d3c00b907b148a290400b941505e612741408a5314aa004452786751c160a7485c4a55802e12ec8394a4f94a60bcc24e8967282a0044a1a8675014e293c14e80e907420932529c03f149f3fc4526c35d1fd90d3e5208a45069e29340788a4f0a6e1c6c3a64a4f802e1a048414a4d94820bcc525c01720f50d3e1f28a41024a00440218017069e0bcc82b835d20710d3e092834f02b214dc83d4a4789263272522c01b002e3f8a521c4eb0d8d08ee349823a9483007400b900e84770f4423e828112a212d411d86c6947f28fc00e801b002e3f5251fca3f2016004c84c4a3f803200547ef4a3d86460f0417a4a398cca5232316c62d198d032e01080f70196205a407c087101d28d634585710a2a28c6288821b1dea18a42fe8e2d06811216332865d0909066619781650331288e14483c71b2e088a367c20d0d9d105e04284168897135c22549bd825e0dcc5a989bd038d28860428414943f16a4a894a1d852e09124f5c3c1079a0a924b8c68512e127963339232936f1c7c28985110b9a158c1a048238a66311a410caff093220a44104243892a119c22042418482090c41145038d1e140a4d8c313063209da385c7ed0d321cdc6e6870b18b926be3068156935b399c111442b84de10aa4cec5d10f5e0d0427681ec933301142a286690316068c21d4997981649924c7c037033e01fc03c84ef0861119623290a8931b1be448f81ec9317011420e498999b6055a4c3c21b1dea0b8a4c2c5d90a2525d6009881c82d305a440e48b7875222da436c36d036a) (ReplayFast.packedGroup 6 0x26c09a814b1559026e5d6809b17550cee1058137026211bc586406d869a03640bf82d508e2145c3a787170f32195432e8c99210e1c6c33994e70d7e1c4c349806d0ffa1b841e081990bb6066c1a687990cba19542ed908704f60c1e07881d884f7145c0ae81b1037e04d45558aa32a9e2a820dfcbad1766553c5d5419b8a2e06fc0ae81b1026e04c40cd41b1a3520d748c2419b960e2c3caa78b048333177c22b406d8caa197416a84710d7e1c4c2ef86cd0d42112c02583b70336066403683b5060e0cea036c1b100da185c0a589c3283106c619d81b11a5e09ec685433b96ce2ce413dc4f707ce4ce20ccc3b70336066413d8b6b1a6a07846c1427b80da052c4ab895d2902236ca0c859504f506661db83b51b91036616a84710d7e019438986cd0d420d340bf87bf0f2a1e6c32587530d0a197432a85a309121c7438f87610eca177c225804b03320e0c144838901b20cec1dbc5e90be617c46ca433b83360cec1da806d0296255c4ae948111b61f94a0c85950f3e09ee30e8b5e80db09ec5868b0f160a13dc036846e84f7083413d863d09a650646818cf31a0a25ac27b81650abd09ee402827b162e185c69443b5876a50644b588db076e08342ca859909a634221dbcb6501aa2da459b84f700da09ea1dac6170c3a36fa19dc33b1b922dcc183cd3f1b16371410683068677201c19d8b131a6a34bc6858cff041a134c0b288ca8677052c398895d11b616545b38b6b167213dc1f393368337066c68b8b45036236620cdc19b1a2a364c5a18d4b12de16520cdc19b1a222d040d8c59512c6052a0cdc6170f3e50644b4896b1216236c3e4814b076a343c5838cf502ca066a06cc38305120e2436686a101b236346c88d8f1a1a17b430b879f28320dd44e187c881b30e0c144838900961b3435081b10676036405381d886770cec6d78dad1b622d544038617041a2c5a19dc3b71b6e36f45ae8d571a4e184c403820d065a059419d43b78c3a09eca0c820d076e25a45ab8b5b12161e7c3e441b18bd617dc6da419985aa11c438986bf0cba19542ef86cd0d42237c0d88198872f2f4c5ef8be512e62f220ccc15d0b1239d42e285e703320e5c5d684d3175516262c48aa717a62f7c5f28bc9041a25ca0d8c2d508e206c42c7c389078d16261c583911aad06c616a84710cba19542ef8713036203c41ca83c7054606ac06d83aa88df2c1c5828973162506c60ae86bf11be0b54225804b0caa1b340d8858900f6082c46f804b006e00d4a5286ab029231342c7861d066604bca49941883631afc16a844b0096195436686a1036201ec01b8035294a1aac09b835d0619112e349826909aa35fc1e3829f0356093451c800508b906c62fc81b106e604dc2f781c70c3a526a0d8c44b025606c4583444b841611bc13d8d351a7e29e4309880706f6112a2f7c39d06e604dc2f78b7288df134c23745f98bf234b467c8b0d06f60cbc3b645f9873a0dcc09b8b650bdf0ccc0f445e797622f545f38aa903c22f2a2e2cbdb155e2f445db8bf503c30f9c0f0458981fe16242e28bd317be2f9406c827a8b8b03fc2f38daf1a3e2d541bd85c48bcf162454c83730b1e1716199812f03d1163e5ae8a29165a136c13d4589841e082c51d44d7841e082c73a8a3a8137134c04d446f9a1629d426b827a87fb34bc5d88b0d1a061e8409888e2873b1cc409b861e84f718742cc41b186f604c430f81c70e6221c468787d919e904ae68a8b431b262f646a58165137903fe07f812b0be617d45ec412b81fe2f4c2fd8d8e81ff17c42fb85f917c5036626984d7150503565a184d3166d016630e8625158630846228a51170e30ec02c858881370f9c237406585aa11c438986cd069a05fc1f1867b07ca088c35f80650e9e1efc3ca879b0f8a184432e86550b16168c37785dd001e056465e8753001e056433d874f07ca1a8446f80d9013639d406a8a1113e228644eb89f9142a266c40384d3101903561fe8391283216644b4890b01aa052c4f784d313ed03564e784d313a1026e004800f001a27a44f98a091416281407f84d30f3e0e72032c2d508e2088c35f83e10e260d340bf85a91746192c3cc873300ca179c29d85fd0c22026c06a831b078d03561a6879901b21dbc3a9872500121b3435087a903620e242e3826900f604ac13d880507fa50644b4896d1216163c4cf89a901aa26922c7c229141e27bc4fb8a1309a6163c2f743fd8c2e18944dd427b93ae26ac097899a83630d341e340d987420f1a04dc2d508e21c4c33a800904460d342d487990c22192c032853b0ca60f94007867b07c21a4c3c48ec7013635740c480dd0dfe0e9406c827b072903761f083e301b6130204dc3e500ca0f841a685a90f3219d433d82d508e21c4c00482230c221e24763815f0a9205fc2fe844d0c9614ec2f386bf17461ccc00683e3049e02c42e283c70b8e09a403d817903620eac1438cef01ba48cc04d8033110e183c442889b080a0f8c21f83fd15ba438206ec3e51426269c50a89fd137603743d08621036a21ea308c34d0ff20f1a2e2c34d0b521e6439983c70d421c9400680b1089a002433d86750b8e09a403d8c4106361e240bc81b10b8a284c4d3870d12fd17161f283e30b8a4a7c23391ba8b8f002433a8cde82570d343cc844d0ea61c941f08675069a093c14083c7039e04741c487f900e2)) (q (ReplayFast.packedGroup 6 0x202c2fd8162818f17d409880c7150e35e46c28d6b199e30fc40381638732058c46a40c7901606745358a811492133c1cc80c7150a083430d816302e90676160833700ae2c0426e819c85cb28dc5e68bc717962f3c5e4822989ba07ae30d81ea836307840d88a5d191232046428c7d0bf60b920d8c1b105ce136c4038229038a257c49983af1936186c64741b194c2297c0d88a6283c32e545c98a33172e2e645cd861b099a083c0f042e7992e327c6498ca30bea0b9630d833484f728ac50d8a27144a06c451642318f9a07c4a7387190e8e0d243cc86950d861eec22381fd83360a0424241f18f9a1a5436187190e8e1e4c0fe81f0843b1fc43da41fd88ea11e41a085d70fde1eca0f8c7190f9a1d1c34a86c303d21eec3da892114ee18ac3b482f883d716340f0c8070be607820f4d4e703361c643e6874706920f8c1f286950f761ed431585dd0cba197c2ff87990d861fb4168871283c322c448587c280a30e9c02841bf8f6a1fd43f887130cca1e620cdc7190f9a1a547ce819b07c60f940df81e10c721eec49085dc83c31ecc2ff944c837f1c643e687471f3a1a5436284e903360f841f281e10012003ca73834903d206fc3da83a30ed60c8a0f4c6950f9a1c640c9818b0b621ed43b58ce683c3168c0e587b30ed20cc20e5c5ff0c4e0d020dfc7190f9a1d1c0cd81bf07ca0f842c285a31e4a1da43d941bf837e066c1f283e31f3a3bbc2ff85dc837f066c33a8f9d0d2a1f3436284e90e321d1ca7383490caa06fc3c487988337066c0e3c7cd0d2a1c643da419b9f3a1a543e686c509d21c643a38eef0bfe18ac1a08793033604020dfc6550c7d06d648d87128363186c26688070389066e34a87cd0d8a1b7449b41998d1615c420c416f808a3bd20b3c42515c1059618c83130511052e020868b127104de34e85d908ad04d6043804107a904be38f851482570d1c0f84067810a16746a2806712a1042e0138425092232da083c6570d36087207fc03501060434a9d40ed87c2011c60a801081b70a2c56c802b1e61036600a8197020d0356023837881370c04118409181d63cbc076406d87ca1c7c2444065964e059c56640598446019416a871308e20d3403680590b1631bc1ab879880db0d3440883570f89016616a84710d7e01943508713069a05fc06c872500b201b43a794e70ce61c5c38d87991932197432a90870336057407f80911a4a34345858d011a3e2ebc403837b0f96083426989611246187430d8d270dc23462048c2d508e21afc38986930d42026c06a809116ba2d6c5968aa716aa2cf440287a10c3a134c0e2409185aa11c435f80ff0e261b3435083690256363c6bb8dbd17c636bc269880507221d6c30e812f03fa3554436808b0122042c6288a8f0356036c08e412b86d21f2c4ab895d2902236ca31812b1b622f7c3d0812f239904ae0958be507221e8430e87e882570da4199812f16a6187c173855706c2471206ac0ff0dc221746e781990bb603541b4812b116a518c0f5895d0f9631445f1812f129904ae1b4833305d20b9409782d91779026e35f86930d9a026c370885d1b9e06642ed81b101aa04bc5de8be3170a05bc5f040d596b62b0458d816f16ad026e35f809b154e2ac45aa409b8d7e03fc106809b025e472a04dcbe507220e5a036c34d0e6a16a4244879880b3036439282d508e21afc38986930d420d340bf85170e9e539c33987170e36421c3cc8c990cba195402c819b0a2e057407f806d026a035404d8b43073a06e42ef8b40813704d428b815d01fe03540b2813706e60ccc0a581b5013606e42ef8d94813735940f4812b084a026c8dc4165967e052c6c940d5826e0dcc06a814b02ca35f41f3852f236e071c8cc4165826e0dcc1058165037e14ac8e2919f038f243c1b08877038d06fe27b85df1b0106d609b852f235e243c2ab8a9716a5059626981b481ab04dc105816501aa2cdc5b281b587ce39e44b28551235d059609b820b100e08a40e5895d0bbe231c29783e708d22cbc3688b30826b082c28b80ff026a2c1c5888b05161a201c11484d307ce25744b08923118e154429341358a2e03fc0ae8131026a06d40b281bf0c3e06e42ef8d28836b345c68a885d0c3e06d460d41bf8a2e05740b282290c3e257446385df0a5e14ac35583e709ee21746c141659a7e342442e8dcf07ce0634581916e826b04c4105851701fe201409a8d151a1234b430e83ac826b20143f081310a2e057411481cb12ba242c46385df0a5e14ac09a83fd08d2187436741359a2213dc687406d8a2e03fc2f3806d1b9e1714402861d026a2eb45da8bab153a134c1b795030d9d04d64028165041a04d40a58bd9075a2f3a0a5c1350666052c1ba8e9682cb201428b80ff15462a8455684d307ce052c3d08f5b030901b62f3851702ba01b43ad85c50dc2217420c8199031a176c0df816515562ab40b78a9482cb059409a91710aa645ca036cbbb17722a7c5e081e1175101661a682d508e2163c1a680d902fe0b5423885170e9e1c5c3cc86550cba539c0368dcf00b2066e1c1830680b305fc16a847101b2145c3a78717069a3264a7387990caa197438d90870bbe1afc38986930d4201640cd827a821709fc2a0409b89aa151419240598a2e05741db86cd087a103422e864119ca0014005810b2396051c19d85c500b250644b4890b1186) (q (ReplayFast.packedGroup 6 0x3b64ff822304fe4a0a056c2ab0b16199432e8123024e057c1448367044a03b405685af02e6069c600811f093a12140ea84d7038a09ec6918d2b03ca34f469b8d131cea186c2668174815b0aac2c58123024e057c0c68e730b4215a40e2827b1a4607946988c251a7a33ec2f984cd0c2a0e2c0dd8807015909ee404827b0e52340467b8c1f1a4213341c581bb0bda2314932832d892649b213dcd251a72309c67e8d330bd2133c1c581bb0c4602b20e2c1c50e5e1cac6aa8db518a20b640dd9244838b0794266827b1b76357c16c81c484f7201c3988d531b660cb413d86150bda22ec32842b99116227c0c642ab8b3e0ae2076c0ed1a32346c3948d1c81db03b42f88d9c81db1cbc3988da880eb01d415587250f2e179c2dd8123024e08d411c85990e4a150c007800b19d20e9c318857f10021ba433e87a70b8a17ac07681c51b3a34642f8c72b1b3d17ae39285430bd617c22fbc35d24a917ae2f585c122fa219491f45eba35a219496c45c59b46366c3948da08557179c2dd8123024e002c16383a7051233a411b823504720aac2e2836511160c1c2f545c5866206346ae80eb0f320c1c99b9327228e4d343a1882a860f1c643e887488557048c093800b097617142cc40758bce16ec0918127001633a411b8235047201d425d82ab0b8a0d940c68d5d01d61e64183937126ae124c8ac45c58c62222c2bf830701da4c02155c68300eb179c091800b058e0e9c6748237046a01d44008631031a357407582aa80eb17142f38123024e33a411a8239054201d4198859880eb048c093898b00ea196c2f7c35d25e901d603a85ef0be349541ae92da8bdf495c392854306ba17040e29129151a030462745c58bce16ec09183a7046a08e42e28791031a18c440094870bd7496c1ae92e28bcf18e418982a1198d17160938ce9046e08e420e83310246002c16383a7046a06346ae80eb0b8a2004a439327265a124c8a345c5874e1fcc15545bb82460e9c11a87fd10ba19543188599831a097c0d942cd859a23d21ccc7931be905b60ef828b02d90b26023839883cb35d468387311b11034e4f586f880ff001403f807901a60b240f2437584c20dd22cbc553187916562a48a4e80df0a4c9f6942500dd0dbe1b7898e8413082410581bc8b1f03d405b458d8b4a072a2c4c3e1285d014e332865700a629fa2bbc07101a1046e275811a830f0f8c0c3456785164f2440b45638fa61b122afcef3297d12ce25983408aa314c42b1850c8a5b2c7c066406f805201ba295c52d005e14aa296c52d220a00947f5452d805600a4296454599c6529431b821a8a83500c886434b869639b2297c3c5064514b601090148a5700a40118fee8a4f00a488e451980322072278c9b104950b9e17f82e6836f16cc333415d8a5a057202bc1b714d6015c57841e989e207a489044f185160a4495144ef8b9a0d0226ec68707c21c640f344db8e921d3c2d48ce689a700ec2be8a8b06d2067c31b8146893701149b38192892f185c3f4443381c2322a204c62f08110b1616282c91d5907fe19a81ff008210ca244c31d109d0e662fe8e2d073110ce32b8432865f4b0c028430f865e0c3a237c0312a3d112e0188fca873b14e44ac427b871609ea0e2c725038904561ce8114885312b453343fd8d0a1c2a1dbc68912810ed62d68948875f00c439343ad867a28f2065c01301950d361a6885a84e712bc139439d82be48ea1cdc69d11f10e6602386b0872f175c2cb439187c654121c1c04510c506062d6818086f700ac41e43799f6a2412033c3e300cd037631b80dc86eb00fc50e43738e4226121b7c12510450da601b866886771a644a94337807e252a19ac5a711650cce34492ba862718e4a6a430d8d1615da185c03b28150c1e38c87ce80eb13bc03a94ee85f3386c06a42e98516124c443942b08810b9e18192a685cb1e243c08ec714fe18cc16bc5a306810b3e25d9256858312ec96e427b85b20c2a11fcf0f0e9108c631786310dfd08a60c48586841b18bc31886f483fb138c37f41f18c5e0d042b384be83d713c452141e9851a45120f0c5a109de0d020e3c5a30b4a1e040c4953c838b0c3428f852525b506fe62a905e83631a0c82b417d8c2a05f20cec31f0f09066e16b9536830b1474323417d893617ac46841758bee202c35481850f91058e3bc81632566155496241638aae1574956413185160a449654115a3b20c048f340e5a77a23ca063c5b31e850146a73819b00a20b4438c87cd0e8e0d241be82890d2a1f3438c81be80b7133c38240518f9a1a5436181e929ce066c1be87190e8e0d2435087250f3a07c43cc908728b2537c33286550b16071c028823103fa11f409c852d022a016c10c808103c206c436694d5100203bc1d1818d113a0bcc06380e5052232fa063d0131fae0704803405b8a5a093c04080c700b60174084d03506ba414202dc24f010209ec26d805b154e2d645ad8b55168e202c30d81c480b7136c107805b16da2d840f58b4c80b7016c26d82bf041e202c1cd907d20e640d482f893b0a3205f445f8923021210a42dd802d092e4fea063c52d018e09ec5968b37165e2ccc595820f04510456167823f023a0a2401a8087075203ca063c20d0a5a045417280c70cfa1a24a6a4115841a14b417280c70752378c1908114818f031c6b98a831ade359c6bb8cc91872) (ReplayFast.packedGroup 6 0x1d40e885c30d064e9c256868700ea1a6c06984f503322394002841d0b66115c27385b70b86168409a8ce30d9a0f8c0e481130b06194c3188231031a0b2c35086bf0d7610ec21b941513d60a940ed83890292125c4b4890b0f8606e40dd8b8e83a301d40cc8549026a0d8c0e8835d2275066606984f500ea12b4343869b1fca1064002803b29123b7422d85ff0332177a0e8c4ad0d0e1a6c0e88edd08ae001420e8fe509ce168406980750876551c41a8029005647d20e8c0d309ea01d4256868703a2177c32b86550c4e3f94447841883a3034c27a8075095a1a1c34d83e30ca617fc22d80051fca54f434181c906ba4c7a0b4c01b003a4272069c07502d2034c0e5c1cb06c6193a0e5d30506ba49d20e2c6812715066632a862708761062089c075095a1a1c34d86f903da071448f40d380ea02b425686870d3604d40e882a10ba61734147845508b606643328c01039626dc2d680d307a2262408942b98ffa0a9437f41138d0e044a147c1d1095a1a1c00286ad083a1584147827a85571a0c32642a1895a1a6c22b80ad03a2143c2b58561041a549c9cc4199895a3b742e9869b08b601d4343827b03e613a40cc898c83a312b43438cbb03a2001476e85d309fe10a2147c65700ea12b4343869b09ce13b422d86f903da1ab42b8891e84f7174c27741cb895a1a1c34d8c6d083200142b08edd0396116a11bcc192669083623c820c822708dc37f81ed0e121afc35d82a507820f0c0894237923e1ff437c83c107861afc35d81138226088a106c4750681074625686870d3610747f2856b09fe0cd422b40d381a637320b4c075020f3f0c1b1835f247d034e48f87fd0df20f1462e409f80ea1a1c2ef862b020d01d605684ad0d3604d403a80d3000a007c023804500761054a45845b0b6608dc04f81d1241a08348e19075002a05a2106c3d121a246bc92a866f2281074604f823701a600140568415008a074490f84dd2441074604f8237095a034c002948b0b6602b420a803b00ea04d40e88ff9206641d4806866f07a23f820e8c0d3007602b403a8a41013e08dc34384ad000a522c2e885d7008a105434d845b03a20d0460085b3026a33141068047003e05a41e884dd023652e40cb915505421494875866f24e505a61fe927122ae4e348e192bf03be0c240cb8168813f0a3c13d80d3095a0014a4585b3003e027a150cac1168e0304514427b851e09ec25680ad00ea034c0028415008a1a1ca4585d10bae1a6c22d81d1068230042d9820d0076007c09a83e305420f4426e811b05563fcc8a3908f12ea4f7c9f142ab947e0aac8178b2328fe42c2155c66f064e2c8486b42a1851e09ec11b84ad01a60014a45869b08b616cc01d801f07fa41849a38015064d0a3e14780ad00ea46c2147c0d3007602b403a8a4104f608dc256800529161a6c22d85b3003e0c9c14783fd23a10a3e056807509ba52e213dc0ad00ea034c0229175095a034c0028237291616cc00f827b013f147404f8f6e84f70114908827b09ba24249f1921484f700ec0228047203229948f542378d4212b406980052916175c02280ad082a1a6c22d81d10d0e08da0e8c6870cca13a427387370b061062069c6870d360f8ca2b80d2831b0d04246862708ad034e2568687083a3f942d0869b0736063422b84e701a611e41a0833b0c620742069c4ad0d360e6c0c680d308ad06362568687083a3f942d0869b0bae2672069c4ad0d0e10741ec869b026a139c6ef827b20360634aa380d284f7088c343839b095a107405680750d3604d435c90ad0df207b43fa87af04720a9422b821f04be51ca056c00b000e0f5203ac4ad0d0e1a6c1f1807508b6115c00285d70ba210747f285a1068213b405681ec847301343514075895a01d41e884ad0d0e01d4042948b094208de34d83e3015a37320f2d12905164a420eccff1051640f203ac687095a01d40ec823704720794002820d291617444c44239868e301a0f2c23703b201d42568fe503ca37e44d78988846f076425686871316139c343898b06ca15a421d41d9895a1a1c01d83d9083a3f941e785a109ce07941b981d9068211e430683fd02ae067c2c141d98ca60cec318848d03a31aec3db4075895a1a1c0ec83c1079a0f2c11b815902b630041c381d100ea08e4a18803b083a0f3c27387b70fe60d0211cc98b06ca15e445340758d0e12b4600869b026a116c22b80050bae10747f2834109da10b42e486f903da50c457982a50f5e01d42814237879612b4343869b1976105c106841d1fca079409b8457094e17f42e4853d10220c1a106c687095a32ec34d823683b312b4343869b03b232ec1068237800a011420a948b08b6312c2eb853d0852160c26e83fc841b1a1c0ec84ad1976105c7f2869b07c6079409b84570bfa51a20f2c687083a32ec27383cf066a18142b58631091a1ecc29e41d9895a1a6c0ac815b1802105c0ec828f0c1a115a0e2c4ad0d3608343158fe5000a3b720c6cacf050a0b4437c417584b60974144417384b6097424e811f85e20a22076c10d114101d61d3833905421ec43158075046e08d411c867d0e220f9431692351866064a03ac239001e16ec03a87b1015b1ebc33e40758bce16ec3ce800f0016057c16383a7051233a411a8239291601d432a88010dd20a8437194870cfa1e9c15c80ad01da0d7490284bb25c5)))) (q (q (ReplayFast.packedGroup 6 0x76c950472b879e378c3da42c7800a0b1a386c68b2879132e015884a82fb132c0be456d82de1c322b4c6550ad10f3638f856c871715c41c542c5879a0b122e4c5310b91134e09184d2813f290404f455f8d2e157a0ffc5a703fd0ed632a83b48d67189c35947298e3e28d2069c4f501a509862fe826083030f940c0472787ca2182392c12314a9102627084088477019c11d40dd89ca03720e3c655038d1c3609189988217005c085470b91e20be2382d20f20be2a248d844bd897a1772164c2c91ae210c237cc57518e2063c28b8faa8ddf03d407746e18dc24b82374c65d0b4e2622371d0cb2782414228fc5170a3e014499644d389a620fa370cb2125c91b461f093c48d9f181429f45b7849e16da35fc22704d906d634a87cd1dde3e74a9487b509d206d235dc6950e321f34a1b4669a5da19a498446b1892a11022f4c4910bd11ab68848681221d1aae39085050ae617542b482828b2b050c2ca88a48d531a04829466f84221442334c68710c107f634c87ed0d0a07f44b84667a416485c01d8a3480df1254037465b8d0e17aa328d2f51a924c22327c03b0e4214142b9819f0c9a17540a3464d8ae60da2325c62f0b11183e27184c082ff22f445582f7275a0a1c4b886ff09c605fc260862908990ab61f082ac865f1c64197456f8a3a146c8df40d3a8ce1c8404280d30c3e18443074565827204dc2b2856f0419191e2a995208c7f494400292588c7b490400292488c732c8493343b980560a2c1dc462d8d1621d20f9c42f03e518ae34091a28a431a1429046258a2e2402311c55310691886012802b1fe5187e34594488ad300ec2b481a7088d185625786550c0610bc30a461d86ba44c230bc35d2611159e01585668c2b20b479942c79a9e0b1c2b585610419183e2ec869d082e304c19486410caa183a308c6730bb2184434e845f1de6104425584528c2315847e3456d8ada334c286460f90020f04451460da29a44f2301c03b030d0b1e1b98d4f0e42176434e84490ad60b1c30387ba8c031804345868524cd1806943868724d117ee91b868924f117e644186730ce24f7c3af45f38b6614122f8c53700a104d60938134816f0b2405b40c7828622942a480c6882b1bcc18e804328a22a2c20a863719a917b624883ae8bd71c842d84579900615e441a45e98dfa2e9c40145e789224ec45d3844489e715d427945e1860629ca2efc303005229ca290d3b3277a1fb434c803327f2221c17b8287117a148437f45518e3e197432a85e10aa1172638f85510f261eb22e2c62b08310bf63c382fc8993124426445bba79e4b02277c57309dd16de21194f88b6301142b98505024e28c22ccc51700a106260c48dc3031d15e62478e548a7b154c5bd4527860253621ebc68b0afa01141eb8df50b621e12279c68d0e3e0f940938c71063a04bc27987888a4b22441b483a106420bac0e98fb289e718ac66c87b10cf911be181846e89df1c6c0938045146203f226ec7b102f501d638f807489a715f454584d301c20da226bc2eb1b55133e2e79542899b1d8c03d44b38b56169c03d44ad89c60162253c4df1495098627f8ee6822f045c01c826100f10dae1b584a726ea124c9ae44a7893212549a842d78c4e0b5a250c2ff242d127e2338a70892f0d7c83f447d86ba52d223cc6810de111d627186f688ab0d74a3a4447828e062a0ccc635033106063448180885350b417e441d805a3caa20cc77f27b21e221c3c3872a6910562be819285c7138417143d9894612ca1eac291051a448a1e7c12727dd0e6e0058d4e87171a2c38f812f0efe001c4c3434186822e721bec35302590ce63398a5906721d1a1b2c03b08350d1e40783418ce2204a19dc33b06ba0d8c978433ba4820d7c935433987021f7219ac6b905a30df414242cb807612bc255844708fa0834217841f0ce614342d590d88593139c21841e1810e010404881e108390b1e5b787bc857302440908cb5078a31d20b6c30902d90a3e10686970abe116c24f827a83db189c317845683031c6c0f3415d973a17fc40741358e420d041a9856f0a29044e347851105921452056c15d044501d634684490ae20b2428840058d361a1c2568075000a01144c584f306ca15e408984ed015a1a1c71188fd1b9902b603a81070d0e01d400284f3015a12b41b285690af2262c08984ed06821a6c23c84570c060114253843b12220f6409a801b003a42841b19094826b02b42568687000a0d942b48579131613cc08984ed06821a6c23c84570c060114253843b122218042d9813507b254b4069807507c61c2427a868703ce551c36482b9030207b416e821900f2065414782a5854a21bc8c342a586ba0a861b191aa851f14747b141ed8ea21c8a0edc683259906ee00d80171fad027e87e80151fe500162568005010a3b7456b83d101a613d404f400580ea001408341998ee6373a0c6c01b002e3f4a002c1bb00ea1a6c25680d309ea0664472818d0d0e00142a4813507c607b4341883503b6115c313953d0392149c8f241ed895a1a6c2d9845703b7034c0cc85490376063409a828f03da076c881802b2a8e4762147c4ad0d0e01d434d80d309ea06644728005083a139c70e41ed83b600a401795472225076e3418b190a3a551c88d923724f646040e8c28b05f506ee0c6801b2165063603a818d06c6006c87a418d81a6) (q (ReplayFast.packedGroup 6 0x294373817b014a0684aa38721036210b41739108885b05ec01d81e90e4200042b981270a0a15a42d98353085a046420d807d091e093c22288e7276608bc0ec42e78f4e485a0d8c03b02be551c19282a903d206c417385248363378c2a28cc528a504560bd811503621ebc3c892dc836304540d0864d2a8e029437381250f4206c4154875f064a47fc94b828b261a0c2460681df248910d6972923f25c24a4418494e4822b068408a8125086a20fa08ac1a10c9a551c19280a50f421d7c09281b10dce05ec3d087210cce0d7408a83cd2471199e154817b03d2199c173c2e70f2e0f349184667824a0fe433387a78f5a47c23cbc2e703be30320d8cce3198a2d8a0d0c17b03421f941ae87e883430294390817b07c204940d887cf03421f0c347824328aa17520d0c17b0f92068429280171fd63dcc85c41b1814a0684390817b07c206c43cb91f70f4e48fc0ef87ab0d1e51544ff92de8f57412c024879f03ca0004aa986a6834304943908573022606823cbc1b10d79132e1ae925c83b30d7491841b1814a05ec05081a109961e7c00b80a10002076417d81b08997132c3dc80a1002e1eac1e644cb8142005c5fd43cd80021e5a052c17b09ea0294345871f0b621f4401d8729024a551c1e687d30116132c8a4912906c2445a265c01d0d0243ec3f59100879b02942b8871f0d1610f43e8803b04360f8433e8ef5079a1e242d8817b091e551c17b87f70ffa0d7c94891f7247e077c0f284ca8ffb4864954925f03be0a2c26547f7aa8e1c7c345803b0e5204942d8801d00361a043fb882f23551fde09284f50fd6465c8c3917723a601bc03691d48fd70d8484a916b22f23dcc9d747e9948240bc00a917c8fcb2904825801523311f86520903f002a462a3efc26f164914961ae9116814b05ec05287d1020e551c1f08045024e00442b9801d0a4a468400e876d86ba529a326d5470ae619343b688908fa31f4408347d986ba0d7c92f47d182f602942b98017148222940d88017092d13be3b4801321610296277910d09de1f44aa39127226205ec0529143003a43fa052c17b014a3dcc3d085d4814b0294846801b225102963e9800105fe2c94052875e8fa71f4c847801921f91f4e00e801b21151f46277817b2286005c7fd47cfa252005c7f847cb8d0640023e4c18d211e004c7f947c39fde005c89044ef89de1f0c8ff47c5a02e005c8fb47c389de527a3dfc35d23d11ee63d687b1a42e005c81347ad80021ea61808796837706ec8538013203113be0bd84ef0f521eb496e801d0e6a1e848d047ad89de05ec3d692dc8f5f0294a0a47ad8036432a3d4c4ef02f6414400b92dc8f4f4b9400b90588f3f40f400b929089df1e7c27747a1824a294c41f479f82f6000417f879788562c92052c1250a6e050c17980a502b51e4600d87878d0643c23b4d02f00363f62327c64f20ca006c7f3464f8026005c86b44ef89de193caa392d08c9f05ec9a28017014241222f9c0170be513be27783612a8e48da277c36109de40bc0bd80a1205517ce00d80a11fb513be0bd801724ad0ab61808b2482f705ec38f868b0b6217ca0bdc17b055a089432785f3050613ba327c7690ec117ce3b4864f221913be3b491430ed20efa156c76909de0ab438d875e89df1a1c32787690be613bc3564781910a2264a3e472b85022c92327c17b0ed2543c89845f38ed21756630915c85071c842b98127008a14142ea8447040a068414186950e421f345f985f28343049c39085050baa01142b984470a22193c0d041ada3ee06b497045f38e421caa0d6c5f3089d06860a881a1035a08823bdc3dd24b91de634193a48cff489c33f9222889f0a4c0158d4906f6239c0ee93b3089e0f3a3b9cc6126791db65d090dc879323ec1e4809a8ed7485433f92108ed305ec3b1cfc51592159a382c95b260d1bae17582208dcf1a1c39346b186124faa352c7050d0652e483d8a89244d19a687d84952349172639a92dc84871c6c434853712ce0bcc14a8a5a82f710f41f086b10d1e011c0bd87210cd215c4590867d04861724aa38df48cd31ac40bd86690f721a3c1f0872128aa4572334c68f07c21c84a2a86e70bd60f841fc930723fe00a440d86a50cd11b9e373868f07c21c84a2a85eb0dd61a043b14765805224723b1cca1267d1bae9cb92232736177c48694108dcf1a3c3934551942e4c1a262c3032929090e39080470d1e122c77a8113098a24940928cd3025905ee358843d02f6090a1e6c6350dce13120bdc0470d1e15c477a84d528ee05ec2a8843a82f71a3c38f83e1008e19f403a81250ae23bd426a808d079a1b9c375817b0f8a09221e6c4c5124a0f32121c2430ec31cdc898475fa2c21d0e34191428e6f0d7c8b243bf8d024572121c24300421ac41df87368e7b195426247378d1e51dc82f43bf84861ac401080290d1e0efc277947720410efe010868f28ee531a121c107281224bc35887370d02090c987930d260e06041df930884871a0434784ef104a23bc36a818106be4ea49d192290486177ca5990f48e6f1ccc39ac68326151cce34194c08c8b145c32246b1a24e1cc4390843d07c21ac400f8029004247c48208573024e141400892a10baa15a4397868108a64b2423f80888d634a8441288ef0e421a0496482ad2596090c35890bf08c21a0c1408f9d25991cc622a92968e5f) (ReplayFast.packedGroup 6 0x10bc2d682b907a20ce20edc057024a4f1c3d741d58e36015c04384af102615ac0f085cd0a6a1164305946a83734cfc341939e82f70d7493c40d381a64914069817b296906c634b887482f71c8406987110d2a05dea4e925682df52bc907411b86be4ea2069c3632a121c841f0868f28aa320c1ae94ea81274e643b940578126015c88d409380ae1872037c41b0ba607ca02bc06f07c2024c08d80570d161c7c2d891dd0d0219f434b91e080af046c069809300ae05dc0ab924500de049c0228187000a51d493e830106be4a2485d801b27d5055e8f4835f23b505261ae83632411046e1b1835d00ae4c3a08ac35d23fd034e049806f0d1e011c08a80d323bd0456023868f012601bc1ae91ff01a715cc0b783710cda551c255843b0b5e049c22340938126015c069810682270f0c3ff40d38d161c7c03783e10d0219f434b86f08197378ca2d83a10f11024e02b809301a6032a082c01d28f5034e02b809306ba03261b193208127024c037805709ea0fe408380d3024a1a040648105245e18f410d917a820b045400e9496819300a4064801d003629041ae92fd00ce425a069c3f900de015c04981070226034c0828115a8ea0a2ca3240d3802e006c069860320760d7c8164113812600a402b811301935024442835d2a3a0322089c06f00ae041c00b801b06ba044c01d81872195044e1b1905a820b48bc358863c81a742bc1af90ba81930d8c94d409380ae024c06480cba51e0d7c92640c980de015c04981070d1e1a04064869710d21de2064c35d2629024e02b806f000a011caa38c230ff61a3c06981070192024c6fa848b0cba0ed424780cb02261a5c43494ba81971a040af954714821a3c023854503be04541ee828728723f0419183c10a52041406585b302921d540dc8b8c820b351437840938192002caa380d300de015c3478047020e290461185490ac2142c1478113022a024c24783df0209044e340928506be491a064d54701a601bc00280570d1e011c0838a41030e032420f8df50916044c38585a7091e19dc38d850f0b6611b406582ab0d8e1b0c13f86ec8197077c10386d3019607043c740c9808e01bc0c38057020e152404980c90d2e11e2064c0570d1e551c069810710d2492c0af83030d49024e2a4815f2a8e034c037800500ae1a3c02381071482151401481df022a503426294951036123c46982f7284633b4710824d0846139c32f828703aa032404981b10e22142422b4093926a1c6c4348697124e1f74a358517128a0fdc3818681012643b2069c15f2a8e011c347806f024a061c069841f1bea50fc0bd40d38d1e057c0928243008e01bc0c3954702ee00142a4856101a6046c0ed82830cee14040c1815702b2096c1c38219180a1b1415542838d1e0f8433e86970555076e11285f3008e1a3c08a84c5091e33b471084e708ae06c634b931282f750cc374417780ae041a08dc5cd09fe2622069c34b2861015e03780050e4205ec34e80d30bb20aa4282861f02ee06c4a3382830016049422e948b1de6424c2058411025a312c2a3848d0b560b2c295811b0526076c145856700ae1a0c8124293a42651ec8f541b1836200a403785d901a61a74002817b02ee519c141800b024a1174a458ef3091e10440968c4b091a0b2c51f829303b651ec9d0429383d21dea0d8c72100de176428280d30d3a00140bd83f90ea60c940bb9467277206c4141800b024a1174a458ef3082204b4625848d059629040ed86830d624e7a141c5d91a9e0b1c2088a7a83630aa40f48753086a1e5c91881b10c7d05de03785d901a61a7439083e128ae184400583731dde1eec3a2822127b6088a0a3c177028d079600e801b213501be03781e525e9086e00e86b083cb01bca6b41b18f5a1f020d6d4cb265506869b9932a82f71a74390871082db01140448010822b525449f83dc814b005482f408da2f200749184075a3220074951406f822a02940bd843d02da01bc3f2806f087a029408a816d0d1617ac0bd812500ea1124373879f0f9e16cc14587c5011a005c5f492e0811b415481681df06f501be21e80a5022a05b40d0817b1482029408a868b0bd610f440c809f0fd21b9c04687e100de46cc00a9062811b15c43458047011a3bd439e8df4834310f4052811502da1a2c2f5857102f60f8409288a500ea11242d986e703420aec3b58017204a1a0c80c41a18576068452680170a4906861ae81a1035a005c92c829317d106b6387902e834348c400b902a82db15c434583e100760c2c394841f1dea086c590812506a60df471482e30716151c39f87b6822b0294390817b09ea068401d8115036206b400e90fb2352551c8c4917b02da47f48b686ab0a0a244c2d9844f234905b687d828b02da1abc2a4848f0e2a19a20d6c1b1034200ec052872122524b94aa381e5252248fc14181ad0cb647da141c16d0d5e152424784950e2a4b820d8c11502f60a0c0d8801d0036427a0d8c17b022a0a0c3e980a50e4206c48498573024e17ac28281130d0e16cc173844f21aa00648d941b1814a1b9c0d8442d803246c20d8c17b0342029439081b0879b435c00c91b485cf462c00c90bc850704540d080a502f6551c173801d079a0a0c34385eb08590a0e0bd801d085a0a0c340835d230510b61ae916a879b05ec17381a12a8e045400e90ff0fce0d741e6917885cf))) (q (ReplayFast.packedGroup 6 0x10f41fc844510be239c2a493b302fd0f7e00e83de864300b47bd80f70641143e1f2869b15f9142e04488328a1300b436f45078cae161a264c7070dca3882258c00106130c247c8445d89923fda089d1650a82044c8a843df892600b41a04397810a1a741cb845d08be12c41ef45058aaa154c90e43ff91da241ca0483ff10610f76249802d07b904e6321848f0a9204e2280c02d09320a442968afe89db0f8c344869b0cf90c2e24c8f7a819f00b440b9401104a24c446e849905220c2c3ac86db0e96033a275c10b2291139e34682d289bb009c7f544b9a0fe10949a244a7805a009c802437d8e360df4a934489804203dc030412d8a2e04b2014c02900463fd2243c33509e512063448726821f043c756446d84ae091222cc51700a215bc28f91ac861b014429c853b05c6175c186444f8062113a22bc0310bc1114e212852288a3008c24f444f8aba0ebc575948e889317fc2ed42d387c6533a0b5c2d302d510e6212906e886b0bc43a7441d862e0a741d5412f824e04ba17cc0470d1e0be416a8c04883738b4253434b863a0d2a208c5a90efd102e1f48ca887db119c21c43dd9cb21dc4401433587ca049c19a43d987de100a1e7c217104a0fa49d5434b8d1a010c244818f06960e3a1dac71b0a62311a1c5c6950e422d8c2898eef0f76181c6e9438388c2123c22c437d8a0e14521bdc02d09321bf21b8c82511ba154c7c883ed16310d0665b83e914e10ce61f18335810e4f0a192c51d120104be2ba812e8643235c066430d810e0f64a4542138932084a185c49908390c269fb890085cf170c31142e38d2e021c1ec820d08b50b2e3b78398858f47248e68051238d0b16a0b938683ef12ec97d40fd83ee03f492242b980561e0c7ca41f781fa07dca5a805702ee1a0c197927a85570f8434582ba8527015c8734207803616ea069c2ff01a507fe01587a883ef03f492b41138b7e15e207ec5ef06ba044c64180fd0976012c1f085510e6a1b8c2338b4f0a2e01449fe41e58016043414080f110e602bc2408b088387520c90f411386ba03f464181130d0e00ecaa388f707e64a5ca2791308227551c2e083f3252e44c4328802b279d03f61ae80c980ae4bea04dc3f31ec901de45794072922026a037c20700a1015e06481270ae6015c020806f00ee12bc4098341083619cc0ff851080ef01dc03782ab035901be03b806f24da01dc2f7806f819215cc02b8041095e0d1c037834080ef079403b80fd087a0aac39a40fd887a079403b82ab02ad01de0f280770e6a01dc0ab81e481c7007400d909480ef015c06485730082049c3948077044a10f4089871b01fa14443318cd9083607dc1c183cf034a01cc0e1832080ef01dc94b94db00ef10f414980c9024e015c02083e1002203242b984d50916049c02b804101c2038c0c5807701a90aae08980c9024e15cc02b80410e3603f428886b319b10a4e06481270ae6015c020868f091637d425c865d1c5a23320f2c1070227044c0f2873525ba0796089819d8d7a055e1ae94ba8297005c3b44113819215cc0938b630b9e1c842888531026a015c0208451083617ac33884ed09ce53cc2a880c90ae6015c020812716c6173c39085110a6204d4228841b0bd619c427684e729e605ea064c05701921a2c2b8881302ae1c7c1f080410cfa21e434f841f061a052c6a885ad022649b439481251bea551c243835d252a47ec96c92f7005e0794a3d415781921c7c34583e100ae19f434a857110260684089c057008203243458571083e21e40a5871f0226055c6a885ad1be9055e38f868b07c2015c020867d0ae2107c6fa8e2d0b5a1374286411381921c7c34583e100ae010433e8729024a052c2478571102621e4186830b08a206746a8869f022614d43ea850d0e9e121c2d982dd05260aac0a4c14902ad0aae22288ef104e23ac9e988e7276600bc40186610556006600d801923310aaea3e90cc8527551c91b95472a5d044e20c81130f350676064954700ae052c18584510e3e1a2c1f080410cfa1ca4092800b0ae23bd4186869506fa114c30484a7083238ec3f88293066a37fc6dc819c852736ac110831f0e190a3e34190888507070406c41e7857213ac048415da0461a0480c405b90fe24f402d40c98192057437381e70e6a041a0f3c3e10e361a1c0f3855084f71de49a1415d84f605741ae835f2956041a13dc0c907c21c6c34381e702f70d740bb415d8dce0322069c02f03b503260bd91ff02f64c240bd80d301924b743bc828d005e1a9c442940900ae13d400e801b21964f549e340c981a605ec0ae827b050603249264283820e4bd414686a7110a23b41419245005e0d8ca04801d23550a0e02b812502864f1c2d992c10da509ee38d828d005e09ec97282fb2352007479c868104de06d498a427b805e015c18486a7276609ec38d802f15c609bc0da82fb102e0074315427b95c60bec40b826f23321f94111801905e2430c121c083283d034e069817b252d086e16282a682f705ec0eac35d23bd05ee0bd81d501a65374181872f005e0a340edc7df15c5075606981db08f905760ae81d4840f251477741db840e4b3c1ae925d03b6461400e87c0840f1c6c18194db005e0d7414681770466220444a83db0369078616a8cea82bb19c402b8041010e12bc407815d08b618442e9809109d609ec2b085310836) (q (ReplayFast.packedGroup 6 0x4d7a03bc04100ae4c8a029c04100a601dc2f894cb081606e203bc0410e42024c09283e5044a14dca0a8ac705e607341de93db0ad64f041bb40538082049403b92d900a64b8203bd4d717ee014e0198781113623b42f3404180a6010497d405380ee014c0208091055608941a68734815b005c3418763226d024625d80d3240603f435485a90d021c14489931080ef0104976805300ee052c21e8041044a102c9848735012202b20a5c053008201dc0ac814a812302441a641598e6a0c3497a414b80a6010405641478aa644e2056c735015a44c2091c49906410386179839d072d034e3408705226602b6179856a81231fb4590871d282a2b1c17987cd00a21ecc13f87490a7612f4166407780821542029d2dd008301dc020822501a602b402981230a3e4f1c34081c5271a455ca0a83010855014e05680d300ee014c02082250122148c34081c512260382091c34d29d9034e0298077015a034c03b80ad0082014c15593dd0a461a04070d0e920ea4e240128596815b01042fb4091869a02b2029c22500a602441a680410bee02b6341835d24e5024602090770bed014e02080770556014c340861f26dd014e30f9328808301dc0208523044a1af428f8053278e034c04880ad0b3a0d3412780e10ace1f2a070c59d049e0a0428f93c7004a0ab42b38574815b034c28f93c70a4602b434080e0815b034c04880250d021a0c05640918a460894000801701220a041a682ad051d0246291851f278e0242070cffd03fe4212069c5230556147c9e386830d0202442b982ab015902463408001002e1c3c0e88ffc80a701dc35e80410a460f841fc822500a6034c1a68683012241ec01294090f020d742938601020216b2069c04100ee148c3418681012202b4012835d206d02b6a04878106ba4a04489928281230fcc0a5405380ee010435e82ab01224f74069852300a602b4012815c81a7147c07086d0812301dc15580410d7a148c048816f01a6543c145818c815b014c0dd8465281230d43c091e2812310f428f83e102d9014e10e950e808301dca6b80050246010428f8fa52406014c301861f03b5014e0028fa50a3e480c0298091003605640158caa81230d7485240539f4a1a741f082ab0d16072433f4041a9ae1a7403b8123044a014c04284170caa02b45ce8041095e185404880ab180502b630f81d31ee605ea029d4d70d3a01dc09181470076079c5ce880f0c5a12bc2d985d703e60d9402982730a92163405684fd05ba242445782db18be12820f3c225000a1a741fc81e9042a074c01782ff0466220444a8b2504de0d749fa863e828f001434e8147173a021c020880f095e175c0f34147828e08561f0821483b708942958159002e1ec40ff8fea83a7485c0ff910882b350244428781245a3e548884147844a07a429581470602076a0a3d2170c9e1f049a4412380ee0f8409180450022051c04294d682ab09dc10f414780ee0f84091804500220564a6b9203046e051c269856902aa0b7417987790602317c45493b315ca16ea0a3c1232406051c10e81d321e508de03b804502460564a6b920307c2004400d823709a615a40aa82f30ef20ae43af42378036048ca6b9203028e53740e9c2b90b7503863458a8b0afa03842b64159a65601dc1f08123008a0044901823709a615a40aa82dd05e609ec1808c5f11524ecc572875e82ab067c09181d302b205543048a6e846f08940919203000a07a43108147043a5024442823306024d0a10ec35d09dd051e022812324061c74345857d0ade0f5c0a3856c81b741dc11b4077844a036c10e834d00ed087638e80db0d2a01dca0a8ac705e61f3413f821c86534d7c991407780ee4d7c19442eb86aa0baa194c077264508ee11d83d112a237ec19442eb8e3a178203bc0db044a0bac1a68077006609ec1ec83010e550f6613d94ed0f220dc203bc27b26660c0401985532a3201dc4a1875d0e5a4d021a6c719158e0bcc3e680510e9214e4a70834c85d7036c35e85db05ba0bcc175803329da0f642d78791049e087ca048a7304de226435f43d98e3a00cc1408f73164a528417b83d9037217863428d5887b312ec341840b07b24ddc19c875e8bb71c7434a8221044603c4127827f0b5e1f3410ec749043a0b322d7c0330d061e448788597102e14849cf40db81b60bee9ad932281b7024c17987190bb6036ca6685af20ed036e83b84bb282a09bc563824f01b61a048ae82fb03423e9419c816e85f71a04019941508160bec9cb82870b9d176e17987190bb6151c11b85af806616ba2edc033282a0bec143828d267e173e4b881fd2035170e00d8f0488331fb438e81fd0dfe28e4260862f083116ee1ae911a86ef0ddc8a845b1854607d407445af860254642a980770a2e250c3c545ad8d060d7494545a9804a005ca3d440b806612443c0889b11da102c2014597803651ea2bcc0870b2d15d6341916887b300cc24c8781019e226c1ec4573805600947fe4377a2ba0ddc8af4571a56a087a16ac2d504d115be38e85d70fde33822b5c223044209bc12780da8767015c1d944898026122220ec1f5083915860418e3a89df052c2774547a99a4d0a014c0310051151601a8fbe8a830f94a0e452d806a19aa291c43d01f9147e02b8c148a27049c37c420f841e31a20dac7190369032e67180ca82ff1fb434286990926) (ReplayFast.packedGroup 6 0xf2441288d326fa475c2338a710a3a2c64247946107ed04ee012805700822904a048825110a23bc340813b0d06079c09e868b270203d49c2413d80ae0f8409e817d060208cc146938902024e3a0bec05707c24e340809392827b015c1f082bb26de4e2422087c1038504ee02b891329d904e6029812d86ba4992056c4850d9d016e02d86d2812b0d7c87a405d8a3a0bf202dc0530082290402d805d25da015c0128041104a23bc04a919f235608748ce4095a61e009402b92fb0a3a0bf497a405d8082290404b8237004a000c9f8882511a6502444c888500ae02541af80ad0a3a017414693a2815b16a49c84095804a000c9f8882511a6502444c888506be02b428e8b190a9221e4096805d845e08cc13682d9027a04fc02e809507ed04b61459164815b015c9c3405b8082290409692ed008246849878681000a015c05681391e463c7c97f805b260504e6056802500064fc441286811212502449780050a3a54544269249051a526402d930c815b1a0c34080050d1616a41f19319015a072202dc025281224bc44c8885051a4cec9fa87e30b36094412982710dae0d6c02d412d8082290404b8237004a55049d9800500ae04b41af8139272a03d49c84139904a2424002851d1dbe2c642d98549068e4ea418082b9027208ca096c057004a0d7c9c3882511a624247d2851d1dbe2c64096922882730a348b3412d86ba0d642d98549068e184c21e8a8b1862123c21183f708d6172c48b83b103de0ee488f40f5851a2b9a04bc35f26c1014e084809b012e014c0208a41027203d42128033025a4bd209cc0f5084a00cc09694d681eb109401980f4825b119c412864311de234c2a492c107ee16cc09640f58272071204bc09701ea04ec7ee835f1fd104ee2e188ef20de119c83f9479206903d63698425012e014c0208a4102761a0c27a80330b86190c47788d30a924bd423392c101ea0fdc2d985170a1a1c7c38d931d0aba481209dc13b024e0d7ca8787be8277109401985c30c8623bc469854925f203d623392c10c8a0fda04bc109012e026e80890ca812f0104520805308fa1a0421280330b8620740e2864311a621ac2478549234249140e080970136157439a871b0a2a14442d98517037a0fdc378836303ba118434b9209208a084204dc7350e36026a04bc1c10066206c41c881d10d6502400580070f021d8c056845f08b616cc23081bd012e0d8c0ee80f501d644ea056c6970d364c4204dc1c1038a186c2a48033103a21ac42885c311a6109427a85150a2216cc28b820907ee04ec1b1846908d6065c2c98f3d1191014e08480530136439c0208a41084a02b42e188d303ce05f41fb41e788ce4db20bec51720ee0144a7640ada5f6439c34e8425008229042e181c511a6123c83b94ed00a2145c1fb846108b6021c3b1835d2231026e0208a4100a6026c0f3817d015a432a0bec4250066425c8ce85c30d02119c32188ef11a605f41fb41e7884a29040f3851d0d061a0410a8a65038a24244698edf07ee16cc21f90e31dde439210ac4250a3a54842a5879d0066170c40e81c51212234c4288edf07ee54542d9843f042a0d7403542159ef23bbc7c141e7a13e109401985c30d0207143418643121223bc469817d09f60fdc2d9843f237a3bbc8df417d89ee0fc422184592379026e020809b234205f404381db8ec644c204dc79d0082026c80884250a3a54842a585c3042a071448488d3010e3b7c1fb876306ba38e471a806a8137427c21285c30d020714341890911a6123c0ed8517013613ea0edc79d058d026e1fb85b308c229ea029c05325f652b4029c09b03ce00cc0208a412342147402981db0b8624240568edf20b616fc82740ad8a3a10942e181c51212234c76f83f7087e4bd2029c51d00822904828842502fa191c043856b0b5202b40298391227105f610a90ca8137079c0198041148208dc28e817d104a242476f823b01360bf4426926c813740ec04d9070847700cc41288d3084a07141fb843f29ad05f611b80411482125c369851d084a54842a580330b8608540e2890911a6021c76f83f70ad6165c1ae8e391c6a05f211bc0410ed908a61fd83f6843b119c07d42158a3a170c7cd8033104a234c21281c507060fda0f3c2dd0082072c0198a4108fa209440e890910a2468428e813f248a070442690ce83b7431c17e90ce83a721449f041d1843e35b40f18078839b0f9457e41c5802e109479441bb8926125499240d781ae31e20d4c6550c4e17120cec033005e47e202cc059078d06361af816d8d024e72020c04106be225a020c041261e0d74020927e80b31a4c38b86850ff206ac37b84e30d6a01643a4415d86be4cc20abc68302ae4c7a0acc2ef15dd055e1ae928c81af30b4a1a4077847635140c383d101ae2542029c56b2269013e019804f0f01010602080530bb2050c02b80770651052e1ae925080ef010402985d9028601dc09bc1570e6901de020805328ce04941b985330bb2050c6a78a6d026e09ec3af8093051601dc18092dc826f353c2ec87210eee3382069c6311bc608a203bc5490bb21a743908591091e04dc5f7820c80a7014c0698041044a1c841f28b2100ee1cd402992dd01a70894020872107ca2c840ce8077824a14dc45282f30e9a0ef40d48c9880a7010402b805300ee034c2f8935a81a701dc020809180ae))))) (q (q (q (ReplayFast.packedGroup 6 0x7140db817e81db00cc0d68041021e03b4082801d0a4e5332082c9ff267903b602081ad021e5494076848f0952074c14389710b9e552c23840eda7960ff414d82a301da0a2201ac06b01ea01740278041006a079c0828763003a1af2082c033228604148af41e787ca00cc59081c503fe149c00e9142838b458c0f3934282cf09dcaa582a680d700cc07a804f00ba1e7411b824304523c14a0488dd1212234c3c09079267e3ea47d39381084a07140b3835d0a3a3b7c2a5806b07ed090e11b8033035a089411d82290a4e1d8c121933d26fe4e6c128c51d04e5090e01988170d0206b49a191430a42093c10f86d902aa0a8c2e7423b8d32090a11bc1ad046e09440f0c6950f9a08ec2ce828103c21b12128c237006608a4a3d94c3267d08de0d682250d3208dc121c7cd01e2167414086c505da1c24134423787ca2c8401982290a4e151a114c015003a417a07ac0f525d907963e6805105021b2429686ce81eb03d489883df25b903d60d6804f01ea0104087855083b7124414681d384e2224c473826d279a1102087c0f105020bc4121405d88fa4bb496e810f003a00cc987805d25f5043e07a92dd009e010401a801d03b500d61f28251021a00d40f293e70592133207ad2dd009e06b400e8041044a1d8ca7580f10b3a0bc41768bfd22620f1408740e38926237447788f30ee21112027c001009e4bb203bc3c728da07ba027c00125ea000407a80e300ee119c027930881eb06b4029828b0d26010401990cb04521c643e680510a2e03d4a7082dd03a64912114c0e300820064865846700664c3c114924481c708dc86180410032038a11bc293046e4b82149c28b2186014c0d6871b07ca0d5c147c033020e1f34028923f29c2145c16e81d2851700042a84233a18a4bbc8958597066a06720d6c1ad0126019c119425187ca0942139c1b717d5085696c84bb25e506b610a81ac84e34ecc9de8033080616dc4434251824e08be01e93be842b08cc020809301e21674140824f068a0bd41bf825101fa094c10a875f00560a2c3b1822f003a22144209323051600ac24982e9019a11842c7425381063eda128c0f10082167435c822517f907960f293c084771a546484237808200cc3c08019281108ce00085c880ef102c866406780ce01da116ca4120ba2904a21421184224e0a114c81b11d251e20f5c665035d01de6a2807712a216741408697278e07aca77422787c61a5c33e421d806632c210ad4b9236108463419332841331fc11041d383a614620f9c05721b507be14483c72a95079e00e876283bb20a40e6410f8106043a0e6c36b080d043e1448277021d070614482772a95038e00092ed006600040208f0511a64bec97a92dd2342119c28e834104522c62064c0010082032400cc019212e007486140c980a6000406480e300024bec019805328121e0478280010ec607040e692e122524b9434d8578839b12ec1b883bb2271070601994090f0200042e483912611038e96b92eb09761d8c1dd912a8193000402080c9219e425c86490c5218e00cc17e851d2185032602080010192000478288ef25f6041c97a821d261d032696b92f123364bac06492e8812b18e4934400180a6010404a80fd000a038c0e0861f039a00041e682ad060209bc207828d17ed073602980950382038c07e876306ba187c34e805707f218fc92a911724ba0a342578649101e2e74180887d0bae07cc1278365045a15242fc41c386be42820e0c10701c7014c04a80fd0a3e0eec02081c106ba038a0e0c7630b7502561ae9257202204b404a801b006620749e99409110a543440d88950b2e0d74a8b82db0386070493c41c3849e089c1ed821e838300cc40b852124f902560e0809500a6010486d803306be4284a0481c3110a545a0e1c0412146543c40e8a7311f642ac42882f7038643e20e0c09503821f620e1c0370a25070600d80970066165c1af881d28121a049e988852a1a06d69d1939d00da4ea204ac1b5012906f625d83ba836b01040da801b085906d63ec8053008206f42cb876300664d5425d81b506be4d4c1dd914e837b05f40de8732836b119c0da41bd837a0d7c9d141bd8976014c0de81c10066149c1af937b07224ea20e0c35f26a60e441dd936b0572453a0dec04108ce0d740da85c311de03ec93f41b5a6c2016c8dc417d86ba49ba09ec35f20cd03d60e680f4827705ec2a840538276014c96e413b80a61af209cc08708bd03d6342844d0fda17f413084110a7d014e029905100a60faa064c46700b7147421480fa80a7016c0298041148203d497680c90c3e1a0400280252812226439a930902764c1a064c0f52196014c07a92ed019200940208a41104a23bc97a92c10b82491207ac05b0082290409c80f50c3e00140129409110a0f24a0488992742151c3bc813ba7ea09bc0da40f5804a0104520813b104a1a044849409110a0a4c341813d02fa0aac87780f521e505f61ae90b4827b01041f0891316423f4487b84f90572152443c909082770104520813b027a0094a04888502fa53741ae830104660a3493c417d87c21a2c15d81a1004a2094477804108ce4b0453885b90b6a123c5458597004a209434088d3239e3ee47dd922b0a3a0bfc57d8bbf151215341fb835906a20b7c1288427111904f6012804114820f844898b210d061a1ca0488850082) (ReplayFast.packedGroup 6 0x97c21b8a7d025602143208ef32916207c71f84c682570c147318123025604941b941a583b6007c0f5825f086e06940f38305024602242a041e783b606940f5825f0b3a079c01886ac834b07ac21b826f14fa097c24081db003e1c8402b83e5024e20cc1b781ef0b3a027403c807d040a0694211843104ee195c18b8245050e331c0eb854904da015c44993bd03ce0dac20041ef87ca049c28541eb8902076c00f872100ae00a409384f30ebe07ac34a80510f9a17c41c582610cde0c4c3da41eb80ae076c30680271ff5079e02b860c805300a426e910a83b701bc02b914a80df079c03781db22be12440f58525225107ae87f801d0681079e8a1868122ba17c43af41e5958e1d7a037c06f22a1076e24081d280df074c39084ed228601bc0ed85d902860e2c1df414382861d7a0edc127221901be0e981db00ae1a742ec872100de002c779948b098e18d43de406f82be015c34e85d90e4228841b98d4f0b3e1eec2c386070cae07b4246806f0ebd076e34e83e51c25074e0009126838b0884111827f02e906fe2129256837b0ccc0ce81011ad906de0ce80bd04fe26b20d6c4ab11810676021894f06660a241888689066605d41254185867a54fa0bfc25d05d505ce4b3817302a904a609383b482473d4473181eb072904765d08317078d04060ba83c712a903ee170801d14e503b621b827904be1674a3b84d71446097c2b8819f062e07d491a40e18522048a064c2f102e9014e0008052810303d41b840538d124a8404080ed01c2032407a84bb00a61a14344811d120204044818909084a0fa44748fbd208203ec89383bb256d047625d86730a2e14748c782f3158e0ef41ce8a5904ce1e62080c689010203b407080c901ea1e7425d86751202381c48188ff121247c447488cf1f7a0fdc8938461081a08bc95b90bf24664b0207ac3ef07ea12c2070c08101da03d408084bb00a61a240708031005a47c419c912681c31a1434492cf09761a242a980e1104a242434084f90b324b22070c6890ce6006c00e90bf01c2463a080c68925a103d634492d10d124adc08085b30d12531402986850d1201443e687b3069a03d436e80ad067d0406076808100a61a143448681259e4b242a9834d01ea534c49540ed8d0e1a2495740c98d0a1a2496740818d124af2029c68900830004397403b897e00d626f8cc0806719ec33a83c3073e0e941d3810501d6356c3c487930c9500ae04382e30b9a157a000c001005500961ae918080030094000806702f500be97d92ed20a206148ff402b8002009403385508003000401981ad004a0a2c0208053007600d4015802f0102032489d83632229032602b8025240612ec9e8836326090206015802500ae4b9c894920306c603b201dc077078a00ec1f1869721be001402b87190f9a01440808eef19d653842e882190a7e10bc4964035806a00cc0298041004a006402b8005037d00d602080250066001400c947b25c100ce000803300824682019c1ad0516014c03b802507c6010411280331f5e014408086bb1dde17642e8853f0102067401a40818cca0f1401b84b3023a1a4425a81f5056d00d614581ad1f5e0144012805300ee3bbc2ec80350082174429f85ab0b4e199400e8033078a04a41dd811d0102093c2b38ccd17ba44e203bd52500ed00d6019828b004a0f8c0d68225006a03240808691051606b406480510f9a1c6401280532a4a1a5ca7082f103de1fd43da403580660a2c02981ad0e364b5c14790c280670a2c0298025035a1d4c01a817f009e06dc019802b25d606f489541bf804a1d8ca3d92ff037a44d2027c0510f9a0b4c34b85d9009e14d43d984d90eee0e6a0bfc041003200941f186e129ee4b5a01ac0c902fe00940d68391006a06de012817f003a06b41c8952a82ff1d4c145802507c606b4020801925ae53dc0bf410fa1da1a0486940eda48612ec91f404f8e2e1e4c2988746806b00cc0158232804b013c0208025044a06b4087803501da1db2087c001009f010401291a0806b009402091c70082009434091b0804b00d401294d6806b043c027859d049e010401a80fd004a08b402b8215278e159c896417fa5c20d5c9724025809e00d407e83e1035a0104112810f01e2167414080ed1b82093c5fe83c5036e125c0128015199a2efc17b87d90a3e527c022849b02fe00420dbc05700821f9497d9051261e4b7428e802505f905fe10184331181043e01a80fd00a5013e1458551006a03f40df8025002a149c0bf94dd035a03f408782f7062a013a0bfc1bf004a0054a0481ad2a1e0d7c3c0922912264892087c0450e2e1a2c2be83990f0900d601a94d7021d03b607a80ec821f00d497a4105873e337202ed52504ee51b40e0404f863609dc5924035835a013c02e8225006a041407682fa820b00d40d6804f00ba010411282fb01eb1a643e6805101e20a0411d806b0d92181417882ed0a7e070432a87f50bba1eca076c6950f9a03c42ce8281021e1b1417682d480d71c9c34c87cd00a20a0423f86c50a621b741a987b2806b00cc07a805d009e06b4035803501da0414087817f003a1d8ca04878122bd05fe99f9143148e4cf2087c6950f9a1674140847f0d8a0994389410581da06b402081db020a530c0ed933e820b1a540f240ed806603b4082801d0a4e1d8c8b1825122a90416076914303fe)) (q (ReplayFast.packedGroup 6 0xd42d8803b84ee07040bf8222806b02d40868009001a03ac01a80e9007607d4073403587c60f8405a80eb1eb20434089800f016604c40a38e330e4a00d40f841318226059a075c10d001200349e580eb03760e94073c159038102d61f083e3016a0abc08982a9000204c489340b5833e0f9433d800d07c619d40e9819100ba09dc0e0822306fe039c0d484490169064633d83e10cf20f8c33a831b0ff21e2437f86f70462183a073c1d3033e00041f2811307c6039c02e82770382088c177819081cf19ec33c867506361fe43c480e70dfd074e0cf800107ca044c8938679001e19ec1f1867513d607041e283a7074a0c6c3c481a501ce48cc37a89fd137603044bf81190aee167423841a587ca0f8c2f1419f8cf619e40d287ed033e1ef20d2c0010226449c1f083e3055e0aa4098c19d0262271a0cfc5b30226067c0d281d313d60e940e041a587c6000489383e1055e0aa40cc819d138e05140d281ab088a00b440188eb27be53f20cfc5b307c6044c000912707c2067c0e982af033206744da89c7028a03140d284c31006152400e8369052246420edc3e107c64a54949849325320a444e341d387c219e41f186750fda07f437f86290981067e2d983e5022619e4000867b0cea0a1c15489eb0fda07043da810506361e242a48d5b0e824af4111826f0ab613f20c8d2330321040e1d181031c66069c198410387520e8c06840b18012003c1f0800d07c61304223865f09ca137c05840e780120f8400683e30af61024260865f09ca137c03d80b181621bec0cf8528819719ec33a80cb07ca0f8433c83e3063e0e8c37b84e3098218a44f289ba81bb0f941f0858502c625f44ef82b502060e4c433884481670f8400683e3074a037407386370d4602cc260403b87c20f8c157810d1eb2002400680e90c6e00ea0ddc1130012003408693cb01d60e9410d41b7821a0f9408980090cf60f84006867907c64f2c0748f590c6e160407f88b70bba058c0d9c7bd246628320d5c291256106961ea92b8833b067495584952561067624c84932571066615483e107c60abc893929d03d206ec4e3419187ca310c2a18a0483130f94004800f07c200340758e330c5e15fa07fc3e5001219ec1f0800d0cea043407f80e9028e22dc172417f86fe094a0a3c009001a0e7c1d080e8828b0f941f083e3055e211c4e341138cea51da080c30504be00e453e843728ee0de449382d10d1a14bc12240d58072097c2788ab8813f37d465783b2810b326440884d480b31754014c05902d600a202cc743010a505c3b04029a2960fe401481d30e86021404f868d05a6016401481132261027e1fc802903a601643a1808501aa019ca788101013e05148ad835f225d05161fc8113028e06ca06ac02907f2074c39b80d48227044c1af915282270d7c80284eb22cd040601384a71ffe3fe422e900281ab0fe401481d300b244ec7f8912f211a44e4013801305ce445202cc743010a00a4a3b868d00ee1d82026c25d0d2a05d41e3856280531d7c08080d5009a1a24a3b86930302016416e82f1033a05d401481451ff643fc8b19155226244340cb8112828b171c31d41138aae034a02cc101022601640c080d5009a1a24a3b914b1ff6450c87f916322aa14742a9819080b3097402c82228227040412e829f078e088c080829f02ea0bc43af410182021a240898247053235b4110828905da1d7a089c1011ada087c5d082790511040606a804d0d1251dc199829f0052091c17b8319074606ac110848f05ba027c539914b22720ebc88340d581520794026943f037a0354344947705020a7c014817f02020e8c0d5848f034a1f2465b8c5903123fca080c0d5287e06f410c8281053e0f043449477049a001c06b40d5a82a1d7a054d43f078e040410f404d8ebe01340bf868928ee00140b994f10666027c054404d808e253c00286930e22015c1f0817f0d1251dc02680d52872129471084b703321bdc0a28113090a106c6a38df50eea160c0ce872305e252da0a2d4771c42011c02b827f0432047435a8165095a1c8c3a88e2d08760eca089c04d0d121a4c0bf94390e2251dc02384a51c4212dc364811309aa1dd434986c90e22015c1f081b70446160c733873b0cba1f6a089c047009a50e425286930e2205fc344947708761974111873b028902a602b811322a9013634494770d26013405484c90d8d02a600281db0dca02a20edd47319d9013614f80470d1201340e2417f803e45540bf94170ebd05fe0bf914b0d1251dc0ed916282ff1a4c3448e13289200242e3894f038a39a41e38289043e0bc40bf841883b73fec01381891f221d7c46c805127be18920e9d14b03b6450c8aa916303a6154c341808500ee3fec0c8c1910a7901de38c87cd00ee00e412f86bb08d9074e28b851b03a5076e34a8e130d1a5124a3b915f04560abc0ed8ff3227e062424889e683b708ac1578c5906d6279a0e9c051010906ce40b93bd039a06968a7835f22550626212914282d744c4095c12b06c2446a0a1c55d060605aa095c01f22c9034e1818856810b51148a3401f83a6076c00f872107ca069434e85d928ce384c042812706e6353c2cf87bb0256097c12e823d01a6050c0d940d3824e1c8402b80d30f7904ae303821f044235b43a28bf10c3204740c48244810b069434e85d90902076c00f80570052) (q (ReplayFast.packedGroup 6 0x1bf42a485b301cd001e003818481db001c07640e3800e038a06bc00701ad063e00383dc8317001c1be4189800e0d2a0c3c007071505fe00385e882cf001c2674163800e061a0b0c0070935057e0038a6c82b7001c1b94159800e28820a9c0070685053e00383ba828b001c4194143800e081209fc00718f104c60038294824f001c9df4125800e4f1a090c00705790036003800c8233001c6a74115800e3022086c00703ad0416003818e8207001c28840e7800e145206cc00703250356003815a8023001c00840d189460482061c51d061101ae03581e0816b1a3406a4045808a06b2039c3c300e5017ea928476803b000495b400b80ae0dba003c00b059e001a005c35d0582001e000800706ba017c06880e70016001c00e80c304420b7405a803124fa157423780d3084606540cb84132069030e05a803104be40d493e81bf02850076003835f01a2039c00e800b24fe1a34a3b946724da40d40859256803b0344005801d24fe120493c405fa49e0d74003401d86be001a005d4db000f0344073929701a2049400587e527aa007406880571af602d40cb8031102e20dc40e8851104a237440d8895000e1c04031805f049e0afc10f822104de0b74065826d26d2036434685f5080a32dc9268f370ab2153c26880c30506083a00ed051001703449ea843704de51dc346868904be001c05a80310016007440d881d112a21641368287048a0bdc081816b089e4c32081c0b528224924225931a803b007496e40e781ce03fe02b92ec81d7015c95740e786ba015c93240dd80ae0bea068c0d100024af2068c0b52666034401880dd25f64e142ae80e7084610948398a7d08260b740ca80d281cf4bec05a803108de0b741ae8a7d249e050c83940dda6661a340fb907706be528c9c340d1a6aa4ccc28f92fa819708641258241049103262118195082503161e983cb050a370205ac0c5016a049c0fb92dc818b1af425d94e8818303240e240bf85e20c1a05cc6370c66122a05ac11523ba045425d93b680c7008c23980628167138407740b192ce024a055c6831f9d029ea50920e80f700840098da680e70f041d0838e80e31b2436284e91a7501761e38175043d00ee10e8f87252500568ff930d20a2468497a80150bd900d600092928067147409f400f805a0202006d3c1009619d400483e50226000400683c30656099ca2586eb1b7254946d5854500f2029c2a18c43067a0d2411c89a3139227744df8a0704160e4c159880904aa054c1b68814801b00041f2811307c219e41f18675001e00d4019858502c60034893803b10920e9402e82af0c6e01c202ec3e10cf20f8c33a89fb0dfe067201dc3e50226000400791f1001a449c1f080330b0a058c4dc81df246d00361f0800f07ca044c000803302c6161401a867b0cf20f8c01d82a3074e03ac0068629036500361f0800f07ca044c000803302c616148f8810d006a051c4ef803b074a26e40b08995054603ac1f18f59074e002400684bf0cca295c26f81af0ac2053c2ee80c08077043401a814701720f8400783e50226000401981630b0a002400683e30116012c9e580e9139607ec06e86cd036e199425f4033801e00ec07f803b021a00d40078009001a00ca01dc03507ca044c000800f23e219e433d83e107c619d4893803b074e0e94082839f0f1229fc76385a305ae16243de87c70c5e26ec4fe833b03be0cb201dc00107ca044c893803507c20f8c01d87f90fe20abc0ce81a5246627f201dc113000200d401d83e3224e003c8f883e100ba06640ce814517da06aa02ec0010226449c00791f10cf219ec1f083e30cea1bfc37b84e3098208c4314878901961ef40ef923d06be48ba01dc3e50cf619e41f1867500761fe437f805d0c521f1c4e6403ba24e0f841f182af0075017689383e10cf20f8c33a805d055e01c623a84c080bb0f8433c83e30cea1bfc01dc19d138d00d600083e50226017413b81c10076088c17789eb0a86310c4e4826b1381003e00083e502260034025815f006a003c02e815504ee070401d822306ce0bbc4f5837f0f2a150c62180af139227045038071071a0ac41618992801f00d433c800102260f841f1867500960e240599127001e07e41d283a1075201cc05886ff033a271c50189db13f61d6c14892d480e7449c0af83e507c219e41f186751ca605e43be86ff0b16168c0ce8a011406276c4c88757061d003e01a83e5001e0f8408180b500f600041f28113006a02cc004800f0cf60f8433a80bf1c6615dc0688725038e087c039857f0156194c313853f01830f9433d867907c61ef43e38a0513ea27b41f38106817f0f8c89383c102be0f8433c867501461bfc0cc819d028a076c4e389b5140606ac06280810e9502d603d8119006a02cc33c800107ca044c004800f0cf60f841f18a391ca613040c583690ca618a431a807100e614fc3de87c70b3a27b45028483020e0f9c4fa407b80020f9408980350166449c007867b07c219e41f1867500f638cc1cf83a3016a0abc37b84e3098218a43e389cd137602fc4bf40b587c219e41f186750dfe030203dc035001202d40d385a100f502d6729800107ca044c893867b07c219e41f183310afe189c3e380b4818306744e3897b017e26d205ac9fd137603044bf40b3801e04340fa81471c6606242d280d0806b002400680b5021a) (ReplayFast.packedGroup 6 0x449d1907f02161a0c9bd93a70d2e021c094801a806f0f94009802b002200a47de88dd006a4e8c185907e806b00440c081568057010c12f8437028a001c137811d005209140b88a928017004c00880a104be002c2ce81c2803f005c008800108a9005e00b801d003e4b840c085c8803f1cd400b801d03024c2200ec001252d005e0008017252d006e015818a802f0f9400b8027005a00c4014905104be051400391fe802f0044083801700ce007421b90cb04de048400d940f02d5007600b8067024200a486580e120a1005e97a92dd07ca005c1408127086e00a4050801c802f432c248801b07da119c211842514d220ec828803904be005c21b4015a98e10949af4011802a000400f801100d60a0421b872e803f0054000872107ca172494b80bd00dd004600083e5002600dc008801f006a1cbc0cc8048806b097c003401f990e015c00f8089023215940368549091e4d7c3c88274802b321c09b8c870d2a1c841f2867d000217c43e68a41002a384c1ab804f00d600d4097807100761ed201ac013006900ee3e687f10ece0f1c1768748802b01b42f8805100aa066407f8055002a4c2201ac057256e4a6401d817f0069014602885310f9a059c2f886950e420f9433e8057026a11fc0368199030e13fc0388691008604740829087047d01be1f2885500ed01b62f885d9030d00f6a5e841c800f00f410f8d6d04420474122808d01be001a024c04900024a82024c0010092015c348872f0d0221a496486950e6101260008013090e536a00ec02d079d005e03e826f1965004e00b80550d1a1c7c0098057003a01b435e80a104be00e405a80f9049639a406582ef06320124144406d80f2028405240498146045c03e8143029a02da00ec06d002600740ac87d8803b01b4024933d00aa1c7c00e81d500624cac0c98199145d01b602480550e3e0074036806f031e0682037c013002e01241f28127077d01b60098159031a012600e8013002e019c1f281270052015438f868d28aa0124037821702ba1d4c03a404983aa005c1f2801d0026049c01480550d1a51dc38f945500da028409e804900ce00c41af93312696124c071829110860332037c017003a01541f2871f0d1a5154a3b809480ab005c00e801303aa01e402a809100de03c416e845680df01bc00b801307ca049c095406f802e007400981d500f2015404880c508ae0b74111826f00de024c1af94110e3605b4276933e818b005c00e801300f2015404881d50aba39640d0406f83aa005c00e80130122157403c805507ca049c018815900de131472c926c8123005c00983e5024e458c048871b04f5024600b801d002601e402a8091031e151c033932e8123005c00e801300f2015483e84250426024202ac3e5002e0074009812703aa02840bd806701e200a416e93430aba0c0c069846f05b6015445480e520b9010612f8039018a29f421b8d8702020b4456783c52a9a0dd2009c041002e031c34694770142417c0208017018e1a34a3b80a10026434a063c017003a01040ea80c70192037405090d281bb0104009801b03aa005c00e905f019329f416e80d3019211ba063c0410996025e00d90f2812b0d7c25c40418d7a0254020901126e600740ea8031103623a400b84670d0232a423c8481272d0256020801d03aa00c440b93bd2022005c02b809508ae1c0416e835d14fa265a04ac017003a0754018881b11d201d49bc8467195202469d08481023501d600b801d0d420f9434682bb28ee0d7c83f937b021606d2020c041002e00740ea803100ea205c9de8091299a1a3434094490da902462ae8b7b18a9010600b801d008201d40ea8031102e4ef402b835d132e1c0493e4075803a07540188817277a005c112805707ca097c01c814f03060d741af911b24fe1a742ec815b02321ef42cf85490c621a04284858724ee17ec15d401d80ae01d486d801d00ae019c17d408b911214a200ec057003a052a03cc25f0072060c1f2814500ae51dc53e84370d1a027403e80792896054c0a181510862141c081401d803a01d40f9401d803a005c02b825f0b3a4d6a00ec3e5002e049c00e94d702d6075400b805701424d74a1d9264803b005c240801c80eb022c0488074811b0a5c14e82888117037403a801d0be20f9400b88550902061c3e6869501161764038826f00361c840ea805712ce04c41e387490d760b7410c82572a72007ca0885df06ba025203ac0570295010638f868d044d007602b8096802f000400e80eb002e010485f835f00e900ae2e9802a80eb10f40af92d1224e04640ec854900360dec9654041802e1a6c02b850f06be4b44390815b0bb204642cf85870fe61ef200ec01702b2115200bc19500021cbc95b801703aa00c438d8199003a039c0c792a32086449c340800d25a6430410385b306be3bbc968401d83b200c495b801d018e0d74046401d8036410c03a90c10b2a00340b5401783aa00c400e8041033200040cf804b002e1f8406392a2833f00c438d80e72595034e018855d01a5057e95b815f25a1049e01f8126801751dc12f8673001506761998172814b02948d841998002066491b818102ed06660cc8181090211e40834199800254ba0cac05700024aba01ac0570069064e02b932301ce4cfa0c8c0db02de06840bb85470b820c9a0c2c311062e0a22073c4911006)))) (q (q (ReplayFast.packedGroup 6 0xd7c985401787c21a0400b91c70046018c28e842300d62c62018c00b001a0054a1c808d0d1e0cdc6bf8011000200c4a76801920ed00c600594ed0016005400680852872023405f81ca804f1f5ca5b80ad0d950076005801d003f05f497d401d990e01440008007002a007c6bf803d1482009c1f5801c804f009c01893a12396533408584532a024de424785b30d2e04e2018c027010100ae00594ec803f0054346800d04b24b1c01e8d7f0022000400f802b002a00fc346824d050e092c12780110002001c52094c7004e10943c3800b18ca20740308735297253b4428808f05b200ca00fc00b002a00f4003822b000200c42a194c7084a007c6a040318002004400a8d7f0d1a4b1c0068259005704ec00cc00b0e2e09fc3eb8227086a02b450f86cb29f629ba00ac00700020bdc00a82dd00320bc40158031258e0592018c03d148200c4013803514e6012201ac425004e00d48d080c3261900d60138a728063002c01e801d05b622b4483907d20e60c94807402b8016005400c82f105ba0bdc008803f000e00043478337030a0594090809f0cca388424781091482026c015926d2436008c1418a73233900ae24f802303aa47fa00cc7350002005400882f705ba1e1c00c801f8016407ca76401985b622b434194b910a64f8493d401782de47fc15d949e802b088c008800d002a0f1c08e83a10136002c003803f002209e400683c7053a0064522800104de290400b803d003e00ac7c380ab0062009c1af832f205100ae233881b093e20e424786ef0131007e005801f0872190c282936c8033021c15b80d101d1005e0058007001a0f1c5228001007e290434781b1013e1994710848f002e505c0848019093e008c0a44019a5f24bd200bc00b000e1a3c01f8a45013e1994710848f0002290405394cb08a2531a00ac019070a005418e809309b61c6423c401580320e141e0800d007e001c00a803d0d1e024c191871705961d2200ac00104de001c00a828700550056005800100320e141e0800d007e001c520954d01260c8c38b87490e9e1e4c29f86530cbe080400b848f002900ae5208c55004e319200cc011041100562298c548023002c006803f0002001c5208163024e020c09286750cf219ec01e801101e2088c24e827d053a01cc1db8a45069e00d407981111eb212fc32a87990a7e1d3405581908023049409386790cea00fc0418163001a0004065821f0022005411a801902ea01bc03983b7022203cc7ac808b08f500661788092802b004401f81270cea093414e8173012500460938675007e032c33c8083001a00446bf824d011a0e041bf86c5033602ba008c00b007e049c33a80cb02c600340008679000e004402e817307021b2423082110d06407c93d8b4f26ed004601f82f705ba04940b18317001600f4520801305b629cc4568f4f003e0ffc008400d97420032009c00b005e4682008d1df125240d2006c03f04ba003400080070a06259c005803d298e53b413d8015203e009c184400d8d1a2a42003c0070022003400983d307960a1421b40138022003409080fd0002001c12f80390082361c21b81d1011a0a140f181a7048a01a4218878d0165004600380930226051412f80390002259c110805f2a8e10dc346801102aa027403e8f5100160c5c122811508620e9432b857f0219004600383bf04be00e411082f1086e001c567824505ee551c01e805f0d1a0b74000802d002229cc2a84011801605a407a8096800f00e412f818302260004a3b95470b3a02f46c38a7d086e1a3401e8007060a048c17a80770056070c00c40078016097caa3803d28ee1a34089814500960484003801d00220cbc1ae865917da527a008c25f0b3a51dc3468a7d1b0e044c0a282f5075a512c03f82628003002c09d80a90002012ca3b803904be551c53e843700a61a342ce8ac7007a0b7413780ed002200a414e801d048a0bdc16d88ad29421e446e84011807a00440dc4001827602a41e0943f00ae06f409b941504de004c01480010d1a1bcc20a818905a60a1c01e854904da00b40ee40018276015c09b8013005253c4a0a826f05e602a418b943f037a010c05083c1000204fc0d19087028201141c386b70d82035439c8711007a00b403880d9071e01d457f86170bf501d60b8889880e3002c01e854902f252f42bf83ab03da0a1c23181cc808b53c405483c105e604fc0d1801300525054137943f037a010c1e287490ce619dc33d8e0b27e60a1c044826d113201c46028045041a1b0a038c1710079004ea7882f301520f041a78a45027e19cc84380bb0025015e09d943f01520f0402b82f3026d01be0938675006901b600580da80d715242aa841f0079015e07880d680ab259c08f405180024a5c00094da809f0f1c2f2403d825a4bb200ec049007a414400e8fb52612491497a930d2a464bb2024c00b25f500f6090814f000240f201dc0f70042011c26a848b0846123c03d8915019900de83e907920de1a0c34d83e3039241ea01ac03f024e02340a3824c80370a7c00d401f804e00c480e401b8d1205d46eb8288802f03bc0798083039d00462808fc91041002e00592dd0d7a002e008800b02ed0046340835d260e002e02b80110676002c00b80110fb1004e0548317287e06f4021803d03ea0362005c017003e002c1af83e5002600ac01b80350026) (q (ReplayFast.packedGroup 4 0x1c009800b148241dc62a801702de53343b294a88027002c00280010d0241dc28e91c68013002c004801300a6091c6b6801a802700141df8503007a00040038a410022530a004c0b1000b00144b38136800b00040038137000a140c009803d0052290400880088027002c0298247053e013c00d4009801600a401e8fbd11ba41e49c084530a7a0dac27393a0800b04dc0038001001200f4a0b8013001650e41f08693000a16f414f801b010a0f1c0b982f10fae52dc05686c88027002ca1c868f0052290466583a5074e0584a2f8765103a11f49ef814920a2468497d930f032e540428e87a500ca13e2004c24f005200040038a4107f200240089079084a114c244836b00ce43ba008c00b1f7a23741fc821306161e8c06790728013096c09b80090e32002c1fc8001000e2904060833300260d7ca4f93870972251a004c00b00a602f4004824d053e01540e2400d80a2321c00e80070212003400a9439011a0a746bf82f90a06004400c80850046009c3694023802a003400c8085006250e4046829d1afe0be4281868f0022000401382a50a3a11e40d8802308ce016c5a7927e804f013405f80928047002ca6581a105e20f1c0134019882a00c4006801528720234281824f0d1e0cdc6bf803f002200040038a410d06005c1558019274e) (ReplayFast.packedGroup 3 0xc004c029077d000e09d8001000600948bd8683234e505c1504003800204ec0038a410012000c28e8919104a242497a8c572489000e520806712321474347800310361084a118b1920a2432c2a4803a8013290417b800900420422004c51d0d1e000c40d8a730842508c58c82dd06ba04242a480f1007642ca002c00d190e014400080070012097400980052872058405c8cc6800b002400283bf049e00f40038c550002001c52084250d02024c0088489272e0674087401380a2321c00680050002001c5208013007a01b462a8425128e05ba009c051190e003400283bf00a2321c00680470d1e0024000824f000a))) (q (ReplayFast.packedGroup 2 0x290421283e91f7a23bc09990730002001c01e842514821e8c0168081019e41f43468036801f0164008831d001609ec00794ec80231a0c0158bed244d000e0288c87001a0014005800301b6002c00080032382001c00180110052008417b801301f60122009c0030092002c1af82c52705004600590728007) (q (ReplayFast.packedGroup 1 0x1c5208217003e00f400080071482251c040801306ba49f4346831d0e2e486c113816e8027001c000930d00160c7401791748023002c01e8001000e) (ReplayFast.packedGroup 0 0xa2321c0068005000600f400780090016004401e802d0002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37946 : (runProg 6 (evenMask 217) (s37946,get4 s37946 0) p37946).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.H3 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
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
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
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
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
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
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1379 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1637 := (m.upC 31 0 [27, 15] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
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
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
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
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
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
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2464 := (m.upC 47 0 [45, 15] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [39, 15] (by decide))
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
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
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
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 62] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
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
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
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
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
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
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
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
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5903 := (m.poolC false [18] [15, 63] 1 0 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [15] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 6] [15] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6109 := (m.poolC false [6, 12] [15] 0 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6111 := (m.poolC false [6, 12] [63] 0 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6125 := (m.poolC false [6, 24] [15] 0 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6145 := (m.poolC false [6, 51] [15] 0 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6191 := (m.poolC false [9, 24] [63] 0 0 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6193 := (m.poolC false [9, 33] [15] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6195 := (m.poolC false [9, 33] [63] 0 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6201 := (m.poolC false [9, 36] [15] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6205 := (m.poolC false [9, 40] [15] 0 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6221 := (m.poolC false [9, 57] [15] 0 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [63] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6309 := (m.poolC false [12, 33] [15] 0 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6311 := (m.poolC false [12, 33] [63] 0 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6313 := (m.poolC false [12, 34] [15] 0 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6317 := (m.poolC false [12, 36] [15] 0 0 (by decide))
  have Z6321 := (m.poolC false [12, 40] [15] 0 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6417 := (m.poolC false [18, 36] [15] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 51] [15] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6433 := (m.poolC false [18, 54] [15] 0 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6493 := (m.poolC false [24, 33] [15] 0 0 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6497 := (m.poolC false [24, 34] [15] 0 0 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6501 := (m.poolC false [24, 36] [15] 0 0 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6505 := (m.poolC false [24, 40] [15] 0 0 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6507 := (m.poolC false [24, 40] [63] 0 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 54] [15] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6523 := (m.poolC false [24, 57] [63] 0 0 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6527 := (m.poolC false [24, 58] [63] 0 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6531 := (m.poolC false [24, 60] [63] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 40] [63] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 57] [15] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [15] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 60] [15] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6601 := (m.poolC false [36, 40] [15] 0 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6609 := (m.poolC false [36, 53] [15] 0 0 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 53] [63] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6617 := (m.poolC false [36, 57] [15] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 57] [63] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6625 := (m.poolC false [36, 60] [15] 0 0 (by decide))
  have Z6629 := (m.poolC false [40, 51] [15] 0 0 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6631 := (m.poolC false [40, 51] [63] 0 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6633 := (m.poolC false [40, 53] [15] 0 0 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6638 := (m.poolC false [40, 54] [15] 1 0 (by decide))
  have Z6641 := (m.poolC false [40, 57] [15] 0 0 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6649 := (m.poolC false [40, 60] [15] 0 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [15] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6657 := (m.poolC false [51, 54] [15] 0 0 (by decide))
  have Z6659 := (m.poolC false [51, 54] [63] 0 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [15] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [15] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6673 := (m.poolC false [53, 54] [15] 0 0 (by decide))
  have Z6675 := (m.poolC false [53, 54] [63] 0 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6702 := (m.poolC false [57, 58] [15] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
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
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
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
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 60] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 60] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 60] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  intro h5 h9 h21 h29 h50 h52 h66 h77 h82 h85 h89 h98 h116
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := (R u82 Z883 82)
  have u93 := (R u29 Z1466 29)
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
  have u81 := (R u113 (R u82 (R u65 Z866 65) 82) 113)
  have good : Claims4 f s37946 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3262,Z6745,(R u1 Z3 1)⟩,⟨(R Z773 u77 77),Z4640,(R Z7348 u89 89),(R Z773 u77 77)⟩,⟨(R (R Z1786 u33 33) u51 51),Z5203,(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u112 Z2377 112),Z6026,(R u112 Z2377 112),(R u112 Z2377 112)⟩⟩,⟨⟨(R Z193 u66 66),Z3501,Z6874,(R Z193 u66 66)⟩,⟨(R u82 Z1140 82),Z4860,(R Z7479 u77 77),(R u82 Z1140 82)⟩,⟨Z1970,Z5376,Z1970,Z1970⟩,⟨(R u50 (R u49 Z2528 49) 50),Z6205,(R u50 (R u49 Z2528 49) 50),(R u50 (R u49 Z2528 49) 50)⟩⟩,⟨⟨Z372,Z3699,Z7052,Z372⟩,⟨Z1375,Z4978,(R Z7715 u89 89),Z1375⟩,⟨Z2112,Z5610,Z2112,Z2112⟩,⟨Z2864,(R (R Z6426 u52 52) u116 116),Z2864,Z2864⟩⟩,⟨⟨Z550,Z4044,(R (R (R Z7196 u52 52) u77 77) u116 116),Z550⟩,⟨(R u96 Z1558 96),Z5064,(R (R Z7819 u52 52) u116 116),(R u96 Z1558 96)⟩,⟨Z2237,Z5781,Z2237,Z2237⟩,⟨Z3047,Z6618,Z3047,Z3047⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3325,(R (R Z6773 u52 52) u116 116),(R u1 Z89 1)⟩,⟨(R (R u82 (R (R Z933 u66 66) u81 81) 82) u114 114),Z4737,Z7380,(R (R u82 (R (R Z933 u66 66) u81 81) 82) u114 114)⟩,⟨Z1817,Z5241,Z1817,Z1817⟩,⟨(R u48 Z2409 48),(R (R Z6080 u52 52) u116 116),(R u48 Z2409 48),(R u48 Z2409 48)⟩⟩,⟨⟨Z281,Z3531,Z6914,Z281⟩,⟨Z1193,Z4911,(R (R (R Z7591 u52 52) u98 98) u116 116),Z1193⟩,⟨Z2006,Z5411,Z2006,Z2006⟩,⟨Z2734,Z6258,Z2734,Z2734⟩⟩,⟨⟨Z405,Z3761,(R Z7097 u98 98),Z405⟩,⟨(R Z1408 u89 89),Z4998,(R Z7732 u89 89),(R Z1408 u89 89)⟩,⟨Z2153,Z5633,Z2153,Z2153⟩,⟨(R u113 Z2936 113),(R Z6506 u89 89),(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨Z594,Z4152,(R (R (R Z7242 u52 52) u89 89) u116 116),Z594⟩,⟨(R u96 Z1604 96),Z5097,(R (R Z7838 u52 52) u116 116),(R u96 Z1604 96)⟩,⟨(R u112 Z2273 112),Z5829,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R u29 Z3109 29),Z6649,(R u29 Z3109 29),(R u29 Z3109 29)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3388,(R (R Z6812 u52 52) u116 116),(R u65 Z127 65)⟩,⟨Z979,Z4767,(R (R Z7435 u77 77) u89 89),Z979⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),Z5274,(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨(R u48 Z2461 48),(R Z6125 u89 89),(R u48 Z2461 48),(R u48 Z2461 48)⟩⟩,⟨⟨Z309,Z3614,Z6967,Z309⟩,⟨(R u32 Z1219 32),Z4930,Z7614,(R u32 Z1219 32)⟩,⟨Z2025,Z5530,Z2025,Z2025⟩,⟨Z2780,(R (R Z6308 u77 77) u89 89),Z2780,Z2780⟩⟩,⟨⟨Z486,Z3855,(R Z7130 u98 98),Z486⟩,⟨(R u96 Z1445 96),Z5024,(R (R (R Z7756 u52 52) u98 98) u116 116),(R u96 Z1445 96)⟩,⟨Z2185,Z5665,Z2185,Z2185⟩,⟨Z2985,(R Z6538 u98 98),Z2985,Z2985⟩⟩,⟨⟨Z676,Z4344,(R (R Z7272 u52 52) u116 116),Z676⟩,⟨(R u96 Z1643 96),Z5136,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2313,Z5856,Z2313,Z2313⟩,⟨Z3175,Z6684,Z3175,Z3175⟩⟩⟩,⟨⟨⟨Z164,Z3434,(R Z6843 u98 98),Z164⟩,⟨Z1021,Z4793,(R Z7453 u77 77),Z1021⟩,⟨Z1924,Z5312,Z1924,Z1924⟩,⟨(R u112 Z2479 112),Z6166,(R u112 Z2479 112),(R u112 Z2479 112)⟩⟩,⟨⟨Z341,Z3658,(R (R Z7010 u52 52) u116 116),Z341⟩,⟨Z1317,Z4947,(R (R Z7693 u89 89) u98 98),Z1317⟩,⟨(R u112 Z2061 112),Z5570,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2821,(R Z6334 u77 77),Z2821,Z2821⟩⟩,⟨⟨Z518,Z3878,(R (R Z7160 u52 52) u116 116),Z518⟩,⟨(R u29 Z1485 29),Z5043,(R (R Z7786 u52 52) u116 116),(R u29 Z1485 29)⟩,⟨Z2217,Z5706,Z2217,Z2217⟩,⟨Z3026,(R (R Z6578 u52 52) u116 116),Z3026,Z3026⟩⟩,⟨⟨Z739,Z4508,(R Z7302 u77 77),Z739⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5173,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2345 u77 77),Z5962,(R Z2345 u77 77),(R Z2345 u77 77)⟩,⟨Z3211,Z6724,Z3211,Z3211⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u48 (R u32 Z3283 32) 48),(R Z6753 u89 89),(R u65 Z27 65)⟩,⟨(R u48 (R u32 Z787 32) 48),Z4668,(R Z7352 u89 89),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1796,Z5217,Z1796,Z1796⟩,⟨(R u112 Z2387 112),Z6034,(R u112 Z2387 112),(R u112 Z2387 112)⟩⟩,⟨⟨(R (R Z244 u77 77) u85 85),Z3508,Z6881,(R (R Z244 u77 77) u85 85)⟩,⟨(R u21 Z1151 21),Z4867,(R Z7485 u77 77),(R u21 Z1151 21)⟩,⟨Z1974,Z5380,Z1974,Z1974⟩,⟨(R u113 Z2614 113),(R (R Z6212 u52 52) u116 116),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z378,Z3706,(R Z7058 u98 98),Z378⟩,⟨Z1380,Z4983,(R (R (R Z7719 u52 52) u89 89) u116 116),Z1380⟩,⟨Z2121,Z5615,Z2121,Z2121⟩,⟨Z2870,Z6434,Z2870,Z2870⟩⟩,⟨⟨Z559,Z4060,(R Z7216 u89 89),Z559⟩,⟨Z1572,Z5068,Z7823,Z1572⟩,⟨Z2241,Z5786,Z2241,Z2241⟩,⟨Z3051,Z6625,Z3051,Z3051⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3331,Z6778,(R u1 Z99 1)⟩,⟨Z953,Z4744,(R (R Z7387 u52 52) u116 116),Z953⟩,⟨(R Z1843 u52 52),Z5248,(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R u112 Z2429 112),Z6092,(R u112 Z2429 112),(R u112 Z2429 112)⟩⟩,⟨⟨Z288,Z3555,Z6927,Z288⟩,⟨(R Z1197 u85 85),Z4915,(R Z7596 u98 98),(R Z1197 u85 85)⟩,⟨Z2013,Z5430,Z2013,Z2013⟩,⟨Z2748,Z6266,Z2748,Z2748⟩⟩,⟨⟨(R (R Z455 u77 77) u89 89),Z3820,(R (R Z7118 u89 89) u98 98),(R (R Z455 u77 77) u89 89)⟩,⟨(R Z1412 u89 89),Z5012,(R Z7741 u98 98),(R Z1412 u89 89)⟩,⟨Z2158,Z5638,Z2158,Z2158⟩,⟨Z2958,(R (R (R Z6512 u52 52) u89 89) u116 116),Z2958,Z2958⟩⟩,⟨⟨Z605,Z4184,(R Z7246 u89 89),Z605⟩,⟨(R u96 Z1608 96),Z5115,(R (R Z7842 u52 52) u116 116),(R u96 Z1608 96)⟩,⟨(R u112 Z2280 112),Z5835,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3133,(R (R Z6659 u52 52) u116 116),Z3133,Z3133⟩⟩⟩,⟨⟨⟨Z139,Z3394,Z6817,Z139⟩,⟨(R Z985 u81 81),Z4774,(R (R Z7440 u77 77) u89 89),(R Z985 u81 81)⟩,⟨Z1900,Z5286,Z1900,Z1900⟩,⟨(R u48 Z2465 48),Z6134,(R u48 Z2465 48),(R u48 Z2465 48)⟩⟩,⟨⟨(R Z321 u5 5),Z3618,(R Z6985 u89 89),(R Z321 u5 5)⟩,⟨(R u96 Z1235 96),Z4934,(R (R Z7618 u52 52) u116 116),(R u96 Z1235 96)⟩,⟨Z2029,Z5544,Z2029,Z2029⟩,⟨(R Z2785 u114 114),(R (R Z6312 u77 77) u98 98),(R Z2785 u114 114),(R Z2785 u114 114)⟩⟩,⟨⟨Z492,Z3860,(R Z7136 u98 98),Z492⟩,⟨(R u96 Z1452 96),Z5030,(R Z7764 u98 98),(R u96 Z1452 96)⟩,⟨Z2189,Z5671,Z2189,Z2189⟩,⟨(R Z2994 u114 114),(R Z6543 u98 98),(R Z2994 u114 114),(R Z2994 u114 114)⟩⟩,⟨⟨Z695,Z4396,(R (R Z7280 u52 52) u116 116),Z695⟩,⟨(R u96 Z1647 96),Z5150,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨Z2317,Z5868,Z2317,Z2317⟩,⟨Z3182,Z6698,Z3182,Z3182⟩⟩⟩,⟨⟨⟨Z174,Z3443,Z6848,Z174⟩,⟨(R Z1040 u116 116),Z4812,(R Z7459 u77 77),(R Z1040 u116 116)⟩,⟨Z1937,Z5344,Z1937,Z1937⟩,⟨(R u112 Z2483 112),(R Z6176 u77 77),(R u112 Z2483 112),(R u112 Z2483 112)⟩⟩,⟨⟨Z347,Z3665,Z7017,Z347⟩,⟨(R Z1333 u18 18),Z4951,(R Z7697 u89 89),(R Z1333 u18 18)⟩,⟨(R u112 Z2070 112),Z5580,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2828,(R Z6342 u77 77),Z2828,Z2828⟩⟩,⟨⟨(R Z533 u9 9),Z3882,Z7170,(R Z533 u9 9)⟩,⟨(R u32 (R u29 Z1520 29) 32),Z5049,Z7794,(R u32 (R u29 Z1520 29) 32)⟩,⟨Z2224,Z5762,Z2224,Z2224⟩,⟨Z3031,Z6590,Z3031,Z3031⟩⟩,⟨⟨Z744,Z4564,(R Z7306 u77 77),Z744⟩,⟨(R u50 Z1724 50),Z5183,(R u50 Z1724 50),(R u50 Z1724 50)⟩,⟨(R u48 Z2349 48),(R Z5986 u89 89),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3235,Z6730,Z3235,Z3235⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u81 81),(R u112 (R u96 Z3309 96) 112),Z6759,(R (R (R u65 Z34 65) u66 66) u81 81)⟩,⟨(R u112 (R u96 Z813 96) 112),Z4692,(R Z7357 u98 98),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1808,Z5227,Z1808,Z1808⟩,⟨Z2401,(R Z6042 u77 77),Z2401,Z2401⟩⟩,⟨⟨Z262,Z3515,Z6898,Z262⟩,⟨(R u21 Z1164 21),Z4900,(R (R Z7578 u89 89) u98 98),(R u21 Z1164 21)⟩,⟨Z1989,Z5394,Z1989,Z1989⟩,⟨(R Z2626 u116 116),Z6226,(R Z2626 u116 116),(R Z2626 u116 116)⟩⟩,⟨⟨Z383,Z3719,Z7064,Z383⟩,⟨Z1394,Z4989,(R Z7723 u89 89),Z1394⟩,⟨Z2133,Z5620,Z2133,Z2133⟩,⟨Z2890,(R (R Z6493 u89 89) u98 98),Z2890,Z2890⟩⟩,⟨⟨Z563,Z4092,Z7223,Z563⟩,⟨(R u32 (R u29 Z1576 29) 32),Z5072,Z7829,(R u32 (R u29 Z1576 29) 32)⟩,⟨(R u48 Z2248 48),Z5801,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R Z3078 u52 52),(R (R Z6632 u52 52) u116 116),(R Z3078 u52 52),(R Z3078 u52 52)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3339,(R Z6784 u77 77),(R u1 Z103 1)⟩,⟨(R (R Z960 u17 17) u51 51),Z4751,(R (R Z7413 u77 77) u98 98),(R (R Z960 u17 17) u51 51)⟩,⟨(R (R Z1865 u98 98) u116 116),Z5254,(R (R Z1865 u98 98) u116 116),(R (R Z1865 u98 98) u116 116)⟩,⟨(R u112 Z2433 112),Z6106,(R u112 Z2433 112),(R u112 Z2433 112)⟩⟩,⟨⟨(R Z295 u66 66),Z3564,(R (R Z6936 u77 77) u98 98),(R Z295 u66 66)⟩,⟨(R u32 Z1203 32),Z4921,Z7601,(R u32 Z1203 32)⟩,⟨Z2017,Z5502,Z2017,Z2017⟩,⟨(R u50 Z2753 50),Z6280,(R u50 Z2753 50),(R u50 Z2753 50)⟩⟩,⟨⟨Z472,Z3825,(R (R (R Z7122 u52 52) u89 89) u116 116),Z472⟩,⟨(R u32 Z1420 32),Z5016,(R Z7747 u98 98),(R u32 Z1420 32)⟩,⟨Z2165,Z5644,Z2165,Z2165⟩,⟨Z2965,(R Z6523 u89 89),Z2965,Z2965⟩⟩,⟨⟨Z616,Z4216,(R (R (R Z7251 u52 52) u98 98) u116 116),Z616⟩,⟨(R u32 Z1629 32),Z5121,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2287 112),Z5842,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3145,(R (R Z6666 u52 52) u116 116),Z3145,Z3145⟩⟩⟩,⟨⟨⟨Z154,Z3417,(R (R (R Z6833 u52 52) u89 89) u116 116),Z154⟩,⟨Z995,Z4778,(R (R Z7444 u77 77) u98 98),Z995⟩,⟨Z1911,Z5296,Z1911,Z1911⟩,⟨(R u48 Z2471 48),(R (R Z6146 u52 52) u116 116),(R u48 Z2471 48),(R u48 Z2471 48)⟩⟩,⟨⟨Z328,Z3633,(R Z6994 u98 98),Z328⟩,⟨(R u96 Z1242 96),Z4938,(R (R Z7622 u52 52) u116 116),(R u96 Z1242 96)⟩,⟨(R u48 Z2039 48),Z5548,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2796,(R Z6317 u77 77),Z2796,Z2796⟩⟩,⟨⟨Z501,Z3864,(R (R Z7146 u52 52) u116 116),Z501⟩,⟨(R u29 (R u21 Z1471 21) 29),Z5034,(R (R Z7770 u52 52) u116 116),(R u29 (R u21 Z1471 21) 29)⟩,⟨Z2201,Z5683,Z2201,Z2201⟩,⟨(R Z2998 u114 114),(R Z6556 u98 98),(R Z2998 u114 114),(R Z2998 u114 114)⟩⟩,⟨⟨Z716,Z4436,Z7285,Z716⟩,⟨(R u96 Z1651 96),Z5156,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨Z2329,Z5883,Z2329,Z2329⟩,⟨Z3191,Z6712,Z3191,Z3191⟩⟩⟩,⟨⟨⟨Z184,Z3454,Z6862,Z184⟩,⟨(R u21 Z1103 21),Z4822,(R Z7469 u77 77),(R u21 Z1103 21)⟩,⟨Z1946,Z5356,Z1946,Z1946⟩,⟨(R u113 Z2511 113),(R Z6191 u89 89),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z351,Z3672,(R (R Z7024 u52 52) u116 116),Z351⟩,⟨(R u82 Z1351 82),Z4969,(R Z7704 u89 89),(R u82 Z1351 82)⟩,⟨(R u112 Z2076 112),Z5586,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2832,(R Z6406 u89 89),Z2832,Z2832⟩⟩,⟨⟨Z541,Z3976,Z7179,Z541⟩,⟨(R u32 Z1530 32),Z5055,Z7800,(R u32 Z1530 32)⟩,⟨Z2229,Z5769,Z2229,Z2229⟩,⟨Z3037,(R (R Z6606 u52 52) u116 116),Z3037,Z3037⟩⟩,⟨⟨Z748,Z4588,(R (R Z7326 u52 52) u116 116),Z748⟩,⟨(R u50 Z1729 50),Z5189,(R u50 Z1729 50),(R u50 Z1729 50)⟩,⟨(R u48 Z2359 48),Z6002,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3250,(R Z6737 u89 89),Z3250,Z3250⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3320,(R Z6769 u98 98),(R u1 Z40 1)⟩,⟨(R u82 Z920 82),Z4732,(R Z7361 u98 98),(R u82 Z920 82)⟩,⟨Z1812,Z5237,Z1812,Z1812⟩,⟨(R u48 Z2405 48),Z6066,(R u48 Z2405 48),(R u48 Z2405 48)⟩⟩,⟨⟨(R Z270 u5 5),Z3524,(R Z6907 u98 98),(R Z270 u5 5)⟩,⟨Z1181,Z4906,(R Z7584 u89 89),Z1181⟩,⟨Z1996,Z5403,Z1996,Z1996⟩,⟨(R u113 Z2718 113),(R Z6250 u89 89),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z392,Z3756,(R Z7075 u77 77),Z392⟩,⟨Z1404,Z4994,(R Z7727 u89 89),Z1404⟩,⟨Z2141,Z5625,Z2141,Z2141⟩,⟨(R u113 Z2924 113),(R Z6500 u89 89),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z588,Z4116,(R (R Z7238 u89 89) u98 98),Z588⟩,⟨(R u32 Z1580 32),Z5082,(R (R Z7834 u52 52) u116 116),(R u32 Z1580 32)⟩,⟨(R u48 Z2255 48),Z5816,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R Z3103 u116 116),Z6641,(R Z3103 u116 116),(R Z3103 u116 116)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3375,(R Z6790 u77 77),(R u65 Z117 65)⟩,⟨Z969,Z4760,(R Z7420 u77 77),Z969⟩,⟨(R Z1869 u116 116),Z5270,(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨(R u112 Z2437 112),(R Z6111 u77 77),(R u112 Z2437 112),(R u112 Z2437 112)⟩⟩,⟨⟨Z300,Z3575,(R Z6943 u77 77),Z300⟩,⟨(R u32 Z1212 32),Z4925,Z7608,(R u32 Z1212 32)⟩,⟨Z2021,Z5524,Z2021,Z2021⟩,⟨Z2770,Z6290,Z2770,Z2770⟩⟩,⟨⟨(R Z480 u9 9),Z3830,(R Z7126 u89 89),(R Z480 u9 9)⟩,⟨(R u32 Z1431 32),Z5020,(R Z7752 u98 98),(R u32 Z1431 32)⟩,⟨Z2178,Z5648,Z2178,Z2178⟩,⟨Z2978,(R Z6528 u89 89),Z2978,Z2978⟩⟩,⟨⟨(R u29 Z628 29),Z4232,(R (R Z7259 u52 52) u116 116),(R u29 Z628 29)⟩,⟨(R u32 Z1636 32),Z5128,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨Z2306,Z5849,Z2306,Z2306⟩,⟨(R Z3155 u93 93),Z6673,(R Z3155 u93 93),(R Z3155 u93 93)⟩⟩⟩,⟨⟨⟨Z159,Z3427,(R Z6837 u89 89),Z159⟩,⟨(R (R Z1015 u18 18) u52 52),Z4785,(R (R Z7449 u77 77) u98 98),(R (R Z1015 u18 18) u52 52)⟩,⟨Z1919,Z5304,Z1919,Z1919⟩,⟨(R u112 Z2475 112),Z6156,(R u112 Z2475 112),(R u112 Z2475 112)⟩⟩,⟨⟨Z334,Z3647,(R Z7000 u98 98),Z334⟩,⟨(R u29 Z1255 29),Z4943,(R (R Z7689 u89 89) u98 98),(R u29 Z1255 29)⟩,⟨(R u48 Z2047 48),Z5564,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R (R Z2810 u51 51) u53 53),(R (R (R Z6326 u52 52) u77 77) u116 116),(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩⟩,⟨⟨(R Z509 u66 66),Z3874,Z7155,(R Z509 u66 66)⟩,⟨(R u29 (R u21 Z1477 21) 29),Z5038,Z7781,(R u29 (R u21 Z1477 21) 29)⟩,⟨Z2207,Z5694,Z2207,Z2207⟩,⟨Z3009,(R Z6564 u98 98),Z3009,Z3009⟩⟩,⟨⟨(R Z721 u77 77),Z4480,(R Z7294 u77 77),(R Z721 u77 77)⟩,⟨(R u96 Z1655 96),Z5163,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨Z2338,Z5954,Z2338,Z2338⟩,⟨Z3206,(R Z6716 u77 77),Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R Z188 u66 66),Z3460,(R (R Z6870 u52 52) u116 116),(R Z188 u66 66)⟩,⟨(R u82 Z1134 82),Z4837,(R (R (R Z7475 u52 52) u77 77) u116 116),(R u82 Z1134 82)⟩,⟨Z1958,Z5362,Z1958,Z1958⟩,⟨(R u113 Z2516 113),(R Z6195 u98 98),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z356,Z3683,Z7036,Z356⟩,⟨Z1363,Z4973,(R Z7710 u89 89),Z1363⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z5592,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨Z2836,Z6417,Z2836,Z2836⟩⟩,⟨⟨Z545,Z4016,(R Z7189 u77 77),Z545⟩,⟨(R u32 Z1534 32),Z5059,(R (R Z7806 u52 52) u116 116),(R u32 Z1534 32)⟩,⟨Z2233,Z5775,Z2233,Z2233⟩,⟨Z3043,Z6611,Z3043,Z3043⟩⟩,⟨⟨Z769,Z4620,(R Z7344 u89 89),Z769⟩,⟨Z1765,Z5196,Z1765,Z1765⟩,⟨(R u48 Z2363 48),Z6012,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3255,Z6741,Z3255,Z3255⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u5 5) u9 9) u17 17) u33 33),Z3264,Z6746,(R (R (R (R (R u1 Z18 1) u5 5) u9 9) u17 17) u33 33)⟩,⟨(R Z774 u77 77),Z4648,(R Z7349 u89 89),(R Z774 u77 77)⟩,⟨(R (R Z1788 u33 33) u51 51),Z5205,(R (R Z1788 u33 33) u51 51),(R (R Z1788 u33 33) u51 51)⟩,⟨(R u112 Z2378 112),Z6029,(R u112 Z2378 112),(R u112 Z2378 112)⟩⟩,⟨⟨(R u65 Z221 65),Z3503,Z6875,(R u65 Z221 65)⟩,⟨Z1141,Z4861,(R Z7480 u77 77),Z1141⟩,⟨(R Z1971 u98 98),Z5377,(R Z1971 u98 98),(R Z1971 u98 98)⟩,⟨(R u50 (R u49 Z2530 49) 50),Z6206,(R u50 (R u49 Z2530 49) 50),(R u50 (R u49 Z2530 49) 50)⟩⟩,⟨⟨Z374,Z3701,(R Z7053 u77 77),Z374⟩,⟨Z1376,Z4979,(R Z7716 u89 89),Z1376⟩,⟨Z2113,Z5611,Z2113,Z2113⟩,⟨(R Z2865 u52 52),(R (R Z6428 u52 52) u116 116),(R Z2865 u52 52),(R Z2865 u52 52)⟩⟩,⟨⟨Z551,Z4048,(R Z7197 u77 77),Z551⟩,⟨(R u96 Z1559 96),Z5065,(R (R Z7820 u52 52) u116 116),(R u96 Z1559 96)⟩,⟨Z2238,Z5782,Z2238,Z2238⟩,⟨Z3048,Z6619,Z3048,Z3048⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3326,Z6774,(R u1 Z90 1)⟩,⟨(R (R u82 (R (R Z934 u66 66) u81 81) 82) u114 114),Z4739,(R (R Z7383 u52 52) u116 116),(R (R u82 (R (R Z934 u66 66) u81 81) 82) u114 114)⟩,⟨Z1818,Z5242,Z1818,Z1818⟩,⟨(R u48 Z2410 48),Z6084,(R u48 Z2410 48),(R u48 Z2410 48)⟩⟩,⟨⟨Z282,Z3533,Z6916,Z282⟩,⟨Z1194,Z4912,(R Z7593 u98 98),Z1194⟩,⟨Z2007,Z5413,Z2007,Z2007⟩,⟨(R u50 Z2745 50),Z6260,(R u50 Z2745 50),(R u50 Z2745 50)⟩⟩,⟨⟨(R u65 Z434 65),Z3762,Z7099,(R u65 Z434 65)⟩,⟨(R Z1409 u89 89),Z4999,(R (R (R Z7735 u52 52) u98 98) u116 116),(R Z1409 u89 89)⟩,⟨Z2155,Z5635,Z2155,Z2155⟩,⟨(R Z2942 u89 89),(R Z6507 u89 89),(R Z2942 u89 89),(R Z2942 u89 89)⟩⟩,⟨⟨Z595,Z4164,(R Z7243 u89 89),Z595⟩,⟨(R u96 Z1605 96),Z5101,(R (R Z7839 u52 52) u116 116),(R u96 Z1605 96)⟩,⟨(R u112 Z2274 112),Z5830,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R u29 Z3115 29),(R (R Z6654 u52 52) u116 116),(R u29 Z3115 29),(R u29 Z3115 29)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3390,Z6814,(R u65 Z128 65)⟩,⟨Z980,Z4769,(R (R Z7437 u77 77) u89 89),Z980⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),Z5275,(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨(R u48 Z2462 48),(R Z6126 u89 89),(R u48 Z2462 48),(R u48 Z2462 48)⟩⟩,⟨⟨Z310,Z3615,(R (R Z6982 u89 89) u98 98),Z310⟩,⟨(R u32 Z1221 32),Z4931,Z7615,(R u32 Z1221 32)⟩,⟨Z2026,Z5531,Z2026,Z2026⟩,⟨(R Z2781 u114 114),(R (R Z6309 u77 77) u98 98),(R Z2781 u114 114),(R Z2781 u114 114)⟩⟩,⟨⟨Z488,Z3857,(R (R (R Z7131 u52 52) u98 98) u116 116),Z488⟩,⟨(R u96 Z1446 96),Z5027,(R (R (R Z7757 u52 52) u98 98) u116 116),(R u96 Z1446 96)⟩,⟨(R Z2186 u98 98),Z5666,(R Z2186 u98 98),(R Z2186 u98 98)⟩,⟨Z2988,(R Z6540 u98 98),Z2988,Z2988⟩⟩,⟨⟨Z692,Z4384,Z7273,Z692⟩,⟨(R u96 Z1644 96),Z5137,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2314,Z5859,Z2314,Z2314⟩,⟨Z3179,Z6686,Z3179,Z3179⟩⟩⟩,⟨⟨⟨Z165,Z3436,(R Z6844 u98 98),Z165⟩,⟨Z1023,Z4797,(R Z7454 u77 77),Z1023⟩,⟨Z1929,Z5330,Z1929,Z1929⟩,⟨(R u112 Z2480 112),Z6168,(R u112 Z2480 112),(R u112 Z2480 112)⟩⟩,⟨⟨Z342,Z3660,Z7011,Z342⟩,⟨(R Z1328 u18 18),Z4948,(R (R Z7694 u89 89) u98 98),(R Z1328 u18 18)⟩,⟨(R u112 Z2064 112),Z5571,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2822,(R Z6336 u77 77),Z2822,Z2822⟩⟩,⟨⟨Z519,Z3879,(R (R Z7161 u52 52) u116 116),Z519⟩,⟨(R u29 (R u21 Z1486 21) 29),Z5044,Z7788,(R u29 (R u21 Z1486 21) 29)⟩,⟨Z2218,Z5707,Z2218,Z2218⟩,⟨Z3028,(R (R Z6580 u52 52) u116 116),Z3028,Z3028⟩⟩,⟨⟨Z741,Z4512,(R Z7303 u77 77),Z741⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5176,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2346 u77 77),Z5966,(R Z2346 u77 77),(R Z2346 u77 77)⟩,⟨Z3222,(R (R Z6725 u52 52) u116 116),Z3222,Z3222⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u48 (R u32 Z3284 32) 48),(R Z6754 u98 98),(R u65 Z28 65)⟩,⟨(R u48 (R u32 Z793 32) 48),Z4672,(R Z7353 u98 98),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1797,Z5221,Z1797,Z1797⟩,⟨(R u112 Z2388 112),Z6036,(R u112 Z2388 112),(R u112 Z2388 112)⟩⟩,⟨⟨Z247,Z3510,Z6884,Z247⟩,⟨(R u21 Z1160 21),Z4877,(R Z7486 u77 77),(R u21 Z1160 21)⟩,⟨(R Z1975 u98 98),Z5381,(R Z1975 u98 98),(R Z1975 u98 98)⟩,⟨(R u113 Z2615 113),Z6220,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z379,Z3708,Z7059,Z379⟩,⟨Z1381,Z4984,(R (R (R Z7720 u52 52) u89 89) u116 116),Z1381⟩,⟨Z2122,Z5616,Z2122,Z2122⟩,⟨Z2876,Z6436,Z2876,Z2876⟩⟩,⟨⟨Z560,Z4064,(R Z7217 u98 98),Z560⟩,⟨(R u32 (R u29 Z1573 29) 32),Z5069,Z7824,(R u32 (R u29 Z1573 29) 32)⟩,⟨Z2242,Z5788,Z2242,Z2242⟩,⟨Z3052,(R (R Z6629 u52 52) u116 116),Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3333,(R Z6780 u77 77),(R u1 Z100 1)⟩,⟨(R Z957 u17 17),Z4745,Z7388,(R Z957 u17 17)⟩,⟨(R Z1844 u52 52),Z5250,(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R u112 Z2430 112),Z6098,(R u112 Z2430 112),(R u112 Z2430 112)⟩⟩,⟨⟨Z289,Z3559,Z6931,Z289⟩,⟨(R Z1198 u85 85),Z4916,Z7597,(R Z1198 u85 85)⟩,⟨Z2014,Z5453,Z2014,Z2014⟩,⟨Z2749,(R (R Z6270 u52 52) u116 116),Z2749,Z2749⟩⟩,⟨⟨Z459,Z3821,(R Z7119 u89 89),Z459⟩,⟨Z1413,Z5013,(R (R (R Z7742 u52 52) u98 98) u116 116),Z1413⟩,⟨Z2159,Z5640,Z2159,Z2159⟩,⟨Z2959,(R Z6516 u89 89),Z2959,Z2959⟩⟩,⟨⟨Z612,Z4188,(R Z7247 u89 89),Z612⟩,⟨(R Z1624 u93 93),Z5117,(R Z1624 u93 93),(R Z1624 u93 93)⟩,⟨(R u112 Z2281 112),Z5837,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3137,(R (R Z6660 u52 52) u116 116),Z3137,Z3137⟩⟩⟩,⟨⟨⟨Z141,Z3395,(R (R Z6829 u89 89) u98 98),Z141⟩,⟨(R Z986 u81 81),Z4775,(R (R Z7441 u77 77) u89 89),(R Z986 u81 81)⟩,⟨Z1901,Z5287,Z1901,Z1901⟩,⟨(R u48 Z2466 48),Z6138,(R u48 Z2466 48),(R u48 Z2466 48)⟩⟩,⟨⟨(R Z322 u5 5),Z3619,(R (R (R Z6986 u52 52) u89 89) u116 116),(R Z322 u5 5)⟩,⟨(R u96 Z1236 96),Z4935,(R (R Z7619 u52 52) u116 116),(R u96 Z1236 96)⟩,⟨(R u48 Z2032 48),Z5545,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R Z2786 u114 114),(R Z6313 u77 77),(R Z2786 u114 114),(R Z2786 u114 114)⟩⟩,⟨⟨Z495,Z3861,(R (R Z7139 u52 52) u116 116),Z495⟩,⟨(R u96 Z1456 96),Z5031,(R Z7765 u98 98),(R u96 Z1456 96)⟩,⟨Z2191,Z5678,Z2191,Z2191⟩,⟨Z2995,(R (R (R Z6546 u52 52) u98 98) u116 116),Z2995,Z2995⟩⟩,⟨⟨Z697,Z4400,(R (R Z7281 u52 52) u116 116),Z697⟩,⟨(R u96 Z1648 96),Z5151,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨Z2319,Z5870,Z2319,Z2319⟩,⟨Z3184,Z6700,Z3184,Z3184⟩⟩⟩,⟨⟨⟨Z175,Z3446,Z6851,Z175⟩,⟨(R u29 (R u21 Z1044 21) 29),Z4816,(R Z7460 u77 77),(R u29 (R u21 Z1044 21) 29)⟩,⟨Z1942,Z5346,Z1942,Z1942⟩,⟨(R u112 Z2484 112),Z6182,(R u112 Z2484 112),(R u112 Z2484 112)⟩⟩,⟨⟨Z348,Z3666,Z7019,Z348⟩,⟨(R u82 Z1347 82),Z4956,(R Z7698 u89 89),(R u82 Z1347 82)⟩,⟨(R u112 Z2071 112),Z5582,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2829,(R Z6344 u77 77),Z2829,Z2829⟩⟩,⟨⟨(R Z536 u9 9),Z3883,(R Z7173 u77 77),(R Z536 u9 9)⟩,⟨(R u32 (R u29 Z1521 29) 32),Z5050,Z7796,(R u32 (R u29 Z1521 29) 32)⟩,⟨Z2226,Z5764,Z2226,Z2226⟩,⟨Z3032,Z6594,Z3032,Z3032⟩⟩,⟨⟨Z745,Z4568,(R Z7322 u98 98),Z745⟩,⟨Z1725,Z5184,Z1725,Z1725⟩,⟨(R u48 Z2350 48),(R Z5990 u98 98),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3236,Z6732,Z3236,Z3236⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R u112 (R u96 Z3310 96) 112),(R Z6764 u77 77),(R u1 Z36 1)⟩,⟨(R u112 (R u96 Z819 96) 112),Z4704,(R Z7358 u98 98),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1809,Z5230,Z1809,Z1809⟩,⟨(R u48 Z2402 48),(R Z6044 u77 77),(R u48 Z2402 48),(R u48 Z2402 48)⟩⟩,⟨⟨Z263,Z3519,Z6901,Z263⟩,⟨Z1167,Z4903,(R Z7579 u89 89),Z1167⟩,⟨Z1990,Z5395,Z1990,Z1990⟩,⟨(R u113 Z2708 113),Z6230,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z385,Z3733,(R Z7069 u77 77),Z385⟩,⟨Z1395,Z4990,(R Z7724 u89 89),Z1395⟩,⟨Z2134,Z5622,Z2134,Z2134⟩,⟨(R Z2891 u116 116),(R (R Z6494 u89 89) u98 98),(R Z2891 u116 116),(R Z2891 u116 116)⟩⟩,⟨⟨Z564,Z4096,Z7224,Z564⟩,⟨(R u32 Z1577 32),Z5078,Z7830,(R u32 Z1577 32)⟩,⟨(R u48 Z2249 48),Z5805,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3081,Z6633,Z3081,Z3081⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3341,(R Z6786 u77 77),(R u1 Z104 1)⟩,⟨(R (R Z962 u17 17) u51 51),Z4752,(R Z7415 u77 77),(R (R Z962 u17 17) u51 51)⟩,⟨(R Z1866 u98 98),Z5257,(R Z1866 u98 98),(R Z1866 u98 98)⟩,⟨(R u112 Z2434 112),Z6108,(R u112 Z2434 112),(R u112 Z2434 112)⟩⟩,⟨⟨(R Z296 u66 66),Z3566,(R (R (R Z6940 u52 52) u77 77) u116 116),(R Z296 u66 66)⟩,⟨(R u32 Z1206 32),Z4922,Z7603,(R u32 Z1206 32)⟩,⟨Z2018,Z5505,Z2018,Z2018⟩,⟨Z2754,Z6284,Z2754,Z2754⟩⟩,⟨⟨Z473,Z3827,(R Z7123 u89 89),Z473⟩,⟨(R u32 Z1425 32),Z5017,(R (R (R Z7748 u52 52) u98 98) u116 116),(R u32 Z1425 32)⟩,⟨Z2166,Z5645,Z2166,Z2166⟩,⟨Z2973,(R Z6524 u89 89),Z2973,Z2973⟩⟩,⟨⟨Z617,Z4220,(R Z7253 u98 98),Z617⟩,⟨(R u32 Z1630 32),Z5122,(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨Z2295,Z5844,Z2295,Z2295⟩,⟨Z3152,(R (R Z6668 u52 52) u116 116),Z3152,Z3152⟩⟩⟩,⟨⟨⟨Z155,Z3418,(R Z6834 u89 89),Z155⟩,⟨Z997,Z4779,(R (R Z7445 u77 77) u98 98),Z997⟩,⟨Z1912,Z5298,Z1912,Z1912⟩,⟨(R u112 Z2472 112),(R (R Z6148 u52 52) u116 116),(R u112 Z2472 112),(R u112 Z2472 112)⟩⟩,⟨⟨Z329,Z3641,(R (R (R Z6995 u52 52) u98 98) u116 116),Z329⟩,⟨(R u96 Z1244 96),Z4939,Z7623,(R u96 Z1244 96)⟩,⟨(R u48 Z2041 48),Z5550,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2797,(R Z6321 u77 77),Z2797,Z2797⟩⟩,⟨⟨Z504,Z3866,Z7151,Z504⟩,⟨(R u29 Z1472 29),Z5035,Z7775,(R u29 Z1472 29)⟩,⟨Z2203,Z5690,Z2203,Z2203⟩,⟨Z2999,(R Z6557 u98 98),Z2999,Z2999⟩⟩,⟨⟨(R Z718 u77 77),Z4452,Z7286,(R Z718 u77 77)⟩,⟨(R u96 Z1652 96),Z5158,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨Z2332,Z5887,Z2332,Z2332⟩,⟨Z3193,Z6713,Z3193,Z3193⟩⟩⟩,⟨⟨⟨Z185,Z3455,(R (R Z6863 u52 52) u116 116),Z185⟩,⟨(R u21 Z1105 21),Z4825,(R Z7471 u77 77),(R u21 Z1105 21)⟩,⟨Z1950,Z5357,Z1950,Z1950⟩,⟨(R u113 Z2512 113),(R Z6192 u89 89),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z352,Z3675,(R (R Z7025 u52 52) u116 116),Z352⟩,⟨(R u82 Z1353 82),Z4970,(R Z7705 u89 89),(R u82 Z1353 82)⟩,⟨Z2079,Z5588,Z2079,Z2079⟩,⟨Z2833,(R Z6408 u89 89),Z2833,Z2833⟩⟩,⟨⟨Z542,Z3980,Z7181,Z542⟩,⟨(R u32 Z1531 32),Z5056,(R (R Z7803 u52 52) u116 116),(R u32 Z1531 32)⟩,⟨Z2230,Z5770,Z2230,Z2230⟩,⟨Z3038,(R (R Z6608 u52 52) u116 116),Z3038,Z3038⟩⟩,⟨⟨Z749,Z4596,Z7330,Z749⟩,⟨(R u50 Z1731 50),Z5191,(R u50 Z1731 50),(R u50 Z1731 50)⟩,⟨(R u48 Z2360 48),(R (R Z6006 u52 52) u116 116),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3251,(R Z6738 u98 98),Z3251,Z3251⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3321,Z6770,(R u1 Z42 1)⟩,⟨(R u82 (R (R Z930 u66 66) u81 81) 82),Z4733,(R (R Z7371 u52 52) u116 116),(R u82 (R (R Z930 u66 66) u81 81) 82)⟩,⟨Z1813,Z5238,Z1813,Z1813⟩,⟨(R u48 Z2406 48),Z6074,(R u48 Z2406 48),(R u48 Z2406 48)⟩⟩,⟨⟨Z275,Z3525,Z6909,Z275⟩,⟨Z1184,Z4907,(R Z7587 u89 89),Z1184⟩,⟨Z2001,Z5404,Z2001,Z2001⟩,⟨(R u113 Z2719 113),(R Z6252 u89 89),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z401,Z3758,(R (R (R Z7076 u52 52) u77 77) u116 116),Z401⟩,⟨Z1405,Z4995,(R Z7728 u89 89),Z1405⟩,⟨Z2144,Z5629,Z2144,Z2144⟩,⟨(R u113 Z2927 113),(R Z6501 u89 89),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z590,Z4120,(R Z7239 u89 89),Z590⟩,⟨(R u32 Z1581 32),Z5086,(R (R Z7835 u52 52) u116 116),(R u32 Z1581 32)⟩,⟨(R u48 Z2259 48),Z5818,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R Z3104 u116 116),Z6642,(R Z3104 u116 116),(R Z3104 u116 116)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3380,(R Z6792 u77 77),(R u65 Z118 65)⟩,⟨Z970,Z4761,(R Z7421 u77 77),Z970⟩,⟨(R (R Z1870 u98 98) u116 116),Z5271,(R (R Z1870 u98 98) u116 116),(R (R Z1870 u98 98) u116 116)⟩,⟨(R u48 Z2457 48),(R Z6112 u77 77),(R u48 Z2457 48),(R u48 Z2457 48)⟩⟩,⟨⟨Z305,Z3579,(R Z6945 u77 77),Z305⟩,⟨(R u32 Z1215 32),Z4927,Z7611,(R u32 Z1215 32)⟩,⟨Z2022,Z5526,Z2022,Z2022⟩,⟨Z2774,(R Z6298 u77 77),Z2774,Z2774⟩⟩,⟨⟨(R Z481 u9 9),Z3831,(R Z7127 u89 89),(R Z481 u9 9)⟩,⟨(R u32 Z1432 32),Z5021,(R Z7753 u98 98),(R u32 Z1432 32)⟩,⟨Z2181,Z5649,Z2181,Z2181⟩,⟨Z2979,(R Z6530 u89 89),Z2979,Z2979⟩⟩,⟨⟨(R u29 Z634 29),Z4236,(R (R Z7266 u52 52) u116 116),(R u29 Z634 29)⟩,⟨(R u32 Z1637 32),Z5129,(R u32 Z1637 32),(R u32 Z1637 32)⟩,⟨Z2308,Z5850,Z2308,Z2308⟩,⟨(R Z3156 u93 93),Z6675,(R Z3156 u93 93),(R Z3156 u93 93)⟩⟩⟩,⟨⟨⟨Z160,Z3430,(R Z6838 u89 89),Z160⟩,⟨(R u82 Z1016 82),Z4787,(R (R Z7450 u77 77) u98 98),(R u82 Z1016 82)⟩,⟨Z1920,Z5305,Z1920,Z1920⟩,⟨(R u112 Z2476 112),Z6158,(R u112 Z2476 112),(R u112 Z2476 112)⟩⟩,⟨⟨Z335,Z3649,(R (R Z7003 u52 52) u116 116),Z335⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z4944,(R (R Z7690 u89 89) u98 98),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨(R u48 Z2048 48),Z5565,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R (R Z2813 u51 51) u53 53),(R (R (R Z6328 u52 52) u77 77) u116 116),(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩⟩,⟨⟨(R Z510 u66 66),Z3875,Z7157,(R Z510 u66 66)⟩,⟨(R u29 (R u21 Z1481 21) 29),Z5040,(R (R Z7782 u52 52) u116 116),(R u29 (R u21 Z1481 21) 29)⟩,⟨Z2208,Z5697,Z2208,Z2208⟩,⟨Z3018,(R Z6565 u98 98),Z3018,Z3018⟩⟩,⟨⟨Z723,Z4484,(R (R Z7296 u77 77) u89 89),Z723⟩,⟨(R u96 Z1656 96),Z5164,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨Z2342,Z5956,Z2342,Z2342⟩,⟨Z3207,Z6718,Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R Z189 u66 66),Z3462,(R (R Z6871 u52 52) u116 116),(R Z189 u66 66)⟩,⟨Z1137,Z4843,(R (R (R Z7476 u52 52) u77 77) u116 116),Z1137⟩,⟨Z1959,Z5373,Z1959,Z1959⟩,⟨(R u113 Z2518 113),(R Z6196 u98 98),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z357,Z3684,(R Z7042 u89 89),Z357⟩,⟨Z1368,Z4974,(R (R (R Z7712 u52 52) u89 89) u116 116),Z1368⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z5595,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨Z2837,Z6418,Z2837,Z2837⟩⟩,⟨⟨Z546,Z4020,(R (R Z7191 u77 77) u89 89),Z546⟩,⟨(R u32 Z1535 32),Z5060,(R (R Z7807 u52 52) u116 116),(R u32 Z1535 32)⟩,⟨Z2234,Z5776,Z2234,Z2234⟩,⟨Z3044,Z6612,Z3044,Z3044⟩⟩,⟨⟨Z770,Z4628,(R Z7345 u89 89),Z770⟩,⟨Z1770,Z5198,Z1770,Z1770⟩,⟨(R u48 Z2364 48),Z6016,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3258,(R (R Z6742 u52 52) u116 116),Z3258,Z3258⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),(R u48 (R u32 Z3274 32) 48),Z6747,(R u65 Z24 65)⟩,⟨Z775,Z4656,(R Z7350 u89 89),Z775⟩,⟨(R (R Z1789 u33 33) u51 51),Z5212,(R (R Z1789 u33 33) u51 51),(R (R Z1789 u33 33) u51 51)⟩,⟨(R u112 Z2385 112),Z6030,(R u112 Z2385 112),(R u112 Z2385 112)⟩⟩,⟨⟨(R u65 Z227 65),Z3505,Z6876,(R u65 Z227 65)⟩,⟨(R Z1145 u85 85),Z4862,(R Z7482 u77 77),(R Z1145 u85 85)⟩,⟨(R Z1972 u98 98),Z5378,(R Z1972 u98 98),(R Z1972 u98 98)⟩,⟨(R u113 Z2612 113),Z6208,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z375,Z3703,Z7055,Z375⟩,⟨Z1377,Z4981,(R Z7717 u89 89),Z1377⟩,⟨Z2115,Z5612,Z2115,Z2115⟩,⟨(R Z2866 u52 52),Z6432,(R Z2866 u52 52),(R Z2866 u52 52)⟩⟩,⟨⟨Z554,Z4052,(R Z7200 u77 77),Z554⟩,⟨(R u96 Z1560 96),Z5066,(R (R Z7821 u52 52) u116 116),(R u96 Z1560 96)⟩,⟨Z2239,Z5784,Z2239,Z2239⟩,⟨Z3049,Z6622,Z3049,Z3049⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3327,Z6776,(R u1 Z91 1)⟩,⟨Z936,Z4741,(R (R Z7384 u52 52) u116 116),Z936⟩,⟨Z1822,Z5244,Z1822,Z1822⟩,⟨(R u48 Z2411 48),Z6086,(R u48 Z2411 48),(R u48 Z2411 48)⟩⟩,⟨⟨Z283,Z3536,(R Z6917 u77 77),Z283⟩,⟨(R Z1195 u85 85),Z4913,(R Z7594 u98 98),(R Z1195 u85 85)⟩,⟨Z2009,Z5414,Z2009,Z2009⟩,⟨(R u50 Z2746 50),Z6262,(R u50 Z2746 50),(R u50 Z2746 50)⟩⟩,⟨⟨(R u65 Z441 65),Z3763,Z7100,(R u65 Z441 65)⟩,⟨(R Z1410 u89 89),Z5000,(R Z7737 u98 98),(R Z1410 u89 89)⟩,⟨Z2156,Z5636,Z2156,Z2156⟩,⟨Z2946,(R Z6508 u89 89),Z2946,Z2946⟩⟩,⟨⟨Z599,Z4168,(R Z7244 u89 89),Z599⟩,⟨(R u96 Z1606 96),Z5107,(R (R Z7840 u52 52) u116 116),(R u96 Z1606 96)⟩,⟨(R u112 Z2275 112),Z5831,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R u29 Z3121 29),(R (R Z6656 u52 52) u116 116),(R u29 Z3121 29),(R u29 Z3121 29)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3392,Z6815,(R u65 Z129 65)⟩,⟨(R Z983 u81 81),Z4770,(R (R (R (R Z7438 u52 52) u77 77) u89 89) u116 116),(R Z983 u81 81)⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),Z5279,(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨(R u48 Z2463 48),(R Z6128 u89 89),(R u48 Z2463 48),(R u48 Z2463 48)⟩⟩,⟨⟨Z317,Z3616,(R Z6983 u89 89),Z317⟩,⟨(R u96 Z1229 96),Z4932,Z7616,(R u96 Z1229 96)⟩,⟨Z2027,Z5542,Z2027,Z2027⟩,⟨(R Z2782 u114 114),(R (R Z6310 u77 77) u98 98),(R Z2782 u114 114),(R Z2782 u114 114)⟩⟩,⟨⟨Z489,Z3858,(R Z7133 u98 98),Z489⟩,⟨(R u96 Z1450 96),Z5028,(R (R (R Z7758 u52 52) u98 98) u116 116),(R u96 Z1450 96)⟩,⟨(R Z2187 u98 98),Z5667,(R Z2187 u98 98),(R Z2187 u98 98)⟩,⟨Z2991,(R Z6541 u98 98),Z2991,Z2991⟩⟩,⟨⟨Z693,Z4388,Z7277,Z693⟩,⟨(R u96 Z1645 96),Z5148,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨Z2315,Z5862,Z2315,Z2315⟩,⟨Z3180,Z6688,Z3180,Z3180⟩⟩⟩,⟨⟨⟨Z172,Z3437,(R Z6846 u98 98),Z172⟩,⟨(R u82 Z1027 82),Z4798,(R (R (R Z7455 u52 52) u77 77) u116 116),(R u82 Z1027 82)⟩,⟨Z1930,Z5340,Z1930,Z1930⟩,⟨(R u112 Z2481 112),Z6170,(R u112 Z2481 112),(R u112 Z2481 112)⟩⟩,⟨⟨Z344,Z3661,Z7013,Z344⟩,⟨(R Z1329 u18 18),Z4949,(R (R Z7695 u89 89) u98 98),(R Z1329 u18 18)⟩,⟨(R u112 Z2065 112),Z5574,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2823,(R Z6338 u77 77),Z2823,Z2823⟩⟩,⟨⟨Z522,Z3880,(R (R Z7162 u52 52) u116 116),Z522⟩,⟨(R u29 Z1489 29),Z5045,Z7789,(R u29 Z1489 29)⟩,⟨Z2219,Z5759,Z2219,Z2219⟩,⟨Z3029,Z6584,Z3029,Z3029⟩⟩,⟨⟨Z742,Z4556,(R Z7304 u77 77),Z742⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5177,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2347 u77 77),(R Z5970 u77 77),(R Z2347 u77 77),(R Z2347 u77 77)⟩,⟨Z3233,Z6728,Z3233,Z3233⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R u112 (R u96 Z3300 96) 112),Z6757,(R u65 Z30 65)⟩,⟨(R u48 (R u32 Z796 32) 48),Z4676,(R Z7355 u98 98),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1798,Z5223,Z1798,Z1798⟩,⟨(R u112 Z2389 112),Z6038,(R u112 Z2389 112),(R u112 Z2389 112)⟩⟩,⟨⟨Z258,Z3512,(R Z6890 u89 89),Z258⟩,⟨(R u21 Z1161 21),Z4884,(R Z7487 u77 77),(R u21 Z1161 21)⟩,⟨(R Z1976 u98 98),Z5391,(R Z1976 u98 98),(R Z1976 u98 98)⟩,⟨(R u113 Z2616 113),Z6221,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z380,Z3710,(R (R Z7062 u52 52) u116 116),Z380⟩,⟨Z1383,Z4985,(R (R (R Z7721 u52 52) u89 89) u116 116),Z1383⟩,⟨Z2130,Z5618,Z2130,Z2130⟩,⟨(R Z2887 u116 116),Z6444,(R Z2887 u116 116),(R Z2887 u116 116)⟩⟩,⟨⟨Z561,Z4068,Z7220,Z561⟩,⟨(R u32 (R u29 Z1574 29) 32),Z5070,Z7825,(R u32 (R u29 Z1574 29) 32)⟩,⟨(R u48 Z2243 48),Z5797,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3075,(R (R Z6630 u52 52) u116 116),Z3075,Z3075⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3335,(R (R Z6782 u77 77) u89 89),(R u1 Z101 1)⟩,⟨(R (R Z958 u17 17) u51 51),Z4749,Z7393,(R (R Z958 u17 17) u51 51)⟩,⟨Z1851,Z5252,Z1851,Z1851⟩,⟨(R u112 Z2431 112),Z6100,(R u112 Z2431 112),(R u112 Z2431 112)⟩⟩,⟨⟨Z293,Z3560,(R Z6933 u77 77),Z293⟩,⟨Z1199,Z4919,Z7598,Z1199⟩,⟨Z2015,Z5464,Z2015,Z2015⟩,⟨Z2750,(R (R Z6272 u52 52) u116 116),Z2750,Z2750⟩⟩,⟨⟨Z470,Z3823,(R Z7120 u89 89),Z470⟩,⟨(R u32 Z1414 32),Z5014,(R Z7745 u98 98),(R u32 Z1414 32)⟩,⟨Z2161,Z5641,Z2161,Z2161⟩,⟨(R u50 Z2960 50),(R Z6518 u89 89),(R u50 Z2960 50),(R u50 Z2960 50)⟩⟩,⟨⟨Z613,Z4196,(R Z7249 u98 98),Z613⟩,⟨(R u32 Z1627 32),Z5118,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u112 Z2285 112),Z5838,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3139,(R (R Z6662 u52 52) u116 116),Z3139,Z3139⟩⟩⟩,⟨⟨⟨Z152,Z3397,(R Z6830 u89 89),Z152⟩,⟨(R Z988 u81 81),Z4776,(R (R Z7442 u77 77) u89 89),(R Z988 u81 81)⟩,⟨Z1906,Z5292,Z1906,Z1906⟩,⟨(R u48 Z2467 48),Z6142,(R u48 Z2467 48),(R u48 Z2467 48)⟩⟩,⟨⟨(R Z323 u5 5),Z3620,(R Z6988 u89 89),(R Z323 u5 5)⟩,⟨(R u96 Z1238 96),Z4936,(R (R Z7620 u52 52) u116 116),(R u96 Z1238 96)⟩,⟨(R u48 Z2035 48),Z5546,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2787,(R Z6314 u77 77),Z2787,Z2787⟩⟩,⟨⟨Z497,Z3862,Z7140,Z497⟩,⟨(R u96 Z1457 96),Z5032,(R Z7766 u98 98),(R u96 Z1457 96)⟩,⟨Z2193,Z5679,Z2193,Z2193⟩,⟨(R Z2996 u114 114),(R (R (R Z6548 u52 52) u98 98) u116 116),(R Z2996 u114 114),(R Z2996 u114 114)⟩⟩,⟨⟨Z714,Z4404,(R (R Z7282 u52 52) u116 116),Z714⟩,⟨(R u96 Z1649 96),Z5153,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2326,Z5871,Z2326,Z2326⟩,⟨Z3189,Z6702,Z3189,Z3189⟩⟩⟩,⟨⟨⟨Z176,Z3451,Z6852,Z176⟩,⟨(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53),Z4818,(R (R (R Z7462 u52 52) u77 77) u116 116),(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53)⟩,⟨Z1943,Z5353,Z1943,Z1943⟩,⟨(R u112 Z2485 112),Z6184,(R u112 Z2485 112),(R u112 Z2485 112)⟩⟩,⟨⟨Z349,Z3668,(R (R Z7022 u52 52) u116 116),Z349⟩,⟨(R u82 Z1348 82),Z4966,(R (R (R Z7699 u52 52) u89 89) u116 116),(R u82 Z1348 82)⟩,⟨(R u112 Z2073 112),Z5583,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2830,(R Z6346 u77 77),Z2830,Z2830⟩⟩,⟨⟨(R Z538 u9 9),Z3885,(R Z7177 u89 89),(R Z538 u9 9)⟩,⟨(R u32 (R u29 Z1522 29) 32),Z5052,(R (R Z7797 u52 52) u116 116),(R u32 (R u29 Z1522 29) 32)⟩,⟨Z2227,Z5767,Z2227,Z2227⟩,⟨Z3033,Z6601,Z3033,Z3033⟩⟩,⟨⟨Z746,Z4572,Z7323,Z746⟩,⟨(R u50 Z1726 50),Z5185,(R u50 Z1726 50),(R u50 Z1726 50)⟩,⟨(R u48 Z2351 48),Z5994,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3248,(R Z6733 u77 77),Z3248,Z3248⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3317,Z6766,(R u1 Z37 1)⟩,⟨(R u112 (R u96 Z822 96) 112),Z4708,(R Z7359 u98 98),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1810,Z5231,Z1810,Z1810⟩,⟨(R u48 Z2403 48),Z6050,(R u48 Z2403 48),(R u48 Z2403 48)⟩⟩,⟨⟨Z267,Z3521,(R Z6902 u77 77),Z267⟩,⟨Z1173,Z4904,(R Z7580 u89 89),Z1173⟩,⟨Z1993,Z5397,Z1993,Z1993⟩,⟨(R u113 Z2712 113),Z6242,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z386,Z3735,(R (R Z7071 u77 77) u89 89),Z386⟩,⟨Z1396,Z4992,(R Z7725 u89 89),Z1396⟩,⟨Z2135,Z5623,Z2135,Z2135⟩,⟨(R Z2892 u116 116),(R Z6497 u89 89),(R Z2892 u116 116),(R Z2892 u116 116)⟩⟩,⟨⟨Z565,Z4100,Z7225,Z565⟩,⟨(R u32 Z1578 32),Z5080,Z7832,(R u32 Z1578 32)⟩,⟨(R u48 Z2253 48),Z5809,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨(R Z3100 u116 116),Z6636,(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3351,(R (R (R Z6787 u52 52) u77 77) u116 116),(R u65 Z115 65)⟩,⟨Z967,Z4754,(R Z7416 u77 77),Z967⟩,⟨(R (R Z1867 u98 98) u116 116),Z5268,(R (R Z1867 u98 98) u116 116),(R (R Z1867 u98 98) u116 116)⟩,⟨(R u112 Z2435 112),(R Z6109 u77 77),(R u112 Z2435 112),(R u112 Z2435 112)⟩⟩,⟨⟨(R Z298 u66 66),Z3569,(R Z6941 u77 77),(R Z298 u66 66)⟩,⟨(R u32 Z1209 32),Z4923,Z7605,(R u32 Z1209 32)⟩,⟨Z2019,Z5508,Z2019,Z2019⟩,⟨Z2762,Z6286,Z2762,Z2762⟩⟩,⟨⟨Z475,Z3828,(R Z7124 u89 89),Z475⟩,⟨(R u32 Z1426 32),Z5018,(R Z7749 u98 98),(R u32 Z1426 32)⟩,⟨Z2168,Z5646,Z2168,Z2168⟩,⟨Z2975,(R Z6526 u89 89),Z2975,Z2975⟩⟩,⟨⟨(R u29 Z621 29),Z4224,(R Z7255 u98 98),(R u29 Z621 29)⟩,⟨(R u32 Z1632 32),Z5125,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨Z2300,Z5845,Z2300,Z2300⟩,⟨(R Z3153 u93 93),(R (R Z6670 u52 52) u116 116),(R Z3153 u93 93),(R Z3153 u93 93)⟩⟩⟩,⟨⟨⟨Z156,Z3420,(R Z6835 u89 89),Z156⟩,⟨(R Z1010 u18 18),Z4780,(R (R Z7446 u77 77) u98 98),(R Z1010 u18 18)⟩,⟨Z1917,Z5302,Z1917,Z1917⟩,⟨(R u112 Z2473 112),Z6152,(R u112 Z2473 112),(R u112 Z2473 112)⟩⟩,⟨⟨Z330,Z3644,(R Z6997 u98 98),Z330⟩,⟨(R u96 Z1245 96),Z4940,Z7628,(R u96 Z1245 96)⟩,⟨(R u48 Z2044 48),Z5557,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2807,(R Z6322 u77 77),Z2807,Z2807⟩⟩,⟨⟨(R Z506 u66 66),Z3868,(R (R Z7152 u52 52) u116 116),(R Z506 u66 66)⟩,⟨(R u29 (R u21 Z1474 21) 29),Z5036,(R (R Z7776 u52 52) u116 116),(R u29 (R u21 Z1474 21) 29)⟩,⟨Z2204,Z5691,Z2204,Z2204⟩,⟨Z3005,(R Z6558 u98 98),Z3005,Z3005⟩⟩,⟨⟨(R Z719 u77 77),Z4464,Z7289,(R Z719 u77 77)⟩,⟨(R u96 Z1653 96),Z5159,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨Z2333,Z5903,Z2333,Z2333⟩,⟨Z3201,Z6714,Z3201,Z3201⟩⟩⟩,⟨⟨⟨Z186,Z3456,Z6864,Z186⟩,⟨(R Z1121 u18 18),Z4828,(R Z7473 u77 77),(R Z1121 u18 18)⟩,⟨Z1953,Z5358,Z1953,Z1953⟩,⟨(R u113 Z2513 113),(R Z6193 u98 98),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z353,Z3677,(R (R Z7026 u52 52) u116 116),Z353⟩,⟨(R Z1356 u89 89),Z4971,(R (R (R Z7706 u52 52) u89 89) u116 116),(R Z1356 u89 89)⟩,⟨Z2083,Z5589,Z2083,Z2083⟩,⟨Z2834,(R Z6412 u98 98),Z2834,Z2834⟩⟩,⟨⟨Z543,Z3984,(R (R Z7182 u52 52) u116 116),Z543⟩,⟨(R u32 Z1532 32),Z5057,(R (R Z7804 u52 52) u116 116),(R u32 Z1532 32)⟩,⟨Z2231,Z5771,Z2231,Z2231⟩,⟨Z3041,Z6609,Z3041,Z3041⟩⟩,⟨⟨Z767,Z4604,Z7331,Z767⟩,⟨(R u50 Z1732 50),Z5192,(R u50 Z1732 50),(R u50 Z1732 50)⟩,⟨(R u48 Z2361 48),(R (R Z6008 u52 52) u116 116),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3252,Z6739,Z3252,Z3252⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3323,Z6771,(R u1 Z44 1)⟩,⟨(R (R u82 (R Z931 u81 81) 82) u114 114),Z4734,Z7375,(R (R u82 (R Z931 u81 81) 82) u114 114)⟩,⟨Z1814,Z5239,Z1814,Z1814⟩,⟨(R u48 Z2407 48),Z6076,(R u48 Z2407 48),(R u48 Z2407 48)⟩⟩,⟨⟨Z276,Z3528,Z6910,Z276⟩,⟨Z1191,Z4908,(R Z7589 u98 98),Z1191⟩,⟨Z2002,Z5405,Z2002,Z2002⟩,⟨(R u113 Z2724 113),(R Z6254 u98 98),(R u113 Z2724 113),(R u113 Z2724 113)⟩⟩,⟨⟨Z403,Z3759,(R Z7079 u77 77),Z403⟩,⟨Z1406,Z4996,(R Z7730 u89 89),Z1406⟩,⟨Z2145,Z5630,Z2145,Z2145⟩,⟨(R u113 Z2930 113),(R Z6502 u89 89),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z591,Z4124,(R Z7240 u89 89),Z591⟩,⟨(R u32 Z1582 32),Z5092,(R (R Z7836 u52 52) u116 116),(R u32 Z1582 32)⟩,⟨(R u48 Z2261 48),Z5820,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3105,Z6644,Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3384,(R Z6807 u89 89),(R u65 Z125 65)⟩,⟨Z971,Z4762,(R Z7422 u77 77),Z971⟩,⟨Z1871,Z5272,Z1871,Z1871⟩,⟨(R u48 Z2458 48),Z6118,(R u48 Z2458 48),(R u48 Z2458 48)⟩⟩,⟨⟨Z306,Z3589,(R Z6961 u98 98),Z306⟩,⟨(R u32 Z1216 32),Z4928,(R (R Z7612 u52 52) u116 116),(R u32 Z1216 32)⟩,⟨Z2023,Z5527,Z2023,Z2023⟩,⟨Z2775,(R Z6300 u77 77),Z2775,Z2775⟩⟩,⟨⟨(R Z483 u9 9),Z3832,(R Z7128 u98 98),(R Z483 u9 9)⟩,⟨(R u96 Z1440 96),Z5022,(R (R (R Z7754 u52 52) u98 98) u116 116),(R u96 Z1440 96)⟩,⟨(R Z2183 u98 98),Z5650,(R Z2183 u98 98),(R Z2183 u98 98)⟩,⟨Z2982,(R Z6531 u89 89),Z2982,Z2982⟩⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z4276,Z7267,(R (R Z640 u5 5) u9 9)⟩,⟨(R u32 Z1639 32),Z5131,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨Z2310,Z5852,Z2310,Z2310⟩,⟨(R Z3157 u93 93),Z6676,(R Z3157 u93 93),(R Z3157 u93 93)⟩⟩⟩,⟨⟨⟨Z161,Z3432,(R Z6840 u98 98),Z161⟩,⟨(R u82 Z1017 82),Z4789,(R (R Z7451 u77 77) u98 98),(R u82 Z1017 82)⟩,⟨Z1922,Z5306,Z1922,Z1922⟩,⟨(R u112 Z2477 112),Z6162,(R u112 Z2477 112),(R u112 Z2477 112)⟩⟩,⟨⟨Z336,Z3651,Z7006,Z336⟩,⟨Z1307,Z4945,(R (R (R (R Z7691 u52 52) u89 89) u98 98) u116 116),Z1307⟩,⟨(R u48 Z2050 48),Z5567,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2818,(R Z6330 u77 77),Z2818,Z2818⟩⟩,⟨⟨(R Z511 u66 66),Z3876,(R (R Z7158 u52 52) u116 116),(R Z511 u66 66)⟩,⟨(R u29 (R u21 Z1483 21) 29),Z5041,(R (R Z7783 u52 52) u116 116),(R u29 (R u21 Z1483 21) 29)⟩,⟨Z2209,Z5704,Z2209,Z2209⟩,⟨(R (R Z3023 u51 51) u57 57),Z6570,(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨Z724,Z4488,(R (R Z7297 u77 77) u98 98),Z724⟩,⟨(R u96 Z1657 96),Z5171,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R Z2343 u77 77),Z5958,(R Z2343 u77 77),(R Z2343 u77 77)⟩,⟨Z3208,(R Z6720 u89 89),Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3467,(R (R Z6872 u52 52) u116 116),(R Z190 u66 66)⟩,⟨(R u82 Z1138 82),Z4848,(R (R (R Z7477 u52 52) u77 77) u116 116),(R u82 Z1138 82)⟩,⟨Z1960,Z5374,Z1960,Z1960⟩,⟨(R (R u113 (R Z2521 u81 81) 113) u114 114),Z6201,(R (R u113 (R Z2521 u81 81) 113) u114 114),(R (R u113 (R Z2521 u81 81) 113) u114 114)⟩⟩,⟨⟨Z359,Z3688,(R Z7043 u98 98),Z359⟩,⟨Z1370,Z4976,(R Z7713 u89 89),Z1370⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z5596,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨Z2838,Z6422,Z2838,Z2838⟩⟩,⟨⟨Z547,Z4028,(R (R Z7192 u77 77) u98 98),Z547⟩,⟨(R u96 Z1556 96),Z5061,Z7815,(R u96 Z1556 96)⟩,⟨Z2235,Z5777,Z2235,Z2235⟩,⟨Z3045,Z6614,Z3045,Z3045⟩⟩,⟨⟨(R Z771 u77 77),Z4632,(R Z7346 u89 89),(R Z771 u77 77)⟩,⟨Z1772,Z5201,Z1772,Z1772⟩,⟨(R u112 Z2375 112),Z6022,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3260,Z6743,Z3260,Z3260⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),(R u48 (R u32 Z3280 32) 48),Z6748,(R u65 Z25 65)⟩,⟨Z777,Z4664,(R Z7351 u89 89),Z777⟩,⟨(R (R Z1791 u33 33) u51 51),Z5213,(R (R Z1791 u33 33) u51 51),(R (R Z1791 u33 33) u51 51)⟩,⟨(R u112 Z2386 112),Z6032,(R u112 Z2386 112),(R u112 Z2386 112)⟩⟩,⟨⟨(R u65 Z233 65),Z3506,Z6877,(R u65 Z233 65)⟩,⟨Z1148,Z4864,(R Z7484 u77 77),Z1148⟩,⟨(R Z1973 u98 98),Z5379,(R Z1973 u98 98),(R Z1973 u98 98)⟩,⟨(R u113 Z2613 113),(R (R Z6210 u52 52) u116 116),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z377,Z3704,(R Z7057 u89 89),Z377⟩,⟨Z1379,Z4982,(R (R (R Z7718 u52 52) u89 89) u116 116),Z1379⟩,⟨Z2116,Z5614,Z2116,Z2116⟩,⟨Z2869,Z6433,Z2869,Z2869⟩⟩,⟨⟨Z557,Z4056,(R Z7201 u77 77),Z557⟩,⟨(R u96 Z1561 96),Z5067,(R (R Z7822 u52 52) u116 116),(R u96 Z1561 96)⟩,⟨Z2240,Z5785,Z2240,Z2240⟩,⟨Z3050,Z6624,Z3050,Z3050⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3328,Z6777,(R u1 Z92 1)⟩,⟨Z941,Z4743,(R (R Z7385 u52 52) u116 116),Z941⟩,⟨Z1831,Z5245,Z1831,Z1831⟩,⟨(R u112 Z2428 112),Z6088,(R u112 Z2428 112),(R u112 Z2428 112)⟩⟩,⟨⟨Z287,Z3543,(R Z6922 u98 98),Z287⟩,⟨(R Z1196 u85 85),Z4914,(R Z7595 u98 98),(R Z1196 u85 85)⟩,⟨Z2010,Z5417,Z2010,Z2010⟩,⟨(R u50 Z2747 50),Z6264,(R u50 Z2747 50),(R u50 Z2747 50)⟩⟩,⟨⟨(R u65 Z447 65),Z3764,(R (R Z7101 u52 52) u116 116),(R u65 Z447 65)⟩,⟨Z1411,Z5001,(R Z7738 u98 98),Z1411⟩,⟨Z2157,Z5637,Z2157,Z2157⟩,⟨(R u50 Z2957 50),(R (R (R Z6510 u52 52) u89 89) u116 116),(R u50 Z2957 50),(R u50 Z2957 50)⟩⟩,⟨⟨Z600,Z4172,(R Z7245 u89 89),Z600⟩,⟨(R u96 Z1607 96),Z5114,(R (R Z7841 u52 52) u116 116),(R u96 Z1607 96)⟩,⟨(R u112 Z2279 112),Z5834,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3132,(R (R Z6657 u52 52) u116 116),Z3132,Z3132⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3393,Z6816,(R u65 Z130 65)⟩,⟨(R Z984 u81 81),Z4771,(R (R Z7439 u77 77) u89 89),(R Z984 u81 81)⟩,⟨Z1899,Z5280,Z1899,Z1899⟩,⟨(R u48 Z2464 48),(R Z6130 u98 98),(R u48 Z2464 48),(R u48 Z2464 48)⟩⟩,⟨⟨Z320,Z3617,(R Z6984 u89 89),Z320⟩,⟨(R u96 Z1232 96),Z4933,Z7617,(R u96 Z1232 96)⟩,⟨Z2028,Z5543,Z2028,Z2028⟩,⟨(R Z2783 u114 114),(R (R Z6311 u77 77) u98 98),(R Z2783 u114 114),(R Z2783 u114 114)⟩⟩,⟨⟨Z491,Z3859,(R Z7134 u98 98),Z491⟩,⟨(R u96 Z1451 96),Z5029,(R Z7761 u98 98),(R u96 Z1451 96)⟩,⟨(R Z2188 u98 98),Z5669,(R Z2188 u98 98),(R Z2188 u98 98)⟩,⟨(R Z2993 u114 114),(R Z6542 u98 98),(R Z2993 u114 114),(R Z2993 u114 114)⟩⟩,⟨⟨Z694,Z4392,(R (R Z7278 u52 52) u116 116),Z694⟩,⟨(R u96 Z1646 96),Z5149,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2316,Z5865,Z2316,Z2316⟩,⟨Z3181,Z6692,Z3181,Z3181⟩⟩⟩,⟨⟨⟨Z173,Z3439,(R Z6847 u98 98),Z173⟩,⟨(R u82 Z1029 82),Z4803,(R Z7457 u77 77),(R u82 Z1029 82)⟩,⟨Z1931,Z5342,Z1931,Z1931⟩,⟨(R u112 Z2482 112),(R Z6174 u77 77),(R u112 Z2482 112),(R u112 Z2482 112)⟩⟩,⟨⟨Z346,Z3663,(R (R Z7016 u52 52) u116 116),Z346⟩,⟨Z1330,Z4950,(R (R Z7696 u89 89) u98 98),Z1330⟩,⟨(R u112 Z2067 112),Z5576,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2827,(R Z6340 u77 77),Z2827,Z2827⟩⟩,⟨⟨Z531,Z3881,Z7169,Z531⟩,⟨Z1519,Z5046,Z7790,Z1519⟩,⟨Z2223,Z5761,Z2223,Z2223⟩,⟨Z3030,Z6586,Z3030,Z3030⟩⟩,⟨⟨Z743,Z4560,(R Z7305 u77 77),Z743⟩,⟨Z1723,Z5181,Z1723,Z1723⟩,⟨Z2348,Z5978,Z2348,Z2348⟩,⟨Z3234,Z6729,Z3234,Z3234⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u112 (R u96 Z3306 96) 112),(R (R Z6758 u52 52) u116 116),(R u65 Z32 65)⟩,⟨(R u48 (R u32 Z797 32) 48),Z4688,(R (R (R Z7356 u52 52) u98 98) u116 116),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1800,Z5225,Z1800,Z1800⟩,⟨(R u112 Z2390 112),Z6040,(R u112 Z2390 112),(R u112 Z2390 112)⟩⟩,⟨⟨Z261,Z3514,(R Z6891 u98 98),Z261⟩,⟨(R u21 Z1162 21),Z4887,(R Z7488 u77 77),(R u21 Z1162 21)⟩,⟨Z1977,Z5393,Z1977,Z1977⟩,⟨(R u113 Z2617 113),Z6224,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z382,Z3715,Z7063,Z382⟩,⟨Z1385,Z4986,(R (R (R Z7722 u52 52) u89 89) u116 116),Z1385⟩,⟨Z2131,Z5619,Z2131,Z2131⟩,⟨(R Z2888 u116 116),Z6448,(R Z2888 u116 116),(R Z2888 u116 116)⟩⟩,⟨⟨Z562,Z4088,(R (R Z7221 u52 52) u116 116),Z562⟩,⟨(R u32 (R u29 Z1575 29) 32),Z5071,Z7827,(R u32 (R u29 Z1575 29) 32)⟩,⟨(R u48 Z2247 48),Z5800,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R Z3077 u52 52),(R (R Z6631 u52 52) u116 116),(R Z3077 u52 52),(R Z3077 u52 52)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3337,(R (R Z6783 u77 77) u98 98),(R u1 Z102 1)⟩,⟨(R (R Z959 u17 17) u51 51),Z4750,(R (R Z7412 u77 77) u89 89),(R (R Z959 u17 17) u51 51)⟩,⟨Z1853,Z5253,Z1853,Z1853⟩,⟨(R u112 Z2432 112),Z6102,(R u112 Z2432 112),(R u112 Z2432 112)⟩⟩,⟨⟨(R Z294 u66 66),Z3561,(R (R Z6935 u77 77) u89 89),(R Z294 u66 66)⟩,⟨(R Z1200 u85 85),Z4920,(R (R Z7599 u52 52) u116 116),(R Z1200 u85 85)⟩,⟨Z2016,Z5487,Z2016,Z2016⟩,⟨(R u50 Z2751 50),Z6276,(R u50 Z2751 50),(R u50 Z2751 50)⟩⟩,⟨⟨Z471,Z3824,(R Z7121 u89 89),Z471⟩,⟨(R u32 Z1419 32),Z5015,(R Z7746 u98 98),(R u32 Z1419 32)⟩,⟨Z2162,Z5642,Z2162,Z2162⟩,⟨Z2962,(R Z6520 u89 89),Z2962,Z2962⟩⟩,⟨⟨Z614,Z4200,(R Z7250 u98 98),Z614⟩,⟨(R u32 Z1628 32),Z5120,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2286 112),Z5841,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3143,(R (R Z6664 u52 52) u116 116),Z3143,Z3143⟩⟩⟩,⟨⟨⟨Z153,Z3412,(R Z6831 u89 89),Z153⟩,⟨Z989,Z4777,(R (R Z7443 u77 77) u89 89),Z989⟩,⟨Z1907,Z5293,Z1907,Z1907⟩,⟨(R u48 Z2469 48),(R (R Z6145 u52 52) u116 116),(R u48 Z2469 48),(R u48 Z2469 48)⟩⟩,⟨⟨(R Z326 u5 5),Z3632,(R Z6991 u89 89),(R Z326 u5 5)⟩,⟨(R u96 Z1241 96),Z4937,(R (R Z7621 u52 52) u116 116),(R u96 Z1241 96)⟩,⟨(R u48 Z2038 48),Z5547,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2795,(R Z6316 u77 77),Z2795,Z2795⟩⟩,⟨⟨Z498,Z3863,Z7144,Z498⟩,⟨(R u96 Z1458 96),Z5033,Z7769,(R u96 Z1458 96)⟩,⟨Z2198,Z5681,Z2198,Z2198⟩,⟨(R Z2997 u114 114),(R Z6552 u98 98),(R Z2997 u114 114),(R Z2997 u114 114)⟩⟩,⟨⟨Z715,Z4432,Z7283,Z715⟩,⟨(R u96 Z1650 96),Z5155,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨Z2327,Z5872,Z2327,Z2327⟩,⟨Z3190,Z6704,Z3190,Z3190⟩⟩⟩,⟨⟨⟨Z177,Z3452,(R (R Z6857 u52 52) u116 116),Z177⟩,⟨Z1095,Z4820,(R (R (R Z7468 u52 52) u77 77) u116 116),Z1095⟩,⟨Z1945,Z5355,Z1945,Z1945⟩,⟨(R u112 Z2487 112),(R Z6190 u89 89),(R u112 Z2487 112),(R u112 Z2487 112)⟩⟩,⟨⟨Z350,Z3670,(R (R Z7023 u52 52) u116 116),Z350⟩,⟨(R u82 Z1350 82),Z4967,(R Z7701 u89 89),(R u82 Z1350 82)⟩,⟨(R u112 Z2074 112),Z5585,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z2831,(R Z6348 u77 77),Z2831,Z2831⟩⟩,⟨⟨Z539,Z3886,(R Z7178 u98 98),Z539⟩,⟨(R u32 (R u29 Z1523 29) 32),Z5053,Z7798,(R u32 (R u29 Z1523 29) 32)⟩,⟨Z2228,Z5768,Z2228,Z2228⟩,⟨Z3035,Z6602,Z3035,Z3035⟩⟩,⟨⟨Z747,Z4584,Z7325,Z747⟩,⟨(R u50 Z1728 50),Z5186,(R u50 Z1728 50),(R u50 Z1728 50)⟩,⟨(R u48 Z2352 48),Z5998,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3249,Z6735,Z3249,Z3249⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3319,(R Z6768 u89 89),(R u1 Z39 1)⟩,⟨(R u112 (R u96 Z823 96) 112),Z4720,(R Z7360 u98 98),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1811,Z5235,Z1811,Z1811⟩,⟨(R u48 Z2404 48),(R Z6058 u89 89),(R u48 Z2404 48),(R u48 Z2404 48)⟩⟩,⟨⟨(R Z269 u5 5),Z3522,(R Z6906 u89 89),(R Z269 u5 5)⟩,⟨Z1180,Z4905,(R (R (R Z7582 u52 52) u89 89) u116 116),Z1180⟩,⟨Z1995,Z5401,Z1995,Z1995⟩,⟨(R u113 Z2713 113),Z6244,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z391,Z3741,(R (R Z7072 u77 77) u98 98),Z391⟩,⟨Z1403,Z4993,(R Z7726 u89 89),Z1403⟩,⟨Z2136,Z5624,Z2136,Z2136⟩,⟨(R u113 Z2921 113),(R Z6498 u89 89),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z567,Z4104,Z7226,Z567⟩,⟨(R u32 Z1579 32),Z5081,(R (R Z7833 u52 52) u116 116),(R u32 Z1579 32)⟩,⟨(R u48 Z2254 48),Z5813,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3101,Z6638,Z3101,Z3101⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3352,(R Z6788 u77 77),(R u65 Z116 65)⟩,⟨Z968,Z4758,(R (R (R Z7417 u52 52) u77 77) u116 116),Z968⟩,⟨(R (R Z1868 u98 98) u116 116),Z5269,(R (R Z1868 u98 98) u116 116),(R (R Z1868 u98 98) u116 116)⟩,⟨(R u112 Z2436 112),(R Z6110 u77 77),(R u112 Z2436 112),(R u112 Z2436 112)⟩⟩,⟨⟨(R Z299 u66 66),Z3572,(R Z6942 u77 77),(R Z299 u66 66)⟩,⟨(R u32 Z1210 32),Z4924,(R (R Z7606 u52 52) u116 116),(R u32 Z1210 32)⟩,⟨Z2020,Z5511,Z2020,Z2020⟩,⟨Z2769,Z6288,Z2769,Z2769⟩⟩,⟨⟨Z478,Z3829,(R Z7125 u89 89),Z478⟩,⟨(R u32 Z1430 32),Z5019,(R Z7751 u98 98),(R u32 Z1430 32)⟩,⟨Z2172,Z5647,Z2172,Z2172⟩,⟨Z2976,(R Z6527 u89 89),Z2976,Z2976⟩⟩,⟨⟨Z622,Z4228,(R Z7256 u98 98),Z622⟩,⟨(R u32 Z1634 32),Z5126,(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨Z2302,Z5846,Z2302,Z2302⟩,⟨(R Z3154 u93 93),(R (R Z6672 u52 52) u116 116),(R Z3154 u93 93),(R Z3154 u93 93)⟩⟩⟩,⟨⟨⟨Z158,Z3424,(R Z6836 u89 89),Z158⟩,⟨(R Z1014 u52 52),Z4782,(R (R (R (R Z7447 u52 52) u77 77) u98 98) u116 116),(R Z1014 u52 52)⟩,⟨Z1918,Z5303,Z1918,Z1918⟩,⟨(R u112 Z2474 112),Z6154,(R u112 Z2474 112),(R u112 Z2474 112)⟩⟩,⟨⟨Z333,Z3645,(R Z6999 u98 98),Z333⟩,⟨(R u96 Z1247 96),Z4942,(R (R Z7688 u89 89) u98 98),(R u96 Z1247 96)⟩,⟨(R u48 Z2045 48),Z5559,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R (R Z2809 u51 51) u53 53),(R Z6324 u77 77),(R (R Z2809 u51 51) u53 53),(R (R Z2809 u51 51) u53 53)⟩⟩,⟨⟨(R Z507 u66 66),Z3873,Z7153,(R Z507 u66 66)⟩,⟨(R u29 Z1476 29),Z5037,Z7779,(R u29 Z1476 29)⟩,⟨Z2205,Z5692,Z2205,Z2205⟩,⟨Z3006,(R Z6562 u98 98),Z3006,Z3006⟩⟩,⟨⟨(R Z720 u77 77),Z4468,Z7290,(R Z720 u77 77)⟩,⟨(R u96 Z1654 96),Z5160,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨Z2335,Z5942,Z2335,Z2335⟩,⟨Z3202,Z6715,Z3202,Z3202⟩⟩⟩,⟨⟨⟨Z187,Z3458,(R (R Z6869 u52 52) u116 116),Z187⟩,⟨(R u82 Z1133 82),Z4831,(R (R (R Z7474 u52 52) u77 77) u116 116),(R u82 Z1133 82)⟩,⟨Z1954,Z5360,Z1954,Z1954⟩,⟨(R u113 Z2515 113),(R Z6194 u98 98),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z354,Z3680,Z7034,Z354⟩,⟨Z1360,Z4972,(R Z7708 u89 89),Z1360⟩,⟨Z2084,Z5591,Z2084,Z2084⟩,⟨Z2835,Z6414,Z2835,Z2835⟩⟩,⟨⟨Z544,Z4012,Z7187,Z544⟩,⟨(R u32 Z1533 32),Z5058,(R (R Z7805 u52 52) u116 116),(R u32 Z1533 32)⟩,⟨Z2232,Z5772,Z2232,Z2232⟩,⟨Z3042,Z6610,Z3042,Z3042⟩⟩,⟨⟨Z768,Z4616,(R (R Z7343 u89 89) u98 98),Z768⟩,⟨(R Z1734 u33 33),Z5195,(R Z1734 u33 33),(R Z1734 u33 33)⟩,⟨(R u48 Z2362 48),Z6010,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3254,Z6740,Z3254,Z3254⟩⟩⟩⟩,⟨⟨⟨⟨Z88,Z3324,Z6772,Z88⟩,⟨(R (R u82 (R (R Z932 u66 66) u81 81) 82) u114 114),Z4736,Z7378,(R (R u82 (R (R Z932 u66 66) u81 81) 82) u114 114)⟩,⟨Z1815,Z5240,Z1815,Z1815⟩,⟨(R u48 Z2408 48),(R (R Z6078 u52 52) u116 116),(R u48 Z2408 48),(R u48 Z2408 48)⟩⟩,⟨⟨Z277,Z3530,(R (R Z6911 u52 52) u116 116),Z277⟩,⟨Z1192,Z4909,(R Z7590 u98 98),Z1192⟩,⟨Z2004,Z5406,Z2004,Z2004⟩,⟨(R Z2731 u85 85),(R Z6256 u98 98),(R Z2731 u85 85),(R Z2731 u85 85)⟩⟩,⟨⟨Z404,Z3760,(R Z7081 u77 77),Z404⟩,⟨(R Z1407 u89 89),Z4997,(R Z7731 u89 89),(R Z1407 u89 89)⟩,⟨Z2146,Z5632,Z2146,Z2146⟩,⟨(R u113 Z2933 113),(R Z6505 u89 89),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z593,Z4140,(R Z7241 u89 89),Z593⟩,⟨(R u96 Z1603 96),Z5093,(R (R Z7837 u52 52) u116 116),(R u96 Z1603 96)⟩,⟨(R u112 Z2269 112),Z5821,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3108,Z6646,Z3108,Z3108⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3385,(R Z6808 u98 98),(R u65 Z126 65)⟩,⟨Z972,Z4763,(R (R (R Z7434 u77 77) u89 89) u98 98),Z972⟩,⟨Z1873,Z5273,Z1873,Z1873⟩,⟨(R u48 Z2460 48),Z6120,(R u48 Z2460 48),(R u48 Z2460 48)⟩⟩,⟨⟨Z308,Z3613,(R (R Z6965 u52 52) u116 116),Z308⟩,⟨(R u32 Z1218 32),Z4929,Z7613,(R u32 Z1218 32)⟩,⟨Z2024,Z5529,Z2024,Z2024⟩,⟨Z2776,(R (R Z6306 u77 77) u89 89),Z2776,Z2776⟩⟩,⟨⟨(R Z484 u9 9),Z3854,(R Z7129 u98 98),(R Z484 u9 9)⟩,⟨(R u96 Z1444 96),Z5023,(R (R (R Z7755 u52 52) u98 98) u116 116),(R u96 Z1444 96)⟩,⟨(R Z2184 u98 98),Z5652,(R Z2184 u98 98),(R Z2184 u98 98)⟩,⟨Z2984,(R Z6534 u98 98),Z2984,Z2984⟩⟩,⟨⟨Z671,Z4288,Z7269,Z671⟩,⟨(R u32 Z1642 32),Z5133,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨Z2312,Z5855,Z2312,Z2312⟩,⟨Z3158,Z6680,Z3158,Z3158⟩⟩⟩,⟨⟨⟨Z163,Z3433,(R (R (R Z6842 u52 52) u98 98) u116 116),Z163⟩,⟨(R u82 Z1018 82),Z4791,(R (R Z7452 u77 77) u98 98),(R u82 Z1018 82)⟩,⟨Z1923,Z5309,Z1923,Z1923⟩,⟨(R u112 Z2478 112),Z6164,(R u112 Z2478 112),(R u112 Z2478 112)⟩⟩,⟨⟨Z340,Z3656,Z7007,Z340⟩,⟨Z1310,Z4946,(R (R Z7692 u89 89) u98 98),Z1310⟩,⟨(R u112 Z2058 112),Z5568,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2819,(R Z6332 u77 77),Z2819,Z2819⟩⟩,⟨⟨Z512,Z3877,(R (R Z7159 u52 52) u116 116),Z512⟩,⟨(R u29 (R u21 Z1484 21) 29),Z5042,(R (R Z7784 u52 52) u116 116),(R u29 (R u21 Z1484 21) 29)⟩,⟨Z2212,Z5705,Z2212,Z2212⟩,⟨(R (R Z3025 u51 51) u57 57),Z6574,(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨Z735,Z4492,(R (R (R Z7301 u52 52) u77 77) u116 116),Z735⟩,⟨(R u96 Z1658 96),Z5172,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R Z2344 u77 77),Z5960,(R Z2344 u77 77),(R Z2344 u77 77)⟩,⟨Z3210,(R Z6721 u98 98),Z3210,Z3210⟩⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3500,(R (R Z6873 u52 52) u116 116),(R Z191 u66 66)⟩,⟨(R u82 Z1139 82),Z4859,(R (R (R Z7478 u52 52) u77 77) u116 116),(R u82 Z1139 82)⟩,⟨Z1966,Z5375,Z1966,Z1966⟩,⟨(R u50 (R u49 Z2527 49) 50),Z6202,(R u50 (R u49 Z2527 49) 50),(R u50 (R u49 Z2527 49) 50)⟩⟩,⟨⟨Z360,Z3697,(R (R Z7047 u52 52) u116 116),Z360⟩,⟨Z1374,Z4977,(R Z7714 u89 89),Z1374⟩,⟨Z2110,Z5597,Z2110,Z2110⟩,⟨Z2839,(R (R Z6425 u52 52) u116 116),Z2839,Z2839⟩⟩,⟨⟨Z548,Z4032,(R Z7193 u77 77),Z548⟩,⟨(R u96 Z1557 96),Z5063,(R (R Z7818 u52 52) u116 116),(R u96 Z1557 96)⟩,⟨Z2236,Z5778,Z2236,Z2236⟩,⟨Z3046,Z6617,Z3046,Z3046⟩⟩,⟨⟨(R Z772 u77 77),Z4636,(R (R (R Z7347 u52 52) u89 89) u116 116),(R Z772 u77 77)⟩,⟨Z1783,Z5202,Z1783,Z1783⟩,⟨(R u112 Z2376 112),Z6024,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3261,Z6744,Z3261,Z3261⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37946 ok37946)
