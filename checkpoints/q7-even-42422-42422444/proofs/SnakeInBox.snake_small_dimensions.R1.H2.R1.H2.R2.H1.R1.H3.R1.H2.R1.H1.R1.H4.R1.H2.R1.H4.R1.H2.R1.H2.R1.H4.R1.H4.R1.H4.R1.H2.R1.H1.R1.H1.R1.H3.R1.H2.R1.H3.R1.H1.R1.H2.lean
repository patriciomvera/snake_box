import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1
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
private def s23949 : Store4 := (node (node (node (node (node (node (lf 1138821) (lf 9372026940224896368670) (lf 1138821) (lf 1138821)) (node (lf 11879686313) (lf 2105460) (lf 11879686313) (lf 11879686313)) (node (lf 9076798002144061571270) (lf 909805195020763150) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3293453) (lf 891806189405896746) (lf 3293453) (lf 3293453))) (node (node (lf 927828394321764490) (lf 8855392014166615818286) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 9224227824150619963546) (lf 111061479784522) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 16980353181) (lf 137448886583316) (lf 16980353181) (lf 16980353181)) (lf 3457359)) (node (node (lf 8043618172539877081226) (lf 9372062994310682837068) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1630279) (lf 950280) (lf 1630279) (lf 1630279)) (node (lf 2072749) (lf 852036) (lf 2072749) (lf 2072749)) (lf 7379400270195359711248)) (node (node (lf 58827026571307) (lf 141296640360460) (lf 58827026571307) (lf 58827026571307)) (node (lf 131406606491851) (lf 765688905285795852) (lf 131406606491851) (lf 131406606491851)) (node (lf 140754200232120) (lf 1125984577426194458) (lf 140754200232120) (lf 140754200232120)) (lf 7379472334386467536924))) (node (node (node (lf 22541666230281) (lf 8855274917277769089064) (lf 22541666230281) (lf 22541666230281)) (node (lf 33538661720085) (lf 141301337702436) (lf 33538661720085) (lf 33538661720085)) (node (lf 14564368585) (lf 9224119712466432475150) (lf 14564368585) (lf 14564368585)) (node (lf 3375389) (lf 909820591002435626) (lf 3375389) (lf 3375389))) (node (node (lf 14161191059) (lf 9371864822732938641460) (lf 14161191059) (lf 14161191059)) (node (lf 16980091061) (lf 141303217029230) (lf 16980091061) (lf 16980091061)) (node (lf 14967038111) (lf 891794097059708948) (lf 14967038111) (lf 14967038111)) (lf 3195235)) (node (node (lf 8117414157133615939724) (lf 9298239996915272777818) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 13960290502) (lf 909818389160312840) (lf 13960290502) (lf 13960290502)) (node (lf 13503584176538449985582) (lf 137452510462026) (lf 13503584176538449985582) (lf 13503584176538449985582)) (lf 9371720687753653223440)) (node (node (lf 33538124898341) (lf 909815644944941070) (lf 33538124898341) (lf 33538124898341)) (node (lf 5436416017) (lf 1071933684510654476) (lf 5436416017) (lf 5436416017)) (node (lf 140204578660539) (lf 108856349327396) (lf 140204578660539) (lf 140204578660539)) (lf 7822257242551085383708))) (node (node (node (lf 42333143965709) (lf 9150666016837537234984) (lf 42333143965709) (lf 42333143965709)) (node (lf 8120639541) (lf 1157555957258895398) (lf 8120639541) (lf 8120639541)) (node (lf 122610245066955) (lf 7748542316153569624078) (lf 122610245066955) (lf 122610245066955)) (node (lf 3457321) (lf 111058459639876) (lf 3457321) (lf 3457321))) (node (node (lf 117110136348821) (lf 8043708259921224646714) (lf 117110136348821) (lf 117110136348821)) (node (lf 12819292319) (lf 76973598670856) (lf 12819292319) (lf 12819292319)) (node (lf 1810649) (lf 11408850980) (lf 1810649) (lf 1810649)) (lf 3539313)) (node (node (lf 270353) (lf 1318920) (lf 270353) (lf 270353)) (node (lf 113263389532298) (lf 945864778902454280) (lf 113263389532298) (lf 113263389532298)) (node (lf 16175194289) (lf 765696601867190298) (lf 16175194289) (lf 16175194289)) (lf 6862900447727854010392)) (node (node (lf 61026049810447) (lf 765700457271476244) (lf 61026049810447) (lf 61026049810447)) (node (lf 185823505596499) (lf 9224443970540092112908) (lf 185823505596499) (lf 185823505596499)) (node (lf 69827243728959) (lf 111058459639844) (lf 69827243728959) (lf 69827243728959)) (lf 9298140883638609985564))) (node (node (node (lf 7527046280383705464964) (lf 8855364991469339918380) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 67624193450027) (lf 141300800766020) (lf 67624193450027) (lf 67624193450027)) (node (lf 6241869901) (lf 9224443971639603740686) (lf 6241869901) (lf 6241869901)) (node (lf 3547567) (lf 945866980207509578) (lf 3547567) (lf 3547567))) (node (node (lf 50029859676187) (lf 9371864833728054919240) (lf 50029859676187) (lf 50029859676187)) (node (lf 1548473) (lf 747678904554258440) (lf 1548473) (lf 1548473)) (node (lf 1621361844068098088) (lf 130853024677926) (lf 1621361844068098088) (lf 1621361844068098088)) (lf 3416479)) (node (node (lf 12215238823) (lf 17247928328) (lf 12215238823) (lf 12215238823)) (node (lf 1695823) (lf 666609715228344332) (lf 1695823) (lf 1695823)) (node (lf 1684415537923153974) (lf 9076563780872066908186) (lf 1684415537923153974) (lf 1684415537923153974)) (lf 6420178592157042720796)) (node (node (lf 131403384938639) (lf 11409563690) (lf 131403384938639) (lf 131403384938639)) (node (lf 990910679573217428) (lf 9530015758) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 1056881) (lf 1125991174495567910) (lf 1056881) (lf 1056881)) (lf 7527109338470707314718)))) (node (node (node (node (lf 10000375941) (lf 7822203205952626606120) (lf 10000375941) (lf 10000375941)) (node (lf 16174686353) (lf 141297579491354) (lf 16174686353) (lf 16174686353)) (node (lf 1108007568621101254) (lf 78073110495246) (lf 1108007568621101254) (lf 1108007568621101254)) (node (lf 3490065) (lf 93466273546282) (lf 3490065) (lf 3490065))) (node (node (lf 1187857) (lf 8855401021365870575662) (lf 1187857) (lf 1187857)) (node (lf 8389107771) (lf 1157560357721391178) (lf 8389107771) (lf 8389107771)) (node (lf 6376087583) (lf 945837291111481364) (lf 6376087583) (lf 6376087583)) (lf 3293523)) (node (node (lf 33537051025421) (lf 9150666037728258162766) (lf 33537051025421) (lf 33537051025421)) (node (lf 118211393167559) (lf 84669374873608) (lf 118211393167559) (lf 118211393167559)) (node (lf 1957999) (lf 16778215492) (lf 1957999) (lf 1957999)) (lf 8855139796094808195088)) (node (node (lf 1342130966965370923) (lf 10805690382) (lf 1342130966965370923) (lf 1342130966965370923)) (node (lf 122609439662223) (lf 747674508521160716) (lf 122609439662223) (lf 122609439662223)) (node (lf 69827377979451) (lf 891803990382395428) (lf 69827377979451) (lf 69827377979451)) (lf 9150359765465805717532))) (node (node (node (lf 9597722763) (lf 7822320299542938452008) (lf 9597722763) (lf 9597722763)) (node (lf 103366442524820) (lf 17247928356) (lf 103366442524820) (lf 103366442524820)) (node (lf 14564270233) (lf 765690008958222350) (lf 14564270233) (lf 14564270233)) (node (lf 3473695) (lf 9224317886243199926314) (lf 3473695) (lf 3473695))) (node (node (lf 1220629) (lf 9372026952319524274228) (lf 1220629) (lf 1220629)) (node (lf 4228341807) (lf 141304022384756) (lf 4228341807) (lf 4228341807)) (node (lf 778333) (lf 91269800181786) (lf 778333) (lf 778333)) (lf 3342691)) (node (node (lf 52231030431771) (lf 9298276037806919712880) (lf 52231030431771) (lf 52231030431771)) (node (lf 1663051) (lf 91267250044936) (lf 1663051) (lf 1663051)) (node (lf 140203773255855) (lf 135254024044626) (lf 140203773255855) (lf 140203773255855)) (lf 8043618164838932889616)) (node (node (lf 11879686315) (lf 945833995731091470) (lf 11879686315) (lf 11879686315)) (node (lf 16174948559) (lf 891789699013197836) (lf 16174948559) (lf 16174948559)) (node (lf 138555311210682) (lf 130849266237476) (lf 138555311210682) (lf 138555311210682)) (lf 9297996768450533867548))) (node (node (node (lf 1207006484530069517) (lf 9372062974519473537064) (lf 1207006484530069517) (lf 1207006484530069517)) (node (lf 12416639157) (lf 141298653233194) (lf 12416639157) (lf 12416639157)) (node (lf 122610245001371) (lf 9076707889463073259534) (lf 122610245001371) (lf 122610245001371)) (node (lf 3260715) (lf 1108000964973576260) (lf 3260715) (lf 3260715))) (node (node (lf 7822230220957885309074) (lf 9150539925943575281722) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 17114325151) (lf 693632409685573640) (lf 17114325151) (lf 17114325151)) (node (lf 1777873) (lf 14093533220) (lf 1777873) (lf 1777873)) (lf 3162487)) (node (node (lf 1319057) (lf 141298384551944) (lf 1319057) (lf 1319057)) (node (lf 44535388921925) (lf 111057654333448) (lf 44535388921925) (lf 44535388921925)) (node (lf 68727597867061) (lf 945840589646364698) (lf 68727597867061) (lf 68727597867061)) (lf 7379454317788934766616)) (node (node (lf 97318524510351) (lf 1157540562887917588) (lf 97318524510351) (lf 97318524510351)) (node (lf 119860996235410) (lf 7305577264003856629774) (lf 119860996235410) (lf 119860996235410)) (node (lf 115457138711704186097745982) (lf 1126015363751493668) (lf 115457138711704186097745982) (lf 115457138711704186097745982)) (lf 6862945487022662680606))) (node (node (node (lf 1171471) (lf 9372026947921477763116) (lf 1171471) (lf 1171471)) (node (lf 12685107355) (lf 17247928388) (lf 12685107355) (lf 12685107355)) (node (lf 8389369941) (lf 84672327663636) (lf 8389369941) (lf 8389369941)) (node (lf 3260741) (lf 9076870052035007725642) (lf 3260741) (lf 3260741))) (node (node (lf 102814874558611) (lf 7896161336625625464904) (lf 102814874558611) (lf 102814874558611)) (node (lf 1515697) (lf 1071938082556772360) (lf 1515697) (lf 1515697)) (node (lf 7449960523) (lf 11409063978) (lf 7449960523) (lf 7449960523)) (lf 3539325)) (node (node (lf 57727112241161) (lf 88520081571852) (lf 57727112241161) (lf 57727112241161)) (node (lf 61029271330891) (lf 9395798028) (lf 61029271330891) (lf 61029271330891)) (node (lf 136905775308983) (lf 945840589646626842) (lf 136905775308983) (lf 136905775308983)) (lf 7526983236581629083676)) (node (node (lf 8781505959783715618958) (lf 13288128545) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 120960776315028) (lf 9530310670) (lf 120960776315028) (lf 120960776315028)) (node (lf 2105585) (lf 891803993469665318) (lf 2105585) (lf 2105585)) (lf 8855274911780210950174)))) (node (node (node (node (lf 581641) (lf 9150368779262130241576) (lf 581641) (lf 581641)) (node (lf 12550856851) (lf 1157555956453589018) (lf 12550856851) (lf 12550856851)) (node (lf 5973385241) (lf 747675608032788494) (lf 5973385241) (lf 5973385241)) (node (lf 3293461) (lf 891806191687614506) (lf 3293461) (lf 3293461))) (node (node (lf 82209907429036952849055752) (lf 9298276001523035996206) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 8389107757) (lf 141301337981010) (lf 8389107757) (lf 8389107757)) (node (lf 6375989279) (lf 7305658332095684329492) (lf 6375989279) (lf 6375989279)) (lf 3375457)) (node (node (lf 86322065875085) (lf 9372081009808703979598) (lf 86322065875085) (lf 86322065875085)) (node (lf 14362984647) (lf 108856349065224) (lf 14362984647) (lf 14362984647)) (node (lf 69826572574799) (lf 130855172161606) (lf 69826572574799) (lf 69826572574799)) (lf 6862900443329807499280)) (node (node (lf 102816082649227) (lf 141296773922830) (lf 102816082649227) (lf 102816082649227)) (node (lf 8781650092566125297806) (lf 9224119711366920847372) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 69827243630651) (lf 93463052107812) (lf 69827243630651) (lf 69827243630651)) (lf 7822203199355556839452))) (node (node (node (lf 10403045515) (lf 9371846801737359360040) (lf 10403045515) (lf 10403045515)) (node (lf 12416639143) (lf 765703206922960934) (lf 12416639143) (lf 12416639143)) (node (lf 67626072694859) (lf 9224137726864941989902) (lf 67626072694859) (lf 67626072694859)) (node (lf 3227941) (lf 945864778902454340) (lf 3227941) (lf 3227941))) (node (node (lf 1243039678521868309) (lf 9371900852629469298742) (lf 1243039678521868309) (lf 1243039678521868309)) (node (lf 8523341879) (lf 693631310173929480) (lf 8523341879) (lf 8523341879)) (node (lf 1056857) (lf 111061009776666) (lf 1056857) (lf 1056857)) (lf 3309929)) (node (node (lf 122606218076303) (lf 88520082333708) (lf 122606218076303) (lf 122606218076303)) (node (lf 1486246156383649867) (lf 1071950177184858120) (lf 1486246156383649867) (lf 1486246156383649867)) (node (lf 1144046262788145326) (lf 16509747304) (lf 1144046262788145326) (lf 1144046262788145326)) (lf 9371864802941729341456)) (node (node (lf 11879686285) (lf 1157555955648282638) (lf 11879686285) (lf 11879686285)) (node (lf 16174948553) (lf 9224263826554996965388) (lf 16174948553) (lf 16174948553)) (node (lf 14020102025499227422780) (lf 909835981346619428) (lf 14020102025499227422780) (lf 14020102025499227422780)) (lf 7896125283639350624284))) (node (node (node (lf 112710479093899) (lf 9371729710346070769708) (lf 112710479093899) (lf 112710479093899)) (node (lf 12416622761) (lf 93469293740074) (lf 12416622761) (lf 12416622761)) (node (lf 138003407790235) (lf 945833994858676238) (lf 138003407790235) (lf 138003407790235)) (node (lf 3391789) (lf 8781560015069509140550) (lf 3391789) (lf 3391789))) (node (node (lf 10330573028833030774804) (lf 9298140900131284402234) (lf 10330573028833030774804) (lf 10330573028833030774804)) (node (lf 499769) (lf 909805195020582920) (lf 499769) (lf 499769)) (node (lf 1712289) (lf 16509747236) (lf 1712289) (lf 1712289)) (lf 3309943)) (node (node (lf 160532187676709) (lf 108862456250376) (lf 160532187676709) (lf 160532187676709)) (node (lf 14027432139) (lf 1126010965704917000) (lf 14027432139) (lf 14027432139)) (node (lf 1675407239156768820) (lf 7305658335394219212826) (lf 1675407239156768820) (lf 1675407239156768820)) (lf 9371765728147973521432)) (node (node (lf 131403519221903) (lf 10805788698) (lf 131403519221903) (lf 131403519221903)) (node (lf 64327135158341) (lf 8781316789903305113614) (lf 64327135158341) (lf 64327135158341)) (node (lf 9445881521099734106334) (lf 7748398214159633039398) (lf 9445881521099734106334) (lf 9445881521099734106334)) (lf 7527046288075924013086))) (node (node (node (lf 43433863553039) (lf 7600959373956556062766) (lf 43433863553039) (lf 43433863553039)) (node (lf 12819325099) (lf 1157540566243360838) (lf 12819325099) (lf 12819325099)) (node (lf 14832853205) (lf 9932668948) (lf 14832853205) (lf 14832853205)) (lf 3293511)) (node (node (lf 120407194820755) (lf 9298239987019668127816) (lf 120407194820755) (lf 120407194820755)) (node (lf 2105521) (lf 11140382728) (lf 2105521) (lf 2105521)) (node (lf 7181262891) (lf 11409358890) (lf 7181262891) (lf 7181262891)) (lf 3539327)) (node (node (lf 89464347826477860678582280) (lf 88520081833996) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 114912858300615) (lf 9396092940) (lf 114912858300615) (lf 114912858300615)) (node (lf 136356019486902) (lf 891797395594592282) (lf 136356019486902) (lf 136356019486902)) (lf 8043492070646436053020)) (node (node (lf 3288702993) (lf 13557309514) (lf 3288702993) (lf 3288702993)) (node (lf 65427317907539) (lf 137448483930126) (lf 65427317907539) (lf 65427317907539)) (node (lf 3285391) (lf 9076707902657212792870) (lf 3285391) (lf 3285391)) (lf 8043681222930297585694)))) (node (node (node (node (lf 1677860873) (lf 7822230227550390878248) (lf 1677860873) (lf 1677860873)) (node (lf 12483723410) (lf 10805084196) (lf 12483723410) (lf 12483723410)) (node (lf 14564384981) (lf 747675610448707598) (lf 14564384981) (lf 14564384981)) (node (lf 3473689) (lf 9224263843047671382058) (lf 3473689) (lf 3473689))) (node (node (lf 936845490254913678) (lf 8043618184630142189620) (lf 936845490254913678) (lf 936845490254913678)) (node (lf 12685107357) (lf 10805477480) (lf 12685107357) (lf 12685107357)) (node (lf 17114587355) (lf 747678909788897300) (lf 17114587355) (lf 17114587355)) (lf 3490145)) (node (node (lf 121506572181645) (lf 9372062998708729348180) (lf 121506572181645) (lf 121506572181645)) (node (lf 57729259986953) (lf 137447141048328) (lf 57729259986953) (lf 57729259986953)) (node (lf 69826438324271) (lf 13556842570) (lf 69826438324271) (lf 69826438324271)) (lf 9150341744470226436112)) (node (node (lf 102266125508746) (lf 1157518572252381198) (lf 102266125508746) (lf 102266125508746)) (node (lf 5436448841) (lf 9224137725765430362124) (lf 5436448841) (lf 5436448841)) (node (lf 13946306040904549089338) (lf 93465468026916) (lf 13946306040904549089338) (lf 13946306040904549089338)) (lf 8043600157037493141532))) (node (node (node (lf 13624369291) (lf 9298113868637915480104) (lf 13624369291) (lf 13624369291)) (node (lf 16577388711) (lf 1157536166049300518) (lf 16577388711) (lf 16577388711)) (node (lf 121510733439179) (lf 891790798524825614) (lf 121510733439179) (lf 121510733439179)) (node (lf 3162407) (lf 1126008766681628740) (lf 3162407) (lf 3162407))) (node (node (lf 117110136283283) (lf 8043681238323460374586) (lf 117110136283283) (lf 117110136283283)) (node (lf 12819325103) (lf 891789696731021320) (lf 12819325103) (lf 12819325103)) (node (lf 1827033) (lf 10335715354) (lf 1827033) (lf 1827033)) (lf 3285391)) (node (node (lf 1318945) (lf 88520215609352) (lf 1318945) (lf 1318945)) (node (lf 113813212455051) (lf 130849266237448) (lf 113813212455051) (lf 113813212455051)) (node (lf 13577380161132323012656) (lf 137454926381166) (lf 13577380161132323012656) (lf 13577380161132323012656)) (lf 5829873772398985314328)) (node (node (lf 61026184060971) (lf 1107974028549603342) (lf 61026184060971) (lf 61026184060971)) (node (lf 50033618231379) (lf 9076707888363561631756) (lf 50033618231379) (lf 50033618231379)) (node (lf 1153060609606779068) (lf 1107994367903711268) (lf 1153060609606779068) (lf 1153060609606779068)) (lf 8043708243428550230044))) (node (node (node (lf 95118293049477) (lf 7527109346167288709164) (lf 95118293049477) (lf 95118293049477)) (node (lf 1531963) (lf 141298653626410) (lf 1531963) (lf 1531963)) (node (lf 9224371956933029609626) (lf 78073111052302) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3350935) (lf 108859436630086) (lf 3350935) (lf 3350935))) (node (node (lf 118759605141657) (lf 9372026955618059157562) (lf 118759605141657) (lf 118759605141657)) (node (lf 1564857) (lf 78073110315016) (lf 1564857) (lf 1564857)) (node (lf 66528037642281) (lf 108862791794726) (lf 66528037642281) (lf 66528037642281)) (lf 3244411)) (node (node (lf 100617059377319) (lf 10805379080) (lf 100617059377319) (lf 100617059377319)) (node (lf 13758980237) (lf 6124958620587021942796) (lf 13758980237) (lf 13758980237)) (node (lf 69827109511255) (lf 765696603612069914) (lf 69827109511255) (lf 69827109511255)) (lf 9372026936926361485336)) (node (node (lf 105015105904783) (lf 11141390374) (lf 105015105904783) (lf 105015105904783)) (node (lf 64327135043605) (lf 84671925010446) (lf 64327135043605) (lf 64327135043605)) (node (lf 2105473) (lf 91266444984358) (lf 2105473) (lf 2105473)) (lf 9371729702649489375262))) (node (node (node (lf 96217938927759) (lf 8855364992568851546158) (lf 96217938927759) (lf 96217938927759)) (node (lf 12550758555) (lf 141300532674630) (lf 12550758555) (lf 12550758555)) (node (lf 14832804045) (lf 9932963860) (lf 14832804045) (lf 14832804045)) (lf 3293515)) (node (node (lf 8043492070650799079562) (lf 9372081006510169096264) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1459212463857270853) (lf 13556596744) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 16980517069) (lf 137450362978346) (lf 16980517069) (lf 16980517069)) (lf 5829873768000938803216)) (node (node (lf 12349415590) (lf 945844441829752844) (lf 12349415590) (lf 12349415590)) (node (lf 114912858267791) (lf 137448349712396) (lf 114912858267791) (lf 114912858267791)) (node (lf 66528440393785) (lf 1125984577426096154) (lf 66528440393785) (lf 66528440393785)) (lf 9371657643955939688476)) (node (node (lf 11879702701) (lf 2105448) (lf 11879702701) (lf 11879702701)) (node (lf 135804250415315) (lf 693632415725469710) (lf 135804250415315) (lf 135804250415315)) (node (lf 3482023) (lf 1107976775717945382) (lf 3482023) (lf 3482023)) (lf 8855419026968287068190))))) (node (node (node (node (node (lf 1204357) (lf 9372080983420424912926) (lf 1204357) (lf 1204357)) (node (lf 11879686289) (lf 17248993398) (lf 11879686289) (lf 11879686289)) (node (lf 999917878962176198) (lf 945833992576598030) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 3408145) (lf 909820588183814186) (lf 3408145) (lf 3408145))) (node (node (lf 927837190414786698) (lf 9150539919346505515054) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 1548349) (lf 141300801011786) (lf 1548349) (lf 1548349)) (node (lf 6376087639) (lf 747678904554389524) (lf 6376087639) (lf 6376087639)) (lf 3162451)) (node (node (lf 1286173) (lf 9372081008709192351820) (lf 1286173) (lf 1286173)) (node (lf 5839069255) (lf 16509747208) (lf 5839069255) (lf 5839069255)) (node (lf 1679533) (lf 15972810820) (lf 1679533) (lf 1679533)) (lf 7526974222785304559632)) (node (node (lf 1342104577880981547) (lf 1157560353560641548) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 122609439694991) (lf 76970377641996) (lf 122609439694991) (lf 122609439694991)) (node (lf 2056315) (lf 9224480007033692536858) (lf 2056315) (lf 2056315)) (lf 7527046286976412385308))) (node (node (node (lf 40133852274697) (lf 9150422822457658785832) (lf 40133852274697) (lf 40133852274697)) (node (lf 64324987297813) (lf 10805379108) (lf 64324987297813) (lf 64324987297813)) (node (lf 16711885013) (lf 7305676343195658960910) (lf 16711885013) (lf 16711885013)) (node (lf 3391773) (lf 9076707904856236048426) (lf 3391773) (lf 3391773))) (node (node (lf 1269907) (lf 7822347327737772490804) (lf 1269907) (lf 1269907)) (node (lf 12684992669) (lf 1157560360137310318) (lf 12684992669) (lf 12684992669)) (node (lf 17114587343) (lf 891794097865015316) (lf 17114587343) (lf 17114587343)) (lf 3228003)) (node (node (lf 8117414157133615890572) (lf 9372026973210245202010) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 14497161414) (lf 945847186716147720) (lf 14497161414) (lf 14497161414)) (node (lf 140203907735759) (lf 14093713490) (lf 140203907735759) (lf 140203907735759)) (lf 9371729694952907980816)) (node (node (lf 24741897609229) (lf 1157536164438687758) (lf 24741897609229) (lf 24741897609229)) (node (lf 7583965201) (lf 1107962482066489356) (lf 7583965201) (lf 7583965201)) (node (lf 139654890217690) (lf 111055641018404) (lf 139654890217690) (lf 139654890217690)) (lf 8043618171436002656284))) (node (node (node (lf 42334217707533) (lf 9298239969427482083368) (lf 42334217707533) (lf 42334217707533)) (node (lf 3825541145) (lf 141298385190950) (lf 3825541145) (lf 3825541145)) (node (lf 138003676356819) (lf 909805197034340366) (lf 138003676356819) (lf 138003676356819)) (node (lf 3162411) (lf 1107996566926999620) (lf 3162411) (lf 3162411))) (node (node (lf 117110136283269) (lf 9298086856935755857978) (lf 117110136283269) (lf 117110136283269)) (node (lf 17114325175) (lf 1107962482066030600) (lf 17114325175) (lf 17114325175)) (node (lf 1810641) (lf 557092) (lf 1810641) (lf 1810641)) (lf 3178869)) (node (node (lf 1319071) (lf 2105352) (lf 1319071) (lf 1319071)) (node (lf 119860459298954) (lf 1071965570347876360) (lf 119860459298954) (lf 119860459298954)) (node (lf 16174948529) (lf 84666959036442) (lf 16174948529) (lf 16174948529)) (lf 7379409281792660979736)) (node (node (lf 61026049777679) (lf 1157518572655034388) (lf 61026049777679) (lf 61026049777679)) (node (lf 120410953392339) (lf 81373390077966) (lf 120410953392339) (lf 120410953392339)) (node (lf 69826975227999) (lf 1107996566926999588) (lf 69826975227999) (lf 69826975227999)) (lf 9371927859933582409756))) (node (node (node (lf 7527046286980976582794) (lf 9371873825534146887724) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 67624193450011) (lf 141301337702468) (lf 67624193450011) (lf 67624193450011)) (node (lf 8389369947) (lf 1107963581578510350) (lf 8389369947) (lf 8389369947)) (node (lf 3178821) (lf 9076743951245441122378) (lf 3178821) (lf 3178821))) (node (node (lf 50031738724379) (lf 7896134315027861192776) (lf 50031738724379) (lf 50031738724379)) (node (lf 1548465) (lf 891794094777597960) (lf 1548465) (lf 1548465)) (node (lf 1621357445551554600) (lf 11141021734) (lf 1621357445551554600) (lf 1621357445551554600)) (lf 3441021)) (node (node (lf 1384489) (lf 141304022384648) (lf 1384489) (lf 1384489)) (node (lf 61028331806795) (lf 9395535884) (lf 61028331806795) (lf 61028331806795)) (node (lf 1684412239320891446) (lf 9224137733462011756570) (lf 1684412239320891446) (lf 1684412239320891446)) (lf 6715326497336932417564)) (node (node (lf 7010555477762724118670) (lf 17248370730) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 990910679573217428) (lf 108861181181966) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 2105599) (lf 7748524314949199642662) (lf 2105599) (lf 2105599)) (lf 7600896314765679738910)))) (node (node (node (node (lf 9933258885) (lf 7895990182247599030312) (lf 9933258885) (lf 9933258885)) (node (lf 12550856885) (lf 1157536165243994138) (lf 12550856885) (lf 12550856885)) (node (lf 1108007568553951430) (lf 1107963581577854990) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 3522833) (lf 1125993373518823466) (lf 3522833) (lf 3522833))) (node (node (lf 9346855575561) (lf 9150548926545760272430) (lf 9346855575561) (lf 9346855575561)) (node (lf 4094074909) (lf 1157562556744679498) (lf 4094074909) (lf 4094074909)) (node (lf 6376054863) (lf 81370840072212) (lf 6376054863) (lf 6376054863)) (lf 3342675)) (node (node (lf 51129237069837) (lf 9298239990318203011150) (lf 51129237069837) (lf 51129237069837)) (node (lf 117661570236615) (lf 1107970178647539720) (lf 117661570236615) (lf 117661570236615)) (node (lf 69826572574827) (lf 111063962566726) (lf 69826572574827) (lf 69826572574827)) (lf 9150287701274697891856)) (node (node (lf 102816082665643) (lf 17248141326) (lf 102816082665643) (lf 102816082665643)) (node (lf 131405532684431) (lf 7305658327697637818380) (lf 131405532684431) (lf 131405532684431)) (node (lf 68727732002907) (lf 945847186716147748) (lf 68727732002907) (lf 68727732002907)) (lf 9297933718055750565916))) (node (node (node (lf 10403029131) (lf 8855337967672552390696) (lf 10403029131) (lf 10403029131)) (node (lf 1499191) (lf 141303753916452) (lf 1499191) (lf 1499191)) (node (lf 1794139) (lf 8781415869095107444750) (lf 1794139) (lf 1794139)) (node (lf 3490079) (lf 1071950177588068394) (lf 3490079) (lf 3490079))) (node (node (lf 29139004497941) (lf 9372080995515052818484) (lf 29139004497941) (lf 29139004497941)) (node (lf 4228341791) (lf 1157562559697469558) (lf 4228341791) (lf 4228341791)) (node (lf 778321) (lf 93468823470106) (lf 778321) (lf 778321)) (lf 3178857)) (node (node (lf 10551960982613844549658) (lf 9372063014101892137072) (lf 10551960982613844549658) (lf 10551960982613844549658)) (node (lf 58829979623499) (lf 1125991174495322120) (lf 58829979623499) (lf 58829979623499)) (node (lf 139654084813006) (lf 137453047332946) (lf 139654084813006) (lf 139654084813006)) (lf 7822320286348798918672)) (node (node (lf 103915460059277) (lf 1157540562485264398) (lf 103915460059277) (lf 103915460059277)) (node (lf 14027448465) (lf 8781541968785162420236) (lf 14027448465) (lf 14027448465)) (node (lf 139654822838458) (lf 7785185316) (lf 139654822838458) (lf 139654822838458)) (lf 9371783744745506291740))) (node (node (node (lf 1207006484530167821) (lf 9372080988917983051816) (lf 1207006484530167821) (lf 1207006484530167821)) (node (lf 12416639145) (lf 1157533967294447658) (lf 12416639145) (lf 12416639145)) (node (lf 138003407855819) (lf 9224281842053018107918) (lf 138003407855819) (lf 138003407855819)) (node (lf 3309867) (lf 1126015363751493700) (lf 3309867) (lf 3309867))) (node (node (lf 7822230218758660702340) (lf 9298113878533520130106) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 516157) (lf 78067741605896) (lf 516157) (lf 516157)) (node (lf 2105561) (lf 852004) (lf 2105561) (lf 2105561)) (lf 3211639)) (node (node (lf 29140078370853) (lf 93469293232136) (lf 29140078370853) (lf 29140078370853)) (node (lf 51132458688581) (lf 1071967769371164680) (lf 51132458688581) (lf 51132458688581)) (node (lf 66528305913909) (lf 84669374955546) (lf 66528305913909) (lf 66528305913909)) (lf 7379481339386699038744)) (node (node (lf 131403519221931) (lf 88520618999828) (lf 131403519221931) (lf 131403519221931)) (node (lf 119861130453138) (lf 7453151216593801478158) (lf 119861130453138) (lf 119861130453138)) (node (lf 140204578889967) (lf 1126030756914511908) (lf 140204578889967) (lf 140204578889967)) (lf 8043537107742221467678))) (node (node (node (lf 2080514063) (lf 9298276000423524368428) (lf 2080514063) (lf 2080514063)) (node (lf 16845873339) (lf 141303753916484) (lf 16845873339) (lf 16845873339)) (node (lf 6241820701) (lf 9932406804) (lf 6241820701) (lf 6241820701)) (node (lf 3293509) (lf 9224444004624952574026) (lf 3293509) (lf 3293509))) (node (node (lf 120407060603027) (lf 8855392028460266979400) (lf 120407060603027) (lf 120407060603027)) (node (lf 1515681) (lf 81371645247496) (lf 1515681) (lf 1515681)) (node (lf 7449960491) (lf 108863060230186) (lf 7449960491) (lf 7449960491)) (lf 3359103)) (node (node (lf 57728185999397) (lf 141296639705100) (lf 57728185999397) (lf 57728185999397)) (node (lf 61028197556239) (lf 108861046964236) (lf 61028197556239) (lf 61028197556239)) (node (lf 140204310192311) (lf 1125984577425801242) (lf 140204310192311) (lf 140204310192311)) (lf 7600770212876601507868)) (node (node (lf 1450033) (lf 13288874054) (lf 1450033) (lf 1450033)) (node (lf 1761367) (lf 130851414065166) (lf 1761367) (lf 1761367)) (node (lf 3187075) (lf 9224263840848648126502) (lf 3187075) (lf 3187075)) (lf 9150422816960100646942)))) (node (node (node (node (lf 319503) (lf 9297942731852075089960) (lf 319503) (lf 319503)) (node (lf 102266796671122) (lf 1157560354500165658) (lf 102266796671122) (lf 102266796671122)) (node (lf 8120901705) (lf 7305658328797149446158) (lf 8120901705) (lf 8120901705)) (node (lf 3326229) (lf 8781541985277836836906) (lf 3326229) (lf 3326229))) (node (node (lf 97316511015053) (lf 9372062977818008420398) (lf 97316511015053) (lf 97316511015053)) (node (lf 8389107741) (lf 1157560358258262098) (lf 8389107741) (lf 8389107741)) (node (lf 8523603999) (lf 7748380189865518874644) (lf 8523603999) (lf 8523603999)) (lf 3408225)) (node (node (lf 103914386186381) (lf 9150566961834990714964) (lf 103914386186381) (lf 103914386186381)) (node (lf 1646665) (lf 111055640756232) (lf 1646665) (lf 1646665)) (node (lf 69826572574767) (lf 13288505414) (lf 69826572574767) (lf 69826572574767)) (lf 7526983229984559317008)) (node (node (lf 837765199746654346) (lf 747686058359308302) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 8781650092566125265038) (lf 7305676342096147333132) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 69827243499579) (lf 891806189405683748) (lf 69827243499579) (lf 69827243499579)) (lf 8043564128240474112028))) (node (node (node (lf 11476787339) (lf 9371864816135868874792) (lf 11476787339) (lf 11476787339)) (node (lf 16577405111) (lf 1157518573862993958) (lf 16577405111) (lf 16577405111)) (node (lf 50033349713947) (lf 78073110757390) (lf 50033349713947) (lf 50033349713947)) (node (lf 3260709) (lf 1071965570347876420) (lf 3260709) (lf 3260709))) (node (node (lf 1243039680132481045) (lf 9372026953419035902006) (lf 1243039680132481045) (lf 1243039680132481045)) (node (lf 8523341871) (lf 747674506507681800) (lf 8523341871) (lf 8523341871)) (node (lf 1056849) (lf 115459056353306) (lf 1056849) (lf 1056849)) (lf 3211631)) (node (node (lf 999903581619609754) (lf 17247830049) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 1486246157188956235) (lf 93466273333256) (lf 1486246157188956235) (lf 1486246157188956235)) (node (lf 139654017433774) (lf 16778215528) (lf 139654017433774) (lf 139654017433774)) (lf 9371873810140984098832)) (node (node (lf 12684992653) (lf 78073110470670) (lf 12684992653) (lf 12684992653)) (node (lf 14027399313) (lf 7748542315054057996300) (lf 14027399313) (lf 14027399313)) (node (lf 14020102025498824769596) (lf 108858631045156) (lf 14020102025498824769596) (lf 14020102025498824769596)) (lf 8043699236229295472668))) (node (node (node (lf 86321394720901) (lf 7822230229749414133804) (lf 86321394720901) (lf 86321394720901)) (node (lf 12416622745) (lf 141298653528106) (lf 12416622745) (lf 12416622745)) (node (lf 9224371956933029675210) (lf 9076743918260092289038) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3506477) (lf 9076707920249398837318) (lf 3506477) (lf 3506477))) (node (node (lf 10330573028833030774792) (lf 9371927876426256826426) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 499761) (lf 945833992576417800) (lf 499761) (lf 499761)) (node (lf 9445732885817342951584) (lf 16778215460) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3449251)) (node (node (lf 1368103) (lf 141300532297736) (lf 1368103) (lf 1368103)) (node (lf 114912724082829) (lf 1126030756914511880) (lf 114912724082829) (lf 114912724082829)) (node (lf 1675405039931916340) (lf 7748380193164053757978) (lf 1675405039931916340) (lf 1675405039931916340)) (lf 8043618169236979400728)) (node (node (lf 105015105904807) (lf 17248239642) (lf 105015105904807) (lf 105015105904807)) (node (lf 46734814781461) (lf 666610817961197582) (lf 46734814781461) (lf 46734814781461)) (node (lf 9445881521099733975230) (lf 891803990382641190) (lf 9445881521099733975230) (lf 9445881521099733975230)) (lf 8043555122140730982430))) (node (node (node (lf 3154370575) (lf 8855337970971087274030) (lf 3154370575) (lf 3154370575)) (node (lf 12819325083) (lf 108862456528966) (lf 12819325083) (lf 12819325083)) (node (lf 14832853197) (lf 108861583835156) (lf 14832853197) (lf 14832853197)) (lf 3162443)) (node (node (lf 120409073901723) (lf 9372026963314640552008) (lf 120409073901723) (lf 120409073901723)) (node (lf 2105505) (lf 11408850952) (lf 2105505) (lf 2105505)) (node (lf 2072817) (lf 130853293113386) (lf 2072817) (lf 2072817)) (lf 5756068777307456864272)) (node (node (lf 101166882300070) (lf 141296639967244) (lf 101166882300070) (lf 101166882300070)) (node (lf 131405666967755) (lf 130851279847436) (lf 131405666967755) (lf 131405666967755)) (node (lf 139654554370230) (lf 9224263834251578359834) (lf 139654554370230) (lf 139654554370230)) (lf 8855148809891132719132)) (node (node (lf 3288670225) (lf 17248632906) (lf 3288670225) (lf 3288670225)) (node (lf 65426781003847) (lf 6125012664882062114830) (lf 65426781003847) (lf 65426781003847)) (node (lf 3350935) (lf 9224281855247157641254) (lf 3350935) (lf 3350935)) (lf 8043699237328807100446)))) (node (node (node (node (lf 2751602697) (lf 9371765736944066543656) (lf 2751602697) (lf 2751602697)) (node (lf 12483739794) (lf 17247535140) (lf 12483739794) (lf 12483739794)) (node (lf 14564384969) (lf 8781397854696597929998) (lf 14564384969) (lf 14564384969)) (node (lf 3490073) (lf 7748542331546732412970) (lf 3490073) (lf 3490073))) (node (node (lf 936845490254913676) (lf 7600959377255090946100) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 16980091067) (lf 17247928424) (lf 16980091067) (lf 16980091067)) (node (lf 14967070879) (lf 9076545763175022510100) (lf 14967070879) (lf 14967070879)) (lf 3514795)) (node (node (lf 121508719730837) (lf 9372081013107238862932) (lf 121508719730837) (lf 121508719730837)) (node (lf 57729259970569) (lf 765703198936973320) (lf 57729259970569) (lf 57729259970569)) (node (lf 69826438094895) (lf 130855440597066) (lf 69826438094895) (lf 69826438094895)) (lf 6862963493724590800912)) (node (node (lf 102266259726474) (lf 88520216051726) (lf 102266259726474) (lf 102266259726474)) (node (lf 7583965261) (lf 891789696731480076) (lf 7583965261) (lf 7583965261)) (node (lf 140204713140443) (lf 1071950177184858148) (lf 140204713140443) (lf 140204713140443)) (lf 9371765730346996776988))) (node (node (node (lf 13624500363) (lf 9371900844932887904296) (lf 13624500363) (lf 13624500363)) (node (lf 1107989974287311014) (lf 1157540564095877158) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 138003542139091) (lf 8781541969884674048014) (lf 138003542139091) (lf 138003542139091)) (node (lf 3211559) (lf 945866977925742660) (lf 3211559) (lf 3211559))) (node (node (lf 86321931657349) (lf 8855337977568157040698) (lf 86321931657349) (lf 86321931657349)) (node (lf 12819325087) (lf 909804095508938760) (lf 12819325087) (lf 12819325087)) (node (lf 1827025) (lf 135250265948186) (lf 1827025) (lf 1827025)) (lf 3309935)) (node (node (lf 270367) (lf 81366075211784) (lf 270367) (lf 270367)) (node (lf 120410282221707) (lf 7785185288) (lf 120410282221707) (lf 120410282221707)) (node (lf 111225898279995991730552880) (lf 16509747316) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (lf 6346382606463792283672)) (node (node (lf 25841409253391) (lf 1157562552718147598) (lf 25841409253391) (lf 25841409253391)) (node (lf 1522266157846528083) (lf 9224281840953506480140) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 2089087) (lf 1126008766681628708) (lf 2089087) (lf 2089087)) (lf 8043735265026314502172))) (node (node (node (lf 112710479093893) (lf 8043618180232095678508) (lf 112710479093893) (lf 112710479093893)) (node (lf 67624059232299) (lf 1157560355573907498) (lf 67624059232299) (lf 67624059232299)) (node (lf 9224362949183415074970) (lf 1125977980356329486) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3473729) (lf 9224444002425929318470) (lf 3473729) (lf 3473729))) (node (node (lf 972878685320454292) (lf 9298276008120105762874) (lf 972878685320454292) (lf 972878685320454292)) (node (lf 1564849) (lf 1107963581577674760) (lf 1564849) (lf 1564849)) (node (lf 62129453998121) (lf 111061815083046) (lf 62129453998121) (lf 62129453998121)) (lf 3277179)) (node (node (lf 100067236446375) (lf 17247830024) (lf 100067236446375) (lf 100067236446375)) (node (lf 14027432077) (lf 639588120685297676) (lf 14027432077) (lf 14027432077)) (node (lf 69827109511223) (lf 7305676349792728727578) (lf 69827109511223) (lf 69827109511223)) (lf 9372080980121890029592)) (node (node (lf 131403384971407) (lf 17248337958) (lf 131403384971407) (lf 131403384971407)) (node (lf 119311307530389) (lf 9529753614) (lf 119311307530389) (lf 119311307530389)) (node (lf 1056895) (lf 1071947978161815590) (lf 1056895) (lf 1056895)) (lf 7822230222052832739358))) (node (node (node (lf 113811198713999) (lf 9150512897748741242926) (lf 113811198713999) (lf 113811198713999)) (node (lf 16845856939) (lf 1157560357452955718) (lf 16845856939) (lf 16845856939)) (node (lf 16980353237) (lf 130851816718356) (lf 16980353237) (lf 16980353237)) (lf 3342667)) (node (node (lf 8043618172539944263826) (lf 8043708269816829296716) (lf 8043618172539944263826) (lf 8043618172539944263826)) (node (lf 178125984563269) (lf 14093533192) (lf 178125984563269) (lf 178125984563269)) (node (lf 16980517037) (lf 13288128580) (lf 16980517037) (lf 16980517037)) (lf 6346382602065745772560)) (node (node (lf 12349472937) (lf 1157540562351046668) (lf 12349472937) (lf 12349472937)) (node (lf 122609439695047) (lf 6125012663782550487052) (lf 122609439695047) (lf 122609439695047)) (node (lf 140754200477912) (lf 1071941381495046170) (lf 140754200477912) (lf 140754200477912)) (lf 6641584557038233780252)) (node (node (lf 11879702697) (lf 15973228654) (lf 11879702697) (lf 11879702697)) (node (lf 122609976631495) (lf 747675606019506190) (lf 122609976631495) (lf 122609976631495)) (node (lf 3514795) (lf 9076870032243798425638) (lf 3514795) (lf 3514795)) (lf 9150566932148176764958))))) (node (node (node (node (node (lf 1204363) (lf 7379481348182792060968) (lf 1204363) (lf 1204363)) (node (lf 11879653521) (lf 16778535034) (lf 11879653521) (lf 11879653521)) (node (lf 1108007568621101266) (lf 78072305188878) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 3440913) (lf 945849385739649066) (lf 3440913) (lf 3440913))) (node (node (lf 927837191354318991) (lf 9298113871936450363438) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 4094124077) (lf 1157555959674814538) (lf 4094124077) (lf 4094124077)) (node (lf 6376087631) (lf 81368424153108) (lf 6376087631) (lf 6376087631)) (lf 3227987)) (node (node (lf 15944730714125) (lf 9298140911126400680014) (lf 15944730714125) (lf 15944730714125)) (node (lf 5839118407) (lf 16778215432) (lf 5839118407) (lf 5839118407)) (node (lf 16980222125) (lf 950340) (lf 16980222125) (lf 16980222125)) (lf 7822122127965194256400)) (node (node (lf 1342130966160048171) (lf 1157562552583929868) (lf 1342130966160048171) (lf 1342130966160048171)) (node (lf 131405532717199) (lf 945832893064970252) (lf 131405532717199) (lf 131405532717199)) (node (lf 69827377979499) (lf 765703198936973348) (lf 69827377979499) (lf 69827377979499)) (lf 7822194192156302082076))) (node (node (node (lf 40134926016521) (lf 9297996775047603634216) (lf 40134926016521) (lf 40134926016521)) (node (lf 12416622741) (lf 17247830052) (lf 12416622741) (lf 12416622741)) (node (lf 14564368537) (lf 7453250295785603809294) (lf 14564368537) (lf 14564368537)) (node (lf 3490077) (lf 9224281857446180896810) (lf 3490077) (lf 3490077))) (node (node (lf 14161240211) (lf 8855392017465150701620) (lf 14161240211) (lf 14161240211)) (node (lf 16980091037) (lf 1157562559160598638) (lf 16980091037) (lf 16980091037)) (node (lf 14966972575) (lf 8781559987581718446100) (lf 14966972575) (lf 14966972575)) (lf 3260771)) (node (node (lf 34636696870927) (lf 9298276025712291807322) (lf 34636696870927) (lf 34636696870927)) (node (lf 118761216090310) (lf 91266444738568) (lf 118761216090310) (lf 118761216090310)) (node (lf 140203907735727) (lf 130855977467986) (lf 140203907735727) (lf 140203907735727)) (lf 7822230214356251344912)) (node (node (lf 11068316686594672508940) (lf 945833992576573454) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 14027448525) (lf 1125976880844406796) (lf 14027448525) (lf 14027448525)) (node (lf 139654890217658) (lf 115454224400420) (lf 139654890217658) (lf 139654890217658)) (lf 8855274910680699322396))) (node (node (node (lf 42334217805837) (lf 9372026945722454507560) (lf 42334217805837) (lf 42334217805837)) (node (lf 8120639529) (lf 1157560355305472038) (lf 8120639529) (lf 8120639529)) (node (lf 122610245066907) (lf 8781559984283183562766) (lf 122610245066907) (lf 122610245066907)) (node (lf 3195179) (lf 1126010965704917060) (lf 3195179) (lf 3195179))) (node (node (lf 6641530511650192507012) (lf 9371873833230728282170) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 12819226783) (lf 1125976880843948040) (lf 12819226783) (lf 12819226783)) (node (lf 2105565) (lf 13288128548) (lf 2105565) (lf 2105565)) (lf 3277173)) (node (node (lf 1319069) (lf 10804822024) (lf 1319069) (lf 1319069)) (node (lf 119860593516682) (lf 108859436351496) (lf 119860593516682) (lf 119860593516682)) (node (lf 1153054011731607728) (lf 891797393312612378) (lf 1153054011731607728) (lf 1153054011731607728)) (lf 8043492068447412797464)) (node (node (lf 91277957943850287122169870) (lf 141297176838164) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 119861130461395) (lf 6124985643284297842702) (lf 119861130461395) (lf 119861130461395)) (node (lf 69826975227967) (lf 1126010965704917028) (lf 69826975227967) (lf 69826975227967)) (lf 9372026939125384740892))) (node (node (node (lf 7527046286980775231620) (lf 9150539918246993887276) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 67623924883483) (lf 17247830084) (lf 67623924883483) (lf 67623924883483)) (node (lf 6241869853) (lf 1125977980356427790) (lf 6241869853) (lf 6241869853)) (node (lf 3195205) (lf 9224317903835385970762) (lf 3195205) (lf 3195205))) (node (node (lf 50031738740763) (lf 8855365006862502707272) (lf 50031738740763) (lf 50031738740763)) (node (lf 1548449) (lf 909808493555515400) (lf 1548449) (lf 1548449)) (node (lf 1621361843598065704) (lf 135251071254566) (lf 1621361843598065704) (lf 1621361843598065704)) (lf 3473789)) (node (node (lf 22542605918217) (lf 1157503178955145228) (lf 22542605918217) (lf 22542605918217)) (node (lf 61028197556295) (lf 91268860657676) (lf 61028197556295) (lf 61028197556295)) (node (lf 1684415537855774774) (lf 891797393312874522) (lf 1684415537855774774) (lf 1684415537855774774)) (lf 6862900449926877265948)) (node (node (lf 8781505959783715651750) (lf 1318980) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 118761551708308) (lf 111060204470286) (lf 118761551708308) (lf 118761551708308)) (node (lf 2105597) (lf 891803992664358950) (lf 2105597) (lf 2105597)) (lf 7822257243650597011486)))) (node (node (node (node (lf 122889) (lf 8043564134837543878696) (lf 122889) (lf 122889)) (node (lf 12282405011) (lf 1157540563290570778) (lf 12282405011) (lf 12282405011)) (node (lf 5973401685) (lf 1125977980355772430) (lf 5973401685) (lf 5973401685)) (node (lf 3178773) (lf 7453376411968333201450) (lf 3178773) (lf 3178773))) (node (node (lf 82209907429036952849072140) (lf 9371927869829187059758) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 8389107765) (lf 141301337882706) (lf 8389107765) (lf 8389107765)) (node (lf 8523604055) (lf 81371645378580) (lf 8523604055) (lf 8523604055)) (lf 3359063)) (node (node (lf 85837127663781805736280084) (lf 9372026966613175435342) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 13826064583) (lf 91262015537160) (lf 13826064583) (lf 13826064583)) (node (lf 62129856929871) (lf 115462009143366) (lf 62129856929871) (lf 62129856929871)) (lf 9371648630159615164432)) (node (node (lf 96218878664843) (lf 1157509776159227918) (lf 96218878664843) (lf 96218878664843)) (node (lf 8781650092566125297862) (lf 7748380185467472363532) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 68727732002875) (lf 91266444738596) (lf 68727732002875) (lf 68727732002875)) (lf 9371720694350722990108))) (node (node (node (lf 11476770955) (lf 9150485872852442087464) (lf 11476770955) (lf 11476770955)) (node (lf 65424767508519) (lf 137449758998564) (lf 65424767508519) (lf 65424767508519)) (node (lf 67626206978131) (lf 765690009763528718) (lf 67626206978131) (lf 67626206978131)) (node (lf 3178789) (lf 9224443987032766529578) (lf 3178789) (lf 3178789))) (node (node (lf 46731190542357) (lf 8043618185729653817398) (lf 46731190542357) (lf 46731190542357)) (node (lf 8523341883) (lf 666609712007053320) (lf 8523341883) (lf 8523341883)) (node (lf 761945) (lf 10335322138) (lf 761945) (lf 761945)) (lf 3211625)) (node (node (lf 86441664369572614550798350) (lf 9372081028500401651824) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 12175328519692063703115) (lf 891806189405683720) (lf 12175328519692063703115) (lf 12175328519692063703115)) (node (lf 139654084812974) (lf 15972810856) (lf 139654084812974) (lf 139654084812974)) (lf 7822338300747308433424)) (node (node (lf 12684992683) (lf 88520216346638) (lf 12684992683) (lf 12684992683)) (node (lf 14027432137) (lf 891789699818504204) (lf 14027432137) (lf 14027432137)) (node (lf 2072701) (lf 135247849619492) (lf 2072701) (lf 2072701)) (lf 8043681221830785957916))) (node (node (node (lf 86321394720907) (lf 7600842279266732589100) (lf 86321394720907) (lf 86321394720907)) (node (lf 12416639129) (lf 1157536166317735978) (lf 12416639129) (lf 12416639129)) (node (lf 120410684874907) (lf 945833994053369870) (lf 120410684874907) (lf 120410684874907)) (node (lf 3326251) (lf 130849669234756) (lf 3326251) (lf 3326251))) (node (node (lf 7822230220957683957892) (lf 8855419042361449857082) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 516153) (lf 747675606019325960) (lf 516153) (lf 516153)) (node (lf 1777825) (lf 15972810788) (lf 1777825) (lf 1777825)) (lf 3252619)) (node (node (lf 160531650773029) (lf 141298653020168) (lf 160531650773029) (lf 160531650773029)) (node (lf 42336231399437) (lf 111058459639816) (lf 42336231399437) (lf 42336231399437)) (node (lf 68727329169461) (lf 84670180261914) (lf 68727329169461) (lf 68727329169461)) (lf 7379508360984463310872)) (node (node (lf 97318524477583) (lf 1157555956050935828) (lf 97318524477583) (lf 97318524477583)) (node (lf 1744981) (lf 7748299121773691174926) (lf 1744981) (lf 1744981)) (node (lf 140204578824415) (lf 1126035154961088548) (lf 140204578824415) (lf 140204578824415)) (lf 9150341752166807830558))) (node (node (node (lf 25840603766799) (lf 7822230230848925761582) (lf 25840603766799) (lf 25840603766799)) (node (lf 103916399583387) (lf 141304022384708) (lf 103916399583387) (lf 103916399583387)) (node (lf 8389369933) (lf 91269397528596) (lf 8389369933) (lf 8389369933)) (node (lf 3342661) (lf 9224444009022999085138) (lf 3342661) (lf 3342661))) (node (node (lf 120409073885339) (lf 9150539933640156676168) (lf 120409073885339) (lf 120409073885339)) (node (lf 2105529) (lf 10334978056) (lf 2105529) (lf 2105529)) (node (lf 8255266891) (lf 111062083518506) (lf 8255266891) (lf 8255266891)) (lf 3383707)) (node (node (lf 57727112224777) (lf 1157516373094875148) (lf 57727112224777) (lf 57727112224777)) (node (lf 61028197523471) (lf 111060070252556) (lf 61028197523471) (lf 61028197523471)) (node (lf 139654621749462) (lf 7453376403172240179226) (lf 139654621749462) (lf 139654621749462)) (lf 7822131141761518780444)) (node (node (lf 3288719405) (lf 13288611910) (lf 3288719405) (lf 3288719405)) (node (lf 48934106587207) (lf 9530408974) (lf 48934106587207) (lf 48934106587207)) (node (lf 3219847) (lf 909818391173873702) (lf 3219847) (lf 3219847)) (lf 9297996769550045495326)))) (node (node (node (node (lf 581647) (lf 9371729708147047514152) (lf 581647) (lf 581647)) (node (lf 12483739828) (lf 141298384551972) (lf 12483739828) (lf 12483739828)) (node (lf 5973286937) (lf 7453232281387094294542) (lf 5973286937) (lf 5973286937)) (node (lf 3408153) (lf 891806192492920874) (lf 3408153) (lf 3408153))) (node (node (lf 114908697059469) (lf 9372080992216517935150) (lf 114908697059469) (lf 114908697059469)) (node (lf 12685107381) (lf 1157562557281550418) (lf 12685107381) (lf 12685107381)) (node (lf 14967070935) (lf 747678908983590932) (lf 14967070935) (lf 14967070935)) (lf 3440993)) (node (node (lf 121506572230797) (lf 9150666041026793046100) (lf 121506572230797) (lf 121506572230797)) (node (lf 57729259987013) (lf 130849265975304) (lf 57729259987013) (lf 57729259987013)) (node (lf 62129856700463) (lf 135253218738246) (lf 62129856700463) (lf 62129856700463)) (lf 8043492064049366286352)) (node (node (lf 102266259734699) (lf 1157516373229092878) (lf 102266259734699) (lf 102266259734699)) (node (lf 1712209) (lf 7453250294686092181516) (lf 1712209) (lf 1712209)) (node (lf 13946306041455445884986) (lf 909820588183601188) (lf 13946306041455445884986) (lf 13946306041455445884986)) (lf 7822230220953321111580))) (node (node (node (lf 13624270987) (lf 8855392010868080934952) (lf 13624270987) (lf 13624270987)) (node (lf 12819292327) (lf 141298384797734) (lf 12819292327) (lf 12819292327)) (node (lf 67626072694811) (lf 7453376396575170412558) (lf 67626072694811) (lf 67626072694811)) (node (lf 3309861) (lf 108859436351556) (lf 3309861) (lf 3309861))) (node (node (lf 1243039680132513813) (lf 9372062982216054931510) (lf 1243039680132513813) (lf 1243039680132513813)) (node (lf 8523341855) (lf 765688905285599240) (lf 8523341855) (lf 8523341855)) (node (lf 106390194915959185433296928) (lf 10335617050) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3244399)) (node (node (lf 8191210140627843104910) (lf 76968028635144) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1486246157188972619) (lf 1125993373518610440) (lf 1486246157188972619) (lf 1486246157188972619)) (node (lf 1974385) (lf 15972860014) (lf 1974385) (lf 1974385)) (lf 9372026932528314974224)) (node (node (lf 846773498580123788) (lf 88520216444942) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 16174948497) (lf 8781559983183671934988) (lf 16174948497) (lf 16174948497)) (node (lf 16980599005) (lf 1071965570347876388) (lf 16980599005) (lf 16980599005)) (lf 8855355975473992138780))) (node (node (node (lf 95117487743109) (lf 9150395803058917769260) (lf 95117487743109) (lf 95117487743109)) (node (lf 16711622837) (lf 1157555957527330858) (lf 16711622837) (lf 16711622837)) (node (lf 8191345281055680184474) (lf 9224317870850037137422) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3522861) (lf 9224281872839343685702) (lf 3522861) (lf 3522861))) (node (node (lf 84628054252200188107194376) (lf 9150666026733141884986) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 96718788214909369626001440) (lf 78072305008648) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 2900074) (lf 93469628776486) (lf 2900074) (lf 2900074)) (lf 3187075)) (node (node (lf 3154452519) (lf 111059332055048) (lf 3154452519) (lf 3154452519)) (node (lf 14832738507) (lf 78074720927756) (lf 14832738507) (lf 14832738507)) (node (lf 1675407238955171892) (lf 9076545766473557393434) (lf 1675407238955171892) (lf 1675407238955171892)) (lf 7822338305145354944536)) (node (node (lf 96218744414351) (lf 1318948) (lf 96218744414351) (lf 96218744414351)) (node (lf 64327135158293) (lf 9076464695083194810382) (lf 64327135158293) (lf 64327135158293)) (node (lf 9445881521099197104318) (lf 909818389160558630) (lf 9445881521099197104318) (lf 9445881521099197104318)) (lf 6862972508620426952734))) (node (node (node (lf 5301854223) (lf 9150485876150976970798) (lf 5301854223) (lf 5301854223)) (node (lf 16845889723) (lf 141300532576326) (lf 16845889723) (lf 16845889723)) (node (lf 16980353243) (lf 111060607123476) (lf 16980353243) (lf 16980353243)) (lf 3195211)) (node (node (lf 120409073868947) (lf 9298276015816687157320) (lf 120409073868947) (lf 120409073868947)) (node (lf 9445588753034933305504) (lf 557064) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 1974477) (lf 11409457194) (lf 1974477) (lf 1974477)) (lf 7379382255796850196496)) (node (node (lf 101166882300070) (lf 1157533965281181708) (lf 101166882300070) (lf 101166882300070)) (node (lf 114912858300559) (lf 9396191244) (lf 114912858300559) (lf 114912858300559)) (node (lf 66528440393833) (lf 9224281848650087874586) (lf 66528440393833) (lf 66528440393833)) (lf 9150296715071022415900)) (node (node (lf 7583703081) (lf 14094180434) (lf 7583703081) (lf 7583703081)) (node (lf 12618104422856315822150) (lf 7305604285601620901902) (lf 12618104422856315822150) (lf 12618104422856315822150)) (node (lf 3416479) (lf 945847188998209574) (lf 3416479) (lf 3416479)) (lf 9371873817837565493278)))) (node (node (node (node (lf 2751668233) (lf 7379535391378320605224) (lf 2751668233) (lf 2751668233)) (node (lf 1482805) (lf 141300532297764) (lf 1482805) (lf 1482805)) (node (lf 16711885015) (lf 747675611254013966) (lf 16711885015) (lf 16711885015)) (node (lf 3522841) (lf 909820590197129258) (lf 3522841) (lf 3522841))) (node (node (lf 10403094675) (lf 7822320306140008218676) (lf 10403094675) (lf 10403094675)) (node (lf 12685058221) (lf 141303753916520) (lf 12685058221) (lf 12685058221)) (node (lf 14967038159) (lf 7305676346494193844244) (lf 14967038159) (lf 14967038159)) (lf 3539297)) (node (node (lf 6936696433977169445004) (lf 9372026971011221946454) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 118761216090310) (lf 91264028819464) (lf 118761216090310) (lf 118761216090310)) (node (lf 13503584177088541573166) (lf 13556940874) (lf 13503584177088541573166) (lf 13503584177088541573166)) (lf 7379472327789397770256)) (node (node (lf 1417261) (lf 141296774184974) (lf 1417261) (lf 1417261)) (node (lf 5436448785) (lf 909804095509397516) (lf 5436448785) (lf 5436448785)) (node (lf 140204713140411) (lf 93466273333284) (lf 140204713140411) (lf 140204713140411)) (lf 7527109337371195686940))) (node (node (node (lf 1155085) (lf 9298140890235679752232) (lf 1155085) (lf 1155085)) (node (lf 3825655833) (lf 91270270484518) (lf 3825655833) (lf 3825655833)) (node (lf 121510733439131) (lf 891790799330131982) (lf 121510733439131) (lf 121510733439131)) (node (lf 3227943) (lf 111057654333508) (lf 3227943) (lf 3227943))) (node (node (lf 117110136316053) (lf 9150485882748046737466) (lf 117110136316053) (lf 117110136316053)) (node (lf 17114325179) (lf 945832893064773640) (lf 17114325179) (lf 17114325179)) (node (lf 2105567) (lf 137449289236506) (lf 2105567) (lf 2105567)) (lf 3457393)) (node (node (lf 270365) (lf 88520618311688) (lf 270365) (lf 270365)) (node (lf 119860593524939) (lf 135247849619464) (lf 119860593524939) (lf 119860593524939)) (node (lf 13577380161131920359472) (lf 16778215540) (lf 13577380161131920359472) (lf 13577380161131920359472)) (lf 6862891440528599253016)) (node (node (lf 61026049810471) (lf 10805739540) (lf 61026049810471) (lf 61026049810471)) (node (lf 185823237144659) (lf 9224317869750525509644) (lf 185823237144659) (lf 185823237144659)) (node (lf 69827243729007) (lf 945866977925742628) (lf 69827243729007) (lf 69827243729007)) (lf 8855419025868775440412))) (node (node (node (lf 6346382602072256233604) (lf 7822338316140471222316) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 67624059232283) (lf 1157562554597195818) (lf 67624059232283) (lf 67624059232283)) (node (lf 1810525) (lf 1071934784425279502) (lf 1810525) (lf 1810525)) (node (lf 3506497) (lf 945866979402203210) (lf 3506497) (lf 3506497))) (node (node (lf 1269787) (lf 9372062984415078187066) (lf 1269787) (lf 1269787)) (node (lf 1564833) (lf 9932275720) (lf 1564833) (lf 1564833)) (node (lf 66527500509225) (lf 115459861659686) (lf 66527500509225) (lf 66527500509225)) (lf 3375485)) (node (node (lf 11678318759) (lf 141303216979976) (lf 11678318759) (lf 11678318759)) (node (lf 14832738445) (lf 9076437672385918910476) (lf 14832738445) (lf 14832738445)) (node (lf 66528440148023) (lf 765696606027989018) (lf 66528440148023) (lf 66528440148023)) (lf 6198817663272125448220)) (node (node (lf 105015105872015) (lf 11408850977) (lf 105015105872015) (lf 105015105872015)) (node (lf 121510330785941) (lf 91268994875406) (lf 121510330785941) (lf 121510330785941)) (node (lf 1056893) (lf 91267250290726) (lf 1056893) (lf 1056893)) (lf 6863008537417445982238))) (node (node (node (lf 113811198828687) (lf 9298086850338686091310) (lf 113811198828687) (lf 113811198828687)) (node (lf 16845856923) (lf 1157562556476244038) (lf 16845856923) (lf 16845856923)) (node (lf 14832803997) (lf 9933062164) (lf 14832803997) (lf 14832803997)) (lf 3391821)) (node (node (lf 8043618172539944263818) (lf 9371900864724097204300) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 178126521434181) (lf 851976) (lf 178126521434181) (lf 178126521434181)) (node (lf 16174915757) (lf 13556596804) (lf 16174915757) (lf 16174915757)) (lf 6420169578360718196752)) (node (node (lf 1400875) (lf 141296640262156) (lf 1400875) (lf 1400875)) (node (lf 131405532717255) (lf 7305604284502109274124) (lf 131405532717255) (lf 131405532717255)) (node (lf 140754200477880) (lf 9076870025646728658970) (lf 140754200477880) (lf 140754200477880)) (lf 6862945485923151052828)) (node (node (lf 11879702673) (lf 17248927854) (lf 11879702673) (lf 11879702673)) (node (lf 135804653068499) (lf 765690004797423630) (lf 135804653068499) (lf 135804653068499)) (node (lf 3547567) (lf 9224443984833743274022) (lf 3547567) (lf 3547567)) (lf 9298140884738121613342))))) (node (node (node (node (node (lf 9799024772) (lf 7600842277067709333544) (lf 9799024772) (lf 9799024772)) (node (lf 16174686377) (lf 17249026170) (lf 16174686377) (lf 16174686377)) (node (lf 1108004270019068102) (lf 1071934784022020110) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 3457297) (lf 1071950177185071146) (lf 3457297) (lf 3457297))) (node (node (lf 927837191354310794) (lf 9371900848231422787630) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 4094124061) (lf 141300801110090) (lf 4094124061) (lf 4094124061)) (node (lf 8523604059) (lf 891794094777729044) (lf 8523604059) (lf 8523604059)) (lf 3277139)) (node (node (lf 33537051025429) (lf 9371927887421373104206) (lf 33537051025429) (lf 33537051025429)) (node (lf 1468220762757857351) (lf 891797393312530440) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 138554572898476) (lf 16509747268) (lf 138554572898476) (lf 138554572898476)) (lf 8043483056850111528976)) (node (node (lf 1342130966965354539) (lf 725160913396727822) (lf 1342130966965354539) (lf 1342130966965354539)) (node (lf 131406606491847) (lf 76973598867468) (lf 131406606491847) (lf 131406606491847)) (node (lf 69827377979483) (lf 91264028819492) (lf 69827377979483) (lf 69827377979483)) (lf 8043555121041219354652))) (node (node (node (lf 40134926082057) (lf 9371783751342576058408) (lf 40134926082057) (lf 40134926082057)) (node (lf 12685058197) (lf 141303216980004) (lf 12685058197) (lf 12685058197)) (node (lf 16711885001) (lf 7748398200965493506062) (lf 16711885001) (lf 16711885001)) (node (lf 3359007) (lf 8781596028473365381162) (lf 3359007) (lf 3359007))) (node (node (lf 1728659) (lf 9150539922645040398388) (lf 1728659) (lf 1728659)) (node (lf 4228341815) (lf 141303753916532) (lf 4228341815) (lf 4228341815)) (node (lf 17114587295) (lf 10335059994) (lf 17114587295) (lf 17114587295)) (lf 3309923)) (node (node (lf 52228882915343) (lf 9372063002007264231514) (lf 52228882915343) (lf 52228882915343)) (node (lf 14497218761) (lf 1071947978161569800) (lf 14497218761) (lf 14497218761)) (node (lf 132507191861423) (lf 14093811794) (lf 132507191861423) (lf 132507191861423)) (lf 7527109330774125920272)) (node (node (lf 97318390292621) (lf 945844441963970574) (lf 97318390292621) (lf 97318390292621)) (node (lf 14027448521) (lf 7748524300655548481548) (lf 14027448521) (lf 14027448521)) (node (lf 1144052860663316666) (lf 6979878948) (lf 1144052860663316666) (lf 1144052860663316666)) (lf 9150422815860589019164))) (node (node (node (lf 1207006483456327693) (lf 9298275998224501112872) (lf 1207006483456327693) (lf 1207006483456327693)) (node (lf 8120639513) (lf 1157562554328760358) (lf 8120639513) (lf 8120639513)) (node (lf 138003676356811) (lf 909805197839646734) (lf 138003676356811) (lf 138003676356811)) (node (lf 3244331) (lf 115455700910148) (lf 3244331) (lf 3244331))) (node (node (lf 7822122132367603810436) (lf 8043735281518988918842) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 17114325167) (lf 9529573384) (lf 17114325167) (lf 17114325167)) (node (lf 1810593) (lf 13556596772) (lf 1810593) (lf 1810593)) (lf 3309941)) (node (node (lf 1319065) (lf 91270269943816) (lf 1319065) (lf 1319065)) (node (lf 1679437) (lf 1126008766681628680) (lf 1679437) (lf 1679437)) (node (lf 68727597867093) (lf 909811792090529818) (lf 68727597867093) (lf 68727597867093)) (lf 6641584554839210524696)) (node (node (lf 97318524510375) (lf 1157536164841340948) (lf 97318524510375) (lf 97318524510375)) (node (lf 117661972979858) (lf 6272559595874242691086) (lf 117661972979858) (lf 117661972979858)) (node (lf 115457138711704186634616894) (lf 115456506216484) (lf 115457138711704186634616894) (lf 115457138711704186634616894)) (lf 9372080982320913285148))) (node (node (node (lf 7527046286980976582788) (lf 9298113870836938735660) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 12685107371) (lf 141303216980036) (lf 12685107371) (lf 12685107371)) (node (lf 6241820749) (lf 9224480000436622770190) (lf 6241820749) (lf 6241820749)) (node (lf 3227973) (lf 1071967769371410506) (lf 3227973) (lf 3227973))) (node (node (lf 1270064576834289691) (lf 9371873840927309676616) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 2105533) (lf 81370839941128) (lf 2105533) (lf 2105533)) (node (lf 8255299691) (lf 137450094542886) (lf 8255299691) (lf 8255299691)) (lf 3506557)) (node (node (lf 57727112241189) (lf 10805673996) (lf 57727112241189) (lf 57727112241189)) (node (lf 43435743043599) (lf 93467883945996) (lf 43435743043599) (lf 43435743043599)) (node (lf 140204444672183) (lf 909811792090791962) (lf 140204444672183) (lf 140204444672183)) (lf 7379409283991684235292)) (node (node (lf 8781505959783715651726) (lf 2105412) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 120960574963860) (lf 115458251046926) (lf 120960574963860) (lf 120960574963860)) (node (lf 2105593) (lf 8781541983078813581350) (lf 2105593) (lf 2105593)) (lf 8043618172535514284062)))) (node (node (node (node (lf 319497) (lf 8855220874082240544808) (lf 319497) (lf 319497)) (node (lf 12550840467) (lf 141297579786266) (lf 12550840467) (lf 12550840467)) (node (lf 5973401673) (lf 6272640660667535507470) (lf 5973401673) (lf 5973401673)) (node (lf 3277077) (lf 7748524317148222898218) (lf 3277077) (lf 3277077))) (node (node (lf 82209907429036952849072136) (lf 9150666020136072118318) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 4094009373) (lf 1157555960211685458) (lf 4094009373) (lf 4094009373)) (node (lf 6376054815) (lf 747678906567671828) (lf 6376054815) (lf 6376054815)) (lf 3318163)) (node (node (lf 85837127663781805736230924) (lf 9372062995410194464846) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 14362935495) (lf 4563697672) (lf 14362935495) (lf 14362935495)) (node (lf 62129856929839) (lf 13288407110) (lf 62129856929839) (lf 62129856929839)) (lf 6346391609265000529936)) (node (node (lf 102815948431499) (lf 88520215789582) (lf 102815948431499) (lf 102815948431499)) (node (lf 8191291231262545068174) (lf 9076545758776975998988) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 68727731871803) (lf 1107976775717404708) (lf 68727731871803) (lf 68727731871803)) (lf 7527055294175667142684))) (node (node (node (lf 13624254603) (lf 9298059825442386935848) (lf 13624254603) (lf 13624254603)) (node (lf 65425170161703) (lf 141304022384676) (lf 65425170161703) (lf 65425170161703)) (node (lf 52232909840411) (lf 9076563774274997141518) (lf 52232909840411) (lf 52232909840411)) (node (lf 3195173) (lf 1125993373519216682) (lf 3195173) (lf 3195173))) (node (node (lf 46732801155093) (lf 9371846809433940754486) (lf 46732801155093) (lf 46732801155093)) (node (lf 4228309023) (lf 9395339272) (lf 4228309023) (lf 4228309023)) (node (lf 761937) (lf 108861986488346) (lf 761937) (lf 761937)) (lf 3260777)) (node (node (lf 10551960982613844549646) (lf 9372081032898448162936) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 1486237360290627659) (lf 909820588183601160) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 131957436039342) (lf 950376) (lf 131957436039342) (lf 131957436039342)) (lf 7896125277042280857616)) (node (node (lf 11611234445) (lf 141296774479886) (lf 11611234445) (lf 11611234445)) (node (lf 14027432081) (lf 9076689873965052117004) (lf 14027432081) (lf 14027432081)) (node (lf 68727732084829) (lf 137447141310500) (lf 68727732084829) (lf 68727732084829)) (lf 7822338307344378200092))) (node (node (node (lf 95118293049483) (lf 8855220876281263800364) (lf 95118293049483) (lf 95118293049483)) (node (lf 16711622839) (lf 1157540564364312618) (lf 16711622839) (lf 16711622839)) (node (lf 138003407855771) (lf 8781596013080202592270) (lf 138003407855771) (lf 138003407855771)) (node (lf 3375405) (lf 7748542346939895201862) (lf 3375405) (lf 3375405))) (node (node (lf 7822230220957885309060) (lf 9150566947541339553850) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 516145) (lf 891790796242665480) (lf 516145) (lf 516145)) (node (lf 2105553) (lf 950308) (lf 2105553) (lf 2105553)) (lf 3277175)) (node (node (lf 160532187643941) (lf 17247535112) (lf 160532187643941) (lf 160532187643941)) (node (lf 12249052440094493458444) (lf 1107996566926999560) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 1675407239156768852) (lf 1125984577425539098) (lf 1675407239156768852) (lf 1675407239156768852)) (lf 7822230218754297856024)) (node (node (lf 131403519221927) (lf 141297177231380) (lf 131403519221927) (lf 131403519221927)) (node (lf 51132995625029) (lf 666610817155891214) (lf 51132995625029) (lf 51132995625029)) (node (lf 140204578824383) (lf 765703200681836582) (lf 140204578824383) (lf 140204578824383)) (lf 6862963501421172195358))) (node (node (node (lf 43432789811215) (lf 9371783754641110941742) (lf 43432789811215) (lf 43432789811215)) (node (lf 138001394393259) (lf 1157536168196784198) (lf 138001394393259) (lf 138001394393259)) (node (lf 8389369885) (lf 93468420816916) (lf 8389369885) (lf 8389369885)) (node (lf 3211591) (lf 9224480053213180903534) (lf 3211591) (lf 3211591))) (node (node (lf 102815008776339) (lf 9150566955237920948296) (lf 102815008776339) (lf 102815008776339)) (node (lf 1450145) (lf 294920) (lf 1450145) (lf 1450145)) (node (lf 8255266859) (lf 115460130095146) (lf 8255266859) (lf 8255266859)) (lf 3473791)) (node (node (lf 89462576903014139050622984) (lf 765700456734605324) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 100948774286038799349235726) (lf 115458116829196) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 139654621749430) (lf 7748524308352129875994) (lf 139654621749430) (lf 139654621749430)) (lf 7895918118056491204636)) (node (node (lf 3288703017) (lf 17248600134) (lf 3288703017) (lf 3288703017)) (node (lf 65426915254355) (lf 135249460641806) (lf 65426915254355) (lf 65426915254355)) (node (lf 3252619) (lf 8781559997477323096102) (lf 3252619) (lf 3252619)) (lf 9371783745845017919518)))) (node (node (node (node (lf 581671) (lf 7379508369780556333096) (lf 581671) (lf 581671)) (node (lf 12215287954) (lf 141298653020196) (lf 12215287954) (lf 12215287954)) (node (lf 8120901657) (lf 7748380186566983991310) (lf 8120901657) (lf 8120901657)) (node (lf 3424537) (lf 9076689890457726533674) (lf 3424537) (lf 3424537))) (node (node (lf 7674638256168252850316) (lf 9371765743541136310324) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 12685107373) (lf 141303216980072) (lf 12685107373) (lf 12685107373)) (node (lf 14967070927) (lf 8781397857995132813332) (lf 14967070927) (lf 14967070927)) (lf 3473761)) (node (node (lf 103914386137229) (lf 9372026969911710318676) (lf 103914386137229) (lf 103914386137229)) (node (lf 40136939708425) (lf 7784923144) (lf 40136939708425) (lf 40136939708425)) (node (lf 69826438324303) (lf 137452242026566) (lf 69826438324303) (lf 69826438324303)) (lf 7379454313390888255504)) (node (node (lf 95669055742090) (lf 765700456868823054) (lf 95669055742090) (lf 95669055742090)) (node (lf 5436465169) (lf 7748398199865981878284) (lf 5436465169) (lf 5436465169)) (node (lf 13946297033705294348346) (lf 945849385739436068) (lf 13946297033705294348346) (lf 13946297033705294348346)) (lf 6863008536317934354460))) (node (node (node (lf 11476885643) (lf 9150539916047970631720) (lf 11476885643) (lf 11476885643)) (node (lf 16577454263) (lf 1157533967026012198) (lf 16577454263) (lf 16577454263)) (node (lf 67626072629275) (lf 7748524301755060109326) (lf 67626072629275) (lf 67626072629275)) (node (lf 3326245) (lf 1107994367903711300) (lf 3326245) (lf 3326245))) (node (node (lf 99516339626131) (lf 9372080996614564446262) (lf 99516339626131) (lf 99516339626131)) (node (lf 12819325111) (lf 76970377445384) (lf 12819325111) (lf 12819325111)) (node (lf 1827037) (lf 130852219371546) (lf 1827037) (lf 1827037)) (lf 3260783)) (node (node (lf 999903581619609742) (lf 76974471086088) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 120410416455883) (lf 108856349327368) (lf 120410416455883) (lf 120410416455883)) (node (lf 62129856913457) (lf 135255903092846) (lf 62129856913457) (lf 62129856913457)) (lf 9372080975723843518480)) (node (node (lf 1433647) (lf 141296774578190) (lf 1433647) (lf 1433647)) (node (lf 1728595) (lf 909804098328018956) (lf 1728595) (lf 1728595)) (node (lf 16980598973) (lf 108859436351524) (lf 16980598973) (lf 16980598973)) (lf 9371864809538799108124))) (node (node (node (lf 112709673787525) (lf 9297969755648862617644) (lf 112709673787525) (lf 112709673787525)) (node (lf 16711622825) (lf 93469293838378) (lf 16711622825) (lf 16711622825)) (node (lf 9224371956933029675162) (lf 1071934784022577166) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3359023) (lf 9224317901636362715206) (lf 3359023) (lf 3359023))) (node (node (lf 972878685320454292) (lf 9298239979323086733370) (lf 972878685320454292) (lf 972878685320454292)) (node (lf 1564861) (lf 1071934784021839880) (lf 1564861) (lf 1564861)) (node (lf 66528037642313) (lf 11140628518) (lf 66528037642313) (lf 66528037642313)) (lf 3219847)) (node (node (lf 1324087980348211239) (lf 141300800765960) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 121509793849485) (lf 639588115316588556) (lf 121509793849485) (lf 121509793849485)) (node (lf 2023543) (lf 9224119719063502241818) (lf 2023543) (lf 2023543)) (lf 8855364980474223640600)) (node (node (lf 131403384971431) (lf 2105380) (lf 131403384971431) (lf 131403384971431)) (node (lf 64327672045637) (lf 9224038647673139658766) (lf 64327672045637) (lf 64327672045637)) (node (lf 9445881518900173848766) (lf 945847186716393510) (lf 9445881518900173848766) (lf 9445881518900173848766)) (lf 8043564129339985739806))) (node (node (node (lf 5301985295) (lf 9371846805035894243374) (lf 5301985295) (lf 5301985295)) (node (lf 138001528610987) (lf 1157555959406379078) (lf 138001528610987) (lf 138001528610987)) (node (lf 14832853149) (lf 115458653700116) (lf 14832853149) (lf 14832853149)) (lf 3244363)) (node (node (lf 6862900449933387776138) (lf 9372062992111659581512) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 46734412161093) (lf 13288128520) (lf 46734412161093) (lf 46734412161093)) (node (lf 1974445) (lf 135251339690026) (lf 1974445) (lf 1974445)) (lf 7822104113566684741648)) (node (node (lf 11812544678) (lf 909815644810723340) (lf 11812544678) (lf 11812544678)) (node (lf 131405666967751) (lf 135249326424076) (lf 131405666967751) (lf 131405666967751)) (node (lf 66528440393817) (lf 1071941381092343834) (lf 66528440393817) (lf 66528440393817)) (lf 9297870667660967264284)) (node (node (lf 7583703057) (lf 17248698450) (lf 7583703057) (lf 7583703057)) (node (lf 119311441748167) (lf 7748326143371455447054) (lf 119311441748167) (lf 119311441748167)) (node (lf 3449251) (lf 9224317884044176670758) (lf 3449251) (lf 3449251)) (lf 8043744273325080887326)))) (node (node (node (node (lf 4899151881) (lf 8043618178033072422952) (lf 4899151881) (lf 4899151881)) (node (lf 31339638464533) (lf 141300800765988) (lf 31339638464533) (lf 31339638464533)) (node (lf 14564384921) (lf 9076545759876487626766) (lf 14564384921) (lf 14564384921)) (node (lf 3162395) (lf 8781559999676346351658) (lf 3162395) (lf 3162395))) (node (node (lf 1220755) (lf 7822338320538517733428) (lf 1220755) (lf 1220755)) (node (lf 12685058205) (lf 141304022384744) (lf 12685058205) (lf 12685058205)) (node (lf 17114587351) (lf 891794094777991188) (lf 17114587351) (lf 17114587351)) (lf 3162467)) (node (node (lf 8117414157133615939732) (lf 9372081014206750490710) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 118761216090310) (lf 891803990382395400) (lf 118761216090310) (lf 118761216090310)) (node (lf 13503521126143666798638) (lf 135253487173706) (lf 13503521126143666798638) (lf 13503521126143666798638)) (lf 7822194185559232315408)) (node (node (lf 26941055131685) (lf 1157533965415399438) (lf 26941055131685) (lf 26941055131685)) (node (lf 7583965257) (lf 945832893065232396) (lf 7583965257) (lf 7583965257)) (node (lf 139105067032763) (lf 1125993373518610468) (lf 139105067032763) (lf 139105067032763)) (lf 7600896313666168111132))) (node (node (node (lf 24740957921293) (lf 9371927866530652176424) (lf 24740957921293) (lf 24740957921293)) (node (lf 3825639449) (lf 141298385092646) (lf 3825639449) (lf 3825639449)) (node (lf 138003542139083) (lf 9076689875064563744782) (lf 138003542139083) (lf 138003542139083)) (node (lf 3326247) (lf 1071967769371164740) (lf 3326247) (lf 3326247))) (node (node (lf 99516339626117) (lf 8043699252721969889338) (lf 99516339626117) (lf 99516339626117)) (node (lf 12819292335) (lf 1071933684510195720) (lf 12819292335) (lf 12819292335)) (node (lf 1826977) (lf 11140382756) (lf 1826977) (lf 1826977)) (lf 3482023)) (node (node (lf 270361) (lf 81372517662728) (lf 270361) (lf 270361)) (node (lf 981897982156300426) (lf 909835981346619400) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 16175194321) (lf 137455463252086) (lf 16175194321) (lf 16175194321)) (lf 8043483061248158040088)) (node (node (lf 61027123585067) (lf 17248190484) (lf 61027123585067) (lf 61027123585067)) (node (lf 185823505580115) (lf 9076870017950147264524) (lf 185823505580115) (lf 185823505580115)) (node (lf 69827243728991) (lf 1071967769371164708) (lf 69827243728991) (lf 69827243728991)) (lf 9150566931048665137180))) (node (node (node (lf 7526974222789667537028) (lf 9371864818334892130348) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 34638576050203) (lf 141300532297796) (lf 34638576050203) (lf 34638576050203)) (node (lf 6241869909) (lf 9076870019049658892302) (lf 6241869909) (lf 6241869909)) (node (lf 3522881) (lf 8781596046065551425610) (lf 3522881) (lf 3522881))) (node (node (lf 32437673631771) (lf 9150503904843137646664) (lf 32437673631771) (lf 32437673631771)) (node (lf 2105535) (lf 81366276538376) (lf 2105535) (lf 2105535)) (node (lf 1621361844068098120) (lf 11140923430) (lf 1621361844068098120) (lf 1621361844068098120)) (lf 3391869)) (node (node (lf 12215189671) (lf 10805477384) (lf 12215189671) (lf 12215189671)) (node (lf 990906280989769868) (lf 81373255860236) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 1684415537923154006) (lf 765696606833295386) (lf 1684415537923154006) (lf 1684415537923154006)) (lf 6346391615862070296604)) (node (node (lf 131404458746023) (lf 11409825834) (lf 131404458746023) (lf 131404458746023)) (node (lf 120960776315090) (lf 93468018163726) (lf 120960776315090) (lf 120960776315090)) (node (lf 1056889) (lf 1107976775717650470) (lf 1056889) (lf 1056889)) (lf 8043600158137004769310))) (node (node (node (lf 783713206245908618) (lf 9371873826633658515502) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 138001260044443) (lf 1157540566511796298) (lf 138001260044443) (lf 138001260044443)) (node (lf 14832738461) (lf 135249863294996) (lf 14832738461) (lf 14832738461)) (lf 3539277)) (node (node (lf 8043618171440365453450) (lf 9372026965513663807564) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 178126521466949) (lf 15972810760) (lf 178126521466949) (lf 178126521466949)) (node (lf 2072781) (lf 14093533252) (lf 2072781) (lf 2072781)) (lf 6862891436130552741904)) (node (node (lf 32438747504683) (lf 1157555955514064908) (lf 32438747504683) (lf 32438747504683)) (node (lf 113813078204559) (lf 747674506507878412) (lf 113813078204559) (lf 113813078204559)) (node (lf 1153058410315055288) (lf 9224443978236673507354) (lf 1153058410315055288) (lf 1153058410315055288)) (lf 6862963500321660567580)) (node (node (lf 16174686383) (lf 1319028) (lf 16174686383) (lf 16174686383)) (node (lf 135804116164807) (lf 891790796242845710) (lf 135804116164807) (lf 135804116164807)) (node (lf 3244301) (lf 1107976775718043686) (lf 3244301) (lf 3244301)) (lf 9371927861033094037534))))))
set_option maxRecDepth 524288 in
private def p23949 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x178c4a988f28d2b12d4303c6170da61a522fcc5f90c0d189e3768626929f297c5328319129d22be06a88af021d1b2e36b86ca926700ac075430386060bf240dc81b063624ca75dc4dd10893a5e18d883092a713644184025804a256a48fc5e50bc6179c49785e9125a133c265832711f2135c011895a8abb179c2f285e3125e157448f4933862e29d2481c55d140524062a48ec491670bfc305c8b3029d17f62fe860a8bdf17bc74b48ff899e0bcc178809a91fb198c17f48e18d3e1352450c4d51d760cc2419c8a1043a17942f48507033a178c2f38901120623fc26784cb098a20cc2a388fd07be24cc2ba84d711c20c7474f8a6b1e2a28aa499ca251e262992450c5e50bd2178c2f38901120623fc45085490bca17a4283819d14522a6c53484d709b222d617d88b191660532457c6230dc21852419c5e90bce178c48088ff05e20bb40bd883309b22a6a35ec5f90d79225e17682f102f5206e4a9894f062a256a3cdc02d000d1d4605483e88af302842bbc009000d063e01780068173178c2f388b50bca22dc2f485d9099e132c26282e705be22bc2b78933153a2a6c2bc85470a9215dc458889707d202e406180c1015202f43cd821b0ea211bc149881b01aa18542fa86230dbe043c08685b1007a03742c18281000e063c01d8f1f86be141a40dc5e30bca22dc2f388b5115e2a6c2a388b10a92225c26584c507d202f43a884cf05e20bb440d4f1d886e29fa78dc1f7074614f278cc28d0b653c5e37086de9e273c4c17f45eb89aa17ac34f4f1585f23c4e336863702a122ce31a866b8d1e19aa457c5e30bd222cc2f388b509ae3bf4457461d8bfa187240dc32702f622bc013881a9e23028c1404f0f823e028c0034f0d85023a72785c2fb0cc713543318f098daa1a7a783c4c505e60b9c091809d02413c1613c82129e0702940034f0184fa028c10d41018062040277fc27d01ed3ac61a68eb09dfb133c26583269df7029477cc031000d3bde11181508f170674744429185220a24142878a85231dfc14887a89deb0eb418f40eb85be12f409a40b7853e051405b80eb023d03f60a2847701f93bce0a28299056e0bd2778c02b000d03f624b84d281f703f400280fa92e325c44b982f49ddf11e41af4e8989aa3a240c246998bfa1a72328c6e10ca117ee2fd869909691bae37686ea9b9337242198dc49433286c50c82f492d709d411a821a92d325ac4b482f49ddb0804775c29d036928b65168a2f05e93ba60a38ee709960bd2519c29d04020bd2518ca3114660bd24e1c4251dcd27064e089c305e93b9e0a380d89dcb17c43424ee38b9615ca770c27b033514ee2f0853b1d5f0b5435e86bf0cb539ee3428e798d9a1b624ccc09f000d1a36376868c8d431a8426a490b8bd217942f189110a26242a410c1bd0386266240ec5e90bce208c40e84d7104119c634786709ceb179c26584c507d20f6447648df869a237a326c3611d5117ce2f9864c8ab7005c2ad85e50bc6169413d82590b4610ac0a985e905e20b7c295852d06c206dc0f18385071629bc525883b89e21a9619a8eaf031118fe2f9863e8cef17a42f1852a8be31b3433b455b8bca178c2d185e50bc610ac2ad85a504f617c435246478c8e05342f7863090730f4476846a5951e299c0a985e70bca132c26282f105da0f7c5508a2702ea2a5c1e88167107220dc1df85490d16053c31bc5f30c6d17c60a982590be2293c73a868789d63a522f8c259098a132c1ef815305be0bc40f2842b0bc60bb40ba868714b2292473c83d10be220ec28c88088d0f13ac2f8c4d50d461a942f785f10c8e1a1c73d83bf14b20f445244edf868e0bfa2f5c5eb0c5a054276ecebd0c853b6e1e88ed9877e0bfc76bcea10d053b5606180b9000d183636a860c9da70fac1e046898d1e1a22767cecf09a93b4626a83bf1d9f1a94766c6b90d0d232e2f88687078123262f385e5119215244654ecb82ce053a2adc5e50bc6112c2d2827b0ab53b2600b8a6e9d8f2a8c1b28a7a9d8b02bc4e74ec3820a02d2760c013002e267a75fc6a509a93af636a862c9d773a1c33b4eb99d16061a75bc02901053ad61a38e8c9d6713a42758a4c9d533aa419a4ead89aa0d9435386790669156e12c855b1d593ac61998ea39d460bea757c64b0cf31a3c33c4e9b9436059c5324e8d9d520cca2adc15305be0bc40f28e9b0ab639e42758e8c8c7728a40b38a9a8ab70bb4178815302ea21042ad8a6b1d5e29a22adc2ed05e2054c0ba88410bd217942ad8a5b154e2a7427581bd1cf6203c409864309ae151c2f6c5eb0cc60bf22adc8410bc63abc52c84eb037a39ec40a86450ab617b431d81569d5f15d45418a5309d23a32420c5e90bce178c42488410a262042756c42b0bd2179452a8a8509e2289c54b816709aa1a7c35185eb0bde18b433b814d06663aae0ce83470a0d3aa674886769d4f0ccc752c2ff1d4719cc750c6d50cc53a7e2f385e307fe15b274ec0a704353a6e2f385e30ada0ffc7424e998052001a337c6d70cdd3a5e32381869d2b135474481889d271b343234e918bde3a3e35184d48807100c2b64e8d9cf63a2e26a8e898c8e3a1e36686a29d0b005c4f74e838dae18ea740c5e90bc6075c2964e7f837a39f627581889cf706f40c44e7994a6059c50b4e7794a606f454b4e75951e06f451d4e7385e20bb4738c15902e9) (q (ReplayFast.packedGroup 6 0x28da461c36b06da29ba460c27b0b4922ee53b83f3151d0d9e1b38a84916f13a475648b189aa3c2431648ab8f5627e2454c8a91e3a2832454c4350862282a41fc5e70bc6013449384d9107d225626284bd08b20294229488d8bd2179402689210b122332312c5e90bc61892445c6cd0d69222627385bd086a213a43ac4e70b7a213a438c5bd0b3121be13c845890d313b421b8334909f166474886d8909b10d43ff48038bd2179c401484b82ce0532419c9ef1066280a424c90f10f6144c48448458346061a419c3f313ed20763d585e90bce1dfc2c4881d11aa137445d477f8bd2179c2f2877e8f57179c2f1804d12a61eac26d88f6904f166473d83c08b2317a42f38590901b136426d8874901717942f188151026161c4064803911e203c26e88728b23222c40584d9111116362c68591004920061f987ff9d9e0f023f7c01714e91f1e76089948f871f0c53b47c58b12161c35247c3802e29023d5c5e70bc6254c424479b8b7a1482359c6d70d651e361b083348d531aa426a477f9252210c26e88f08ef3164c2c780248eb71d64483858912091d662f285e3118223142c388c28e6f13c44504735802e29f2390c5e3004a22342c7886e8e37213c288884c8e1b21643bf80410e351b7e7648a388a2b146c28a804c8c4b21c4473851311c9188e26284cb07d20bb417382290bce271c5418a8914c2287c543822307b215d44534609804607c401f8ee88c0f12642eb4323876a082404c43218642132419145b3875a11cc269433b88f616e2091c1450245043e05383ca819f0a4c2d840c9819e000c06440d9827a0a3c01f810e815f091c20b84b50c0e0342012c5e30bca133c17882f3004a026c39b84cb05da036448f875a804b0cec05780250052266219dc5e50bc616cc19d87c68b670b9c26282f3015e00940148f0e815f0024057433b8bca178c26584c507d2246c4df80ad06750f8e0ea819a867322c417e402593160bcc26582ed01b2009206dc0090f3500962f285e30eb6178c2f284cf05e20bcc012860901321cdc25e82ed05be04dc401806d00de2254488830907c60ce44a188b7004208ec0ac884a815f17942f182f30996131417682e70452036c2d983e911561d6c4e780af1235185e0da8f1e8c13182402685e50bc6179c49788f909ae256a304c5e50bc623e417984cf09960bc417680990e6e008c06c875a804b178c2f284cf05e20bcc04c80250e6d17d601789988bb3133c265831e88d702b423588ae8b6717942f185e7125e132c26282ed05ce08a41f488ab0a96246a2aec69b0c1114f60fb83a301190f8e2f385e30ad90cee17984cb05da036c3ad432580563c0a012c04d0bca178c26784cb05e20bb40bd83251096009447c43398aba280a122c69b0c4902ee05d87c30f5603943bc40bb81761fbc07088d281d717942f184c5097a169422c40d789b20914061ceaf0a7902f602685e70bc6237426c88268177038c06f87fe817309940c3408b81161c34022872081170104021878c809b01342f185e90172260477e808b11e502e6173804d098a0bcc2f185e901721f1409185e5125a179c49585470a920cea045c5e30bd2133c17882f3009a026c39a84c505ce02e43e281211e0e048c4b0802301161d644db80bb1df102e62f285e30bd224b423780b90bea0bb42ec85e712561b7c4a788a905ce0a4c2d982290a8e245c0618f23017a01340758006817b20cc05c85f50dbe188c2f285e30bd224b4149846f027a01342f3892b0bb2133c17982f105da0b9c283894f0b6606d445485471e4608a448b80a901863b140208735012e00cc00340b98bc617a409e85e71256185405c88a9017a1d6420b824701a202a417682e7045102f626582f305da035c05e8a008173178c2f385e91256185405c83390eb102e6120813d082e02ac068404d8bca178c2f4892d0bce24ac02688a90a922802026ca0113ae17dc02689010bc617a449988010bca24b42f3892b0996131417982e70a8e245c1f180a7000e00ac08f87c50c2e037c07088d91246082c1e180b91206247230bca0f0aea284a2fbc5e70bc608e42b7404d9202178c2f385e912560ce43ac8247082e04fc01e85e5125a02a404f8f27000e00a442280d50c2a185c2fa85f70c46181476287c5009e013402888690e6a20cc0f8839d012121162f485e3099e0bcc17882ed02f6026442280210e69190635f8640915f04fc4574f278bca178c2f4892d08de11a43e280c1122d1b4e3698616926724cc7938007120300242f185e906721d642f2892d0bce24ac26584c505da0b9c4804f27897a0bcc16f80a302653c96004809d000d24ce179802912653c8e17682e7013e08a2480c3e90452245c48088a89e430e2c29549db9d0a276a4ebc94313b617a42f182f105da05cc4eb816510893ba609f80d50122243630b86d30c090cee48b80c1115102f62f285e30bd224b42f3892b0a8e152448b80bd11510ce617882ed05ce0b7c77440eb8bd2178c26784c505e60bc4173835f067600d401c83391246025c09080eb121a1cd43e2880100de03844c6461b8d36186a73bcf211e460c5473b8a3e9e4728dc52581bd14ed3c865248a67037a28d278cc035000d009626d80249e2b29d45418365152d3b16149810e9d7702841e3494f8a923c6240dc81b129d254e2f485e312a6135c75d49538bd2) (ReplayFast.packedGroup 6 0x225c0ae8717142a28945138a17037a200a38bc71712b6059c4a4471782ca05b451f46038bd2178c296439b8996133c18e83670bd217941a385070bce178c17882e7065200d41c281b5112e0e6c02a800710363c8c4028831105a20bc41588170a261524550439b807a132c267831d00d2206c2f485e5105620bc38b839b08da14f41a7867d0c05258654d816d12c106362f485e50a0e0bc416f8677068206340f34f5b8a52175a7acc47108b104d61628134933b108420c830a9337266c4ce84d29eaf003c57a44e18aea13827aac08701023d4e0fe809a9ceb0c44186841b1ce93d46189830e9e9f0f3421583c89e9b10641f484b708113d2e60d8f49801a2bfa7a3c00f156d3d1609980869e87003c5a24f41853a07e417a4f3f8b5a154279ec00f15f525ee186841b080925e64bd897905e93cee21589089e730f442aa45518aea154264cc3d119312d060078b409e6f00445934f35801e2bda783c0171e0d3cce0ce818696130c5c5844f3187520c324a9c4331d1e13542f8868912a53cbe4a781f49e5b003458f4f2b877a3ca618983eb061d249e49383349e4f0d1c199406780ce00040314f2587920f1c1fb84429e3f16a42d282c30c0d3c76127857e9e37029c10c45ef8bde18c2787c22b0ac12c560078b149e1302841ee83c88dc315d437046d586261b52783c0111645110e21d844309a5024e049805c9e0718040254ef59dca0efa777c01115dd3b3e0068be09d9303e40a2811509a53b161ea83bc928710cc4a14ec19dca0cd2587c00f161d3abe123865e9d5b07040c24e9180222bc2743c365060d18ae31582d49d0b003c588422f845e08b432f4e7b801a2c7273bc2590456086a0ddc1bb030939d619384bb080929be1158a4b82c6057a519c31b160d284e2ba8552941f1b0c26a4a0d84d60862505c1b71d1127be24082a50245276e2e6852a93af09640c349bf87e6331236ac6d50619267e0b6814c93033a3c7498185036e238475e815d02c605324a9c1f5066a253e1f586d692870cd477281f49267061c0a886ab84b21aaa497c16302b924b63448634925707840ae492987160c32493c3610619248e32381849243003457e491f829a061448ec163036e057248dc57511871a843658562901b0f441de47f58aea08ac2b1478d84b20622370c55f09be16ec29a852a8daf0d8418846d586c20cc2366c27d0d8b028c10c46c38d120ef235fcecf03e91ae6215878c8d5b10cc19a46ab843a08620fac4330781035e0fa80d68c130e8430440af827e02ba34dc3671ced11ae0548e7488231044235468f86ce1fd2330c039118519661b3880c819f177406745db80563c922e4c2511465043609e810c8b8f176c2e341418bb61722048c141012102360a0808c81ab04fc06a40d1827e0342069c13f01a516c62ee85b08a73178429c46558cc21952315c69b0c55184e32c86128c231a3c30846018d1e1802340c6bf0d0119f6370867c8d4f1ae4362460f8d72183a2ffc6cd0bfd1a7636b86ac8d2f1b5436146938daa1aaa26ac6a709a912d634e84b48d231a5c25a465d8d2612d232dc69109690b5632e82d48277196c16a412b827604aa096c13b0259023e0a0808e825f04ec09746078bc6181a19dc5e5067514f60a0853c922f178478d491188423bd2487c3ad1ddd242e28a890a8137052404d40998292026208fc145023d025e0a48096823b051408e4121828a048209bc143026d04ce0a181328a8b17a42a2490989e20cca2c0c5e70b01175e2f185d68aff179c2bf457d8bce15f22bdc5e70af504d60a181348bab178c2ea45d38bc6174a2e8c5e30ba116e62f285b891e700b4479432382920c8a05bc477016d241e01d83448d330d9c525465f85aa12d434c865e92070b54330865e91cf0e2c18848e5830a05540a647c787e610c419a86ed9dca0f0235ac4d51d0e1ad236cc0a70996131425e82ed05ce0fa411483c910de0862351c4e906611a7e273879a8caf15dc114462d8dda195a1b6c8e503350d9e460836d1d0a28dc2fb836d1206267c25e84cf0f8e0e4c53b8a7d09ce29d42658a7b0b7a2874473836700760d14215831d0f5613540b186a30d3e1b3436a86d90c5a16640a68259033a0662473ca75099e132c18e88e692073a141b68a3703aa05740b18033032e06743e38a7714fa139c50e851791620532286c5170a1a01321f1c03307c50db61b685f713b523e601b88f184f2066a201c5e70bc6132c25e84028bb300544dd436d86da2304503436d91e223e43e384cf097a240c1c985d913f20db447389058b7a280a473c5e70bc6013448784d711cd240e0ea8901912e057247cce85099e132c17882ed147e29142de8175063a1eaa479c1af033123c63e389fc86db0db44c548ef83aa0582472c27908ad237627384ed150909fe13f875b8bca178c2d247598eb21de42f285e30eb5231601980868f8f3a042f185e90a5a076c3e38013118923062f285e311811fd65258a53062a2922399c7f500da1cca46cc5e70bca23d42c388ee85e70bcc26782f1013123562ba8562918711341a248bb8bca178c22585a28d9f1ae436746db8d721b6a43dc5e90bce201c43d84d910f11f660098a3e8e471c8c03787d8902322ec55148038bce200a406c8d514b50d9e461836714ed200e401880d1022135c40248d5949e0fcc52548c5802a))) (q (ReplayFast.packedGroup 6 0x1ccc265839b00b2133c19382ed05e205ec01d81970a060d0c0ae830f0e2e0f0c28747338bd2179417882ed02f6057438b88410a8e00944218513102501360e1805900760e6c0cb85030686132c26283df0099143e17882ed02e6070c1cd80590076065c281834106fe2874404404d8856065c0ce873307a2191c31a8151043a201c26a85190a1e0132403c5e70bca21b2399ca8d032e0674399814d02c6059c0ae8a3a8c8f1a24335864690073ca417e47338c6e3b8454a84e70d511c8e1e883ba8387016401d839b032e140c1a1842b033a180c5338a27152e2a84192814d0c5e18d434e866b0d12070c547864787a2145617e8f290775070e74f8aa30aea145427240598c0617a42f284cf098a0164285835f0a0e06740e1897f150a299c5138a97069a0c940a686350cd60bec28ac31b12b9070e02c850b1202070a285c1af005a065a0e1c50b0a2a016430185e90bca133c26584c5097a0d7c283819d0c8e0e44424890b11f21c8c0e1855b1376268c4cd898d12ca116421b834d11f51c8e51c8a15148613a42a485ea8c8f00cc17884cf097a0b7c04d807f026600cc478450b8736016430184cf05e2142c0198197033a06bc32383610136020a323c2f105da05d43918a8314ca191c4be47238bce178c401887b06260c242b687230e662a2451c8a870aea059c4204733900e3af4399884b1469201e27488e08e673af4750814d05f6059c1a6896c8e470bc417682e705be286450f89690c8f13a42c8c34d1141142e17882ed02ea133c25e8391061a0c4c2858a1f132228941b5887a8a17164442485e90bca178c323887b10fe21f443c8a651536142c2a38f608c8f191c0b38a3906d62652323ca8306d626ba2c8c5e90bc620544078511100d016648085e30bca01642d1842b0c8e3acc17882ed05ce0b7c2ad8a3914621c8c74740f581ea3bc202cc059145e2974323839b0bd2179c2f182f105da2a7c3998a4702ea06f40b38803101e210440a851110f60c242b685910ab22aaa399c64700b229b45178a8b14ba3acc2f485e502ba058c55484d511c226043358ebd033a053c283834711420bfc2a586248e4717a42f28e930be20cd4484851505e5191e02c86030bca178c5428a55154a16942d182590856289c27883250e46067432381868e4717a42f28eb50a0d0c96301882b152d016602c860313f90bce755818480b3180c46e85830736179c2f189f7120a160c30184cf05e20b9c16f805905020c941798efb0e46026c2f485e51ed51c8e2c182df05ce01641408603064a0bcc01880a30996131403f80f307920fa4390c5db0c2d0bce16f84cf097a0e4409b82f31316178c390872310fd1c862f185150e650c96390839b064a0e6c26584bd05e20bb4202823911520c240b988aa91530e6c3accefd06191c8625e85e70bc6132c2b7840507360c9677e830e80b3278c02c821b1d3a028c390405993c6160c1cd86030bd2179426784cb098a12f47b28f6702ba0c94229840506220e4439080a30062086400380ff00b23db2390c4c50b0612f422985e31152234c13289d2864b3d9c0ae86030bd2179426784bd05be029c78d8f6d064a03ac09987210a2a1d641c8802900fe001c7b5c05500ae141a192c15d1eda17a42f283251ed6016602c805b0a0d3dae0ae8f6d00563dac07f4f6d8bd2179426784c506be3bb42834f6b898a160c25e845905da0b9c30b85db04513da601880f700a601fa7b3cf6505da0b7c11d4f6593c6180c46e85830736131425e8e9f0472114c3908515037a3ccc51c4f63879a3d8633182fc909318942f485e70bc621224fbce9f0ada0fac4f98a071d7e3b344fb8f5f88620f027aec4310ffd3cce26a86790d5217cc2f485e511420cd41a387791e66141a791c561146f1b3c75f4a1d899e132c17882ed02e60c9c4e78a3f038626ba4e7c5e90bce1eac2898915106a137447549c9951a0f4454d48ff910a2a441e989ce910b0f441ec89c890ef00d41bf88ff010521b644188850a9221b2405ca930b7a2a5231dcaa90c76202a410c2f105da0b9c16f882110ee28c24e6ca59038226da4d8ca5d0b7a296a4bac50b09a925c6278898092b71a8434e84e4929300c4099489785da0b7c10a8f1b080608ea447c011129921de0e081bd13291c6e2f485e30e3521ce0de8e8890a3068c4c046ef8d7a1bba312c5150bd2179c2f1888f0a22224a1cdc8510996133c18e8603097a0e6c1c6881b0c49218e53e8a6d062a2a7a428c60310a22a5a430c4f10cc521463018a6714ee0c541b38a5507362a1430b84f11542198c17e83d907a2273454780090142005474c89b08c2f17a42f284cf098a0bc417386169057059c0b1815d14811c6e415871b10a120c617882ed05ce0b7c5128a19062a2872417c2f105da0b9c16f897d12ea0c544b8482b8a2a17a42f188610a26218a3e1c02f06b20d021cdc39b0c06132c267831d10361f0c312c5e90bc6189428a88730a2221da3f7c3671d1e1354749866b030a292434782fa8737225c1cd45178346145a3e1ca770022257234dc4eb1e150e6e301815d105e1f0c1cd87ef0996133c18e85e910061eac34d8513105520be0ae86030f860e6c3f784cb099e0c740aa880287370d9c0ae839b05e20bb417382df146a28c451f8a3709d6201618a8f0a873712f4267860307260d9c265831d0736) (q (ReplayFast.packedGroup 6 0x12f4265840109d6143432c88e28e3729742758aa48d77013401283670bee1aea38bc68f09de218a35dc5e90bc60bc416f81e503c60e14295469987a223b2323c3d111d116360c68025009a06dc2f485e50b1a141c1a383590c8e238475082fb105e20c40d187ee8c8f1a3c785458d804a0d9c026858d0c77223c34c458d833a282a0c6c02506ce01340db85e90bca0bc41738a49031a141c0ce81b50f863a241b38a4914be133c26584c5097a13ac5338385002a266a0c6ca1b004a0d9c524804d036e17942f1834706b225cc0d1858d14da168c19b818d0cee13ac533458d86ce292427787ee804b00944f345198aea157a0c6c04d036e17942f186a90be6169412c818911822922012c18d00b218ec01d8733004a0c341888341120e0c4c1f5834708560bec334866b1d9a1c8c26a88c10f15009626284cb00b21ccc1ef863b007601340c681b705e20b7c1b0837f03d2054c3c6819d0a06062c1cd8343085600942c6878b07a2191c31a8519144e139c517458d89aa191c38b40258bce178c2c684d50c8e2a3c5108a8d1526202c2ba85eb004a153448c458d8f160f4432386350d761c6c28cc1511192163428c478d85e20b7c0c6804d06fe07a426284cb00b21ccc1ef863b007617a42f385e50a0e06641a3833706da17dc13c87ff0cc61e2c1e8878d152e2a8c5528a110aea10d4489478d89ce1e323ffc4cb097a0bec1898405061d1e362f485e70bc62a5454f8aab07a215d417f8919122a19ac4ba478b951e139c54a4733809a06dc3ac88bb031a1ccc4458e8f140e139c4fe473386c222ec74f818d1406281c34f89fc8e37289c515869f145d1b0e1f483c68d37139c26a463b809a063426784cb05e20b7c0f3837f0c4b0c9c1864519953e267c4b1432586fe1f0a0c6c5e90bc60df4295405980b2013417882df031a0c941be837f03d22a842738361036e3a3c445869f0bee2a9a192c05914d20d9c53c8a5915360c5427783250cc61462192c4ef009a06dc2f485e50f16141a0c6c0590cee2a842738a69009a0bc416f832503ce06341b383470c4918be0ce814c864b016433b8aa109ce29a401a8341068e0c94312c30d06263c2a301c6db0c910c9602c86771542139c5348a79100a2a6a02ccaa90bd2178c1928a5900b22a84295838506fa26dc00a8a788a3329a4287c34705f50c961b3836d07360cdc186831306490e6e02685e90bca178c283818b0b490db62f285e30b450c961b3855b148601340ea8a69031a241c18883470856112c1f582fb1522232c33440598a1229a402682f105be05f427581e700b229e454d831509d601340db85e90bca3a3c34d8e9305e5016601a837f068a0c44215844b07d61ffc548404d8bca178c301839b00b201341928aa114b213ac1b68aa71d1e3a4c44588a906fe143c4e686251551143e1b0837f139a1a7a1b6ca591d3e2a442f185e70ada0fac27585e505e20bb475f8ecd078210ac2d185f7148605d40de863a864b01341cd86030bce178c1b6850f13ce18bc52a8aa3064a3a7c2b68a8f07d60f441de86831d7a3a8428c814c8c5f143c02682f105da0b9c16f862f0e3613ac2738a5b14ba156c2fb8a308c5f0e6c28789e70bd2179c2f184cb098a2a743178e9f0ada0f7c54689c907d6221c44086c312e91c6e1cd850f009a279c2f385e309aa1c6c3448a5b1d3e15b452783eb10191c6e1b6839b0a1e279c4708ebd1d4214642f5814d043a058c0b3871b02ba291238dc4cb098a3a7c1ef871707a2201c17e8313139d1c5e2fb8a3a8a330db41cd80590a1e279c2f485e505e20bb417382df033a068c283834706b20bfc4c183d11d3e25e2287c04d00b20e6c30185e70bca178c26784cb098a12f42878a6714922994275857510920dfc4cd81c1112616f43548a6d0be61892287c36d009a01641cd86030bd217942878a55152e0c942ba85190d5218dc0a6819d0346141c1ac897e8a33179c2f285e3099613142778aa50b46112c2158a8f07be0f444418647030218d40a6450f809a01642f385e50bc6132c262850f09d6139c52e8a530b46112c2ba83df149e0f4448c85191105143e02680590736238475f86930d9e143c317857510920dfc410816102ba08ac0b185610a261382317c04d00b20e6c52981c1135e0dfc3e188768a1f0db4747888b0d5217cc02c804d05e20b9c2878a530c5e1f0c0da897d03461c6a317c5e50bc60d8434f8a9f0c4b1e342d2450f86da3a3c44586a90be6155c02680590bd2179c2f285e30aea189442488930d3e143c4d88185033a068c28383591309143e2f285e711220db402c85e90bc6132c26285a308960cdc1ef8507110606742a685ea86db0e6c02c804d0c0617942f182f105da0b9c16f8a27142e13ac1b68a2b0d523a3c2f9888b144a15d4312884906fe26440e081890d3e09642d28a2c86db180c1cd8a27009a285c27582ed05ce0bc416f8a190bce178c74f856d14420fac0e1c3d1141d013602c839b098a12f401d81970a060d0c0e1804d0c5e28ac74f850f06d918be215803b033609642878875145d143e01d8ee0809b2804267839b00b200ec0cb850306820dfc0ce84cb098a12f40268a6513361c5c0a6862f0d3a1b2c009850f146a0c3c0b083eb0456235411c8a6a8e2f058c74d815d1469143e2f385e306260c24272856d0aea29aa026c1c3009a) (ReplayFast.packedGroup 6 0x13602c80eb05e20bb405e8e8102ea0d9c18987ab009a17a42f385e50a0e0e6c0c582f3103a162426d84d7104503ae1738759017a0e2c4d780eb14a63a043ec40eb85ce1d641b08182817b133c1738759004a12f41c8804d06da075405e84e909da2a942ad8a40817b0b9c1b684cf0eb2009425e8391009a07541b080bd01d63a3c5048a350be2156c19a843714d902f6173836d00b20c4c17882ed099e1d6401284bd072201340ea8175017a1eac06e807b00fa01a41b081b70bce03ac74786a914ce28d4445863f1d36147c0ab839f09ae14dc158800f0f9a1c64249812d011e17e431440eb809a0b9c1b684cf0eb2009425e839103aa02f402c82f105da05d41b383130f560d842f485e51d1e17c41988335068e0d342c38507073606bc4c240bd85ce1d641b08a65017a03ac450436d80b20bc4176817b13f210041b684f105ce1d641b08059009a06dc2f285e30806258c2d185a50856096435244038636279a200c4ed05ce1d641b08059062601340db87ab06ce1f141b6ca49063625321b3c3130bce17943bf84db09ae211a173c81b00b10b7e111814e81eb068c77b4059899e132c16f805906c2189202cc05901ea294c012818315050b7e02c80f514a600945418183004a0d8433b8f1484ff3a8432140f580b2299407582fb1d4202f447040eb804a2a0c2f485e5068e0d3428381af12f902f60128a8309d213b454b8a9f1d02156c51f4059804a01342f385e300b203ac1b38e9f01ea0db413f88f305be15b42b783eb1ce602f45458a9514da26141e8834d05f63b5c1de42df81d609fc012805901ea0db402685e70bc62aa42b78e73017909fe075802500b20d9c74f804d0bd2179c2f285e3099e132c262818b0322141c2b7835f07be39cc1088efd04fe15dc47f8a69110a298c1ea89c484ff17a42f388ed1052078e26c88ea81eb0d9c74f84c5097a114c13f845481d70164012804d036e132c26282f105ce0b7c07582590806143420082810bee03d40f281e30cee0d842c685db07d20f2421586df09da1a9431d440384b2009402681b70bca178c17882ed05ce0b7c2d1842b0bee07942ad8677147228c41b0883a81d7016402682f105be100c02c80eb0bee078a075c67700b21d6c28680eb004a013426784bd05e20bb41c781e102e914362fb8a4703c61cd2075c75b004a013426784c5097a0bb417380bd08a622540758e9f0a1a19dc1c781e1006201f444b80f7045202fc77d450d809a0bc416f84038bee079207ac5f703c6100a02cc0250bca178c26284bd01ea0edc28680588a1f0f447b042f3809a3a040ed8a47002626ea0c1c04d036e17a42f284f10d5222842f982f280b3016450340f580b2143c55480590a1e2aac0c1804d036e17a42f285750b0a29742788e8f0d423a4c34e86cb030a139426f819d02c6141c1a388a106c219dc55280f50a223c3a2c2c0590a1e2aac2ba8a950306009405386d91dfa036c53685e7099e13144c2835f11bd143e0c185e30bca169412c804d036e23044f184f11d29060e0128a6100b22a2c544804d036e17a42f285e30a1e29fc2d28259143e2a1c31185750142161433582fb05fa0d1c1e6850707360f1c0ce8a4d07d6060c32286430d963af42b181510bb308ac10e82168b0b15d401286b109ca05b44ab450f804a17942f184c5097a0edc286c5a50b4609f422a40bd8a1a02f20f1c04d0bd2178c17882df03ca3c840f140bd817a1de441f40599dfa0162286c5e90bce179428687790b0e235c46d84d9104914362f2888d0a1a136441e8589103d14362f385e5124a1624467446b8d6a1a7a200c2e705be3c4207ac2f105be057c0f240598802009402685e90bce17942f1805901ea29845448a4d0aea23d447b85890b0a22f426a818b0cd6143c28340f580b210042f385e309da03d45248a6b0aea23dc35085bd0d3a299c2728e811d3628d207ac0590802160c01285e70bca178c26284bd05e20bb417382df0a1a296c2c6857511ea23dc235858911b2270445e8459001203d2286c4ed0802160c01285e70bca178c26284bd0a1a15d447a88f70b12236443788bc8a1b17a42f284d50cd60bec1a3834d0a0e06bc4c1405980b205f4277830d06c23ccc286458d804a185a286c4010b0600942f385e3098a12f45308a890aea23dc23588d9138e1c8422c4401804a2a1c2768a290d52238431b8ea114d217a42f282fb068e25840c6c62f0a0d01661b3805914b213bc01284d50d5219e42f98a8709de01340db85e90bca06140c4819d0ef23c9c283405986ce00942f485e300b22a2452d84ed1e660d842958ec680b300942c1804d036e179c2f285e3098a12f42ba88f511ee16142c488d90d5211642f9818906ce009417882ed05ce0b7c524846b0e422702012c5e70bca178c26784cb00b200941b3831d0d7606342c1858d0e2e13bc5298a5b0aea23d42c288f6831b0164012818d0d76191c32c858d0a1a0d9c20088bb0e360e142ec44018c8e1aec01284cb099e0c7426284bd07be1004347883311d11a3e35d802500b2063432386590b1a14341b383d1149e13ac5478385002a26aa32cc4cb099e0c742f384c514fa29d453d88bb0aea0f7c34c8a708c8f009440d450d8996133c18e86770a1a1a3c2758a97062a29da286c67706ce132c26284bd0e3622ec1ef84010a1a2a3c40886468a1b)))) (q (q (ReplayFast.packedGroup 6 0x21ce275887288d7139c23548df87fe0f2a46ec38506891efe0fb85388ddb050c0a280fb13a1187620b8eae8c3716f42b2453d805e0d641a1433b814e0cec1e4441583ae0572094c6ed066504962188e8c81a318742fe87be815f07dc20b8247052602bc094812705aa157430d80d0815f0a4c23783a303ee105c123865f096a04942fe853d020a02ba157c1430fce051415a82af0176159c45643a18c36157420a83a08aff171c2ab857e91b7050c0a282a7055a1f7c2b380ba8f831334175857e8acf133417585670afd0e8601183a10f7f035408280908b1f050c0a280e501c6163c3bb47a7828605143f580e10f4d16360a181450b191d060a481430e220e8c1cb87e90a461f8a39ec143028a051c39e80e10e81034629e810501a109760a48139028a051c3d187c10f7e1c1c39f87bd04ba098c2ee824703ee0e8c48186c10a711fee3df80df0ff5236606f846f0ff91d160a18145028e1d1406f873e8c5708f4097c62b025d234e0a181450b26162420047ed828605142c3858d8b1a1fb212bc2390b9615bc0af825711a5235e0e782f491a708e42e5856f1dc610742c048cb849208ea464c3f31d892306002844b0d4a0f1423c883d09a522fe186831106260fac41748bd917a32341e98daa842b027c05184a502660b5c16c82c1057608a410a48bd87a20f5464248bb814609a410c48ab864e0ec41d685069153099c10c80050331225e0d1814c912b005c79a41fd910e07f2449c1d502b9224623b8120911f1284099488d84aa1602101c2030135222e0ed819a910f0c3c1d38310910b0d0c1d2834491070ea42a246438c8602c2440c2790305129e25385d290ff0f44509487b89d613520ecc0a5089a0f2a0e4c1d903920bd243cc0a30e9b0864124821a81d3000c07480648d770e9431283cb0d760f223a5c3d3077d1d260d18ec302a2183c319474381463bfa395c00300bd1c062e5852a8deb00240634627898e134425f84cd133600f419389390636006a158c4e7056118860a4814302e70dfc040412b862e006a086c10d0256189c310401b899a05240a284c7028e259c004801b0e021bd40b980ad07d21caa0b9c967001226f200dc96710f600040018009028e1d3410e81730e92006c4a04173828e050c3a182eb02920bbc0b9821702b201fc43c874a8e9b0bac172814704521d3243ec19d02a121ee00c894090f301b44c448778cd20bf2436c31b062a2542431c359005e141c2cf834290b309ac2d240978756025a425c2510492057a00fc6110cd602cc00f82fc8d630c6c2ba82fd0d621392424c26905e9102e123841701a624340474407881612e42034847849607ec7384843894e04da420c0131e5920fe21a83be907b108420c830e88b7116c22c849710670fec1884831896e130c1c8482f877a20ae76b82fc904b0b0c24f856b0bad208e326831090430a8419d46b18cd61ac240fc03506fe0d0240ec7b31e62151240dc30d0622206620d8326902b07fc36f87b30619204e1c283408af710742bd48118c2619b20fec327061d025e0fe807b012d203e24c85a10ba5202e16382bd01d5202615f82b701d51e0e1638782900f128c3ffc2c30ba51fbe3d489070fb30c34188875f892a1d7a3e9c431077d1f460c18197057207ec17a412388fe048a3e7c47d02451f3618d82fa8f8b106420447b3876215123d5c1e102c11ea601d83408f1b0e941c8478b894617523c1c4a31eb51e0618a82fc8eb300cc0ea83e38eb20f8a3bfc44b07951dee0cd8297032d1de60e3820702b91abe36786ae8ebf106c2d9474786d60cd235bc6cf0d6d09be137819886db11cc1af40ed82ba1d1c0cd4063835e23cc031836d053203b4004811e8eb700ec075875982ba1d1e0cb82b704961c8239ac2c1094204da399c2bb026d193e25284a70a6518b6316864e8e43080414b82f48b3310dc2cc471d8292050c38dc1d500fd1c6676b83be8e2f05140a3809f018d1b7e1d4852703fe151236cc1d702c11aee20c86b5893a134a352c44b06851a6615d849b01e604ca127c24f0b011a3e2b48f1c8cef10641e184048cb30a7414b8f1b0809191e24f86468c9b021404184a105822522323c2c30ad6174a321c019008d18fe31f8041008a1c7231fc78100861c0231dc747103202b43bd462f83ae142a314c02d032e0ae40cc462588e611e41e4462380ca017c10180988c2f130408c83dd019a031c1298ee6804b00947a0460b804a3b222fbc0251e49110e01284428b6700942d940fd804a03f22e4c0250b9117a60128ef289a7009426942f5804a0bd22f3c54503fe06a60d481968bcb10ac1b083448bc70d841a0440188021ff22c6c0e10f51161635a85208abf0bfc33586c68ab724b41df45378c160bf228fc3d51da114363d987f301be22fa267c8590f06037c3e844cb8ebe1f4c07187ce898b1a7436584e514de158a25ec689066a0d84769831088a70fac3268310880709940c4440191a2037c3e0439f823e019a1cdc43704ca20ea1b6c02d00c10d9e75e814e85e710cc1df42f187a20bf202cca3700b10bb60048998813b0024088809d01990b9e01a8086856316f4413418b807211341a1418380760662096c057013503ae01d819a817b0fcc50740598b7a157a026c69711c10096026802513e501361b682e70eb202f4026834706c2228427688c105e5) (q (ReplayFast.packedGroup 6 0x1ce4123841702921be42ef81390b26121c156806f0eee118c14485b10dce1ba42fd8903073a0e8c0f887690ee613f4265406f80320ab403684870b26023437680e30286051c0a280e50e72091c0a486f90bbe133409c84d100de11843b484f90a0a1dcc26581f7050a030c48184d70de21d9c0a085c70a22156418e876b06121dba037c6ed00da006407180e501220ab424385930b7602340a18147028a1ce420b85df02720b9432d86eb0b8e155c2ac876f00de133425f8404812305140a481430df20e741d1876909f21dca037c5ab0675006603686ed0122038439e80190dda01b4037809101c2051422f87a102921bfc05687a5011a1cf403580ae803305140a480190dfd02be0a481450dfe0e8c0fb8247082e1334263808f0c0a1b4c3a880d480df05240a2806d0dda024407086ff015a1e941d181f70912023439e8247082e177c09c84b50bfa0064037808e815b051403686ed0122038405680af0ef902b6376806d01c2049c0a481450dfe1224046873d048e105c2ef84bf028604e416e80d9073a0e5c3ce879f09f2163409785830b0e02b2097c0e1028a052437f81390e7a122409380d9073a1e7427c858d09fa0a4401085b10dc61b4c0694127828a118c230858d09f21e7206cc02103e601bc25a85fd011d034648186e90b61024604686ed00da1cf41238417099a05240a18145098e1c443b28465015e1f24010809101b20e741d187e10fd213f4265828f007e104445787510fc902460a180af0f920524388808d00da1bb425f82dd01220e741d187410fc21fa42ea84f90b51024639e814302921c4401081f3028a1d942328247082e177c09c80d10d8212d424287e3021202443f4410989b2245a06cc6ed00da050c0a280bb01b2121c3b28465011a1cf420b85df02720b9426385fb0dce033c084858c81b30b9426385830b721fb2057c2eb05de05ea048c4d105de148c2a2408d8dda01b404680e30286038414587ea811b1bb4036828b028605143d380e50ee901b6048806d0dda05143d181490e0e07dc3de81f109ee1e1a037c1270d2a034a036c1450292024438381430ee201ac0a28091028e1cfc0a48707003205140a480910e0e02bc047855d028e1cfc036840b0fb901b6036814501221e8c0a18771055604e4037808d05aa0a142808786811b051404887a30dda178427987bc80df051c0a280910e7e08f43cc8567048901b603685a704ba0364502406d828a050c376840104ba11b428680910ee2052438384bf05ba01bc3dc808d00da1e4c29488e30ba902360488145080209740a184a90f460a242ee87710556051c39f81390c561e642b387dd048e04ba037c1450122100412e84690f76050c376846d0a1a12a43d182890bba02bc3b882ab028e1cfc0a48707027201bc31587990ace1f74123813b0bf21a04047808d004600f43d6890f12220ca4180836e81b310040a1814501221dc40a487070f461bb425f82dd0b0609942c485af01b202ec3dc85d500de26d452b81db010909760a280910f46100414485dd015e050c3b882ab028e1cfc0a487070dda04e41318589017603643dc806f092218ac30e87990ace1f7206cc583097e0b740a181450dda100404887a30b1202ec2ea8509099a0bac06c858104b9098e0a280910f460a242ee81430ee20aac0a3873f0dda133417581390b621b7437486eb120608f412387990fba159c05d84930afd02be0a280910f46050c3b882ab028e1cfc0a487070dda133409c84b3095e0e741d183970a1a1ef43dc84fd09f2100414880d90b621ba4481823d048e02bc3cc40d98dda12fc0a1814505ba160c2c480ad8176148c2ea40918dda050c056874501be0a4c16980d9059a098c46d87dd082e024420088d9019e1b8c36980d30dda02b406f814302921c543a2829305a6036415487d7054e0e843ef40918dda02b43a280df05260b4c06c8143028a0aa43eb82a70fbe097c0a48715050e13cc3de8091091b14042654091874600fc0d286530aba02441d0c021108e1f2a169c14902861bb405680df0e2a05142f085dd0f7a1ff427c84fb0fe6019c020893085a31494157c5a90ba90a4e0a481430dda02b406f871503ee1ef40a281f109ee132a06cc1430dda02b406f8745028a036411e82470fbe1f742b380bb048a100446c88d3019e1b743758293091a1fdc2b487c08527171c2ab87c0848b0b9426381098b5616e206cc14902861bb405680df0e2a0a1c3a284cd0272134416a83a1064e1fc2056c1470ea61334056823d048e1e5c057c24f0fb902b626381470ea6133405780a9015a0fa446340af82921ca4057885b03e204240a387530dda04e414984b1095a105c06c87dd048a0abc16a429382921ca4057885b028e1d4c26684d10c120c9c45c428b899a0bac2c040af8a02100405784f7119902be2ee81490e52051c3a981430fce1bb426682eb027202bc2c087dc82131bb416882d3051e042414581070526216c44c88d109f623343fc81490e520e8c0a38753099a3ba420b888d0fb91fe60a48729028e00643a940c383ee0e8c061467d8cba19f41a747bd828605143de80df0ff11f7637687dd119d10063768143028a10023fdc2ef05ba06640ca803303d11f760a181450ff51e5e3768143028a22b43ee80e10f2d23ae0178342898b15d426248e9834617aa471c4ff0b51) (ReplayFast.packedGroup 6 0xc4c2ee450598a22f3428286090bf63102304c9a7005e0b4c3e18c4f06e213ac2738c270c1231522aac555091b185c623848d0c3b13a42788c5d0c5e30b230bc9b5005e0b3c29e82af18ba13ac2738c2d18ca03b40d788f30b3e162a2aac5550bea027c2c480db095a0c4c17e866b09aa182e5f284f117bd18260d788f30bce218a2aacbdb07ca15522c5c2cf06b2205428345558b1e181433686690cd618dc76686a709aa053c1de83bf0aaa154c0b183eb085616b42c5815d02be0c4436f8239114a1e0c26c85a318b5181617f82fd068e0c4c187830d07d6181434183bc8c0b3af434b814f02a215540b1819d0b5a05742fec6df0a0d12b6187830d093a101420c84ac8997132c5f345fb89d213c4627862f184d132e2bf84cb0bea17ec61a85e11d7e3b342ed82f317e917ee2fa84fb97ca2fa418a82fd0cd613ec26a45f5801217d22f2c3150b8f1c6417e44cb97da15fc5ed85c7099630d45e482230bc2135400f8ace8bc313a42788c3b0c5e308a2d0c25911e5132e5f285a117d210c418a84cb0bbb218417e45c797b614f421585a1179230e4111874b0b5f1a0c2d3cebd1d421a5c0a782fd09ba154a2d0cbc317d21d2c18a882a8b1f088c5e1458d89d213c4603862f17f9162604f85878472085a1a7c34f131e00bc1698c0709d6139c5fe8c0d035e23cc28581c7103a218a19dc4d50cd60cec28f457f97ba15e60078ac68ad330241e88c028acf00bc2bc455d802e2f8a0ffc55d09d6139c2b383d1185a07fc6324567984e07fc62a455d98ba0f446274559814e085a29cc2651cfd149612c8f1a8a47005c5ff451188da0c3a282c2231d7e135435486a70cd618dc2a982fd0a0a0b7a286c63505bd141626e8c4c83d314f41ac802f11e606bc28585e70c5207a4283886305c6026219dc42b067513f660384eb09ce2ff40ff8c0c88f311c423c834284ef306c27584e7181e30840ffc8f3035e142c13b886303fe07a227dc4ed09e2132a27cc4330e95132e5ef81ed17e112d62d68506896714d4283436f879a26d41ec836e89630df418844af979613c45e344ad883e032a255c0a11785032e00480ca8953125420444a784f63c6a249c5e5077512461118bd4891b1354335846d08c912263ec8344890f112c35286bb0689121627688b088df0c4c7b0446d87d6283a234c42b021d11967a882fc87cf09e436243e587ce13041f244639dea0cca230c14f0a96139222fcc0f182a306427883a0885f13b42788c30883b005c5fd4411802e3072200cc151842306427683a1862a3d821cec43109da3b421cbc167062a14da1b7c147028a03244c3434f805e0aba19dcedf06850cc600b8bdc863b06ac13742e986ae134a16ac28106b20a5a169c37d061a0c441a0875f06890b465e683d918a10a5e1718297053201be017834100de019a167c37d0f850b361b087c2859703144e180cc85930d041a2834708563b6215ec3d107a62f4a157ced111fa0aa6215834706850a9e05a8ef70206067403241ed84f623ca0e5c1a70396065a048c1ed01210a4e09f861c80b3139c02c4291856e2122147c02b0c15035e2ef80d6851700ec3e84063805a018a076c0ed02c10a26004861681d3001407442638eb605820bcc3a30f7d05de0bc82e902ed097600a884082e700d40b942458eb21eaa11ec4950ced07de019871c83e700cc38d41c583ae14ca09dc4f1066104e61638f5a819f11bc067406d857a01b2097c2c1111d049e019888a821300d431040e58592129a071c2c91085038620e868e81b3029c1e340d5857a203a061c31b05f902ee01d8342815f2f3c60282df18b102b613381c8813311d42dc4091838a18b40d2408d9872315c1b28c4280df0eac04c406d8b4212642ea4019897e050c0a282dd0dda01b400c80e301ca01bc05d80ad012212a425584850ed602343bb82890b621b9435e82af028a05240a186f90a12148c3df8772811b050c0a286ed00da006407280e3015a024421784ab095202340a38739048e052437c85df027213fc3b485010996019c0218977069e060c33f896f04be02ba056c2e5098e160c2dc858e8123050c0a286ed00de02ec046806d0032038c0a380e50e72105c0a486f90bbe12fc09c82dd015a0b2c154876101b202443bb85b10dce17ec1d182d10ee5024604685df0dda01b400c80e301ca050c0a381450e72105c05682cb054e1d8c154876101b2035432a825f059e052437c813901221a4435e80c30ed2123402181a4818702440a1814509f21414061877281b3050c0a280d8818705140a481430df20bbc16e81090a721d7428481590ff60792056c143028a1bb4046806d0032038c0a380e50e72105c2ef80ad0186132c14280d501b3118c230877709fe1da206ac6e9028604e40a284b50b6202443bb40c3828a05240a186f90272030c25a839d07461da427e87728187050c0a280c2815b0234376806d0032038c0a18147028a039439c824702921be42ef8139015e132c05680c388c611843bb85050ed102b63768145028601b400c80e5027202342ef80e302921be40a38739048e02bc26580ad0a021dda057c28503e2240a056c08d0dda01b400c80e30286051c0a280e50e72091c20b81490df2177c09c82890b62240c37381f703e217ec3b984cb073a13f43b4406f811a1bb4036801901c6050c0a3814501ca))) (q (ReplayFast.packedGroup 6 0xc8e0c784fa841f083c4258199053a08a20c7c21d0a7a10ac0c78bff187a30dc61c831d8b5e0efa0c7c53d0856063c5f34063892e18bc03184c3072502de00180b7109601940d9822884830c7412041a784e2069a120c22904f608c410d408d809e087404680a704820dbc1988bff18260c8c61a8c3902ce053c75e88e109e2036c6114401814e0f1c1e48495035e23cc14a809910de189423b869486df029c017836f0aee0c8a1b7c0a708220f6400b802f0aee2f12120c04f043a09045ff8c131872059c29b831b159d0d4e114827b04923a72120c04f043a107400b8c19062a14dc0b68acc811b02341a98241002e305a120c3d108210236027821d011a09045ff8c13186e30d461c81671166053c31a8ebd0d12238419583be8483023400b845f03da1002046c21d0a7a10ac0468241182e31341cb8c36848308740c78c131872059c2ad814e831f1b042e3409d857e0092046c52317f5013e2bf808d079a0dbc0c7845d0012027421480a102323aec2b386e3019a001c1fd8051009e134c0508f1b042e08c412044ad86ee14fc295859b0a0d10a61e6836f031e117404e85f5095a0f341b7818f08ba027c06584af061e221c2148326895f0dbc0c7845d0bea0f44620809f01b6309c2788c4d07d63afc3678589042e1fd462944ad98a2311c5fc84330c3a114c30e86bf18a112ae27586a888bb024422e83cd09560f1c1e4870707d60ffc21582e985d22fb41ec8bcf179612bc3508e8d05ee131222ec02f05a60d643e1853d089a10e41b8837b0de2000c311811f054a0a8c171881d0a0d063e1e684ad0a86032c0c786c51d75063e0c783cd0a8602741a9845d18a2311c5fc84330c3a3afc7548ecd060a0f020c7c4ad031e150e5f683d9178512b625580a1092112ae04884ab07b22fb2248cbed08bb0f445f3441387a230b21a9cc3d07a230da191cc3d07b22f22174cc6307b22f52168c4c908110af600285dd03ae072c0b0819b056e0bd2141c35305d103f61bd883281230af4168408d8afe12b404680910142002407e8007005e0ffc1f5821704561ba40d84241814203341e485e908b2167c2a18506836330246028c011816163448d418b856e1af2048c08d095a02441fb883d01b102462bf808d031612b435280a7042e08c411a84cb04561c443298f1b036200ac12c862b07d60fec2fd86250122090436e823504620c8c30b42418d521b4c057c637036e24bc0a74091812219fc418830d06260bf433584d510f61b0c6124091898e11741f582350456096411885090c2e150417a828304d61a0404884af09da088c623409189223afc26a86a911fa1b4c367866b0c6e06dc2b1856505fa05742ef8413048216fc2e0839902c602bc0a685750122067c4d9865e8c2f131c30b45fb8afa029c10b8f1b07d20f2422c826b0b3e047c2fd89b5135a261c4dc85750446229a2fdc0a707d20f2426985fb06b61aea329c19d0a0a26844b889968363029c0d884c1099212e437841b1846208d40538007052e141431581b10c4a1be419186178a0e185c2da864686470c8c2a085e900cd185e29686530a0d06c631580a7000e0a5c1f48617079217ec0d885430dd91c466048c051802302c2c68ebf09aa1b3c335880311a91a960d788f30c521a92383c62f0a16205447981af005a1be437684c909720e4440d46f9898620c440d46ed8c420fec37883e906b60f2428386e58b3e1b92352c02d014e085c1188007052e069a0c5c57f011a12b401783590a7a1a9421c86ed03151bc6003829709a61b8e1fb883d078d0a5e31389ac831700bc352818b014e3c6c14b86e28ddb06bc479850b0b161b9614d85b8811b12b404686e50ace2f8c375c60b09aa19ac36082fc8dd32fb45f48bef158e1b9e0b686b08dc73c6c37182168dcb028406d46e3846a0a0236ec6c3188a13ac61246d39d7e1aa436785f3031230b461488d5185d1b161e4841f092a132c20446c389d213c461546c1862a2fa20c7c009031d1ad61a288850d6902362bf808d095917862f08c348d7b0ae40b046bb83621a5603383230a0d1a46032815f068e058c459468f896e12e41f44677898613241f4458f8b96168a279c52b09e6168a254c541039e14ba1c7c5b90a0d02360538f1b042e08c42658587056e03545ed808d01b218ac2388421099213340d382d5071e17ec33b858f09522fa45f58be5062a0d9444d44a9987e308c61d8c3909d63afc61e86a7142502362658bdb014e085c118857d0b0e3c6c06a82b709520f0c26084c9099a106c0d382d5071e17ec33b858f114e2274451808d062a30f42ba8c3e8b1f163c5f6468198ca088c5eb467f97a2088c62e46778a8214aa310c3c70c420f2a2fdc2b7014e0bd4148826b0bf50b56225844d05a9069e01681a6826f0b1409b44a9899612a42c34119814200241ee8119019919561bb853f0a5d03160a38145018903f60508ebb0622221c1e583dd107a125c07e84d3028e0312329c29b11ad12462488c628c5b0e94186462b81b2043c310c47107d1185e1fd83f71312134a2fdc4590972125436145dd83ae1dea2c3c0a7021e3d341e441a784ce069c0e382f4871f0e3c2aac497093a043a282c1b303620bd2031c4970c5e018c1d58392834f099c0cb81a705e9132e0538586895b15fc5ed84cb0aaa14142fa8c41013e162406d84ad184e) (q (ReplayFast.packedGroup 6 0x24b416f42979a1a3314685829718e632bc2198cfb1a260f4c111874b003e1a0c31a860d05be00740594297966e2d145718b0705aa10cc3a586830c1a3af47508edf052d01ee05382a700f6018a16ac3d307aa2cea167c01115f10b1613d819880f706ac051809f00222bd457e8add15f201ec576416b9a3e336c0b58d1a80f70f4c18a84330b8d0146051809f000600140d788f30a16099c03d8050857b204417f41ab857a06ac0538d0c857b06ac05382a780222bea13bc3d911f9097e0b1892a835706ac04f825f06b209dc71a8c9f07aa23ac21583bf0d06183475e829684ef09dc1ac853d08560efc341860d1d7a3a8415382971cb2030c5a242a79942030c57142978006001411182a684ef0f441e98ca284bf097c04f827718e10a260088adc84ef1f0c1c2825f1a0a14f42158d030a3e139c2758d0903da33a212fc09f0a7a10ac13b825f0b8e0c5463c42778a7a10ac1e9874b0d063a8417e8317062a2bf212fc3d118f906ae0d581df814e33220d9c2c5026506ae04f81ab190e36846d98db707aa14f421583bf0d063a840618b108363001416441ab813e330c45e853d08560efc3418ea10f02332a0b5c2390f55047e219851e8123075c15e806f84620582036c5cb0475018e01e806317c1018620c83e080bb06ac454405180ba018423f811e809f013c031806d0122029c05b884b00a201ba05bc6e303f901be0b0815f03f605ea028c09107f60ffc1f5884b014e06cc00480070bb601bc05b86e3045608d410581b103be141412f83cd079210ac1298289018e134c22d8051095a1b7475f84d50d421b3c33c816b06660bdc5f48bed098a2fba12fc3ff0dd1077e00c823d0e2d06ce4258091014e02dc37182290c420b5c17182e5054206cc1fd88ab02f60c340ae86df03ce141c1bb81a786ba134a0b5cc471886235462440d1892e3d6205bc02d01b602341144091834e09dc03782d5012200ac05b82cf043a077c62889a51352309c5fb83d709e217ac47086a90342067c75e86970be6053c0b1816b02ba057c0db82390312314c12f826501a215420efc3d117f218744a941a7852e089c14b8091000202dc03782cf109608740ef82e9034e1a0c1de83eb061e0c4c29b816302ba057c15f82f5039e1b744704297816e01bc167884b043a08a41508295052e0ba66288c4d184e31042d384f111c10a5e0d38683077e238421585a9085d069e75086050919024605b806f1096069c0038009012208a416b82e3054206cc14a817b0436057411c81e71cea1e0c29388590a0e10bc1a388fc834f0b3c208809f0006212c10e8229041a0a7c0d98690816f212c01681e9034e0a5c003406f909600bc05b806f0cad02de29e8359005e027c05b42cf980615a41a78490834f069c479426f8c6a090633586790daa0bea107c66b0d1207fe79582fc83d3001404f820e80db018c027821d00da029c0f481ff079a0f1c1e483ff08562f6c1208be902ce053c75e88e10c1600b405381af080209bc06d83528483307460c8c15183e0f642ba8bc50012001c0168c0f09e223842f58e8d0d261a5c0ce834705ee154426f85ad096507fe027806300da08745ed81ff095e14dc0a786350c6619ac3538be906362b64509846507fe2b6a0f4c02f06b21f0c0f48371028a26b4313862283ff08744c98c1d183207a42d383bb182907a616787c30a7a10e41c9837106f60ba41ed81e9048101b60278063043a07fc195856900da0b5413b8167029e3af447084f109f600b42098c2689f7024400480070823027c048432b809e018c0ff821d17b60cac208431d88660c72195c21d095e14dc459814f0c6a3af4335868911c213ec19584fd0636145456944fd877e313227dcc4306362b42208cc1d182a30642d383bb91c213b42788c2103da303a13bcc4d07a231620ffc21d059e09dc2b4806d03fe238475e84af029d09de167853d085608742088277095e14dc0a783130c6a3af434488e1061e14f421583eb07761822257c16702ca2b5213bcc1d183209dc1984411980613f47684393814e0f1c1fb83fb079210e412982e905ca051417586f504510ba6017828309a60dc41a041df898e077a16acc4707a231020efc4cd07be1c5a0c7c27104360afc0cd408d84ce0a740cc406d983a0f4460b4063809e02340c780a705aa0f341e383c907d610ac03182e908220e4c015845d187a30e461a85e11d1a1a8417b84c5187e0fe411c81df111a3a74036856e87270ba40048393031d104617480090822063a174c063031e029c16a83cd079210ac1e383eb0482212c11482951d3a08e4174424180de1134225822905b209247864063831e029c16a83cd079200b4120835900c61f0a22ec011158d094e129836f883e3b9a16ac21d05aa00bc1b782d5005a00bc37541df844e095c11c8e9d02c2077c14042d5843a0b5422e836e892330046028acb0b1a117e33180c288bb117416a86ea885f10bc62584ef184911760c782d5014e090606d824084ab05140a4805c848323cc14a81af0c5218bc0538241045209e4105840104aa1a3c2ea8f590ade161a214c4ef11c10b560c780a700de0d643e1853d00c615dc11482d904620b5474e406f86b20b8c14f81b300dd1076118815a882300bc1c9c0a7000d0c8e20c83e8831f124410e818f06460dbe5ff8c3d0bc230e4198c5a711c1) (ReplayFast.packedGroup 6 0x33d2028c21500a2007c1e9811f0152029c1cb80dd00e6001409a83bf117e1b1c1be83710bce01940f4811d012e088c25981de812f27fc5ba809704c50856028801f07a6047c00980a700e61184671822306b615443098cd51d8601945b2411f803e0f4c03982150576047c18e8433117e1d2c1b0868309f213c42578cf4863b01cc68e822303be0efc0b186c702be21fc11c8d1e8577004c028421580a2007c1e980a7015201cc009811f07ca07a410a8433117e13ec3a583610d0a1a0c2f8832f069a12bc4ff8d3501222dd210ac3d300e600144f88d1d01da088c0ef81d7102a22941df84d90d8e154a08fc3d319b60c746714051803e0f4c039800500a2054c08f849113120b4c5f68beb04460d6c1df85510c2618dc3638ec310fe104a08fc01f057608545f2860b023e2fb210ac01f07a6014415d8073091a0d7418e848d04290d7668e8ced0aa2346a15dc051003e0f4c039835d05762f9418ec2230639014600f807300a212445ee816703be2fb2028c051003e100466a8cdb09e210cc28f8ce28803007c039816703be34742b78cf480a3007c1e980730576088c0ef835b117e169c0b386130d062f747618299092201445b642bb857612445f642bb9a3a2fb4077821589f634d20efc07305be18dc1ad401f814e01cc6938afb04460f6400f816d0a1901ce20080730b19025e08280970eda01ac382407383be0f4c66788bf06c201cc21984f9053213c427686851982334c2f8827b065e23cc1a68b6280e7037405481df076e0f4c45f8215077e0f940028cc70576124443d8bdb198201945b1811d020a1db4039806b0f22025c382458d8146329a2c4c0a71a45161e0068af88aef004c66d4571801a2bea2b7c4f106a514a616385290f150aee00282bb198d15a627889528acf004c66a4563801a2c0209ac491000a050c3f780ed06f604d2230c00513b20b4c670435b87a6118215dc9d505a63332077c0ef0575069e1ad81a6847f088c1ec834d047d1546275833187b2088c1984543838239f21c4c38906f2134a29fc24109a9149e188888706f6230227dc43309d213ea291c04f16b514562718d9a8a2313a427ec36b1d5113ee27186891e5e3aa227cc433066a3b943a544e389d2135226fc451068512ce2a984d91149124e02384931c2232745c9822305be3b0c2a984dd0c1e21da257c2230b4d124e0518d5a8827013c2598b5d08262d62248c00505791236473838b03c21eac49583e30c9903be09381db071603bc46244898d121b4215ec109057911fe1bf81090fdd1186345866d03fd0efe1e9820e86a70f4c230835285530014335868905fe0aa41df4461862614421f6c00511ce07843d5838b025e021a1f0c1c103110aee002838b024e239c0ed80870576223a08dc11b01910eee2b882c30f150e5e0028479107a0f8215ec81f06fe12220d8c0a719fd012e04f8c70808f012c0ef804b008e027c0518c6b198e329c6678cc319960fb4232404b809605ac0538d2719fe348c11183d9062a0e5c17e853719ba19a40b1815f0d4e08e4230416b814e06c2025c04702d633f4217833b009505ae15e80a306020f4c0b5847f07da0bf417f8315069a0eec5b8447f87a632d465c831508ca088c33483970a6e3b346548163119207c60af8239197505ae15e83d3008e347468c822308ca169c1cb866b03e21a0c470801519da182c464887b02d50fb63348ecd09f10af6051809f008e31d463483d718e20af463c43bd87aa0efa047c0a7011d0e8e4708ea108c90d4e1e98f60867713c421984d51d521a24179c30503e90af62328ed705330f44179423f857a3b0a0f8c017008e00545f2835d19b5011e0538047054d06c604f8c7681eb0f642d3408f814632ca03dc4a50265011e0238cc300f6011c1de809f01462da46388cad1a0a088c1ea874880f7011c025cce9002a005c2484047813e028c0a5808f008e00140d881f1047e0c5403d82fd0856199c336866b002a0d0c2ff863710f60d1c14c81a301ea012c0828cb8847f07c40a581b1008e0014697833b09d6005425741f1829606c40238c7907ae119400a866b178621ec1c28c7a82df088c3a4414b87a60f441eb408f877a2d7c1e9804716e20c5417e866b16ea0d4c00a887b16aa0e145b94047800a11fc26f83d3091a0c5417e86650cce19b4334866f0d3a17fc3098ecd002a005c008849307da13ec0828ec301621d2c11f842b01a60d0c30c83470bf21904025804703e2023c1d184e3029605ba27dc0a319562f641ae8ca889270014249830689bf005400b8c6f17860d7463644c5857604ca14ccccd070a2f6a08ec11d05320a8e1518198891b00546788017091912ce5c08b5706ba2dfa23fc3bd16ce005400b847e895f34b41c28be88923335c1ae8be0891b337c1ae8be888ff2d541ae8b6488cb0f443c04461942634a2074c011160101961ac87c30a7a06bc479850b01d2125c36f806510c6115a1abc45106890196001800506ae23ac23b806486bb00141ae442f814632b2209c23914960b7a208c01115e9100604f8c6a87c7081419543d7813e31f21dec301077700540314393843a053a1aec1f703aa0f8c477435387a206c21a7c011002e2bc2195c15d02c2092c0bd42e982da118214bc3d10b8d06ae18d816d116901ee1e985e480c7018c03d80a7013e028c0d5829685ab))))) (q (q (q (ReplayFast.packedGroup 6 0x17a095c31f02550d760d18eb8832306440eb8f1e85df00c407c42dd86d607043cd428f928206ee00889ea827313c40c240278292050c1c5808080370b9417781b50a06009c00d406b89d63ab2013c149028a0014395401b93ca140c17782e5036a00f426682eb0292051426884c7028e1604035805f001205ec19383e90452006c09c8a23153225644e5822307b21d3c013863a82730bac1728229028a051c18d894512be24f425f8223114e137431d406b85de0b944f281b5033a0bac0a48143028a0b740a380010052275409c8a57132e06ec06389c1045201aa0ddca51079a195c31a866b0186252a09cc19d05de0b940da89e5000200ac01489d5051e14042668145098e051c1ae89ad150213c422a80c7079a0f7c32b85a30c6a18c43358e9305fa06ec32081391479115654c84cd05d605240a182e5098e0fa411489cb00d7088c1ec87db00d61c921aec2ef05ca06d44f2800100522754266814509a2051c1ae83cd018e115419382eb05ca08a4266858105de05ec25f800d12bd12fe1ec893d02da0c6c40b854b105911564da83d9130d0d760ce82ef05ca06d44f2802913aa0d7449c816d06360ce21aec19d13ca0bbc17281b5005600a44ea85a3051e140425f84d1098e19c418683910b4a0d7422a858e8b4b0bbc17281b5051e140409c864c8b4713342688326827312fc177830d061e0cac1b083ff036e04e42d285a304b210ac41d89f08ce3190419c816d0ce1195e26684c702a2195c1f4428f897e131c22c828e8ce300544a84657843a0312329c9890ca300344a0464d801a004c4a3428f8032133425f814305ca134416e828e8c8321b44ac831714e50a3e14080a3051d18ce24e84048c570d3475346298932043a313c10f0bd2106424e84088c431024310462388460f1a303c15f03f605822ebc52d070e174a212c5d70c0e127c087441f883e10941e3461d840a026a23dc41908f6134a249c2a10b710dbe1b78d6d0926393a1b7c36f1cae10dc6b7436f886610c46b941418dde05020e4c3af0a0d02b60e480ad013e089c10c40c18416029c08785e9018203ec07f80310e690b1607d824d853e1f3a04ec24d06dd023612482c5013a3b8202ec02d011a017230cc03301de001a30bc6170c3210cc21a8e448c33392c21b8e3a8c2f35ac6b484311acd185630a8d4f1a9210c46a346159b9210dc21a8dbc833700ec13881d3033517a605383c888f311e42f4460f9d3a232c78d460d8cea1826359869e854700dc15180f68c0b18146eb8ddd07aa323a302c6051932324a302c3d907a637d2203c97b080d17ee05180f70582086a03dc07f00f6020a240c3b50a89048624081208bf309e401b81928beb0e1c4ed45e988321ad2091c34d066502fe1c282c880b7016c05f8122809f00f402740b3874e02ca293c5270efd17960018f6884870ca412140b989de02e2201c4ef0805072e01681ca89bf00e426f435780720d5a209c037082507de0078b3e81db07540fb803301d90af601a82bc8bc30fcc17bc4e906ca135450786711d0e0bdc45045c789d623a2122c1f70489170618a813d87e620ba058c13d016116fe1e98302816304fc05845af87a60e722d3c01517e5167e0088b188b170e1400a8c208b1310ac29e456f98c213a4625455180222bca158c3f3056114361a68e8c89f321d4688430391c2283c7508302897b12f472a84f11c3112f627784ed1c1912ce2598e5b09d63862259c4ef09ce384a257cceb09de345a249c4351ca9118622b80ba88a7379c2738dea882f37142738dbe8487090c2768d7e882706b413681988803127c2e843f5834a33cc2738cf887af0ecc19343c589e213b467c43bf89d213c471343bb89e213a4679439789ce21c2067c4e7019d0d7625f84cd080a07f21adce2309d639a2197c00d0c150c7615d8e2909ce389a15dc4ef09d639b2154c2a91c3613b471442a989de13c473242979c4a139c70f424389d2139c6ba42158cf212f20ffc3d103fd084634683f483e310c42298f5c83df13b4218883883d310d414b41df95de00345ed41a589d613bc69c417182e213b42738d1a82e334842748d3882d713ac2788d1a8297003458241358bae168a08fc26510e904761bf8310820f03244de40dd877615b2069c1210191033e75f86cf0c3502d60068af08167130c25d83ad08ae0cfa04bc1d701d902460098be480e70034579406590960092028c47907890076023801d00a2027c6394051808e007402880a3195d0146054801d008e00140538d0d07a6343c6628d130446169c341874b107e0a642158d171a160d0c29e82a90a062dac31a86c7058a1d24249401d803a014404f80a318d1014604f801d00a231d42488bc3001a2b72028c09f003a26f40b5843307ae052c45f829909f60d843428c7b0be20e2c19a832f178613c41a6801318de2d7c0488c6c803b01cc00e808f07a6028c65c8cb50446077c1df816302ce1b1c6548a1303e1007e0de8922803b01cc00f8d2f07b2088c2c481df06b60efc30986370be61b1c05a80b31d863bdc79c8553020e090c00e81ef082e034c30a86191e2e194432080cf034a05c427781550805007e039801f07a6047c10a805106b60efc45f86130c6e1b1c1be80650446077c77b85a71d863ce40b1819d0d0616b40ae815f107e162c11c82111e3e2de2032cd3510f6) (q (ReplayFast.packedGroup 6 0x10cc28f801d1a09018e35c80a301de1244034801d008e1aec6e980631aca03b45cd84331c02068c1ea8e34877b38140768dd681df06c42ea801d085e156c248858d02ce254c2488433003a13c427486b905aa39340778e0885ab0b541de458d892200740238da10b1a254c27d84f11b5203bc6c844918baa124400e8cfc8d8700745f046c19b561af676083bc836300740d8409799d2025c68146bb803a011c0538e308d73007402545d5803a011c67d455b803a34021a2c01d1985098e40585d4819b0c340028311068a098c1a040c7818e0332160c43902110aae0c5821a82f30b040994141828205e2086c2ab02190f6605283d8824b13b409240278976009a028c37d00a10f561ea855a8bf709cc2fd46b589da1f1a0b4c25102d11ab61d6812c8c67028c78242a381460a8a2d1c24b0b45125e04f863288e711cc24b40d3814a034a353c4750dc91a960e381a880d712ac2f9806a8d4720540ae4135858604d204bc005012d1a562788df28d2305ec0bb824b02c1127e24e849f0a651a3624e849f0a55196e0d188728c8b106c1d9810889030f4c05e4209841212021abc38506ad134e17181e48423084432d4169840205ea0b2c4d302ca05a2304c4c109920d7a268c473092a0422265c4cb047213422f7c4950812130422c44278a06023425342e5806e09e447c85ef0331031e06383c681bb112c19e405180760ffc17280dd084e10e4028442787fe0dec213830e87c3139c1f081c10c1219120ffc66b0d1207fa2adc55b1ded1a2e7488cd88c2709ec770800504310f662268039067e0dec1b883c90796184c20c847d02110ad62c98520836702040d9808282cb05940b68c9485670acc63e8d0507a6349a159c2b318ee0f6467f42b387aa0f4463842ad855a0ad415987d489a72b9c2698ade8443088432f46859b0e363418a8d888d03365c6ce83d11b21016e14f805a8cff13442ac4623842e13460c58e9c81c30384311824e83170a540c5860709a118ce1138a0c8bdb00d4169404d809a284a268c84b020d0e9e1d383b3010112961878633061901f6252807d026d118e2768462870f0e1c26845c186260f442f642cb87a2170208bc1170595024e01480928ceb13a43a3467187fe02da24bc497074a0422336c02f05a5195e0e6815a8ca71a142f889268ca309ec012c219004a086a1fcc3c9078e10e41fc81088c9b15d44ad4183834604e2012c24901d6060c40480248c87082c78f43b580fe0eac04341c9876a072231dc63b062a2c2231dca331ae1187601d82d28c2703e439980fe8c1b14bc163c2c70a55034e22680d3079517fe21e8f0884a7347c1ff8d0a818f094c06340d3889a00e417a83c88197032c06945f788960f222fac10f05ea17a22f7c0a3043221e401245c9806e3c0404683e6850f081c1258106821b0a1c06f810c858709d42d582c3043516ce16b82e303cd0b1e16385d28b4b0df419e835506a213d4188830d0bea106c08445a3856e06ea14dc29b020d149e10387b287fb0ff41e54505806e025a1d5c3ab0c39109e21383a7021105a664181691915134e0b38ae089a30ddc08444cd801e2c0a263c8bd1b4a371c1ec8c88894307e40f2449b889e3c0406086cc890f125c188447b8346054223cc49b0942043a151c279043509b613682a2866b139c1b5860d066903461e380d10795118e2188ea888870e9c1d8870087bf086c10b818b052a041a056c1690d61006600c80ac80cb00640324389803211ea17ac01908f10bbe00c86b4811b006404641a78032069a04bc019012d0bae00c838885cb006429342d38032121a141c01905050a4600c82d2851f0064282428b80320a42131c0190ebd095600c828a83770064390414980321fba0a3c01904c5009600c8024828b00642fb41438032110a095c0190b6504a600c85c882130064269410780320bd2082c3d108c5031611583eb11a902ae27684310251017e01a88dc804f00c40988f54804300d4409401b834617bc44b401993fe00644b3801b00420954014865280430bac1728009045100660a481430ca226242d1802113e219444c4801b043a277c4ea84f10292050c0d181510c6a18c433c8e93030e04e412c81b700321ae404240218ca22624084828e8037194c01084cd09a2131c00d803d004e26f41f4805f01560d7c0628657020902ae0a28147113e1ebc0558754820b017c4f2802113ea007476c842b05dd03164f280210036017c17f866d0c26199c2ff8027137a274408286431281017e010801b004e26f426684c707d219340a280410f2a088c4ea402793ca13340a48143028a131c0a380c907be02840628001010225041b08027069a06ec4f8402785fe199c2f8801113d6042401389f10d4627ea010c9e5028a051c1e683d9020d006e0a4814512ce18ec01489bd13aa088c00d810913d6017c4f2812b1281006e31d89bd099a131c1f489e507b219340a48145028e1d3c2d2801b00ce0d1c4ea8941004222ca32bc0a5089a0bba326c149028a051c392870501561bda0ddc109037519060518ef88c7713340a284c7028e032400483df014203122d2c1490286168e0f989d9001e25022c7c27b0435140e13d8e9c8a030f4c41744bf89d21ab2177c143028a0bba22ac78500821c7a18fc22b04b23a72095c4cd09a20c0409542558292051402fc2550a06) (ReplayFast.packedGroup 6 0x29c012415b83ae056a141c3f7050506ee0dd802484e30dfc1ec4255806a06cc322830c8377092c1338271037609521cfc2e304020e7a1aac1b301363d4c16d8f4486a3153c0d884b106810bbe1aa835109a20bba258c3710581115e24a849d0679111e13284ef086a209a21fc01319cd0df627a868c85230df4148830d0962106c19e83ad064d0a4621f82910072111c258849508ae130c1be881906190a5610d8295042d0b0622082c0888f10fc1be830d0962106c1ff83fb0a9e0cf421c84470211153e1aa83510211111e1d8860c88871b2c34e86e0887f0df418684b1083616942258447087e042422184048a6f00345864535970e0f445c144c58956128e0d186370be6247a250c64d1e52246a242c2ff1e26199c10e8e9313ae3c6a0a8c1511e2618d41e686791e7617a2228c00d16990f7e1ef870500861eba1efc03f008a1cb219cc0a70bd90ba62748584858b37842188dd684eb11e426242378a5a14bc25185d28467011c13383de8353071c1338106831b2d8c0c0cb75031a0f542bf85b116e206340c084df16dd06061e883d516ca060418d8aae83030bf433182fd0cca3a0c02381670a6e0ce410e8217043208ac119823702ae004c0db818116aa06a45b3418d96e209d45ba8b69015a2ddc1e88b710d622aba056c0ad16dd03563498ebd063605b417486b0815b2dc42d880470d760fac05683c916ee12142a780d5031a190c316418d81aa16c45b886bb008e02b41e48b77090a153c26183fb07d6054c0c6816d08a214d206ac5b116e21aec02380ad0792121426182c501aa063413ac16d155d03561fd865d061a0ecc1d683b100c606cc01986af01aa1a6435382750a56021425085068d5f011c10d860f057e208a32ec4c307ee1aba2a7c4c307f60fdc023822b0706086c10b86990d4e190c2a785030cba1abe17580628cbb0c341d98063115602140fc8eea8c870af4031454f8456011c10b821d04361a9c261842b08b20b945b6854f09da13c45cc454f8bd63aa4746819d06c20d1c28383b1061912165b885b10d7602b45bb804707920fec1fb83eb0212050c21c854f0c5a08ac10b821d16f22db4242814e8a9f059c2a7862d96da2de427685a392362dd22a7c22b07062d9229ac4c308b20dc41a887a915822b1455a84e189de246a228cb7105ca034c162853509c22edc5dd8451123514d61158383156513861628b7115822b14276891a831b16c435d83fb07ee04245b880ad16ee011c1e483eb070608ac270847306ee0dc41d48b75018a1b2475e8697031a14d448d418d808e11641f682190d4e063229ac2e5058a11445dd84e9178113862d88b7116ee0c341898b750aea031435784e486bf0994754884f0a361a1a11ec5a30a0d030e1d2835e815b0f34061864316ea2dc45b480ad155d030e5bb86bb0b6208f41e683fb07ee0fac5ba8b710b6215d432e8383018a08ac36886c90cd63af434986971426153c11185ad01862adc5b0816d133e3c2427084e5033a042429a83130c5a141a061c0c305fa246c55683131e120c34084837706e22afc2748aba8cbb19745c446bb8b621ae602380b68cbb1b9c5594643801e2b0a303c2190436183c12482d70451046e11383dd02350b1622782c48baf16dc42c413d87a204f22eac107070216dc32145b196d60044557428d8cba3c5c14641a984ce00cc0d481068b1b00ec2fa4491870a1242244c80d091223522bfcf47171115f60ff887a89bf011c338445189de13b45ca405b814e0b5c171826b0419000e001800104fa1b3426f845100b603fa2adc3f31099154e1f580ce89f7191c27d454d820e12a40e7815d050e175a2a5c2390db113ee4038310858b09f427d80310589093611388ba818317a40528e9d1e3603fc060824c89f7029424d827d089e16a44f780fe89ef00e405282d289b307fc26a42c5808e0f241e5821b04321cd406082c4892300cc0ed819709ee14ba146c5530a9e0a342d8442f923a060a137c34d09e209bc12081630c9605740db818284df13c41a6826f112d0b960238037031e0b921f6c21d1e7e190a155c2ab042d03160238383018a02da14dc2b90535094601880868497092c1288558813f0b6c04f43df832a04a410c43d584720e0a1dec5751e450e0e303804707be212c10b4381941a085c159c231020d083610d85a904320a841248106836322141a18355021103361c18108816b0e04084409f840a01ea04bc097013e21942a6886a813f152c2a48866812f215c42a854710a5018e2bf80130169012e0078afc808f029c00e80630096011c73d86c280970074066809f0baa33fc35c804b003a340c217809706fa33f427884330d7a3412066c361013f012c00e8097013e007406685d4813f06c41ea809e8097012c0d840ef8026335a025c04b013f0074217404b8ab60d1407785d5076e142400e804b013e34141f282b309f6088c67e83ed02c6057c3518231041a08e4452857d07790fb611182df05aa18d421586110a7a3b0c5b440cd819a33f2077c0470d86004c02386c3003a39ea031c04700261b0a023c01d008e018c6d080a301de0fb40318491003a350c0538da909f63692077c06301de00746c343bd89b2229a031c01d00c603bc66b406380c6029c05180ef0922007407683ed0b1a0ef46ac84fb1c0d163600e842f036212441eac4f10d72))) (q (ReplayFast.packedGroup 6 0x101a101c91b1b55076e751813a80ab18641c589290066076c2978083032e0ec402a820282af012c0aac00f15dd012e00b81550096029c79e404b8b1e055c2138f3500960b5409a84ff030200a417d892911ce0e2c0d9c42107ae0fec0d942fb801e2bfa16ac167026a13fc16a81cb19e633c449488e707160c4c21083eb07fe0fec67b8ce905f62d9c01483d703650bee1a682fb0cca110c67a442782aa3cf20abc58f09d2012c0b38157001e04d40e58af282af06f4213822b02ae18e431e8ebd1d26053c3558e7e8bbf329418b8bb482ab011c00b8135039605522e2ce8f11c23a4c75e82b485ab13c428b41559eae055400f858f1e6a012c0b3800f05aa016c366821d1d9618d42e1c1ff16010b5621982d5160105562c785730a86003c0aa8135062e2aba2d8c95300b5163e007801f15f115fe27884e91c0d07de00b81f68ae7003c56e4543801e2bca149c6370be62392091c2930b0a048a28ec3f30d7d146e1f98d06824713c409186730cf63af42f982b4839700cc0e54155834613c435485170be6055409c45039d4a04ea27fc44f0d9a3c0413e849b0b52092425fc5b7045112b61b284be894f004c56344a597d22fbc48d8bec884f085c10d821d04b2053c76e818887c713c40c443b9801e2be21bec3eb016d0dd626084a4860b005c74240038072028c001400780262b5a001c003000d0b265ff8291180d007e00b82c9003e0af474242c9803e06ae00780131595007e00b801f02a6190a00fc371060a007c0d5853d08563d0c6758cfb006a20e427582c883570c1400f80350b620dd40d542c986fa0f4416441ab835633ea1bec3851a2106ae6888021070a0d1c16483d11c2a39640d181ab16890dd60078b2d0cb62ae209ac15300c5007e1ba801f026a2d021b8c0470ca104d600982bd17cd007e02385ed0cda187400f801317bd0376023877f07f6112c46f85f7026a0e2427f837101b9007e275818d0346007c0098be886eb0dd415e829100262faa1bacb41008e17b4182c01317c50c0e1be854e85ef00cc0ed8196856b068c499429389e2068c1a68484846f1de411b42438aea05b4272405b80b632b2062c4e90525016e02d85730a39016e02d80c5195a32c412182b51b0632c421884ed09aa3aa434483051ebd0ad61708cbc84871474658824306e90a4e1b282f706060ee47544243803a023433383f3038632e2062ccaf195a016c0628cb1197a093c65c40c58a3a090c00e808d84f615fc4b5821904620314046424380b632c433384d91971016e659851d0996016a11cc2390b1d016e659805b197507ce27686a90be61a8435981c10a8614441b582b4815b07cc0ea83e31125016e6568cb100b6090c32283cd197a13b40564243814e32c428e805b0d72188c1f5822b052608cc121851b019e230c6bc85751b0108ce11a823103ae1054119854c85271474053862304561ae41f58cb100b618b4329405b80b632ea109c43b1e11016e28e805b0323011c213827b094e140c4b5884b018b03140ae814582520652062c1c7032216dc083405b995a1474658805b0cce0e0c115865307d603641e680ad8c763d8202dc51d1962199c02d4095812a06ca02dc047016e0fac06283830456084c056805b02a2063202dc231008e25ac05b83fb0dc60a3c0d3805b039e0e04083820b0b6e16a4256814280b702dc1fd81a7046225ac147815d0caa05140a1838900b60a1c28340ad808e02dc1f58383045602b428d4241813e0caa056c047016e0e0c412823104560fac0a880ad10f61a8446182410d960d241a582930ac9146e6bb891b1af50a4e26a86790d5217cc02380b707f61b8c0d3896b051e17142e1829302ba1a8c0db8507031216dc12c81070b5607342158675009d0a4e2ef86a90be618dc02380b707f61b8c0d3896b051e058c0a6814f0342067c10e829307023c6c10382591dce141c74a85430b6a144c28d804f07f21d5a329ccb5123632e2109cd5d1236357a062cd4b1a9a350427886a10d9603120c3c4ab1d2a18dc12c814f043a084a0a8c34d03463a2c0c3852502a1170611580ce849f0f4421884ed0fa61a0c2e08652839702342c7418f86ca118a02ec499049d00b601681cb00ba063c083401f82ce007a333c4f11955164e1b286b485c313b42c942b7856e0a04170823a8cbb0d34120459387e63d72174c1bd09da3a54754859305d119162f485ef01b115861a688fc8a3b191465440d78d421b2c3598e830b7a06f443985610a3a3a5406b81568c8b003c576462d89da13c46b140d78342098406b460d869a3a347a788fc8a4b087429245a580520bb2046c27b011a08622c2c3cd085617a2269c4d3061d15fe023858e8ae7007429dc239055502f61e880bc8a6305740af81b7045611ac4a780ce862f002474c413d862e04f2269c3f9061913463478f58815f139c23580af0d510f0e0e0868680c30f0c0304429912e3af421444b1963e127600a8acc88df144c29d4409893a13241bc840887f30fdc17542c5858a37521bac01116150bd6237830c854b0f2417a83ca849f15b4127857282430a94090437387f211041e442b98572134c140433d857e14c205ac33d06e602d2066c375019909c601c844d04e20cfa12ac37f04aa0472210c421083603621a1c34106860dcc16043af9a3e34642ba8d1c825b08141d7812c87b3) (q (ReplayFast.packedGroup 6 0x14403b803901720f642c6825908560daa05cc29117d6139c0078e8f1d262f7c29c8ac880ef00bc03b8bf080a301d4017807717e202e401c805081730a441ec858d04a609642158875183501465f8829117d6029c02888750856043c1f580cf0456085c10d818b0a7a02e2028c0a704b2086c11585530d7100be009802f0a6e01d4017839b0522029c35c82ab07d608ac0c08ccd019e132c6684039807201d2017c075014e00bc077812b00a2004c672412b80260d44077802f00ea029c01c8cd50ce201d41488d5505ba37ea01cc44d04e200e408783f705dd03be017807700ea0a4407783d90b1a0964215843f10ea04aa077c013063e0d44277807501de064418f835109de01d401782910d421aa435985f319c20704035869f0806068c1b087c316f50d46009802f00ee339a18fc02f0acd0bee20086290ba1064622682710bd20d1c17d40ef81de00be03b80750522132c35c83f707f6094c0c8802f1a6e34fc67b82dd83820994343402f81a60a446be8d831ac2139c1a8802f098a06320c8c253014e0aac11586b907d6132c14882dd063e06440d2811a85bb0a446998d3919f213ac08d4253814e0aac11883d90352051a119cd03019e342203bc39b00eb01d4663807517ca0ea403a84cb1a3e01d41298077014e0aac35c822b07d6132c1198d2119da34642708d1c80ef0b742658d1f1a3a33f405382ab04561ae41f58d1911aa01dc36480f518e9094e03a8be504a60ea603a857684a701d418086b90752094a1ffc0a701190ea603a86b907d6029c155822b075205ac68c891b1a390ea60538d1b19da033c0468d208723051c0a481b706c211aa095c01319c102e66078bf316b2068c25585f3017101461ff88df00a20f1c22087a906162674095438789de21421bbc4ef052d0d7e2628d1a867b139c26242dd998e012c66d42d9814e086c307864706790b0e261867708b217a215bc2b704d50a6e053860684d7085c14a822905b20a020fec10f09a203620e7c887058607f203ac1cf0af201d211fc4f109d213b471641fb89e213b46cf41e78652079a0f9c4e909da372a0f3c4ed0add073e0098074832333e40678cf281cf08c411a85d480eb018c07380a70ce2064403a82ab04561ae41f581cf0776129421383bb08d1073e03180e7014e19c40c882ab04561ae41f58cf109e224842524119814e0aac1158335123633445bb812319ed039e0e7807500c6029c155822b0d720fac33883290232016c0f981fb03ce039c6338c5f185e10dc1af423d840205720fdc0630d720fac05382ab045601d40f98119046219c40fd818d088611c20fdc8f30352142a0f9c4e909da34e20e7c07500c60ca40e741e7823634fc69b81f319ed073e35c80a705560b9411a83fb07ee073c2dc830c839f0e443c688310752079a08dc91b1a6a033c69e40e7923631740678c6480eb018c05386b907f60fdc338807500ee039c171826b0cb216dc0fd843b08b5039e05382ab046208d435c83f7020e08a42548541039e3c6c1bb838702ba0f84312823c80ef029c1558231046a1ae41fb84970426041c1c384a880eb018c05382ab046208d411586b907d619c419482330232153421e805b02360f14238811900c6029c155822b0d720fac338823f00ee34fc67b8cd11a7631fc132843701ea187c33980e700ea21a203bc91b1a7a33d413284371d2a01dc754423f85362f546318c0b047e013e027818c8537246c16e411b814e19c435c83fb05560fdc32c82e30462089c04e832b1e36046c14d845b9156116a21ec0a70ce21ae41fd82ab07ee08d4118854d0cb21cd445d826905420a7c45580fb087a116a238cd0712363412234c00d12362c021f6c21907da086a22dc30f061a0fdc1c34443869a14fa1cfc16102ba08ac0b184a0866b333c67a84a316e90b760238c330c1a148a161c4b9072109562788b3484730b740e083eb08d20cd2046c2390119088e102839e841b09c412a41fb8586083207ac22301e9027e0fd809e821b123c08643e1896e11d2016c04700590e6e14880dc8353074c0d4438192d60e020ddc495090d0186238806081c3029c0dd40c7808e0382050c0a1018d0e3e27684e91bf90dae5f7887517d5046608c8cdf014e19c4311861d046633c218fcd2d019e34c208cc11919bd0b761b582dd063e0f820fcc437023d046608c8cca8303110c6064119865211f402d86b907ee187469981f906c20e1c1cd8869036e19cc33d815d1d7a17cc0b180b9034606040a7821d1a5e046416f8c7883f3029c3118231046a18742548107061a11f419581b706261ae41fb84f106520c9c261845b0bd20f3433b82271e3609640c4864b0cd60bf468041e78c3216cc0f381f9071d18660ae869105c608041c7447588ea0e242f445b9864e130c30c815d0d22080417185b88c330c9c26185b303ce07e42dcc5b911550b76278861b0d6e0b7223ec6190d72029c311823504621cd41fb86710c3a0e1c21e85e908fa03ec134854c8c3b1ae405386230ce208ac1f5828a8c33029c338862309f608ac35c83f707d60c3419383b10a560a2e6968d31019e34ca0b4c235064e130c1d683b10516086424988ab00ca05a40ae428b846209a414585b90a0e08040fc815c8b1f12ac6814443801a2c62213cb03001a2fba1ebcecf15e90bee1e688fc85ab239c299849f0b96) (ReplayFast.packedGroup 6 0x604263846d00a100160978cc709d200140c4818b16190016284818109d204bc00281b3098e016c21980470556039c0e682ef02ba00a4102818d104618ac1b086c1190904be0c082bd03bd01f60518147033622040a481c700ca01f4319826d0565001666480050103055465f4005800a334c63585af1985009e1888027080d00160ef818101020474663800501670dfc059411d998e03e629d8f19023a0dfc01a830d0556106c097840505de05cc24a86ad067d02066638053814614ec0188641023a0dfc1868081083610142248131004e014c07c41b39e0209f436682311e3e06ae1508228834f1a8c103881c8317361c22f8d8c81670c34059881a8313320c1e98d8683033bbc6624177884615b2094c1d505460f9c2fc82350252224a0b4c31509d205a20abc437116d04ae6d28daf02ae36b40958d4282d322dc215816882db17a43e2810e82d33d8c1e441678bc60c1a0abcda507e636b20a1c26b043504ae2de8446824709e44794119823223ca08dc54f068504663e183590a1614f40d781158d4e17f2084c3db06e5033601a80cd0a9e0d0207ec0db174903d61da815c81e7000469340ab88620d347588f29015503be1b0812a81b71aa428b85f3085d0206018800106220204056c131080d02861c582d4813b07fc5f640959696139c5a84077809a1494343402f801e2c4a000c4df005e0004266402f8142025403b80010d72029c01781cb00aa02746c7818b1936377c6fc83311bfd0286000802f012a015405381cb00ee036c35c809d099a062c6f881ab1bbd025600084cd00ee028400080a719ca33dc04a8cd116ee048c68f40958d720fec1fb80a7005e0aac11a8231091a00a405681a7012a0a3c0b4830d09a60de408a83e100ce082428340ad89fe050a050cd0700031ae40008077014202b4172805b00ee00bc05381cb00aa0ee405380b709da003c747860d1cf22abc57f85a101dd02de0078b04815b000404e8cbf005e000401980770142029c0e5809d05ca02dc0bb805505f602b46f68181164205b474b40b7861206ca056c00100ee00bc05381cb013a0b9402d8055031600cc67384371d520d840d9830c814300bc00080a70396015405b80a707d60b9402d8cfd1a12340c0b884370b7a033c73b884e813b00bc0ea8383112602b4195812f040217e2000c0f502a600bc00080a1071624a44738421064e0ec41fd809d05b2046c1d88108814303d40aa80f5001e03d40a98001013a03cc05080dd014e0df45828afd15fe059c0de80cf0456061a079c0a7005e03f478c800b023607641418270813b055c07a400181ea054c0178001071624a44738421064e0ecc1d883fb013a0b64079810984e6174c29540f384ea0b1c04240a18a8603d204ec02f1252108419383b10716029c18b84970a5614bc2e781d10c1e06d42ce88aa800303d40a980a7014212dc26084c3042617fc78480010582027406840a1805e03d4050810f01b206ec1ed82eb02120c2c08e80f302ae1162079c0311daa0e9c0798f1a814300bc1f583f707f60424050820d075a134a050c0a7005e0c5c07a80a1001e055c57780a7155e2c1410b8afe8143029c6748cc100962d9c676823f0c19000626180a7005e0c5c2ff83dd1e120d5423b80010141027626180a7005e0c5c2ff83dd1e1211dc0508001013a0a5410d827505720a0403f82db0135027604e812f0192089411d82db057e026c03f40f581ea32fc08c80f504a600bc246807701ba029c01782ab04561ae41f5848d1d7e1b3c669861b1999046607a8cbf0736094c07a80a7005e1ae424682ab07d608ac0c4811909d613c46df4119805e13fc0a180290d720fac1cd80a7055608ac35488c3075e046466541899b4e0a5c10140f580ee03d208dc0a7056e0a6a07ac253059208cc08d8189005e00c413f88e101ea337c06a8ce281eb23840538b21164a2ca430680f515660bb45704189831209fe2778694831300bc02d828b071624a4473831308420c9c1d983b107f6130c16c845904b209d42f48085079a06dc17e827f03110a2e6738cdb03f2338208dc0a7005e1ae424682ab07d60374115811b05150256053802f055608d411886b907f60fdc246802905da02540d3828f05de0b0c40e83e10a0d08ce1648cd7014e00bc35c848d05560fac11582328593094c27f82c9063e336c66f8af109e20c6c0b6864d19c50c7e053802f0d7212340a182ab07d605ac014822b063e0d462d18b70812b00bc01483f707f60fe404a8108836706cc017431f814e17120a1c0a7005e0aac11886b907f625ac09983f705de0e04083820b054216a421d8143074e134a177c1cd013e0572164c0a7005e0a5c6808cd70d720aac1f5822b08e10a5e27584f11baa123471f4253814e00bc1298d851b321ae4246807705560fac6cd8d95045613a448d8d9c84a701dc053802f19aa33c46768af3091a05b415583bb0456128467a4217819e17642e341f389e2073e1a688fd0b0a3a320a8c4f102a106ae3068b8e832307cc20b418b871e37bc2738df2830337bc2de8df2825716ec29940ef8b7a166206ec4f1007102e61f586d708d501de15e802e80eb10dc43a4051839e0c4201cc377052e13ac735402f89be00e40178bee807300e40d5802f00720c0403a82c905222fec35c80dd0cfe0fac2e08c0c8073155c03a802f0522)))) (q (q (ReplayFast.packedGroup 6 0x2da41d18b7080372d3c5a6801b169100861e88e2080370fcc46a4009808e0022005c1e10f56017c1c282e701e2193c0bc40098012002c6648033062e06240d24009804e002c0048317091a006c02d8021006600e40298953086a00cc29d8317015233b4132806f038e39a2037c87510a2177a029c17301b90086004848d00360644013805b12a6009c08e800880370024013803501650026013800b004214ec019805303c21eac495806f00b608d40b1807f001202b4057801b19ee0b84676401b89de061c00d40af82c233e2004c0290012027c0838227022d01fe02d80f900fe364c6d88db9137e06d203fccc705c23342029c033004e0084029800b030200e403f805b086a02bc07e8317006600e40af40af806600e42ad853b1a6e063c68f407f804e008402d8d17006600e429d8128803713bc132855b00362ee2010c053004e002c78c8009004214ec0198181015e03bc21a807f01b612cc07ec8391c29036e06d81ba80ff10d429d826500fe0e1c5d58875175d01fe13284ef00fd03be65584ef01de21445be40ef89de21440088ab0815f02bc68b40db89ce06e203fc55b06ba2dda029c027001614ec019807f062e1234029805b0072036c30b80ef12a6380c7218e3f173a099409540ef8072391407e8e0a81b7009c03f805301b600cc24680390b61036e03f8027023901fe013800b00fe03bc02d811119f600cc29d85a501b613b467e40db99fa06fc06d8ce8837f156c5d141bb8ab633da0c3c0db0ab62dda0afc4350a7609940af81bb030e0d745d74187830e062e0fc8baa830f099421a88450c921b6c1cb8d1082bf14ec0af80db0ab6063c5df415f84ca156c1ae8bb8825304b4219851d031503be013807f006614ec30a812900b6057c0f08da31b5a36846c883f301de1ad20afc05b006614ec7778db51b2636e40fc8db0825337146e68dbb03f6200203fc0330a76009c0058f19006a0bb4010811100fe32b4674843509de09940948e33173638dc095c8450c060e5a094c12917420ac45d1412989de211432480110db62ce41cb8b3c81cb17040af407f80fe364206dc265108a061c325407f804e3c640108da1025636a2013c00b025214ec049807f091a014c013803906c2039406d81bf03a207545cb85911c35075602981d504de2dba0eacbb3067a397a0e8ce29177a09bc73241bf8252123401c8b850b2236f206dc0e5025201fc029848d0072002c0498e051b4a2e7c06d8e3a81cb14ec005809300fe009c1b0812900a6123401c80e5037e07440ea8cf316ce33b432e869a83ab07542318b6c83ab09bc1af41d19a4233e41378b78837f0394094848d0072334c0498cc716c60d342188105199d0396684846319f901fe0058093025201fc0728189054e383c4288ba683130c74154813d80423c62072ccc900ff002c0498129030204f403f80ad897a02b203fc00b012614ec09480af03120784495807f01ca0cac103852c831300e429d818910a22db40c78b72827b060409e800a830b2cb43e68e1082ff13bc2e2413d812614ec094817f030a04f45b5838719d504f60df8aaf16ee04f45ba41bf870e33dc579813d19e9061678c8021015e12cc70c8e5b098a2ec20bfc09302fe06dc0888b691e3200840948ce909de068c0c285f30b1d05fe088809302ba058c0948ce908522da2088c0af1c71024e0188009022217ec155824d0462041c0e6823d012503e62cf8dba81bb00e47128bbb098a39aa01cc23f007102b63548ceb09462daa03fc03104a201fc1d5815c8017002c019c12900660754477889300de08d404f810704ce086414e8192801702b463b80ad19de002c24680ad1a4a002c24680ad063a001429d80dd1a5634a42de84ab0a62057c75f863702c608ac36d814d019e06741f58311061e0d84293873708d60d1c0bf84b50b290376029853b1cca398c25585310c6e058c16f8e60815b002c02980ad00b6123406e817319d9037602d848d01ba254c29d8d21086a099468f88751a3502b600580f9091a06fc637805301ba31d464084310c8214ec63d8c7f0a6221d423180db02be056412c836116be17940568310837f002c0df81d119f216bc67441d180a633b20dfc00b00a6123406e81bf03a210c42d7851f1a0907461a98d08838f13145dc41bf80a60d4c67e4173847e254a07cc00b091a0014666405380a603e2005c173001634320ddce5110ea394a005c1bb001605cc6398d0b0b5e33ea0ddc1731a2d061e33c868905e621a20b0c33b0259057e0b0815f036e058c0c341b980222cc20dac4f1128603be0778446831722dc737417382e615420c4cced19ee33e42c98cf282e70a9c00582cf09e20a2400885bf15e904b60088b50815f0044582400b9e32008401a853b0016060468884b31a2e33ac6398d0d13da27a467d8d1507a606242de88fd1ec21a84507842b090610b41a38399081e1acc19f83610a4202bc0dc81bf043e0882005c2a71e320084005818b0259002e29d8f19001614f4215817305123afc7688ecd07a6146c1e0412d8a7604b20d2ccef10a22dba096cd371a06120463d4021806a0e140f0812d0041062e0d28cf283133afc766874b18e505ce27384eb19f104b6041812d02b9001600280010301055602381ca825f011c0464005999205540028cbf068a14ea002c12f198e0014274812f0a12) (q (ReplayFast.packedGroup 6 0xe6006800119f500ae000858d07b210ac12c84f91a2d00360068be7001a15c2012c02b0d9a044c150874301c62162006c039004a00341eb804f013a0b845f84025809e00e4006802507ae0194037825717dd01be0628bea80cb019406d860b017a2fb2032c5e117d5013e006802517c900e60068be3004a003401c8be500ca13c4027406587ae007429d800d17de0034037806517bd01be012800d007202cc5f2804f83e22fc201cc00d07ae00945f28be3025e2f7c137804e801b00541eb801d0a760034037803909e234ec1eb84d91a2900e6037800d07ae007401c80730a7633dc68a8d3f09da18bc0558b7680e7036c12b8cf680df00341eb801d004a0142006c01507ae0094006806f1a16345c0f78d1280df0f5c006806f0ac6093c0a5406f804a161a006c05300de0f5c01280ad00b61b3410e8073017209bc278818d0bb6003456e83d31602013457e40ad870608ac037802507ae02b42b480b99a3234741e886e715f102b64ee8ced086627842c18cf519e20f440ff8edb091215d4363834b06920fc41f7828c811b13f4688406f802a05f41eb80250072036c28280651a16345c1b784ed0c5e14345b5406581b6075c2ab80ee80a314ec68f403980e60f5c00e8025011a00e468b806f1a1500e61eb801d011a0094028806507d6016c0b881c312a61142012c02517ce005401c8291004a3432047c1d7007617740cd8231046e041a01cc02517ce00540478047004a00e2047c0251a4a009405d80cf038202e4056808f05ba34aa056c025057602b469540cf808e349468684eb0aae0f0c47080f304b21a5c1f68d228177009469280250176033c0128cee819f34ac1c88d0c81770dc467740b981d2395a056c0b901c9027600e853b17dd01f61488d12804b0094056829117c60a440294025815a0f5c00e853b004a2f8c1eb807d013a30bc62f857d18c5027600e811680fb0f5c04e83d700fa2fac5f8839117bd01f603e809d97d6027443d407d803a19445ef402580fa345407c807d004a3444035c1c100d6068c68b80dd16d5009607c807d07ae344400e8d1719d60b940128caf04b2222203ec3d701f201f469b8d3b03fe1a6c69f407d87ae03e403e80bb1a6a34e427784d8817705f400e84eb038212ac43d84a30cd61a2405d82f106260c3c1f580e50e4616245bc40bb866a037469e407d87ae03e400e811d01fa0f4403e81110cd61a2417882ff06260d1c18783eb0e4610ac05d82ab0456033c67c407d996e01f467941118d3632f403e8cf881fb044407e839119e904761eb812903fe00340958cf302920dec69c843503d23b6c189834706ea0472095c69b160904a669a8cf5072234f208ec07d08c1045e1558231028e06a401241119c5601f46bd40fd9c5e01f46c040f987ae03e40298f4910f600342e140f987ae0074328807281e303c4276825481e32d442778b2e81df105436c823509f614b41438267035a0652074c1c100d611ac0d183610f862e9a032c279006e104c47c81990d4a074c0328107046218ca06ec2cd08d5036e023896b03ae09ec20a81450c2502ce0f3856f09ce3112057c319048502b600a845c81270034577406f886201ba03fc4e709d22d42037c00d0a222d0a029c00d15ed00860028db4803704b472a400b801604f2004c00900360af424680ed00420f541c1822b008e039c0e6815d02c60814411836100a60efc037807f012616440c640938012006c246838307aa011c073802905da06cc177407f9c921284723406f8042349a029ce1b1cbe398c7308e5d09d61282010c009003603b424682bd07aa0e0c02380e7039a05740b1820510460d84010806f00fe024c05683d105fe22cc334821d1d9a1b3402940ad9a5e02b47158b3309d2198c3e640ad9a5e011c137850303b606341e9831b062e2baa049cccf07a20bfc281866b0a2901fe004801b057a123407683d50706011c07381cd004201bc0ae8201034e0d1c1a68507031a16d418b81b3044501be0ae81630afe01bc4a986a900b618dc1c986cc80df369c6d5839f1b59008600d8009091a0e0c1ea804701ce07340ae816301da0af4037807f1c462cbc71080210d62387203fcd1d07a21364275835b16961ac4733406f80360024246838307aa011c07381cd02ba058c11580ed057a054c71e8e031c82390c14b84a0803703b400d40398a7634a200dc01b1a1a0a9c00dc0470036002401c8ceb12d607843d5892b006616ec29d8d150f5608ac09e8d0b1a26343c27883bc8073006c0c0803919d5014e14c805a807314ec68a8d131a1e344427588e119f6009e06a8af68037011c2a8853b0012009c49581630f5608ac09e81e112d6060401985bb0072347c278801b0a3634c41d18d3a8037238435084d51d7a1b2c344814f043a1b3402d81f50022006a01cc7ab04560fcc2b286c91d7a24ac0b18897029e08743668381013e00a40c640338a5a175c14340278aa214ec0c08009004e00cc01c84f106b500e629d80330072016c26a86791a3e12b469b40398a7600cc0d980930b8a2dda019c16b09aa171434483f30066016c0fa8d1d101a33f2019c3f30a763c040d9822b01260d42013c53b0066009c2758d36804f14ec26a80271a7634c433584650a3500ce01984eb1a6a34b41658d0280670fcc013c4d50d1200d42e280e91d8a009c1768288804f) (ReplayFast.packedGroup 6 0x113c05985a8820b000468b4101971a2e240f78b90814b000466c40198032064a00ec0a5088a04c40804007800e007206bc00701ad03f60038eb8809b001c02640f9800e09da079c0070ac103c6003844281df001c7b040ed800e145a074c007109d0396003810481c3001c1d040dd800e085206dc00712a5033e0038838818b001c40240bf800e23f205dc0071d5102e60038e8c816f001c75f40b5800e3a3a04ac00706650246003832c811f001c2cb408d800e1aa203fc07f106e20d426b882880ff01fc48a84db11d901fe26e81e280f301e409b407d800e1a82039cebd00bf001c470404f8cf2009a01ec3d3041e009e00384d4803f001c15740138bd6001e003806b004e007c00984e919c1004e009801f19b2023c003c03d0026009c27484f10652001c1e28ceb19e6017c197403d804e13c40274027802600f4013802b003e0a4466c402b80160032013c02707ea00f4015800906720032015c073004f00f41b8802b00d6009c01e402b807a01ac0154027800e007c008802708a501ce00f8cd509d6338201ec03d001200040098d0a809f007c66a403d803e336a015c007003e0a442488011009d007e007800680270044003c01300fa001c048801300fa00f4276808c8027004c003803d00fe2c82009c06b003d001e0098007003e00f459584e700e62c9a009c009000e02d400f8001000e00ac2588491003d001e003807d0025001e04a84e700fa001c05ac09509ce01f400f806b1e95025600f806b007a339c01e808d00fb007c035809500fa1244593847f018901fe2768b2a80fb01fc00f807d09da01ac66d807d09da007c02a81f680fb007c035803d00fe2cac02a807c812b007c04a806b057a139c01e8b47002e2caa04ac03d0a1205c203fc03d00fe02542768b52807b007c1b8803c80e7124414884b0807b01cc05a801f00d600f205ac0b5003d01ce00f8073016b012c0aa81de816702cc33b83c881670f241e5868f071102c61ef845510b901ce00f807304f6049c566807303da172402d8b2101622c8c2198b29163a027476d40b180e6000412e4073848a003201ecb2109d22c9a00fc03d0162007c0258073162502c6078803d07ea0a4400b84ae807b02c401e8009001a0ce4058803d001a002c1fa40b195f201ce2788af280bf0784039403d963613c45908b1b09de02c405980b5016e0a4401e8d511aa6112c02f85a6807b0a4427b8357007902de1488df71bd6355c2c58660816702cc05accd701622ca41488b1f017e1272059cb1b0162011c0598b23163613bc59585ed093902ce14884ef1bd6378c2fb866d0bda1dfc1e68b8b083213bc1488deb08960c0c0ef8de9016a084c0b78c9081632c6c2758b26810700c4041404f84ba304a01ecc17002a378a017c25d17b9009e23f8ce709ce3d2a00ec135003a3d5c44a802701660c94007804b016e00a4176802f007a0c0435485f309aa1a240588ae915ca24fc49d81bd05d23d7c1f18125073a04e41b18369081a096c1308467033e084432f822d009d02c626a86890c2216bc1e980b10e96255447e8f610172283a017c4d50cd624a4473831307d60bc4280800f15d5009e44a801d1eae000435480db001e2af40138abb06fe02ec56040278d52036c007893500962b1449b8001157a135434483011ebe1f4c092846305260fac206848b079e0d240d0819f11ce0844117804f157d007644a801d03be009c587837f0176033a013c001199100760ef8895004e2c3c00e802f062e0372017c02f161e110c5b140dd800a2c52013c02703be22544948313161e007406e8317117a3d8206ec1df12520c4c06e850f1b8103760ef89290626027426a84430cd614d417c40db83460a4a05fc3d1006a02fa06bc64b0c6a0ad2068c035019a10e40d84027802e009a067c00f162d031600b8b42817b09e4051803701fd02ee1e882f48173120c207842d073219f2059c00f015a2bea026cba9009a2eba02ec05d07f902b600b80011e6902ae05380010bde07f2053c5e90d1e01da030c06102ee0fa2050c0010c41017625c849500b902761a6818c8127000418240138522004a047c05500c5004e009855c811b004c5f8407d802e345a03bc00102d901ce00080a080df000431340219dde0082035c0ed001901966c5800980120032027c4e701ad00ae2a5802a804f33240008cc4801b00345ed8093001b009c0068039800200b622e8be28057036c282804f01b600aa013c015004d00ae053800103ae00ac2f780d901a23d6424c81c480570004087849f02d9009e00684cb001a00ac000802d19d6345467d80391a1613c40138d128073000468a80391a2e13bc03e80279a1e009c4704051814e05fa016c00101b6152c0eb8d17009e0144685802d09da2dac0e78cfa80a3092c20e404f81c2023c0ad40398002112c0b686270b9a13ca015c065009e00ac0068001007201446884039801a000468882e5005613a40278329001a000401c805a809f0034015804f000234441ff84e9000233ac0e08d0f1a2614442c2807680a3000468b823919d500e668b8437011900ae00680010072342c0278001005634440358cea807300e400680a700e60144265806e80e700042ab8d0b00df029c000844b0bee19b4328877f079a34440b68b6b19d6115c0d184eb068e1212032c00d009f029c000853b1a29))) (q (q (ReplayFast.packedGroup 6 0xac7768024805700740058329005500be01180aa8057003401180490706212c012823501120a1c08380730a0e0814042805701850096006815d1096022200ec01d046219fa00ec00b0652003401884cb004600bc171824d11760164134829d05420a7c10e80c1003a009421587ff00aa00cc0f0807900020084011806b011a02e431b83470a0e1514015810501b20f3401f847b0116385c2de8e12807f01345d640338106072404d402f801a00c400f84cb020e02240178f1b01ea11e434c8076805f0574011800d005e132c105801d0ffe007c03580011dda0a1c1028083006614b41c640338046000401583a501b22084283402f8062132c74e8657040a0ed4041869900dd007e139801e80170004005802d81a6342a005c02300d600040058d5b1ae62df40328d4480170004685800100d633ac00580010059002e2658035001617d421580230002345468b811f1a2100ae25d82d0804700bc0498023005500be011804b00570d3c052402389960034017802300561092011c00d0706008c0e681e100b9008e1c18231018e00bc001800d0672016c034858300020574019805d064207ac171809f0402081c1028029011e0634099807700da021421d8891071a030c1ca84c900a610242838ee701521a9c156803f0c7e010c38680230082037c38740238f121cec37d80230815010e02280430de61bfc384870b0dfa04fc123828509ae11ba01fc2ad099e00fc3b487030f6a1e3c3d8848f0a26050201fc10b007e1cbc389810d0e4d023e23c8555010901b619c813300ee021421d88910186022c42f87b7007e1cc2015c02f125607843d58033000616ec2e685cb00da00ac006807700e224ac0f0843b0b3600a419584a90402081c061850680db023c6718ce50002017c65f806d1ba62c7c06a8de480db01f434e806d1bb202bc58e406d80fa1b2c0088b2501c201b428c408f8096024a044c1cd03ba041a03fc06b0aa101ce23c813280e324ac0f0824080d702b40094017802e004a007c00f0025019e2b98012803f08d400f405389761324033401380d6004a01bc39d19b5004e7488012803310cc06740138026336c01b801900b6036c66c401999b200640098cdb02fa1724673805300e20d34091810119c501c60098cdb006e10c40728ce280ab0d8405d403799ba00660008cd900222c740088063164a006417b801319b603141a681af156500660098cdb197e3cdc00c805b02ae01c46734019806e09e41f38055043a017c75e806300e608a443e801880e7004c66d8365053e02f421580ba80e30554031406d87d60f3406c4047808e050a033c04701410196023817e80c3011c0b4405d808e039a02cc0470529015e02386248077011c10c402f808e25aa012c04701ed007e023821a8027007c0358057008e01ac671803b0232034c012806100ba1304264841f00ce00bc1ed83c70af60194009819d00b20cdc1aa80628027011c009821d0192032c09081ad012d01960358cbe805f011c035806100ba019c6718065011a18dc000802f078e0f3405f80ef068e1a1402c819d029a3bdc0b240598f5200ec0cb8115033100be023806b00c20174033842b004a338c032803b05a6339c05b86db00020fac017849100da0f641a38259017e03e4047854700b101b6023806b00c201741f58067085613240128ce300760b4c67380b70db6023431b8cbf0bce0f6412c86a7011e141c0ce80131dee152402ccc9b00b2325a033c04709820f241e583db064501862208555120d017603580d100c50096023806b00ca00ec1698ce700020a9402e843900c2098c01280cd005d00960238439099204240124061808e00ec152843908560174169811b099204241b983cd00c202fc2dd834701d21ea412c852901d501960358cd680af3c1c031847f1bc5007e00f83b70011007e01d8cd7003e0f446714055808e1d32029cdcf008e336c0008dd700c6072c02a82c51bb60374271404f86ce017a016c02d002a014a024c821013217a2012c06106e500165a680f11581000e2e48003000a176c24d8025000e012c5c086811b2a03cc6c84025800a126c00485db0d9a08742e480251b0e373c5c4807308f500960128005093600240018cdb0bb60272012c005093600242ed8ce30b92000c66d86cd043a00940048d871b9e2e2423d81a30c6a18c430086791d26012409d818301120d8403881b701063042012c0090b92000c66d86cd043a09f40518025085616ac2d480e30b5a040c0278065171a013c6e881a31e06035a027c3d10abe3ce2012c009012a19cc75e8025009e11ec5c680e51711013e004806501ca361a012cdd101ca373a002c6cd1e0209240598229001206ac16b829f053a216407d842b00fe019c28383470d9a3c04124822905c60b5c05980090b92000c11d80250b96079432080571d6e0d840278007009600146cd404f8012336c027809080cf1b34780824909ea019c036820880ff1b347808249035608a442c829d053e0b8c16b80b300120f940c6807f09ea08ec2e5856b04121ecc441830b0042012c30280b080ff02cc00480fb0d9a3c04124822905c605d40d58859053a0b5c1f280030a0e0db43048473075a160411d80090b9615ac18580210096181403f8cde81f71b34780824904fa12fc2d440e384fa028c07f80fb0062038a059c27d0146) (ReplayFast.packedGroup 4 0x8c0008eef00ca006a006c01d0022002c01280c5062a007c0c6809d0042097c006402180be1a4c07684e51b8615d46e0401d8022007c0038cdb03e62d92008c00b0022007c0038021003a2bc2010c02900160044010800d0b4a2bfc053842b116e2be2014c00b0022007c0038af08043034c01040258016004457e401f80fe002e000800b000e01ac675400b8002007c01680a50016008600685a500520074265802300d600bc02380a706b21f0c118823508720a3c01085070bfa082403d40218046124c3538f1a803f0294005800d0b4a0ca4265802f014a007c1188382803f008405284cb001600342d28053014e10ac00f828f02ba073404488bb05420294005801d00d600042a280b5004e141c2f8866b068e24240c28e008043029400680010996002c00e85a5004200a40b1824b004a02240ac8058804b014c0538445065200041c680870d323c6c10e804e803b132c011800d070600a42d2892b03c208c403880a702f6111410387ff0a59002e05284cb004601ac0058329003a009478d855904b208d414082e3001a016c01581e1065500ae011806b000200ac70c8e1700ea384a015c001004600ac0188dbb02a238e2018c001086e01446dc8875199900ae5d8818b175d0096052801d00160ca42658025044e00ba012c0a500d6)) (q (ReplayFast.packedGroup 3 0x4401381ff0009004600885a5007a019a008c0170021003e007800d99820004004854300071a2c00d818d0032338c00e8cdb0006339c00681ef0029003600d800c803b000466d800319ce00540548605006d0036647800d1711006e00d801319a9006e0d1805f01fa3af412c847b043a00ea00cc32500c5000e001801580023372001ccd70652000a008cf350002002466c40038006016c00c8ce2801b1694031400b8012000600084cb005100060008411001500060058025062a031403e83470cde00040778015079a00e406c803507d6059a000c0110016009400f800d000207cc0308b72800300445b6800b003e) (ReplayFast.packedGroup 1 0x2800b000600040048080800b001c00680131eae00340078001000a3cf400940058026129c009800508fe2252002c013112a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23949 : (runProg 6 (evenMask 217) (s23949,get4 s23949 0) p23949).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1.H2 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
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
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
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
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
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
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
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
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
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
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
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
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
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
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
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
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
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
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3107 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3114 := (m.upC 60 0 [61, 52, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3120 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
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
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3224 := (m.upC 62 0 [60, 58, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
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
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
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
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5953 := (m.poolC false [3, 5] [15] 0 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [63] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5961 := (m.poolC false [3, 9] [15] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 9] [63] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [63] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [63] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6141 := (m.poolC false [6, 40] [15] 0 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6143 := (m.poolC false [6, 40] [63] 0 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6157 := (m.poolC false [6, 57] [15] 0 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 36] [63] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6245 := (m.poolC false [10, 20] [15] 0 0 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6247 := (m.poolC false [10, 20] [63] 0 0 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [63] 0 1 (by decide))
  have Z6257 := (m.poolC false [10, 34] [15] 0 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6259 := (m.poolC false [10, 34] [63] 0 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6470 := (m.poolC false [20, 51] [15] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6482 := (m.poolC false [20, 57] [15] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [15] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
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
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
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
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h3 h9 h11 h50 h51 h57 h68 h75 h89 h114 h115 h118 h121
  have u3 := posOk (f:=f) (i:=3) ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mpr h3)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u11 := negOk (f:=f) (i:=11) (fun eq => h11 ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u121 := negOk (f:=f) (i:=121) (fun eq => h121 ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u3 (R u1 Z3 1) 3)
  have u5 := (R u3 (R u1 Z8 1) 3)
  have u17 := (R u3 (R u1 Z10 1) 3)
  have u33 := (R u3 (R u1 Z11 1) 3)
  have u67 := (R u3 Z88 3)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u117 := (R u114 (R u113 Z2507 113) 114)
  have u97 := (R u114 (R u113 Z2509 113) 114)
  have u81 := (R u114 (R u113 Z2510 113) 114)
  have u116 := (R u118 (R u114 (R u113 Z2549 113) 114) 118)
  have u122 := (R u118 (R u114 (R u113 Z2553 113) 114) 118)
  have u98 := (R u118 (R u114 (R u113 Z2554 113) 114) 118)
  have u82 := (R u118 (R u114 (R u113 Z2555 113) 114) 118)
  have u54 := (R u118 Z2734 118)
  have good : Claims4 f s23949 := ⟨⟨⟨⟨⟨⟨(R u65 Z20 65),Z5309,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u96 Z1238 96),(R (R (R Z6284 u11 11) u75 75) u122 122),(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2236,(R Z7087 u82 82),Z2236,Z2236⟩,⟨Z3378,(R Z7643 u98 98),Z3378,Z3378⟩⟩,⟨⟨(R Z348 u67 67),Z5568,(R Z348 u67 67),(R Z348 u67 67)⟩,⟨Z1516,(R Z6606 u116 116),Z1516,Z1516⟩,⟨(R u112 Z2390 112),(R (R Z7187 u11 11) u75 75),(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3684⟩,⟨⟨Z670,Z5815,Z670,Z670⟩,⟨Z1765,(R (R (R (R Z6776 u11 11) u68 68) u75 75) u122 122),Z1765,Z1765⟩,⟨(R u118 (R u114 Z2778 114) 118),(R (R (R (R Z7356 u11 11) u75 75) u98 98) u116 116),(R u118 (R u114 Z2778 114) 118),(R u118 (R u114 Z2778 114) 118)⟩,Z4758⟩,⟨⟨Z1046,(R Z6092 u122 122),Z1046,Z1046⟩,⟨Z2017,(R Z6947 u82 82),Z2017,Z2017⟩,⟨(R (R Z3104 u116 116) u122 122),(R Z7487 u122 122),(R (R Z3104 u116 116) u122 122),(R (R Z3104 u116 116) u122 122)⟩,Z5092⟩⟩,⟨⟨⟨Z158,Z5369,Z158,Z158⟩,⟨Z1324,(R Z6376 u82 82),Z1324,Z1324⟩,⟨(R u112 Z2279 112),Z7106,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3451,(R Z7664 u122 122),Z3451,Z3451⟩⟩,⟨⟨(R u65 Z441 65),Z5624,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u96 Z1558 96),(R Z6692 u122 122),(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2434 112),(R Z7259 u116 116),(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3767⟩,⟨⟨Z721,Z5864,Z721,Z721⟩,⟨(R (R (R Z1867 u68 68) u98 98) u116 116),(R Z6810 u68 68),(R (R (R Z1867 u68 68) u98 98) u116 116),(R (R (R Z1867 u68 68) u98 98) u116 116)⟩,⟨(R Z2813 u51 51),(R (R Z7376 u11 11) u75 75),(R Z2813 u51 51),(R Z2813 u51 51)⟩,Z4812⟩,⟨⟨Z1100,Z6138,Z1100,Z1100⟩,⟨(R u48 Z2048 48),(R Z6997 u98 98),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z3147,(R (R Z7522 u82 82) u98 98),Z3147,Z3147⟩,Z5141⟩⟩,⟨⟨⟨Z262,Z5412,Z262,Z262⟩,⟨(R u32 Z1426 32),Z6436,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2332,Z7145,Z2332,Z2332⟩,⟨Z3512,(R (R Z7745 u98 98) u122 122),Z3512,Z3512⟩⟩,⟨⟨Z504,Z5727,Z504,Z504⟩,⟨(R u96 Z1604 96),(R (R Z6728 u68 68) u122 122),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2477 112),(R (R (R Z7308 u11 11) u75 75) u82 82),(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3832⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R (R (R Z5966 u11 11) u68 68) u75 75),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R (R Z1920 u97 97) u117 117),(R Z6849 u68 68),(R (R Z1920 u97 97) u117 117),(R (R Z1920 u97 97) u117 117)⟩,⟨(R u118 Z2870 118),(R Z7399 u82 82),(R u118 Z2870 118),(R u118 Z2870 118)⟩,Z4926⟩,⟨⟨Z1164,Z6186,Z1164,Z1164⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z7033,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨Z3224,(R (R Z7543 u82 82) u122 122),Z3224,Z3224⟩,Z5185⟩⟩,⟨⟨⟨Z296,Z5484,Z296,Z296⟩,⟨Z1481,(R Z6540 u98 98),Z1481,Z1481⟩,⟨(R u48 Z2350 48),Z7169,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3620,(R Z7800 u122 122),Z3620,Z3620⟩⟩,⟨⟨Z622,Z5760,Z622,Z622⟩,⟨(R u96 Z1648 96),(R Z6751 u68 68),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R (R Z2650 u50 50) u51 51),(R (R Z7328 u11 11) u75 75),(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,Z3875⟩,⟨⟨(R (R (R Z988 u67 67) u81 81) u115 115),(R (R Z6020 u68 68) u122 122),(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨Z1977,(R Z6907 u98 98),Z1977,Z1977⟩,⟨(R (R Z3021 u51 51) u57 57),Z7432,(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩,Z5059⟩,⟨⟨Z1193,(R (R Z6247 u11 11) u75 75),Z1193,Z1193⟩,⟨(R Z2184 u98 98),(R (R (R Z7058 u11 11) u75 75) u98 98),(R Z2184 u98 98),(R Z2184 u98 98)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z7596 u98 98),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩,Z5259⟩⟩⟩,⟨⟨⟨⟨(R u65 Z66 65),Z5333,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u96 Z1247 96),(R Z6312 u98 98),(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R Z2240 u75 75),(R (R Z7092 u82 82) u122 122),(R Z2240 u75 75),(R Z2240 u75 75)⟩,⟨Z3397,(R (R Z7649 u98 98) u122 122),Z3397,Z3397⟩⟩,⟨⟨Z353,Z5573,Z353,Z353⟩,⟨(R u32 Z1523 32),Z6624,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2405 48),(R Z7208 u82 82),(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3704⟩,⟨⟨Z679,Z5832,Z679,Z679⟩,⟨Z1796,(R (R Z6787 u68 68) u116 116),Z1796,Z1796⟩,⟨Z2787,(R (R (R Z7361 u11 11) u75 75) u98 98),Z2787,Z2787⟩,Z4764⟩,⟨⟨(R (R Z1068 u5 5) u17 17),(R (R Z6106 u11 11) u75 75),(R (R Z1068 u5 5) u17 17),(R (R Z1068 u5 5) u17 17)⟩,⟨Z2021,(R Z6961 u98 98),Z2021,Z2021⟩,⟨Z3109,(R Z7492 u82 82),Z3109,Z3109⟩,Z5099⟩⟩,⟨⟨⟨(R u65 Z221 65),Z5375,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R (R Z1359 u82 82) u122 122),(R (R Z6392 u82 82) u122 122),(R (R Z1359 u82 82) u122 122),(R (R Z1359 u82 82) u122 122)⟩,⟨(R u112 Z2286 112),(R Z7112 u116 116),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3464,Z7672,Z3464,Z3464⟩⟩,⟨⟨Z459,Z5649,Z459,Z459⟩,⟨(R u32 Z1574 32),(R Z6708 u122 122),(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2456 48),(R (R Z7294 u11 11) u75 75),(R u48 Z2456 48),(R u48 Z2456 48)⟩,Z3774⟩,⟨⟨Z740,Z5869,Z740,Z740⟩,⟨Z1871,(R (R Z6815 u68 68) u122 122),Z1871,Z1871⟩,⟨Z2833,(R (R Z7381 u11 11) u75 75),Z2833,Z2833⟩,Z4854⟩,⟨⟨(R u118 Z1125 118),Z6143,(R u118 Z1125 118),(R u118 Z1125 118)⟩,⟨(R u112 Z2064 112),(R Z7003 u116 116),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R (R Z3156 u117 117) u121 121),(R (R Z7527 u82 82) u98 98),(R (R Z3156 u117 117) u121 121),(R (R Z3156 u117 117) u121 121)⟩,Z5146⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z5416,(R (R Z270 u2 2) u5 5),(R (R Z270 u2 2) u5 5)⟩,⟨(R u96 Z1440 96),(R Z6456 u98 98),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2336,Z7150,Z2336,Z2336⟩,⟨Z3522,(R Z7752 u98 98),Z3522,Z3522⟩⟩,⟨⟨Z508,Z5735,Z508,Z508⟩,⟨(R u96 Z1608 96),(R Z6733 u68 68),(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2481 112),(R (R (R Z7313 u11 11) u75 75) u82 82),(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3850⟩,⟨⟨(R u112 (R u96 Z823 96) 112),(R Z5980 u68 68),(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1925,(R (R Z6857 u68 68) u116 116),Z1925,Z1925⟩,⟨Z2959,(R Z7404 u82 82),Z2959,Z2959⟩,Z4942⟩,⟨⟨Z1177,Z6208,Z1177,Z1177⟩,⟨(R (R Z2134 u97 97) u121 121),Z7044,(R (R Z2134 u97 97) u121 121),(R (R Z2134 u97 97) u121 121)⟩,⟨Z3235,(R Z7551 u82 82),Z3235,Z3235⟩,Z5197⟩⟩,⟨⟨⟨Z300,Z5505,Z300,Z300⟩,⟨(R u89 Z1498 89),(R (R Z6560 u98 98) u122 122),(R u89 Z1498 89),(R u89 Z1498 89)⟩,⟨(R u48 Z2360 48),(R (R Z7173 u11 11) u75 75),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3637,Z7813,Z3637,Z3637⟩⟩,⟨⟨Z650,Z5768,Z650,Z650⟩,⟨(R u96 Z1652 96),(R Z6760 u68 68),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u49 Z2693 49),(R (R (R Z7333 u11 11) u75 75) u98 98),(R u49 Z2693 49),(R u49 Z2693 49)⟩,Z3879⟩,⟨⟨Z999,(R Z6046 u82 82),Z999,Z999⟩,⟨Z1991,(R (R (R Z6922 u11 11) u75 75) u98 98),Z1991,Z1991⟩,⟨Z3035,(R Z7446 u98 98),Z3035,Z3035⟩,Z5064⟩,⟨⟨Z1199,(R (R Z6257 u11 11) u75 75),Z1199,Z1199⟩,⟨(R (R Z2188 u98 98) u122 122),(R (R (R Z7062 u11 11) u75 75) u116 116),(R (R Z2188 u98 98) u122 122),(R (R Z2188 u98 98) u122 122)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R Z7602 u122 122),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩,Z5264⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z92 1) 3),Z5337,(R u3 (R u1 Z92 1) 3),(R u3 (R u1 Z92 1) 3)⟩,⟨(R u89 Z1292 89),Z6336,(R u89 Z1292 89),(R u89 Z1292 89)⟩,⟨(R u48 Z2255 48),(R Z7097 u98 98),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3418,(R Z7654 u116 116),Z3418,Z3418⟩⟩,⟨⟨Z379,Z5584,Z379,Z379⟩,⟨(R u32 Z1534 32),(R Z6644 u122 122),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2410 48),Z7218,(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3758⟩,⟨⟨Z702,Z5837,Z702,Z702⟩,⟨(R (R (R Z1817 u67 67) u97 97) u115 115),(R (R Z6797 u68 68) u82 82),(R (R (R Z1817 u67 67) u97 97) u115 115),(R (R (R Z1817 u67 67) u97 97) u115 115)⟩,⟨Z2795,(R (R Z7366 u11 11) u75 75),Z2795,Z2795⟩,Z4773⟩,⟨⟨Z1082,(R Z6116 u82 82),Z1082,Z1082⟩,⟨Z2027,Z6970,Z2027,Z2027⟩,⟨Z3120,(R (R Z7502 u82 82) u98 98),Z3120,Z3120⟩,Z5108⟩⟩,⟨⟨⟨(R u65 Z231 65),Z5381,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u89 Z1388 89),Z6402,(R u89 Z1388 89),(R u89 Z1388 89)⟩,⟨Z2312,Z7117,Z2312,Z2312⟩,⟨Z3491,(R Z7734 u98 98),Z3491,Z3491⟩⟩,⟨⟨(R (R Z481 u2 2) u9 9),Z5692,(R (R Z481 u2 2) u9 9),(R (R Z481 u2 2) u9 9)⟩,⟨(R u32 Z1579 32),(R Z6716 u68 68),(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2466 48),(R (R Z7299 u11 11) u75 75),(R u48 Z2466 48),(R u48 Z2466 48)⟩,Z3799⟩,⟨⟨Z765,Z5879,Z765,Z765⟩,⟨(R (R Z1894 u5 5) u33 33),(R Z6825 u68 68),(R (R Z1894 u5 5) u33 33),(R (R Z1894 u5 5) u33 33)⟩,⟨(R Z2838 u115 115),(R (R (R Z7386 u11 11) u75 75) u116 116),(R Z2838 u115 115),(R Z2838 u115 115)⟩,Z4875⟩,⟨⟨(R u118 Z1137 118),Z6156,(R u118 Z1137 118),(R u118 Z1137 118)⟩,⟨(R u112 Z2073 112),Z7008,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R Z3182 u54 54),(R Z7531 u82 82),(R Z3182 u54 54),(R Z3182 u54 54)⟩,Z5159⟩⟩,⟨⟨⟨Z282,Z5430,Z282,Z282⟩,⟨(R u96 Z1450 96),(R Z6470 u116 116),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2341,(R Z7155 u122 122),Z2341,Z2341⟩,⟨Z3528,Z7772,Z3528,Z3528⟩⟩,⟨⟨(R Z588 u11 11),Z5745,(R Z588 u11 11),(R Z588 u11 11)⟩,⟨(R u32 Z1632 32),(R Z6740 u68 68),(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u112 Z2485 112),(R (R (R Z7318 u11 11) u75 75) u82 82),(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3856⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),(R Z5994 u68 68),(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨(R u118 Z1953 118),(R Z6862 u68 68),(R u118 Z1953 118),(R u118 Z1953 118)⟩,⟨(R (R Z2968 u50 50) u57 57),Z7414,(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩,Z5001⟩,⟨⟨Z1184,(R (R Z6234 u11 11) u75 75),Z1184,Z1184⟩,⟨Z2144,Z7049,Z2144,Z2144⟩,⟨Z3258,Z7571,Z3258,Z3258⟩,Z5213⟩⟩,⟨⟨⟨Z310,Z5543,Z310,Z310⟩,⟨(R u89 Z1503 89),Z6576,(R u89 Z1503 89),(R u89 Z1503 89)⟩,⟨(R u112 Z2375 112),(R (R (R Z7178 u11 11) u75 75) u98 98),(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3649⟩,⟨⟨Z657,Z5784,Z657,Z657⟩,⟨(R u96 Z1656 96),(R (R (R Z6766 u11 11) u68 68) u75 75),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u49 Z2700 49),(R (R (R Z7337 u11 11) u75 75) u116 116),(R u49 Z2700 49),(R u49 Z2700 49)⟩,Z3886⟩,⟨⟨Z1014,(R Z6062 u98 98),Z1014,Z1014⟩,⟨Z2004,(R (R (R Z6926 u11 11) u75 75) u116 116),Z2004,Z2004⟩,⟨(R (R Z3049 u115 115) u121 121),(R Z7455 u116 116),(R (R Z3049 u115 115) u121 121),(R (R Z3049 u115 115) u121 121)⟩,Z5068⟩,⟨⟨(R u32 Z1215 32),(R (R Z6262 u11 11) u75 75),(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2201,(R (R Z7067 u11 11) u75 75),Z2201,Z2201⟩,⟨Z3324,Z7610,Z3324,Z3324⟩,Z5272⟩⟩⟩,⟨⟨⟨⟨(R u3 Z146 3),Z5345,(R u3 Z146 3),(R u3 Z146 3)⟩,⟨(R (R u89 (R Z1305 u81 81) 89) u121 121),(R (R Z6362 u82 82) u98 98),(R (R u89 (R Z1305 u81 81) 89) u121 121),(R (R u89 (R Z1305 u81 81) 89) u121 121)⟩,⟨(R u112 Z2269 112),(R Z7101 u116 116),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3436,Z7659,Z3436,Z3436⟩⟩,⟨⟨(R Z404 u68 68),Z5603,(R Z404 u68 68),(R Z404 u68 68)⟩,⟨(R u96 Z1548 96),(R (R Z6662 u116 116) u122 122),(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2430 112),(R Z7224 u122 122),(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3762⟩,⟨⟨Z715,Z5851,Z715,Z715⟩,⟨Z1828,(R (R Z6805 u68 68) u82 82),Z1828,Z1828⟩,⟨Z2802,(R (R (R Z7371 u11 11) u75 75) u116 116),Z2802,Z2802⟩,Z4796⟩,⟨⟨(R (R Z1093 u81 81) u117 117),Z6124,(R (R Z1093 u81 81) u117 117),(R (R Z1093 u81 81) u117 117)⟩,⟨(R u48 Z2041 48),Z6981,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R Z3131 u57 57),(R (R Z7506 u82 82) u116 116),(R Z3131 u57 57),(R Z3131 u57 57)⟩,Z5133⟩⟩,⟨⟨⟨(R u65 Z238 65),Z5401,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u89 Z1401 89),Z6420,(R u89 Z1401 89),(R u89 Z1401 89)⟩,⟨Z2326,(R Z7139 u116 116),Z2326,Z2326⟩,⟨Z3498,(R Z7740 u98 98),Z3498,Z3498⟩⟩,⟨⟨Z495,Z5712,Z495,Z495⟩,⟨(R u96 Z1600 96),(R Z6722 u68 68),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2473 112),(R (R (R Z7304 u11 11) u75 75) u122 122),(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3823⟩,⟨⟨Z777,(R Z5958 u68 68),Z777,Z777⟩,⟨Z1901,(R (R Z6844 u68 68) u98 98),Z1901,Z1901⟩,⟨(R Z2864 u54 54),(R (R Z7394 u11 11) u75 75),(R Z2864 u54 54),(R Z2864 u54 54)⟩,Z4904⟩,⟨⟨Z1152,Z6162,Z1152,Z1152⟩,⟨Z2084,Z7014,Z2084,Z2084⟩,⟨(R Z3207 u122 122),(R Z7537 u82 82),(R Z3207 u122 122),(R Z3207 u122 122)⟩,Z5167⟩⟩,⟨⟨⟨Z290,Z5455,Z290,Z290⟩,⟨Z1466,(R Z6484 u122 122),Z1466,Z1466⟩,⟨Z2345,(R (R Z7160 u116 116) u122 122),Z2345,Z2345⟩,⟨Z3613,(R (R Z7784 u116 116) u122 122),Z3613,Z3613⟩⟩,⟨⟨(R (R Z616 u68 68) u75 75),Z5749,(R (R Z616 u68 68) u75 75),(R (R Z616 u68 68) u75 75)⟩,⟨(R u96 Z1644 96),(R (R Z6745 u68 68) u122 122),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2646,(R (R Z7323 u11 11) u75 75),Z2646,Z2646⟩,Z3869⟩,⟨⟨Z967,(R (R Z6006 u68 68) u116 116),Z967,Z967⟩,⟨(R u118 Z1960 118),Z6888,(R u118 Z1960 118),(R u118 Z1960 118)⟩,⟨Z3005,(R Z7424 u98 98),Z3005,Z3005⟩,Z5053⟩,⟨⟨Z1188,(R (R Z6242 u11 11) u75 75),Z1188,Z1188⟩,⟨Z2156,(R (R Z7053 u11 11) u75 75),Z2156,Z2156⟩,⟨Z3264,(R (R Z7591 u98 98) u116 116),Z3264,Z3264⟩,Z5234⟩⟩,⟨⟨⟨Z334,Z5562,Z334,Z334⟩,⟨(R u89 Z1509 89),(R Z6592 u122 122),(R u89 Z1509 89),(R u89 Z1509 89)⟩,⟨(R u112 Z2385 112),(R (R (R Z7182 u11 11) u75 75) u116 116),(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3668⟩,⟨⟨Z666,Z5788,Z666,Z666⟩,⟨(R (R Z1733 u33 33) u50 50),(R (R (R Z6771 u11 11) u68 68) u75 75),(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u118 Z2774 118),(R (R Z7342 u11 11) u75 75),(R u118 Z2774 118),(R u118 Z2774 118)⟩,Z4751⟩,⟨⟨(R (R (R Z1039 u68 68) u82 82) u116 116),Z6074,(R (R (R Z1039 u68 68) u82 82) u116 116),(R (R (R Z1039 u68 68) u82 82) u116 116)⟩,⟨Z2010,(R (R Z6931 u11 11) u75 75),Z2010,Z2010⟩,⟨Z3056,(R Z7478 u116 116),Z3056,Z3056⟩,Z5072⟩,⟨⟨(R u96 Z1229 96),(R (R (R Z6272 u11 11) u75 75) u116 116),(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2218,(R Z7079 u122 122),Z2218,Z2218⟩,⟨Z3335,(R Z7621 u116 116),Z3335,Z3335⟩,Z5303⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z5312,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u96 Z1241 96),(R (R Z6288 u11 11) u75 75),(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R Z2237 u75 75),(R Z7088 u82 82),(R Z2237 u75 75),(R Z2237 u75 75)⟩,⟨Z3393,(R Z7644 u98 98),Z3393,Z3393⟩⟩,⟨⟨(R Z349 u67 67),Z5569,(R Z349 u67 67),(R Z349 u67 67)⟩,⟨Z1519,(R Z6608 u116 116),Z1519,Z1519⟩,⟨(R u48 Z2402 48),(R Z7202 u82 82),(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3697⟩,⟨⟨Z671,Z5816,Z671,Z671⟩,⟨(R u3 Z1774 3),(R (R (R Z6777 u11 11) u68 68) u75 75),(R u3 Z1774 3),(R u3 Z1774 3)⟩,⟨(R u118 (R u114 Z2779 114) 118),(R (R (R Z7358 u11 11) u75 75) u98 98),(R u118 (R u114 Z2779 114) 118),(R u118 (R u114 Z2779 114) 118)⟩,Z4759⟩,⟨⟨(R (R Z1063 u5 5) u17 17),Z6096,(R (R Z1063 u5 5) u17 17),(R (R Z1063 u5 5) u17 17)⟩,⟨Z2018,(R (R Z6949 u82 82) u98 98),Z2018,Z2018⟩,⟨Z3105,Z7488,Z3105,Z3105⟩,Z5093⟩⟩,⟨⟨⟨Z159,Z5370,Z159,Z159⟩,⟨Z1327,(R (R Z6378 u82 82) u116 116),Z1327,Z1327⟩,⟨(R u112 Z2280 112),Z7109,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3452,Z7665,Z3452,Z3452⟩⟩,⟨⟨(R u89 (R u65 Z449 65) 89),Z5625,(R u89 (R u65 Z449 65) 89),(R u89 (R u65 Z449 65) 89)⟩,⟨(R u96 Z1559 96),Z6696,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2435 112),(R Z7262 u122 122),(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3769⟩,⟨⟨Z723,Z5865,Z723,Z723⟩,⟨(R (R (R Z1868 u68 68) u98 98) u116 116),(R Z6811 u68 68),(R (R (R Z1868 u68 68) u98 98) u116 116),(R (R (R Z1868 u68 68) u98 98) u116 116)⟩,⟨Z2821,(R (R (R Z7377 u11 11) u75 75) u116 116),Z2821,Z2821⟩,Z4825⟩,⟨⟨Z1101,Z6140,Z1101,Z1101⟩,⟨(R u48 Z2050 48),(R Z6999 u98 98),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R (R Z3152 u117 117) u121 121),(R (R Z7523 u82 82) u98 98),(R (R Z3152 u117 117) u121 121),(R (R Z3152 u117 117) u121 121)⟩,Z5143⟩⟩,⟨⟨⟨Z263,Z5413,Z263,Z263⟩,⟨(R u32 Z1430 32),(R Z6440 u122 122),(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2333,(R Z7146 u116 116),Z2333,Z2333⟩,⟨Z3517,(R Z7746 u98 98),Z3517,Z3517⟩⟩,⟨⟨Z505,Z5730,Z505,Z505⟩,⟨(R u96 Z1605 96),(R Z6729 u68 68),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2478 112),(R (R (R (R Z7310 u11 11) u75 75) u82 82) u98 98),(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3842⟩,⟨⟨(R u112 (R u96 Z813 96) 112),(R (R (R Z5968 u11 11) u68 68) u75 75),(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R (R Z1922 u97 97) u117 117),(R Z6852 u68 68),(R (R Z1922 u97 97) u117 117),(R (R Z1922 u97 97) u117 117)⟩,⟨(R u118 Z2882 118),(R (R Z7401 u82 82) u98 98),(R u118 Z2882 118),(R u118 Z2882 118)⟩,Z4927⟩,⟨⟨Z1167,Z6188,Z1167,Z1167⟩,⟨Z2110,(R (R Z7037 u11 11) u75 75),Z2110,Z2110⟩,⟨Z3228,(R Z7544 u82 82),Z3228,Z3228⟩,Z5186⟩⟩,⟨⟨⟨Z297,Z5487,Z297,Z297⟩,⟨Z1482,(R Z6544 u98 98),Z1482,Z1482⟩,⟨(R u48 Z2351 48),(R Z7170 u122 122),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3632,Z7801,Z3632,Z3632⟩⟩,⟨⟨Z628,Z5762,Z628,Z628⟩,⟨(R u96 Z1649 96),(R Z6755 u68 68),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R (R Z2651 u50 50) u51 51),(R (R (R Z7329 u11 11) u75 75) u122 122),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,Z3876⟩,⟨⟨Z989,(R Z6028 u68 68),Z989,Z989⟩,⟨Z1980,(R (R (R Z6918 u11 11) u75 75) u82 82),Z1980,Z1980⟩,⟨(R (R Z3023 u51 51) u57 57),Z7433,(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩,Z5061⟩,⟨⟨Z1195,(R (R Z6248 u11 11) u75 75),Z1195,Z1195⟩,⟨(R Z2185 u122 122),(R (R Z7059 u11 11) u75 75),(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨(R u112 (R u96 Z3300 96) 112),Z7598,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩,Z5260⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z87 u68 68) u82 82) u98 98),Z5334,(R (R (R Z87 u68 68) u82 82) u98 98),(R (R (R Z87 u68 68) u82 82) u98 98)⟩,⟨(R u89 Z1281 89),Z6320,(R u89 Z1281 89),(R u89 Z1281 89)⟩,⟨(R Z2241 u75 75),(R Z7093 u82 82),(R Z2241 u75 75),(R Z2241 u75 75)⟩,⟨Z3399,(R Z7651 u98 98),Z3399,Z3399⟩⟩,⟨⟨Z354,Z5574,Z354,Z354⟩,⟨(R u32 Z1531 32),Z6628,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u48 Z2406 48),(R (R Z7209 u82 82) u116 116),(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3706⟩,⟨⟨Z680,Z5833,Z680,Z680⟩,⟨(R (R Z1812 u97 97) u115 115),(R Z6791 u68 68),(R (R Z1812 u97 97) u115 115),(R (R Z1812 u97 97) u115 115)⟩,⟨Z2789,(R (R Z7362 u11 11) u75 75),Z2789,Z2789⟩,Z4765⟩,⟨⟨Z1070,(R (R Z6108 u11 11) u75 75),Z1070,Z1070⟩,⟨Z2022,Z6962,Z2022,Z2022⟩,⟨Z3113,(R Z7494 u82 82),Z3113,Z3113⟩,Z5100⟩⟩,⟨⟨⟨(R u65 Z225 65),Z5378,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1360,(R Z6396 u82 82),Z1360,Z1360⟩,⟨Z2295,Z7114,Z2295,Z2295⟩,⟨Z3465,(R Z7682 u122 122),Z3465,Z3465⟩⟩,⟨⟨Z471,Z5652,Z471,Z471⟩,⟨(R u32 Z1575 32),Z6712,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2458 48),(R (R Z7295 u11 11) u75 75),(R u48 Z2458 48),(R u48 Z2458 48)⟩,Z3793⟩,⟨⟨(R Z747 u11 11),Z5870,(R Z747 u11 11),(R Z747 u11 11)⟩,⟨Z1879,(R Z6817 u68 68),Z1879,Z1879⟩,⟨(R (R Z2834 u115 115) u117 117),(R (R Z7382 u11 11) u75 75),(R (R Z2834 u115 115) u117 117),(R (R Z2834 u115 115) u117 117)⟩,Z4861⟩,⟨⟨Z1129,Z6144,Z1129,Z1129⟩,⟨(R u112 Z2065 112),Z7005,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R (R Z3157 u117 117) u121 121),(R (R (R Z7528 u82 82) u98 98) u122 122),(R (R Z3157 u117 117) u121 121),(R (R Z3157 u117 117) u121 121)⟩,Z5147⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),Z5417,(R (R Z272 u2 2) u5 5),(R (R Z272 u2 2) u5 5)⟩,⟨(R u96 Z1444 96),Z6460,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2338,Z7151,Z2338,Z2338⟩,⟨Z3524,(R Z7753 u98 98),Z3524,Z3524⟩⟩,⟨⟨Z509,Z5736,Z509,Z509⟩,⟨(R u32 Z1627 32),(R (R Z6734 u68 68) u82 82),(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u112 Z2482 112),(R (R (R (R Z7314 u11 11) u75 75) u82 82) u116 116),(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3852⟩,⟨⟨Z894,(R Z5982 u68 68),Z894,Z894⟩,⟨Z1929,(R Z6859 u68 68),Z1929,Z1929⟩,⟨Z2962,(R (R Z7405 u82 82) u116 116),Z2962,Z2962⟩,Z4969⟩,⟨⟨Z1178,(R Z6210 u116 116),Z1178,Z1178⟩,⟨(R (R Z2135 u97 97) u121 121),Z7045,(R (R Z2135 u97 97) u121 121),(R (R Z2135 u97 97) u121 121)⟩,⟨Z3248,(R Z7563 u82 82),Z3248,Z3248⟩,Z5203⟩⟩,⟨⟨⟨(R u3 Z305 3),Z5506,(R u3 Z305 3),(R u3 Z305 3)⟩,⟨(R u89 Z1499 89),(R Z6564 u98 98),(R u89 Z1499 89),(R u89 Z1499 89)⟩,⟨(R u48 Z2361 48),(R (R (R Z7174 u11 11) u75 75) u82 82),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3639,Z7814,Z3639,Z3639⟩⟩,⟨⟨Z651,Z5770,Z651,Z651⟩,⟨(R u96 Z1653 96),(R (R Z6761 u68 68) u122 122),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u49 Z2694 49),(R (R Z7334 u11 11) u75 75),(R u49 Z2694 49),(R u49 Z2694 49)⟩,Z3880⟩,⟨⟨Z1004,(R Z6048 u82 82),Z1004,Z1004⟩,⟨Z1993,(R (R Z6923 u11 11) u75 75),Z1993,Z1993⟩,⟨Z3044,(R Z7452 u98 98),Z3044,Z3044⟩,Z5065⟩,⟨⟨Z1201,(R (R Z6258 u11 11) u75 75),Z1201,Z1201⟩,⟨Z2189,(R (R Z7064 u11 11) u75 75),Z2189,Z2189⟩,⟨Z3318,Z7604,Z3318,Z3318⟩,Z5265⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z100 1) 3),Z5338,(R u3 (R u1 Z100 1) 3),(R u3 (R u1 Z100 1) 3)⟩,⟨(R u89 (R Z1301 u81 81) 89),Z6344,(R u89 (R Z1301 u81 81) 89),(R u89 (R Z1301 u81 81) 89)⟩,⟨(R u48 Z2259 48),Z7098,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3420,Z7656,Z3420,Z3420⟩⟩,⟨⟨Z382,Z5585,Z382,Z382⟩,⟨(R u32 Z1535 32),Z6648,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2411 48),Z7220,(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3759⟩,⟨⟨Z705,Z5844,Z705,Z705⟩,⟨Z1818,(R (R Z6798 u68 68) u82 82),Z1818,Z1818⟩,⟨Z2796,(R (R (R Z7367 u11 11) u75 75) u122 122),Z2796,Z2796⟩,Z4775⟩,⟨⟨(R Z1089 u81 81),Z6118,(R Z1089 u81 81),(R Z1089 u81 81)⟩,⟨Z2028,Z6973,Z2028,Z2028⟩,⟨Z3121,(R Z7503 u82 82),Z3121,Z3121⟩,Z5110⟩⟩,⟨⟨⟨(R u65 Z232 65),Z5389,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u89 Z1390 89),Z6404,(R u89 Z1390 89),(R u89 Z1390 89)⟩,⟨Z2313,(R (R Z7134 u98 98) u122 122),Z2313,Z2313⟩,⟨Z3493,(R Z7737 u98 98),Z3493,Z3493⟩⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z5704,(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,⟨(R u32 Z1581 32),(R Z6718 u68 68),(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2468 48),(R (R Z7300 u11 11) u75 75),(R u48 Z2468 48),(R u48 Z2468 48)⟩,Z3820⟩,⟨⟨(R Z773 u75 75),(R Z5930 u116 116),(R Z773 u75 75),(R Z773 u75 75)⟩,⟨(R (R Z1896 u5 5) u33 33),(R (R Z6826 u68 68) u122 122),(R (R Z1896 u5 5) u33 33),(R (R Z1896 u5 5) u33 33)⟩,⟨(R (R Z2839 u115 115) u117 117),(R (R (R Z7387 u11 11) u75 75) u116 116),(R (R Z2839 u115 115) u117 117),(R (R Z2839 u115 115) u117 117)⟩,Z4882⟩,⟨⟨(R u118 Z1141 118),(R Z6157 u122 122),(R u118 Z1141 118),(R u118 Z1141 118)⟩,⟨(R u112 Z2074 112),Z7009,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R Z3184 u54 54),(R (R Z7533 u82 82) u116 116),(R Z3184 u54 54),(R Z3184 u54 54)⟩,Z5160⟩⟩,⟨⟨⟨Z284,Z5436,Z284,Z284⟩,⟨(R u96 Z1451 96),(R Z6472 u116 116),(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2342,Z7156,Z2342,Z2342⟩,⟨Z3533,Z7774,Z3533,Z3533⟩⟩,⟨⟨(R Z590 u11 11),Z5746,(R Z590 u11 11),(R Z590 u11 11)⟩,⟨(R u32 Z1633 32),(R Z6741 u68 68),(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u112 Z2487 112),(R (R (R Z7319 u11 11) u75 75) u82 82),(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3861⟩,⟨⟨Z936,(R Z5996 u68 68),Z936,Z936⟩,⟨Z1954,(R Z6880 u68 68),Z1954,Z1954⟩,⟨(R (R Z2970 u50 50) u57 57),Z7416,(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩,Z5007⟩,⟨⟨Z1185,(R (R Z6236 u11 11) u75 75),Z1185,Z1185⟩,⟨Z2145,(R Z7050 u122 122),Z2145,Z2145⟩,⟨Z3260,(R Z7588 u98 98),Z3260,Z3260⟩,Z5217⟩⟩,⟨⟨⟨(R u3 Z317 3),Z5547,(R u3 Z317 3),(R u3 Z317 3)⟩,⟨(R u89 Z1504 89),(R Z6578 u116 116),(R u89 Z1504 89),(R u89 Z1504 89)⟩,⟨(R u112 Z2376 112),(R (R Z7179 u11 11) u75 75),(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3661⟩,⟨⟨Z660,Z5785,Z660,Z660⟩,⟨(R u96 Z1657 96),(R (R (R Z6767 u11 11) u68 68) u75 75),(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u118 (R u114 Z2771 114) 118),(R (R Z7339 u11 11) u75 75),(R u118 (R u114 Z2771 114) 118),(R u118 (R u114 Z2771 114) 118)⟩,Z4733⟩,⟨⟨(R (R Z1036 u68 68) u82 82),(R Z6064 u98 98),(R (R Z1036 u68 68) u82 82),(R (R Z1036 u68 68) u82 82)⟩,⟨Z2006,(R (R Z6928 u11 11) u75 75),Z2006,Z2006⟩,⟨(R (R Z3051 u115 115) u121 121),Z7460,(R (R Z3051 u115 115) u121 121),(R (R Z3051 u115 115) u121 121)⟩,Z5069⟩,⟨⟨(R u32 Z1218 32),(R (R Z6264 u11 11) u75 75),(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2203,Z7069,Z2203,Z2203⟩,⟨Z3328,Z7611,Z3328,Z3328⟩,Z5280⟩⟩⟩,⟨⟨⟨⟨(R u3 Z147 3),Z5362,(R u3 Z147 3),(R u3 Z147 3)⟩,⟨(R (R u89 (R Z1306 u81 81) 89) u121 121),(R (R Z6364 u82 82) u98 98),(R (R u89 (R Z1306 u81 81) 89) u121 121),(R (R u89 (R Z1306 u81 81) 89) u121 121)⟩,⟨(R u112 Z2273 112),Z7103,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3437,Z7660,Z3437,Z3437⟩⟩,⟨⟨(R Z405 u68 68),Z5609,(R Z405 u68 68),(R Z405 u68 68)⟩,⟨(R u96 Z1549 96),(R (R Z6664 u116 116) u122 122),(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2431 112),Z7225,(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3763⟩,⟨⟨Z716,Z5852,Z716,Z716⟩,⟨Z1834,(R Z6806 u68 68),Z1834,Z1834⟩,⟨Z2807,(R (R Z7373 u11 11) u75 75),Z2807,Z2807⟩,Z4802⟩,⟨⟨(R (R Z1094 u81 81) u117 117),(R Z6130 u98 98),(R (R Z1094 u81 81) u117 117),(R (R Z1094 u81 81) u117 117)⟩,⟨(R u48 Z2044 48),(R Z6992 u98 98),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z3134,(R Z7508 u82 82),Z3134,Z3134⟩,Z5137⟩⟩,⟨⟨⟨(R u65 Z239 65),Z5402,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1411 u75 75),Z6424,(R Z1411 u75 75),(R Z1411 u75 75)⟩,⟨Z2327,Z7141,Z2327,Z2327⟩,⟨Z3500,(R Z7741 u98 98),Z3500,Z3500⟩⟩,⟨⟨Z496,Z5713,Z496,Z496⟩,⟨(R u96 Z1601 96),(R Z6723 u68 68),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2474 112),(R (R Z7305 u11 11) u75 75),(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3824⟩,⟨⟨(R u48 (R u32 Z787 32) 48),(R Z5961 u68 68),(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1906,(R (R (R Z6845 u68 68) u98 98) u122 122),Z1906,Z1906⟩,⟨Z2865,(R (R (R Z7395 u11 11) u75 75) u122 122),Z2865,Z2865⟩,Z4906⟩,⟨⟨Z1160,Z6168,Z1160,Z1160⟩,⟨(R (R Z2105 u9 9) u33 33),Z7015,(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨Z3211,(R Z7538 u82 82),Z3211,Z3211⟩,Z5173⟩⟩,⟨⟨⟨Z291,Z5459,Z291,Z291⟩,⟨Z1475,Z6488,Z1475,Z1475⟩,⟨Z2346,(R Z7162 u116 116),Z2346,Z2346⟩,⟨Z3617,Z7793,Z3617,Z3617⟩⟩,⟨⟨(R Z617 u68 68),Z5750,(R Z617 u68 68),(R Z617 u68 68)⟩,⟨(R u96 Z1645 96),(R Z6746 u68 68),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨Z2647,(R (R Z7324 u11 11) u75 75),Z2647,Z2647⟩,Z3870⟩,⟨⟨(R (R Z984 u81 81) u115 115),(R (R Z6008 u68 68) u116 116),(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,⟨(R u118 Z1966 118),(R Z6898 u122 122),(R u118 Z1966 118),(R u118 Z1966 118)⟩,⟨Z3006,Z7425,Z3006,Z3006⟩,Z5056⟩,⟨⟨Z1190,(R (R Z6244 u11 11) u75 75),Z1190,Z1190⟩,⟨Z2166,(R (R (R Z7054 u11 11) u75 75) u82 82),Z2166,Z2166⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z7593 u98 98),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩,Z5240⟩⟩,⟨⟨⟨Z336,Z5563,Z336,Z336⟩,⟨(R u89 Z1510 89),Z6596,(R u89 Z1510 89),(R u89 Z1510 89)⟩,⟨(R u112 Z2386 112),(R (R Z7184 u11 11) u75 75),(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3670⟩,⟨⟨Z667,Z5791,Z667,Z667⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z6772 u11 11) u68 68) u75 75),(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u118 Z2775 118),(R (R (R Z7353 u11 11) u75 75) u98 98),(R u118 Z2775 118),(R u118 Z2775 118)⟩,Z4753⟩,⟨⟨(R (R (R Z1041 u68 68) u82 82) u116 116),Z6076,(R (R (R Z1041 u68 68) u82 82) u116 116),(R (R (R Z1041 u68 68) u82 82) u116 116)⟩,⟨Z2014,Z6933,Z2014,Z2014⟩,⟨(R (R Z3099 u116 116) u122 122),(R Z7483 u122 122),(R (R Z3099 u116 116) u122 122),(R (R Z3099 u116 116) u122 122)⟩,Z5075⟩,⟨⟨(R u96 Z1232 96),(R (R Z6278 u11 11) u75 75),(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2226,(R Z7082 u82 82),Z2226,Z2226⟩,⟨Z3337,Z7628,Z3337,Z3337⟩,Z5304⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z5330,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u96 Z1244 96),(R (R Z6290 u11 11) u75 75),(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R Z2238 u75 75),(R (R Z7089 u82 82) u116 116),(R Z2238 u75 75),(R Z2238 u75 75)⟩,⟨Z3394,(R Z7645 u98 98),Z3394,Z3394⟩⟩,⟨⟨(R Z351 u67 67),Z5570,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨(R u32 Z1521 32),Z6616,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u48 Z2403 48),(R (R Z7205 u82 82) u98 98),(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3701⟩,⟨⟨Z676,Z5830,Z676,Z676⟩,⟨(R u3 Z1783 3),(R (R (R Z6778 u11 11) u68 68) u75 75),(R u3 Z1783 3),(R u3 Z1783 3)⟩,⟨(R u118 Z2780 118),(R (R (R (R Z7359 u11 11) u75 75) u98 98) u122 122),(R u118 Z2780 118),(R u118 Z2780 118)⟩,Z4761⟩,⟨⟨(R (R Z1065 u5 5) u17 17),Z6100,(R (R Z1065 u5 5) u17 17),(R (R Z1065 u5 5) u17 17)⟩,⟨Z2019,(R Z6952 u82 82),Z2019,Z2019⟩,⟨Z3107,(R Z7489 u82 82),Z3107,Z3107⟩,Z5095⟩⟩,⟨⟨⟨Z160,Z5371,Z160,Z160⟩,⟨(R u89 Z1336 89),(R (R Z6380 u82 82) u116 116),(R u89 Z1336 89),(R u89 Z1336 89)⟩,⟨(R u112 Z2281 112),Z7110,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3456,Z7666,Z3456,Z3456⟩⟩,⟨⟨(R u65 Z450 65),Z5634,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u96 Z1561 96),Z6700,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2436 112),Z7268,(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3771⟩,⟨⟨Z738,Z5866,Z738,Z738⟩,⟨(R (R Z1869 u68 68) u116 116),(R (R Z6812 u68 68) u116 116),(R (R Z1869 u68 68) u116 116),(R (R Z1869 u68 68) u116 116)⟩,⟨Z2822,(R (R Z7379 u11 11) u75 75),Z2822,Z2822⟩,Z4831⟩,⟨⟨(R Z1119 u54 54),Z6141,(R Z1119 u54 54),(R Z1119 u54 54)⟩,⟨(R u112 Z2058 112),(R Z7000 u98 98),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R (R Z3153 u117 117) u121 121),(R (R Z7524 u82 82) u98 98),(R (R Z3153 u117 117) u121 121),(R (R Z3153 u117 117) u121 121)⟩,Z5144⟩⟩,⟨⟨⟨Z267,Z5414,Z267,Z267⟩,⟨(R u32 Z1431 32),Z6444,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2334,Z7148,Z2334,Z2334⟩,⟨Z3519,(R Z7747 u98 98),Z3519,Z3519⟩⟩,⟨⟨Z506,Z5731,Z506,Z506⟩,⟨(R u96 Z1606 96),(R Z6730 u68 68),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2479 112),(R (R (R Z7311 u11 11) u75 75) u82 82),(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3847⟩,⟨⟨(R u112 (R u96 Z819 96) 112),(R (R Z5974 u68 68) u82 82),(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R (R Z1923 u97 97) u117 117),(R (R Z6853 u68 68) u122 122),(R (R Z1923 u97 97) u117 117),(R (R Z1923 u97 97) u117 117)⟩,⟨(R Z2891 u116 116),(R Z7402 u82 82),(R Z2891 u116 116),(R Z2891 u116 116)⟩,Z4932⟩,⟨⟨Z1172,(R Z6196 u98 98),Z1172,Z1172⟩,⟨(R (R Z2130 u97 97) u121 121),Z7040,(R (R Z2130 u97 97) u121 121),(R (R Z2130 u97 97) u121 121)⟩,⟨Z3229,(R Z7545 u82 82),Z3229,Z3229⟩,Z5189⟩⟩,⟨⟨⟨Z298,Z5491,Z298,Z298⟩,⟨Z1486,(R (R Z6548 u98 98) u116 116),Z1486,Z1486⟩,⟨(R u48 Z2352 48),(R Z7171 u122 122),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3633,Z7802,Z3633,Z3633⟩⟩,⟨⟨Z634,Z5764,Z634,Z634⟩,⟨(R u96 Z1650 96),(R Z6756 u68 68),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R (R Z2652 u50 50) u51 51),(R (R Z7330 u11 11) u75 75),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,Z3877⟩,⟨⟨Z992,Z6032,Z992,Z992⟩,⟨Z1989,(R (R Z6919 u11 11) u75 75),Z1989,Z1989⟩,⟨(R (R Z3025 u51 51) u57 57),(R Z7444 u98 98),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩,Z5062⟩,⟨⟨Z1196,(R (R (R Z6254 u11 11) u75 75) u98 98),Z1196,Z1196⟩,⟨(R (R Z2186 u98 98) u122 122),(R (R Z7060 u11 11) u75 75),(R (R Z2186 u98 98) u122 122),(R (R Z2186 u98 98) u122 122)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R Z7599 u116 116),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩,Z5261⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z89 1) 3),Z5335,(R u3 (R u1 Z89 1) 3),(R u3 (R u1 Z89 1) 3)⟩,⟨(R u89 Z1283 89),Z6324,(R u89 Z1283 89),(R u89 Z1283 89)⟩,⟨(R u48 Z2243 48),(R Z7094 u82 82),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3412,Z7652,Z3412,Z3412⟩⟩,⟨⟨Z377,Z5580,Z377,Z377⟩,⟨(R u32 Z1532 32),(R Z6632 u116 116),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2407 48),(R (R Z7212 u82 82) u122 122),(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3716⟩,⟨⟨Z694,Z5834,Z694,Z694⟩,⟨(R (R (R Z1814 u67 67) u97 97) u115 115),(R (R Z6793 u68 68) u82 82),(R (R (R Z1814 u67 67) u97 97) u115 115),(R (R (R Z1814 u67 67) u97 97) u115 115)⟩,⟨Z2790,(R (R Z7363 u11 11) u75 75),Z2790,Z2790⟩,Z4767⟩,⟨⟨Z1071,Z6112,Z1071,Z1071⟩,⟨Z2024,Z6964,Z2024,Z2024⟩,⟨Z3114,(R (R Z7495 u82 82) u116 116),Z3114,Z3114⟩,Z5101⟩⟩,⟨⟨⟨(R u65 Z226 65),Z5379,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1369,(R Z6398 u82 82),Z1369,Z1369⟩,⟨Z2301,(R Z7115 u122 122),Z2301,Z2301⟩,⟨Z3488,Z7684,Z3488,Z3488⟩⟩,⟨⟨Z472,Z5658,Z472,Z472⟩,⟨(R u32 Z1576 32),(R Z6714 u68 68),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2461 48),(R (R (R Z7297 u11 11) u75 75) u98 98),(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3794⟩,⟨⟨Z748,Z5871,Z748,Z748⟩,⟨(R Z1892 u33 33),(R Z6820 u68 68),(R Z1892 u33 33),(R Z1892 u33 33)⟩,⟨(R (R Z2835 u115 115) u117 117),(R (R (R Z7384 u11 11) u75 75) u116 116),(R (R Z2835 u115 115) u117 117),(R (R Z2835 u115 115) u117 117)⟩,Z4869⟩,⟨⟨(R u118 Z1130 118),(R Z6146 u116 116),(R u118 Z1130 118),(R u118 Z1130 118)⟩,⟨(R u112 Z2067 112),(R Z7006 u122 122),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z3158,(R (R Z7529 u82 82) u98 98),Z3158,Z3158⟩,Z5152⟩⟩,⟨⟨⟨Z275,Z5423,Z275,Z275⟩,⟨(R u96 Z1445 96),Z6464,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2339,(R Z7152 u116 116),Z2339,Z2339⟩,⟨Z3525,(R (R Z7763 u98 98) u122 122),Z3525,Z3525⟩⟩,⟨⟨Z510,Z5743,Z510,Z510⟩,⟨(R u32 Z1628 32),(R Z6735 u68 68),(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2483 112),(R (R (R Z7316 u11 11) u75 75) u82 82),(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3854⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),(R Z5984 u68 68),(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨Z1931,(R (R Z6860 u68 68) u122 122),Z1931,Z1931⟩,⟨Z2965,(R (R Z7408 u82 82) u122 122),Z2965,Z2965⟩,Z4981⟩,⟨⟨Z1180,Z6220,Z1180,Z1180⟩,⟨Z2136,Z7046,Z2136,Z2136⟩,⟨Z3251,(R Z7566 u82 82),Z3251,Z3251⟩,Z5205⟩⟩,⟨⟨⟨Z308,Z5514,Z308,Z308⟩,⟨Z1500,(R Z6568 u98 98),Z1500,Z1500⟩,⟨(R u48 Z2362 48),(R (R Z7175 u11 11) u75 75),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3641,Z7829,Z3641,Z3641⟩⟩,⟨⟨Z654,Z5771,Z654,Z654⟩,⟨(R u96 Z1654 96),(R (R (R Z6764 u11 11) u68 68) u75 75),(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u49 Z2698 49),(R (R Z7335 u11 11) u75 75),(R u49 Z2698 49),(R u49 Z2698 49)⟩,Z3881⟩,⟨⟨Z1005,Z6052,Z1005,Z1005⟩,⟨Z1996,(R (R Z6924 u11 11) u75 75),Z1996,Z1996⟩,⟨(R (R Z3046 u115 115) u121 121),Z7453,(R (R Z3046 u115 115) u121 121),(R (R Z3046 u115 115) u121 121)⟩,Z5066⟩,⟨⟨(R u32 Z1203 32),(R (R Z6259 u11 11) u75 75),(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2191,(R (R (R Z7065 u11 11) u75 75) u122 122),Z2191,Z2191⟩,⟨Z3320,(R Z7606 u116 116),Z3320,Z3320⟩,Z5266⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z101 1) 3),Z5339,(R u3 (R u1 Z101 1) 3),(R u3 (R u1 Z101 1) 3)⟩,⟨(R (R u89 (R Z1302 u81 81) 89) u121 121),(R Z6352 u82 82),(R (R u89 (R Z1302 u81 81) 89) u121 121),(R (R u89 (R Z1302 u81 81) 89) u121 121)⟩,⟨(R u48 Z2260 48),Z7099,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3433,(R Z7657 u122 122),Z3433,Z3433⟩⟩,⟨⟨Z383,Z5586,Z383,Z383⟩,⟨(R u96 Z1546 96),Z6652,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2428 112),(R Z7221 u116 116),(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3760⟩,⟨⟨Z706,Z5847,Z706,Z706⟩,⟨Z1821,(R (R Z6802 u68 68) u82 82),Z1821,Z1821⟩,⟨Z2797,(R (R Z7368 u11 11) u75 75),Z2797,Z2797⟩,Z4779⟩,⟨⟨(R (R Z1090 u81 81) u117 117),Z6120,(R (R Z1090 u81 81) u117 117),(R (R Z1090 u81 81) u117 117)⟩,⟨Z2030,Z6974,Z2030,Z2030⟩,⟨(R Z3127 u57 57),(R Z7504 u82 82),(R Z3127 u57 57),(R Z3127 u57 57)⟩,Z5120⟩⟩,⟨⟨⟨(R u65 Z233 65),Z5399,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u89 Z1397 89),(R Z6412 u98 98),(R u89 Z1397 89),(R u89 Z1397 89)⟩,⟨Z2314,Z7137,Z2314,Z2314⟩,⟨Z3495,(R (R Z7738 u98 98) u122 122),Z3495,Z3495⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z5706,(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,⟨(R u32 Z1582 32),(R Z6719 u68 68),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2471 48),(R (R (R Z7301 u11 11) u75 75) u116 116),(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3821⟩,⟨⟨Z774,(R Z5953 u68 68),Z774,Z774⟩,⟨(R (R Z1897 u5 5) u33 33),(R Z6828 u68 68),(R (R Z1897 u5 5) u33 33),(R (R Z1897 u5 5) u33 33)⟩,⟨Z2840,(R (R (R Z7392 u11 11) u75 75) u122 122),Z2840,Z2840⟩,Z4900⟩,⟨⟨(R Z1142 u82 82),(R Z6158 u122 122),(R Z1142 u82 82),(R Z1142 u82 82)⟩,⟨(R u112 Z2076 112),Z7012,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u118 Z3192 118),(R Z7535 u82 82),(R u118 Z3192 118),(R u118 Z3192 118)⟩,Z5161⟩⟩,⟨⟨⟨Z285,Z5440,Z285,Z285⟩,⟨(R u96 Z1452 96),Z6480,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2343,Z7157,Z2343,Z2343⟩,⟨Z3534,Z7775,Z3534,Z3534⟩⟩,⟨⟨Z591,Z5747,Z591,Z591⟩,⟨(R u32 Z1642 32),(R (R Z6742 u68 68) u116 116),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),(R (R Z7320 u11 11) u75 75),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57)⟩,Z3866⟩,⟨⟨(R u3 Z942 3),(R Z5999 u68 68),(R u3 Z942 3),(R u3 Z942 3)⟩,⟨(R u118 Z1958 118),(R (R Z6885 u11 11) u75 75),(R u118 Z1958 118),(R u118 Z1958 118)⟩,⟨(R (R Z2971 u50 50) u57 57),Z7421,(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩,Z5022⟩,⟨⟨Z1186,(R (R (R Z6238 u11 11) u75 75) u82 82),Z1186,Z1186⟩,⟨Z2146,Z7051,Z2146,Z2146⟩,⟨Z3261,(R Z7589 u98 98),Z3261,Z3261⟩,Z5224⟩⟩,⟨⟨⟨(R u3 Z318 3),Z5548,(R u3 Z318 3),(R u3 Z318 3)⟩,⟨(R u89 Z1505 89),(R Z6580 u116 116),(R u89 Z1505 89),(R u89 Z1505 89)⟩,⟨(R u112 Z2377 112),(R (R Z7180 u11 11) u75 75),(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3663⟩,⟨⟨Z663,Z5786,Z663,Z663⟩,⟨(R u96 Z1658 96),(R (R (R (R Z6769 u11 11) u68 68) u75 75) u98 98),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u118 (R u114 Z2772 114) 118),(R (R (R Z7340 u11 11) u75 75) u122 122),(R u118 (R u114 Z2772 114) 118),(R u118 (R u114 Z2772 114) 118)⟩,Z4741⟩,⟨⟨(R (R Z1037 u82 82) u116 116),Z6068,(R (R Z1037 u82 82) u116 116),(R (R Z1037 u82 82) u116 116)⟩,⟨Z2007,(R (R (R Z6929 u11 11) u75 75) u122 122),Z2007,Z2007⟩,⟨Z3054,Z7467,Z3054,Z3054⟩,Z5070⟩,⟨⟨(R u32 Z1219 32),(R (R Z6266 u11 11) u75 75),(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R Z2214 u11 11),Z7073,(R Z2214 u11 11),(R Z2214 u11 11)⟩,⟨Z3331,(R Z7615 u122 122),Z3331,Z3331⟩,Z5291⟩⟩⟩,⟨⟨⟨⟨(R u3 Z149 3),Z5363,(R u3 Z149 3),(R u3 Z149 3)⟩,⟨Z1307,(R Z6368 u82 82),Z1307,Z1307⟩,⟨(R u112 Z2274 112),(R Z7104 u122 122),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3439,(R Z7661 u116 116),Z3439,Z3439⟩⟩,⟨⟨(R u65 Z437 65),Z5610,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u96 Z1556 96),(R Z6668 u116 116),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2432 112),Z7229,(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3764⟩,⟨⟨Z718,Z5859,Z718,Z718⟩,⟨(R (R Z1865 u98 98) u116 116),(R (R Z6808 u68 68) u98 98),(R (R Z1865 u98 98) u116 116),(R (R Z1865 u98 98) u116 116)⟩,⟨(R Z2809 u51 51),(R (R (R Z7374 u11 11) u75 75) u122 122),(R Z2809 u51 51),(R Z2809 u51 51)⟩,Z4803⟩,⟨⟨Z1095,(R Z6132 u98 98),Z1095,Z1095⟩,⟨(R u48 Z2045 48),(R Z6993 u98 98),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z3135,(R (R Z7509 u82 82) u122 122),Z3135,Z3135⟩,Z5139⟩⟩,⟨⟨⟨Z247,Z5410,Z247,Z247⟩,⟨(R u32 Z1419 32),(R Z6426 u116 116),(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2328,(R Z7142 u122 122),Z2328,Z2328⟩,⟨Z3501,(R (R Z7742 u98 98) u116 116),Z3501,Z3501⟩⟩,⟨⟨Z501,Z5714,Z501,Z501⟩,⟨(R u96 Z1602 96),(R Z6724 u68 68),(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2475 112),(R (R Z7306 u11 11) u75 75),(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3829⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R Z5962 u68 68),(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R (R Z1918 u97 97) u117 117),(R (R Z6846 u68 68) u98 98),(R (R Z1918 u97 97) u117 117),(R (R Z1918 u97 97) u117 117)⟩,⟨(R Z2866 u54 54),(R (R (R Z7396 u11 11) u75 75) u122 122),(R Z2866 u54 54),(R Z2866 u54 54)⟩,Z4910⟩,⟨⟨Z1161,(R (R Z6170 u11 11) u75 75),Z1161,Z1161⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z7021,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨Z3222,(R Z7539 u82 82),Z3222,Z3222⟩,Z5183⟩⟩,⟨⟨⟨Z294,Z5474,Z294,Z294⟩,⟨Z1476,Z6492,Z1476,Z1476⟩,⟨Z2348,(R Z7167 u122 122),Z2348,Z2348⟩,⟨Z3618,(R Z7797 u116 116),Z3618,Z3618⟩⟩,⟨⟨Z618,Z5751,Z618,Z618⟩,⟨(R u96 Z1646 96),(R (R (R Z6748 u11 11) u68 68) u75 75),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2648,(R (R Z7325 u11 11) u75 75),Z2648,Z2648⟩,Z3873⟩,⟨⟨(R (R (R Z985 u67 67) u81 81) u115 115),(R Z6016 u68 68),(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨(R u118 Z1970 118),Z6899,(R u118 Z1970 118),(R u118 Z1970 118)⟩,⟨Z3009,(R Z7428 u116 116),Z3009,Z3009⟩,Z5057⟩,⟨⟨Z1191,(R (R Z6245 u11 11) u75 75),Z1191,Z1191⟩,⟨Z2169,(R (R Z7055 u11 11) u75 75),Z2169,Z2169⟩,⟨(R u48 (R u32 Z3280 32) 48),(R (R Z7594 u98 98) u122 122),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩,Z5247⟩⟩,⟨⟨⟨Z346,Z5564,Z346,Z346⟩,⟨(R u89 Z1511 89),Z6600,(R u89 Z1511 89),(R u89 Z1511 89)⟩,⟨(R u112 Z2387 112),(R (R (R Z7185 u11 11) u75 75) u122 122),(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3672⟩,⟨⟨Z668,Z5801,Z668,Z668⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R (R Z6773 u11 11) u68 68) u75 75) u116 116),(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u118 Z2776 118),(R (R (R Z7354 u11 11) u75 75) u98 98),(R u118 Z2776 118),(R u118 Z2776 118)⟩,Z4754⟩,⟨⟨Z1042,(R Z6080 u116 116),Z1042,Z1042⟩,⟨Z2015,Z6937,Z2015,Z2015⟩,⟨(R (R Z3100 u116 116) u122 122),Z7484,(R (R Z3100 u116 116) u122 122),(R (R Z3100 u116 116) u122 122)⟩,Z5077⟩,⟨⟨(R u96 Z1235 96),(R (R Z6280 u11 11) u75 75),(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2227,(R Z7083 u82 82),Z2227,Z2227⟩,⟨Z3339,Z7629,Z3339,Z3339⟩,Z5305⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u81 81) u97 97),Z5332,(R (R (R (R u65 Z34 65) u67 67) u81 81) u97 97),(R (R (R (R u65 Z34 65) u67 67) u81 81) u97 97)⟩,⟨(R u96 Z1245 96),(R (R Z6292 u11 11) u75 75),(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R Z2239 u75 75),(R Z7091 u82 82),(R Z2239 u75 75),(R Z2239 u75 75)⟩,⟨Z3395,(R Z7648 u98 98),Z3395,Z3395⟩⟩,⟨⟨(R Z352 u67 67),Z5571,(R Z352 u67 67),(R Z352 u67 67)⟩,⟨(R u32 Z1522 32),(R Z6620 u122 122),(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u48 Z2404 48),(R Z7206 u82 82),(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3703⟩,⟨⟨Z677,Z5831,Z677,Z677⟩,⟨(R (R Z1786 u33 33) u51 51),(R Z6784 u68 68),(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u118 (R Z2784 u117 117) 118),(R (R (R Z7360 u11 11) u75 75) u98 98),(R u118 (R Z2784 u117 117) 118),(R u118 (R Z2784 u117 117) 118)⟩,Z4763⟩,⟨⟨(R (R Z1067 u5 5) u17 17),Z6102,(R (R Z1067 u5 5) u17 17),(R (R Z1067 u5 5) u17 17)⟩,⟨Z2020,(R (R Z6956 u82 82) u122 122),Z2020,Z2020⟩,⟨Z3108,(R (R Z7491 u82 82) u98 98),Z3108,Z3108⟩,Z5097⟩⟩,⟨⟨⟨Z161,Z5372,Z161,Z161⟩,⟨(R u89 Z1339 89),(R Z6388 u82 82),(R u89 Z1339 89),(R u89 Z1339 89)⟩,⟨(R u112 Z2285 112),Z7111,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3460,Z7669,Z3460,Z3460⟩⟩,⟨⟨(R u89 (R u65 Z452 65) 89),Z5635,(R u89 (R u65 Z452 65) 89),(R u89 (R u65 Z452 65) 89)⟩,⟨(R u32 Z1573 32),(R Z6704 u122 122),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2437 112),(R (R (R Z7293 u11 11) u75 75) u82 82),(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3773⟩,⟨⟨Z739,Z5867,Z739,Z739⟩,⟨(R (R (R Z1870 u68 68) u98 98) u116 116),(R Z6814 u68 68),(R (R (R Z1870 u68 68) u98 98) u116 116),(R (R (R Z1870 u68 68) u98 98) u116 116)⟩,⟨Z2823,(R (R (R Z7380 u11 11) u75 75) u122 122),Z2823,Z2823⟩,Z4850⟩,⟨⟨Z1124,Z6142,Z1124,Z1124⟩,⟨(R u112 Z2061 112),Z7002,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R Z3155 u117 117),(R (R (R Z7525 u82 82) u98 98) u116 116),(R Z3155 u117 117),(R Z3155 u117 117)⟩,Z5145⟩⟩,⟨⟨⟨(R (R Z269 u2 2) u5 5),Z5415,(R (R Z269 u2 2) u5 5),(R (R Z269 u2 2) u5 5)⟩,⟨(R u32 Z1432 32),Z6448,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2335,(R Z7149 u122 122),Z2335,Z2335⟩,⟨Z3521,(R (R Z7748 u98 98) u116 116),Z3521,Z3521⟩⟩,⟨⟨Z507,Z5733,Z507,Z507⟩,⟨(R u96 Z1607 96),(R (R (R Z6732 u11 11) u68 68) u75 75),(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2480 112),(R (R (R Z7312 u11 11) u75 75) u82 82),(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3848⟩,⟨⟨(R u112 (R u96 Z822 96) 112),(R Z5978 u68 68),(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1924,(R Z6855 u68 68),Z1924,Z1924⟩,⟨Z2958,(R Z7403 u82 82),Z2958,Z2958⟩,Z4939⟩,⟨⟨Z1175,Z6204,Z1175,Z1175⟩,⟨(R (R Z2133 u97 97) u121 121),Z7041,(R (R Z2133 u97 97) u121 121),(R (R Z2133 u97 97) u121 121)⟩,⟨Z3234,(R (R Z7549 u82 82) u122 122),Z3234,Z3234⟩,Z5192⟩⟩,⟨⟨⟨Z299,Z5492,Z299,Z299⟩,⟨(R u89 Z1497 89),(R Z6556 u98 98),(R u89 Z1497 89),(R u89 Z1497 89)⟩,⟨(R u48 Z2359 48),Z7172,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3635,(R Z7804 u116 116),Z3635,Z3635⟩⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z5767,(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨(R u96 Z1651 96),(R (R Z6758 u68 68) u116 116),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u49 Z2692 49),(R (R Z7331 u11 11) u75 75),(R u49 Z2692 49),(R u49 Z2692 49)⟩,Z3878⟩,⟨⟨Z993,(R (R Z6038 u11 11) u75 75),Z993,Z993⟩,⟨Z1990,(R (R Z6920 u11 11) u75 75),Z1990,Z1990⟩,⟨Z3032,(R Z7445 u98 98),Z3032,Z3032⟩,Z5063⟩,⟨⟨Z1198,(R (R (R Z6256 u11 11) u75 75) u98 98),Z1198,Z1198⟩,⟨(R (R Z2187 u98 98) u122 122),(R (R Z7061 u11 11) u75 75),(R (R Z2187 u98 98) u122 122),(R (R Z2187 u98 98) u122 122)⟩,⟨(R u112 (R u96 Z3309 96) 112),Z7601,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩,Z5263⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z91 1) 3),Z5336,(R u3 (R u1 Z91 1) 3),(R u3 (R u1 Z91 1) 3)⟩,⟨(R u89 Z1286 89),(R Z6328 u116 116),(R u89 Z1286 89),(R u89 Z1286 89)⟩,⟨(R u48 Z2247 48),Z7095,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3417,Z7653,Z3417,Z3417⟩⟩,⟨⟨Z378,Z5581,Z378,Z378⟩,⟨(R u32 Z1533 32),Z6640,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2408 48),(R Z7217 u98 98),(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3756⟩,⟨⟨Z697,Z5836,Z697,Z697⟩,⟨(R (R (R Z1815 u67 67) u97 97) u115 115),(R (R (R Z6796 u68 68) u82 82) u98 98),(R (R (R Z1815 u67 67) u97 97) u115 115),(R (R (R Z1815 u67 67) u97 97) u115 115)⟩,⟨Z2791,(R (R (R Z7364 u11 11) u75 75) u116 116),Z2791,Z2791⟩,Z4769⟩,⟨⟨Z1076,(R Z6114 u82 82),Z1076,Z1076⟩,⟨Z2025,Z6969,Z2025,Z2025⟩,⟨Z3115,(R Z7499 u82 82),Z3115,Z3115⟩,Z5106⟩⟩,⟨⟨⟨(R u65 Z227 65),Z5380,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1378,(R Z6400 u82 82),Z1378,Z1378⟩,⟨Z2310,Z7116,Z2310,Z2310⟩,⟨Z3489,(R Z7686 u122 122),Z3489,Z3489⟩⟩,⟨⟨Z475,Z5671,Z475,Z475⟩,⟨(R u32 Z1578 32),(R (R (R Z6715 u11 11) u68 68) u75 75),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2462 48),(R (R Z7298 u11 11) u75 75),(R u48 Z2462 48),(R u48 Z2462 48)⟩,Z3797⟩,⟨⟨(R Z749 u11 11),Z5872,(R Z749 u11 11),(R Z749 u11 11)⟩,⟨(R (R Z1893 u5 5) u33 33),(R Z6821 u68 68),(R (R Z1893 u5 5) u33 33),(R (R Z1893 u5 5) u33 33)⟩,⟨(R (R Z2836 u115 115) u117 117),(R (R (R (R Z7385 u11 11) u75 75) u116 116) u122 122),(R (R Z2836 u115 115) u117 117),(R (R Z2836 u115 115) u117 117)⟩,Z4870⟩,⟨⟨(R u118 Z1131 118),(R Z6148 u116 116),(R u118 Z1131 118),(R u118 Z1131 118)⟩,⟨(R u112 Z2071 112),Z7007,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z3164,(R (R Z7530 u82 82) u98 98),Z3164,Z3164⟩,Z5158⟩⟩,⟨⟨⟨Z281,Z5427,Z281,Z281⟩,⟨(R u96 Z1446 96),Z6468,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2340,Z7154,Z2340,Z2340⟩,⟨Z3527,Z7769,Z3527,Z3527⟩⟩,⟨⟨Z511,Z5744,Z511,Z511⟩,⟨(R u32 Z1629 32),(R Z6739 u68 68),(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2484 112),(R (R (R (R Z7317 u11 11) u75 75) u82 82) u122 122),(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3855⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),(R (R Z5992 u68 68) u98 98),(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨(R Z1948 u54 54),(R Z6861 u68 68),(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨(R (R Z2967 u50 50) u57 57),(R Z7410 u82 82),(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩,Z4984⟩,⟨⟨Z1181,(R Z6224 u122 122),Z1181,Z1181⟩,⟨Z2141,(R Z7047 u116 116),Z2141,Z2141⟩,⟨Z3252,(R Z7568 u98 98),Z3252,Z3252⟩,Z5211⟩⟩,⟨⟨⟨Z309,Z5541,Z309,Z309⟩,⟨Z1501,Z6572,Z1501,Z1501⟩,⟨(R u48 Z2364 48),(R (R Z7176 u11 11) u75 75),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3644,Z7851,Z3644,Z3644⟩⟩,⟨⟨Z656,Z5780,Z656,Z656⟩,⟨(R u96 Z1655 96),(R (R (R (R Z6765 u11 11) u68 68) u75 75) u82 82),(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u49 Z2699 49),(R (R Z7336 u11 11) u75 75),(R u49 Z2699 49),(R u49 Z2699 49)⟩,Z3884⟩,⟨⟨Z1010,Z6054,Z1010,Z1010⟩,⟨Z1999,(R (R Z6925 u11 11) u75 75),Z1999,Z1999⟩,⟨(R (R Z3047 u115 115) u121 121),Z7454,(R (R Z3047 u115 115) u121 121),(R (R Z3047 u115 115) u121 121)⟩,Z5067⟩,⟨⟨(R u32 Z1212 32),(R (R Z6260 u11 11) u75 75),(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2192,(R (R Z7066 u11 11) u75 75),Z2192,Z2192⟩,⟨Z3322,Z7608,Z3322,Z3322⟩,Z5267⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z104 1) 3),Z5342,(R u3 (R u1 Z104 1) 3),(R u3 (R u1 Z104 1) 3)⟩,⟨(R (R u89 (R Z1304 u81 81) 89) u121 121),(R Z6356 u82 82),(R (R u89 (R Z1304 u81 81) 89) u121 121),(R (R u89 (R Z1304 u81 81) 89) u121 121)⟩,⟨(R u48 Z2261 48),Z7100,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3434,Z7658,Z3434,Z3434⟩⟩,⟨⟨Z403,Z5597,Z403,Z403⟩,⟨(R u96 Z1547 96),(R Z6660 u116 116),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2429 112),Z7223,(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3761⟩,⟨⟨Z714,Z5849,Z714,Z714⟩,⟨Z1822,(R (R (R Z6803 u68 68) u82 82) u122 122),Z1822,Z1822⟩,⟨Z2801,(R (R Z7369 u11 11) u75 75),Z2801,Z2801⟩,Z4789⟩,⟨⟨(R (R Z1091 u81 81) u117 117),Z6122,(R (R Z1091 u81 81) u117 117),(R (R Z1091 u81 81) u117 117)⟩,⟨(R u48 Z2039 48),Z6975,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R Z3130 u57 57),(R Z7505 u82 82),(R Z3130 u57 57),(R Z3130 u57 57)⟩,Z5127⟩⟩,⟨⟨⟨(R u65 Z237 65),Z5400,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u89 Z1399 89),Z6416,(R u89 Z1399 89),(R u89 Z1399 89)⟩,⟨Z2315,Z7138,Z2315,Z2315⟩,⟨Z3496,(R Z7739 u98 98),Z3496,Z3496⟩⟩,⟨⟨Z491,Z5707,Z491,Z491⟩,⟨(R u96 Z1599 96),(R (R Z6721 u68 68) u98 98),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2472 112),(R (R Z7303 u11 11) u75 75),(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3822⟩,⟨⟨(R Z775 u75 75),(R Z5955 u68 68),(R Z775 u75 75),(R Z775 u75 75)⟩,⟨Z1899,(R (R Z6839 u68 68) u98 98),Z1899,Z1899⟩,⟨Z2847,(R (R Z7393 u11 11) u75 75),Z2847,Z2847⟩,Z4903⟩,⟨⟨Z1148,(R Z6160 u122 122),Z1148,Z1148⟩,⟨Z2083,(R Z7013 u122 122),Z2083,Z2083⟩,⟨(R u118 Z3193 118),(R (R Z7536 u82 82) u122 122),(R u118 Z3193 118),(R u118 Z3193 118)⟩,Z5164⟩⟩,⟨⟨⟨Z286,Z5441,Z286,Z286⟩,⟨(R u96 Z1457 96),(R Z6482 u122 122),(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2344,(R Z7159 u116 116),Z2344,Z2344⟩,⟨Z3536,Z7781,Z3536,Z3536⟩⟩,⟨⟨(R Z614 u75 75),Z5748,(R Z614 u75 75),(R Z614 u75 75)⟩,⟨(R u96 Z1643 96),(R Z6744 u68 68),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2645,(R (R (R Z7322 u11 11) u75 75) u98 98),Z2645,Z2645⟩,Z3868⟩,⟨⟨(R (R Z958 u17 17) u51 51),(R Z6000 u68 68),(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨Z1959,(R Z6887 u82 82),Z1959,Z1959⟩,⟨Z2999,Z7422,Z2999,Z2999⟩,Z5032⟩,⟨⟨Z1187,(R (R (R Z6240 u11 11) u75 75) u82 82),Z1187,Z1187⟩,⟨Z2153,Z7052,Z2153,Z2153⟩,⟨Z3262,(R Z7590 u98 98),Z3262,Z3262⟩,Z5230⟩⟩,⟨⟨⟨(R u3 Z319 3),Z5550,(R u3 Z319 3),(R u3 Z319 3)⟩,⟨Z1507,Z6588,Z1507,Z1507⟩,⟨(R u112 Z2378 112),(R (R Z7181 u11 11) u75 75),(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3665⟩,⟨⟨Z665,Z5787,Z665,Z665⟩,⟨Z1723,(R (R (R Z6770 u11 11) u68 68) u75 75),Z1723,Z1723⟩,⟨(R u118 (R u114 Z2773 114) 118),(R (R Z7341 u11 11) u75 75),(R u118 (R u114 Z2773 114) 118),(R u118 (R u114 Z2773 114) 118)⟩,Z4744⟩,⟨⟨(R (R (R Z1038 u68 68) u82 82) u116 116),Z6070,(R (R (R Z1038 u68 68) u82 82) u116 116),(R (R (R Z1038 u68 68) u82 82) u116 116)⟩,⟨Z2009,(R (R Z6930 u11 11) u75 75),Z2009,Z2009⟩,⟨Z3055,(R Z7475 u116 116),Z3055,Z3055⟩,Z5071⟩,⟨⟨(R u32 Z1221 32),(R (R Z6268 u11 11) u75 75),(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2217,Z7075,Z2217,Z2217⟩,⟨Z3333,Z7617,Z3333,Z3333⟩,Z5298⟩⟩⟩,⟨⟨⟨⟨(R u3 Z150 3),Z5368,(R u3 Z150 3),(R u3 Z150 3)⟩,⟨Z1321,(R Z6372 u82 82),Z1321,Z1321⟩,⟨(R u112 Z2275 112),Z7105,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3441,Z7663,Z3441,Z3441⟩⟩,⟨⟨(R u89 (R u65 Z440 65) 89),Z5618,(R u89 (R u65 Z440 65) 89),(R u89 (R u65 Z440 65) 89)⟩,⟨(R u96 Z1557 96),(R Z6672 u116 116),(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2433 112),(R Z7248 u98 98),(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3765⟩,⟨⟨Z720,Z5862,Z720,Z720⟩,⟨(R (R Z1866 u68 68) u98 98),(R Z6809 u68 68),(R (R Z1866 u68 68) u98 98),(R (R Z1866 u68 68) u98 98)⟩,⟨(R Z2810 u51 51),(R (R Z7375 u11 11) u75 75),(R Z2810 u51 51),(R Z2810 u51 51)⟩,Z4806⟩,⟨⟨Z1096,Z6136,Z1096,Z1096⟩,⟨(R u48 Z2047 48),(R Z6994 u98 98),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z3141,(R Z7511 u82 82),Z3141,Z3141⟩,Z5140⟩⟩,⟨⟨⟨Z261,Z5411,Z261,Z261⟩,⟨(R u32 Z1425 32),(R Z6428 u116 116),(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2329,Z7143,Z2329,Z2329⟩,⟨Z3506,(R Z7744 u98 98),Z3506,Z3506⟩⟩,⟨⟨Z502,Z5720,Z502,Z502⟩,⟨(R u96 Z1603 96),(R Z6727 u68 68),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2476 112),(R (R (R Z7307 u11 11) u75 75) u82 82),(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3830⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R Z5963 u68 68),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R Z1919 u97 97),(R Z6848 u68 68),(R Z1919 u97 97),(R Z1919 u97 97)⟩,⟨(R u118 Z2869 118),(R (R Z7397 u11 11) u75 75),(R u118 Z2869 118),(R u118 Z2869 118)⟩,Z4916⟩,⟨⟨Z1163,(R (R Z6172 u11 11) u75 75),Z1163,Z1163⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z7032,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨Z3223,(R Z7542 u82 82),Z3223,Z3223⟩,Z5184⟩⟩,⟨⟨⟨Z295,Z5480,Z295,Z295⟩,⟨Z1480,(R Z6536 u98 98),Z1480,Z1480⟩,⟨(R u48 Z2349 48),Z7168,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3619,Z7799,Z3619,Z3619⟩⟩,⟨⟨Z621,Z5758,Z621,Z621⟩,⟨(R u96 Z1647 96),(R (R Z6750 u68 68) u82 82),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R (R Z2649 u50 50) u51 51),(R (R (R Z7326 u11 11) u75 75) u116 116),(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,Z3874⟩,⟨⟨(R (R (R Z986 u67 67) u81 81) u115 115),(R (R Z6018 u68 68) u122 122),(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨(R Z1972 u98 98),(R (R Z6901 u11 11) u75 75),(R Z1972 u98 98),(R Z1972 u98 98)⟩,⟨(R (R Z3020 u51 51) u57 57),(R Z7431 u122 122),(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩,Z5058⟩,⟨⟨Z1192,(R (R Z6246 u11 11) u75 75),Z1192,Z1192⟩,⟨(R (R Z2183 u98 98) u122 122),(R (R Z7056 u11 11) u75 75),(R (R Z2183 u98 98) u122 122),(R (R Z2183 u98 98) u122 122)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z7595 u98 98),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩,Z5253⟩⟩,⟨⟨⟨(R Z347 u67 67),Z5565,(R Z347 u67 67),(R Z347 u67 67)⟩,⟨Z1512,Z6604,Z1512,Z1512⟩,⟨(R u112 Z2389 112),(R (R Z7186 u11 11) u75 75),(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3679⟩,⟨⟨Z669,Z5813,Z669,Z669⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z6775 u11 11) u68 68) u75 75),(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u118 (R u114 Z2777 114) 118),(R (R (R Z7355 u11 11) u75 75) u98 98),(R u118 (R u114 Z2777 114) 118),(R u118 (R u114 Z2777 114) 118)⟩,Z4757⟩,⟨⟨Z1044,Z6088,Z1044,Z1044⟩,⟨Z2016,(R Z6946 u82 82),Z2016,Z2016⟩,⟨(R Z3101 u122 122),Z7485,(R Z3101 u122 122),(R Z3101 u122 122)⟩,Z5091⟩,⟨⟨(R u96 Z1236 96),(R (R (R Z6282 u11 11) u75 75) u122 122),(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2229,(R Z7086 u82 82),Z2229,Z2229⟩,⟨Z3375,(R Z7630 u122 122),Z3375,Z3375⟩,Z5306⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23949 ok23949)
