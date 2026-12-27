import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1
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
private def s36884 : Store4 := (node (node (node (node (node (node (lf 17314168838) (lf 3244363) (lf 17314168838) (lf 17314168838)) (node (lf 103915460010125) (lf 1080966176089964602) (lf 103915460010125) (lf 103915460010125)) (node (lf 130306960629901) (lf 7453223273088327909388) (lf 130306960629901) (lf 130306960629901)) (node (lf 1639371844329504812) (lf 909817292064899108) (lf 1639371844329504812) (lf 1639371844329504812))) (node (node (lf 42333143965709) (lf 3441023) (lf 42333143965709) (lf 42333143965709)) (node (lf 134153036562613) (lf 1135026963804553306) (lf 134153036562613) (lf 134153036562613)) (node (lf 64327403610181) (lf 738668411596603406) (lf 64327403610181) (lf 64327403610181)) (node (lf 140204444672215) (lf 1098986069003108402) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 30238650343447) (lf 900809546141335580) (lf 30238650343447) (lf 30238650343447)) (node (lf 4094074909) (lf 78072707817486) (lf 4094074909) (lf 4094074909)) (node (lf 67626206978131) (lf 1098960780235423766) (lf 67626206978131) (lf 67626206978131)) (node (lf 2089087) (lf 137447141654598) (lf 2089087) (lf 2089087))) (node (node (lf 270367) (lf 954870334929666092) (lf 270367) (lf 270367)) (node (lf 8412670170696942895236) (lf 9076473698983914684424) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 9371950412022486253726) (lf 135247849472026) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 3277083))) (node (node (node (lf 13221798021) (lf 3318163) (lf 13221798021) (lf 13221798021)) (node (lf 7449468943) (lf 1117002669690388552) (lf 7449468943) (lf 7449468943)) (node (lf 122059751022794) (lf 76970511974412) (lf 122059751022794) (lf 122059751022794)) (node (lf 69826572574767) (lf 4698030118) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 7527046286980775231620) (lf 900809545336029200) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 135802505322647) (lf 7379409281792660979736) (lf 135802505322647) (lf 135802505322647)) (node (lf 48934106587207) (lf 1062927584633176078) (lf 48934106587207) (lf 48934106587207)) (node (lf 136905775554777) (lf 1062964968028782642) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 118209782210711) (lf 774708756708950046) (lf 118209782210711) (lf 118209782210711)) (node (lf 4228341815) (lf 10805100582) (lf 4228341815) (lf 4228341815)) (node (lf 138003676356811) (lf 945838390623387670) (lf 138003676356811) (lf 138003676356811)) (lf 1056895)) (node (node (lf 125905692598437) (lf 954870335063883822) (lf 125905692598437) (lf 125905692598437)) (node (lf 12101460473106039095304) (lf 1098953083654029320) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 1876163) (lf 945866977925742618) (lf 1876163) (lf 1876163)) (lf 3227941))) (node (node (node (lf 40134926016521) (lf 3457393) (lf 40134926016521) (lf 40134926016521)) (node (lf 7583703081) (lf 954876381639639118) (lf 7583703081) (lf 7583703081)) (node (lf 7583965201) (lf 1098955282677547020) (lf 7583965201) (lf 7583965201)) (node (lf 16846332147) (lf 111055641034790) (lf 16846332147) (lf 16846332147))) (node (node (lf 927837190414786698) (lf 756694357796782104) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 12416639157) (lf 9297933718055750565916) (lf 12416639157) (lf 12416639157)) (node (lf 122609976631447) (lf 9224281842053018107918) (lf 122609976631447) (lf 122609976631447)) (node (lf 140204713140459) (lf 1107993268392083524) (lf 140204713140459) (lf 140204713140459))) (node (node (lf 32437673631771) (lf 1080953531370700830) (lf 32437673631771) (lf 32437673631771)) (node (lf 17114325175) (lf 17247879238) (lf 17114325175) (lf 17114325175)) (node (lf 14832853205) (lf 1098960780236013590) (lf 14832853205) (lf 14832853205)) (lf 3350935)) (node (node (lf 26940786663461) (lf 981883685752750132) (lf 26940786663461) (lf 26940786663461)) (node (lf 129207314784459) (lf 1062924286232985608) (lf 129207314784459) (lf 129207314784459)) (node (lf 16443547845) (lf 1126034055449444378) (lf 16443547845) (lf 16443547845)) (lf 3457327))) (node (node (node (lf 1006739467) (lf 3187075) (lf 1006739467) (lf 1006739467)) (node (lf 168229171806259) (lf 1080980469741125716) (lf 168229171806259) (lf 168229171806259)) (node (lf 185823505596499) (lf 675618016813301774) (lf 185823505596499) (lf 185823505596499)) (node (lf 136905641074869) (lf 1126015363751493670) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 6493974569610265067656) (lf 963859940656201752) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 8254906427) (lf 7896026217641687826484) (lf 8254906427) (lf 8254906427)) (node (lf 5973385241) (lf 1107967979624284182) (lf 5973385241) (lf 5973385241)) (node (lf 114852675792889672658288700) (lf 9224480030123436720196) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 120957017759884) (lf 954870334661230632) (lf 120957017759884) (lf 120957017759884)) (node (lf 9445588753034933305504) (lf 639585916427550728) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 6376054863) (lf 3355754522) (lf 6376054863) (lf 6376054863)) (lf 3490065)) (node (node (lf 3959791627) (lf 1116992774085738550) (lf 3959791627) (lf 3959791627)) (node (lf 100344827939109294114897932) (lf 9002686724887965515788) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16711753897) (lf 1107975676205875236) (lf 16711753897) (lf 16711753897)) (lf 3506497)))) (node (node (node (node (lf 1597573) (lf 3391821) (lf 1597573) (lf 1597573)) (node (lf 846773498580074636) (lf 1144016570873266234) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 8707854109071898132620) (lf 9002749775282748817420) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 139104396091565) (lf 945846089083928612) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 9887797112474236461066) (lf 734170311808974864) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 31339772796967) (lf 1144046257687216240) (lf 31339772796967) (lf 31339772796967)) (node (lf 121510330785989) (lf 78070023503886) (lf 121510330785989) (lf 121510330785989)) (node (lf 1144050661371822294) (lf 115454224416818) (lf 1144050661371822294) (lf 1144050661371822294))) (node (node (lf 47830836371463) (lf 954852741669879836) (lf 47830836371463) (lf 47830836371463)) (node (lf 8389107741) (lf 1107967980363235350) (lf 8389107741) (lf 8389107741)) (node (lf 52232909905947) (lf 82468070113302) (lf 52232909905947) (lf 52232909905947)) (node (lf 115457138711704186634616894) (lf 9076743951245441122378) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 1319071) (lf 1116987276527599660) (lf 1319071) (lf 1319071)) (node (lf 43435608825863) (lf 1098953083653931016) (lf 43435608825863) (lf 43435608825863)) (node (lf 729169) (lf 945863679390810138) (lf 729169) (lf 729169)) (lf 3391773))) (node (node (node (lf 4764803079) (lf 3473761) (lf 4764803079) (lf 4764803079)) (node (lf 11812593806) (lf 927853684363739212) (lf 11812593806) (lf 11812593806)) (node (lf 122059751022734) (lf 76973196328972) (lf 122059751022734) (lf 122059751022734)) (node (lf 69826438094895) (lf 7382384678) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 43432789811215) (lf 954852740864573456) (lf 43432789811215) (lf 43432789811215)) (node (lf 135252682399894) (lf 7600842268271616311320) (lf 135252682399894) (lf 135252682399894)) (node (lf 47834326425623) (lf 8707745986390446866446) (lf 47834326425623) (lf 47834326425623)) (node (lf 16712114361) (lf 1126015363751493682) (lf 16712114361) (lf 16712114361))) (node (node (lf 963870386419859607) (lf 837759151492251678) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 4228309039) (lf 10805428262) (lf 4228309039) (lf 4228309039)) (node (lf 1126021967399051466) (lf 1107967979624644630) (lf 1126021967399051466) (lf 1126021967399051466)) (lf 2105599)) (node (node (lf 8412526040113556504708) (lf 1080959579020197934) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 14564270277) (lf 74774173073416) (lf 14564270277) (lf 14564270277)) (node (lf 1925283) (lf 1107996566926999578) (lf 1925283) (lf 1925283)) (lf 3211559))) (node (node (node (lf 9740205152083657170950) (lf 3178869) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 11879702673) (lf 981897979403911246) (lf 11879702673) (lf 11879702673)) (node (lf 14027448465) (lf 945832894944395276) (lf 14027448465) (lf 14027448465)) (node (lf 16846315731) (lf 134148203790374) (lf 16846315731) (lf 16846315731))) (node (node (lf 82209907356971112272592904) (lf 878297595049787416) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 12416622761) (lf 7822338307344378200092) (lf 12416622761) (lf 12416622761)) (node (lf 999917878962176150) (lf 1098956382189502478) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 140204578791643) (lf 909834884250943556) (lf 140204578791643) (lf 140204578791643))) (node (node (lf 50031738724379) (lf 774711505823563816) (lf 50031738724379) (lf 50031738724379)) (node (lf 9371806279240076607646) (lf 6051162634893771505672) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 14832804045) (lf 9224480004834669281302) (lf 14832804045) (lf 14832804045)) (lf 3547567)) (node (node (lf 10920688686960707141640) (lf 1144013272338382900) (lf 10920688686960707141640) (lf 10920688686960707141640)) (node (lf 8634058123378647646346) (lf 6051171644292049518604) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 909383) (lf 909817289648685092) (lf 909383) (lf 909383)) (lf 3309875))) (node (node (node (lf 1812062219) (lf 3309947) (lf 1812062219) (lf 1812062219)) (node (lf 33538661834789) (lf 1135023667417153620) (lf 33538661834789) (lf 33538661834789)) (node (lf 120410819158163) (lf 78068681228302) (lf 120410819158163) (lf 120410819158163)) (node (lf 9298276040563618382004) (lf 1126029657402867750) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 7674638256168252833928) (lf 1116982327987077144) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 8254873627) (lf 7896161325630509187124) (lf 8254873627) (lf 8254873627)) (node (lf 14564384981) (lf 738672806958759958) (lf 14564384981) (lf 14564384981)) (node (lf 139105067245789) (lf 1107996566926999622) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 17044242358287) (lf 1116985077504344104) (lf 17044242358287) (lf 17044242358287)) (node (lf 1613893) (lf 9002650693891923230728) (lf 1613893) (lf 1613893)) (node (lf 6375989279) (lf 115454224154650) (lf 6375989279) (lf 6375989279)) (lf 3277077)) (node (node (lf 1417261) (lf 900822190994817082) (lf 1417261) (lf 1417261)) (node (lf 121509793849541) (lf 76969169600524) (lf 121509793849541) (lf 121509793849541)) (node (lf 136354744303784) (lf 7748515306650433257508) (lf 136354744303784) (lf 136354744303784)) (lf 3227973)))) (node (node (node (node (lf 1335443) (lf 3162451) (lf 1335443) (lf 1335443)) (node (lf 1062952877763625100) (lf 927851487487967304) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 61028197556295) (lf 76970511876108) (lf 61028197556295) (lf 61028197556295)) (node (lf 9298240007368016167084) (lf 9003074047650059616292) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 95118293082253) (lf 734173610343907344) (lf 95118293082253) (lf 95118293082253)) (node (lf 65424633258023) (lf 1144052856904466556) (lf 65424633258023) (lf 65424633258023)) (node (lf 134705007206597) (lf 78072707858446) (lf 134705007206597) (lf 134705007206597)) (node (lf 1144050111280234678) (lf 135247849635890) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 10256777044238889312262) (lf 981874339434151964) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 16980091067) (lf 8657616922) (lf 16980091067) (lf 16980091067)) (node (lf 67626072694811) (lf 82470754467862) (lf 67626072694811) (lf 67626072694811)) (node (lf 140204578889919) (lf 1107996566927294538) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 1351843) (lf 819750800632234030) (lf 1351843) (lf 1351843)) (node (lf 47834057990151) (lf 9002749773083725561864) (lf 47834057990151) (lf 47834057990151)) (node (lf 1827033) (lf 1126007667169984538) (lf 1827033) (lf 1827033)) (lf 3359007))) (node (node (node (lf 2617434119) (lf 3178861) (lf 2617434119) (lf 2617434119)) (node (lf 3288719405) (lf 963882483530252364) (lf 3288719405) (lf 3288719405)) (node (lf 5436465225) (lf 882782497476739084) (lf 5436465225) (lf 5436465225)) (node (lf 13577380161132323012656) (lf 107756837699622) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 43433863667727) (lf 981874338628845584) (lf 43433863667727) (lf 43433863667727)) (node (lf 3825655833) (lf 7379517368183718068248) (lf 3825655833) (lf 3825655833)) (node (lf 103366625961301253300994070) (lf 1062927584633339918) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 69827377979483) (lf 135247849963570) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 5972893705) (lf 927831144039825438) (lf 5972893705) (lf 5972893705)) (node (lf 8523341871) (lf 115459526115378) (lf 8523341871) (lf 8523341871)) (node (lf 6241869901) (lf 9076707893861119770646) (lf 6241869901) (lf 6241869901)) (lf 3162371)) (node (node (lf 30239321546759) (lf 1144009973803499566) (lf 30239321546759) (lf 30239321546759)) (node (lf 14564270217) (lf 7748515291257270468616) (lf 14564270217) (lf 14564270217)) (node (lf 1089999767986520226) (lf 1098993765584617498) (lf 1089999767986520226) (lf 1089999767986520226)) (lf 3506473))) (node (node (node (lf 110512261177481) (lf 3252619) (lf 110512261177481) (lf 110512261177481)) (node (lf 16174686381) (lf 1117005970372755534) (lf 16174686381) (lf 16174686381)) (node (lf 16174948553) (lf 9076861010750892507148) (lf 16174948553) (lf 16174948553)) (node (lf 66528305913909) (lf 1062960569982205990) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 79724190736521) (lf 878304192119652376) (lf 79724190736521) (lf 79724190736521)) (node (lf 16711622825) (lf 7896017198347805163550) (lf 16711622825) (lf 16711622825)) (node (lf 1108007568553951382) (lf 82465922433046) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 9372081034555501002938) (lf 945863681269973060) (lf 9372081034555501002938) (lf 9372081034555501002938))) (node (node (lf 10404369013426501148682) (lf 819747502097350696) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 401441) (lf 630578719320277000) (lf 401441) (lf 401441)) (node (lf 14832738461) (lf 90164651393050) (lf 14832738461) (lf 14832738461)) (lf 3244301)) (node (node (lf 11879653541) (lf 927841589735833654) (lf 11879653541) (lf 11879653541)) (node (lf 42336231399437) (lf 8707502790911056789516) (lf 42336231399437) (lf 42336231399437)) (node (lf 581671) (lf 1107975676205776932) (lf 581671) (lf 581671)) (lf 3473719))) (node (node (node (lf 5033385995) (lf 3416479) (lf 5033385995) (lf 5033385995)) (node (lf 7852171315) (lf 1080981569252753494) (lf 7852171315) (lf 7852171315)) (node (lf 8929188018558074372242) (lf 78072707760142) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 2023543) (lf 1108019656671526950) (lf 2023543) (lf 2023543))) (node (node (lf 5704491033) (lf 734173611149213724) (lf 5704491033) (lf 5704491033)) (node (lf 16778756283) (lf 8043618185729653817398) (lf 16778756283) (lf 16778756283)) (node (lf 14564368585) (lf 738672809643114518) (lf 14564368585) (lf 14564368585)) (node (lf 139104664527069) (lf 1098993765584617542) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 105014031999119) (lf 783720904101576748) (lf 105014031999119) (lf 105014031999119)) (node (lf 178126521434181) (lf 675614714251886600) (lf 178126521434181) (lf 178126521434181)) (node (lf 17114587355) (lf 137447141064730) (lf 17114587355) (lf 17114587355)) (lf 3277079)) (node (node (lf 7315234853) (lf 927843788759089210) (lf 7315234853) (lf 7315234853)) (node (lf 121509793849485) (lf 945832893064888332) (lf 121509793849485) (lf 121509793849485)) (node (lf 16846250187) (lf 909817289648947236) (lf 16846250187) (lf 16846250187)) (lf 3211591)))) (node (node (node (node (lf 11074084997) (lf 3342675) (lf 11074084997) (lf 11074084997)) (node (lf 7449485359) (lf 963880284506996808) (lf 7449485359) (lf 7449485359)) (node (lf 100948774286038799349235726) (lf 1098955282677284876) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 9298240007367613317292) (lf 1125990074984284196) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 6346382602072256233604) (lf 783715955024183312) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 93694038668630720082395158) (lf 5829873772398985314328) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1098997070630109380) (lf 882783596854001678) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 113643749955258445950812216) (lf 111058056986674) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 118208171548823) (lf 1135014318951071772) (lf 118208171548823) (lf 118208171548823)) (node (lf 12684992669) (lf 1107975676205760545) (lf 12684992669) (lf 12684992669)) (node (lf 138003542139091) (lf 8707745990788493377558) (lf 138003542139091) (lf 138003542139091)) (node (lf 1153061709118619838) (lf 9224480037820018114642) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 160531650773029) (lf 918841538044854318) (lf 160531650773029) (lf 160531650773029)) (node (lf 1646665) (lf 74771488620552) (lf 1646665) (lf 1646665)) (node (lf 1777873) (lf 7382548506) (lf 1777873) (lf 1777873)) (lf 3490079))) (node (node (node (lf 22541666164743) (lf 3285391) (lf 22541666164743) (lf 22541666164743)) (node (lf 3288703017) (lf 1117004868713644108) (lf 3288703017) (lf 3288703017)) (node (lf 7583965261) (lf 9002893890470824935436) (lf 7583965261) (lf 7583965261)) (node (lf 132507057660081) (lf 107759522054182) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 113811198713999) (lf 1134996725959720976) (lf 113811198713999) (lf 113811198713999)) (node (lf 8120639541) (lf 9371765728147973521432) (lf 8120639541) (lf 8120639541)) (node (lf 135804250415315) (lf 1125977980356050958) (lf 135804250415315) (lf 135804250415315)) (node (lf 13946306041455445753914) (lf 909834881834991684) (lf 13946306041455445753914) (lf 13946306041455445753914))) (node (node (lf 828750302635278472) (lf 963859941058854942) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 12819325087) (lf 945863679390810145) (lf 12819325087) (lf 12819325087)) (node (lf 6241820701) (lf 9076743922658138800150) (lf 6241820701) (lf 6241820701)) (lf 3260675)) (node (node (lf 3154436103) (lf 918833290969448500) (lf 3154436103) (lf 3154436103)) (node (lf 1486230763086635018) (lf 1062924286098456584) (lf 1486230763086635018) (lf 1486230763086635018)) (node (lf 1876133) (lf 1126029657402867738) (lf 1876133) (lf 1876133)) (lf 3260715))) (node (node (node (lf 900812294115631236) (lf 3449251) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 32439284441139) (lf 963886879429279828) (lf 32439284441139) (lf 32439284441139)) (node (lf 1728595) (lf 675618011981463566) (lf 1728595) (lf 1728595)) (node (lf 1675405039931916340) (lf 1062964968028782630) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 114908697059465) (lf 927831143637172248) (lf 114908697059465) (lf 114908697059465)) (node (lf 33539064487963) (lf 7896026205547059920926) (lf 33539064487963) (lf 33539064487963)) (node (lf 8120901719) (lf 945838390623027222) (lf 8120901719) (lf 8120901719)) (node (lf 2072701) (lf 1062957271581818948) (lf 2072701) (lf 2072701))) (node (node (lf 6241361947) (lf 918826693899681832) (lf 6241361947) (lf 6241361947)) (node (lf 1564849) (lf 9076428662987640897544) (lf 1564849) (lf 1564849)) (node (lf 6376087639) (lf 90167335747610) (lf 6376087639) (lf 6376087639)) (lf 3375377)) (node (node (lf 11879653513) (lf 963870386754863158) (lf 11879653513) (lf 11879653513)) (node (lf 51132458639373) (lf 675616911664529420) (lf 51132458639373) (lf 51132458639373)) (node (lf 15369576617) (lf 945846087204618276) (lf 15369576617) (lf 15369576617)) (lf 3375425))) (node (node (node (lf 13624270987) (lf 3539325) (lf 13624270987) (lf 13624270987)) (node (lf 134702591025317) (lf 1144031964036055126) (lf 134702591025317) (lf 134702591025317)) (node (lf 51132995625029) (lf 738668407570071566) (lf 51132995625029) (lf 51132995625029)) (node (lf 66528440148023) (lf 909834881834975282) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 151738242007064) (lf 810737553593761820) (lf 151738242007064) (lf 151738242007064)) (node (lf 4094124077) (lf 9298113888429124780108) (lf 4094124077) (lf 4094124077)) (node (lf 14564270233) (lf 82468070014998) (lf 14564270233) (lf 14564270233)) (node (lf 9445872513900345131196) (lf 1099008059235991622) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 999887088878010510) (lf 900814494413422636) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 117111747289221) (lf 7748308125674411048968) (lf 117111747289221) (lf 117111747289221)) (node (lf 14967038111) (lf 115454224252954) (lf 14967038111) (lf 14967038111)) (lf 3490073)) (node (node (lf 90673421238059478307602444) (lf 963872585778118714) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 130306155323533) (lf 738667307253137420) (lf 130306155323533) (lf 130306155323533)) (node (lf 68727060930605) (lf 1098968476817080356) (lf 68727060930605) (lf 68727060930605)) (lf 3457353))))) (node (node (node (node (node (lf 1138821) (lf 3260747) (lf 1138821) (lf 1138821)) (node (lf 130304812884133) (lf 1116994973108994106) (lf 130304812884133) (lf 130304812884133)) (node (lf 8707854109071898132676) (lf 7748371178268217606156) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1639378441399271468) (lf 9002920925262728740900) (lf 1639378441399271468) (lf 1639378441399271468))) (node (node (lf 42334217707533) (lf 3473791) (lf 42334217707533) (lf 42334217707533)) (node (lf 134152768102564) (lf 1144034163059310682) (lf 134152768102564) (lf 134152768102564)) (node (lf 7852433477) (lf 9002749776382260445198) (lf 7852433477) (lf 7852433477)) (node (lf 140204444672183) (lf 1107993268392067122) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 47830836387863) (lf 900827138327379996) (lf 47830836387863) (lf 47830836387863)) (node (lf 8389107765) (lf 78073983516686) (lf 8389107765) (lf 8389107765)) (node (lf 51133398278171) (lf 1107967979624382486) (lf 51133398278171) (lf 51133398278171)) (node (lf 69827243729007) (lf 1126034055449444422) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 270365) (lf 963864889196724268) (lf 270365) (lf 270365)) (node (lf 8412670172895966150788) (lf 738665108095582216) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 778333) (lf 137447141163034) (lf 778333) (lf 778333)) (lf 3293467))) (node (node (node (lf 1006706695) (lf 3375457) (lf 1006706695) (lf 1006706695)) (node (lf 91277957943850287122137102) (lf 1135017068199903304) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 999913480378728590) (lf 909804095509250060) (lf 999913480378728590) (lf 999913480378728590)) (node (lf 62129856700463) (lf 111055640870950) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 7527046286980976582788) (lf 918823943845543952) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 104465954168982) (lf 7600770210677578252312) (lf 104465954168982) (lf 104465954168982)) (node (lf 48934106488855) (lf 78072707956750) (lf 48934106488855) (lf 48934106488855)) (node (lf 16712130777) (lf 115456103563314) (lf 16712130777) (lf 16712130777))) (node (node (lf 819742003801809042) (lf 783715955963707422) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 4228341807) (lf 8657616934) (lf 4228341807) (lf 4228341807)) (node (lf 138003407855819) (lf 1062931982679851030) (lf 138003407855819) (lf 138003407855819)) (lf 1056893)) (node (node (lf 8412526040113757855906) (lf 963865988708352046) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 12101460473106039078920) (lf 1107960283042988040) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 1876131) (lf 1062960569982205978) (lf 1876131) (lf 1876131)) (lf 3260709))) (node (node (node (lf 40134926082057) (lf 3482023) (lf 40134926082057) (lf 40134926082057)) (node (lf 7583703057) (lf 954876383787122766) (lf 7583703057) (lf 7583703057)) (node (lf 14027448525) (lf 1107962482066505740) (lf 14027448525) (lf 14027448525)) (node (lf 16443662547) (lf 115454224416806) (lf 16443662547) (lf 16443662547))) (node (node (lf 927837191354310794) (lf 774708756306296856) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 12416639145) (lf 9297969746852769595420) (lf 12416639145) (lf 12416639145)) (node (lf 135804116164759) (lf 945833994456023054) (lf 135804116164759) (lf 135804116164759)) (node (lf 140204713140443) (lf 1126007667170000964) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 50029859676187) (lf 1116982328389730334) (lf 50029859676187) (lf 50029859676187)) (node (lf 12819226783) (lf 111058056986657) (lf 12819226783) (lf 12819226783)) (node (lf 14832853197) (lf 1107967979624972310) (lf 14832853197) (lf 14832853197)) (lf 3449251)) (node (node (lf 31338833174565) (lf 1080962877555081268) (lf 31338833174565) (lf 31338833174565)) (node (lf 8634058124478226456770) (lf 9003074032256896827400) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 16443547813) (lf 90163309232164) (lf 16443547813) (lf 16443547813)) (lf 3162419))) (node (node (node (lf 1812045835) (lf 3219847) (lf 1812045835) (lf 1812045835)) (node (lf 1482805) (lf 1117009266760155220) (lf 1482805) (lf 1482805)) (node (lf 120410953392339) (lf 9076473702282449567758) (lf 120410953392339) (lf 120410953392339)) (node (lf 139104664330421) (lf 129749754937382) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 7674566190327676371080) (lf 963877532842246168) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 3959840795) (lf 7600959377255090946100) (lf 3959840795) (lf 3959840795)) (node (lf 8120901705) (lf 1125982378402201622) (lf 8120901705) (lf 8120901705)) (node (lf 114852675792889672121417788) (lf 945866977925742662) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 120958896832669) (lf 963862690173468712) (lf 120958896832669) (lf 120958896832669)) (node (lf 1614019) (lf 639585917232857096) (lf 1614019) (lf 1614019)) (node (lf 8523604055) (lf 107756703236122) (lf 8523604055) (lf 8523604055)) (lf 3522833)) (node (node (lf 163830319906826) (lf 1135007172595253302) (lf 163830319906826) (lf 163830319906826)) (node (lf 114912724082885) (lf 9076473701182937939980) (lf 114912724082885) (lf 114912724082885)) (node (lf 136355549839560) (lf 1125990074983792676) (lf 136355549839560) (lf 136355549839560)) (lf 3522881)))) (node (node (node (node (lf 1204363) (lf 3457357) (lf 1204363) (lf 1204363)) (node (lf 1062952877965025444) (lf 918844286085726280) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 8707854107422429315212) (lf 9224110704167666089996) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 132507057627309) (lf 9002956954059747770404) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 9887797121270329483274) (lf 878285499884830736) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 34638307680295) (lf 1135043456478969976) (lf 34638307680295) (lf 34638307680295)) (node (lf 134705007206611) (lf 909805195020779534) (lf 134705007206611) (lf 134705007206611)) (node (lf 1144050661371822262) (lf 129749620408370) (lf 1144050661371822262) (lf 1144050661371822262))) (node (node (lf 47832447049751) (lf 954870333855924252) (lf 47832447049751) (lf 47832447049751)) (node (lf 12685107381) (lf 2550407194) (lf 12685107381) (lf 12685107381)) (node (lf 52232909840411) (lf 909809593067388950) (lf 52232909840411) (lf 52232909840411)) (node (lf 115457138711704186097745982) (lf 1062960570116702282) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 1319069) (lf 1135001675037114412) (lf 1319069) (lf 1319069)) (node (lf 5839069255) (lf 738665108229881864) (lf 5839069255) (lf 5839069255)) (node (lf 663585) (lf 1062957271447273498) (lf 663585) (lf 663585)) (lf 3440925))) (node (node (node (lf 1543626759) (lf 3490145) (lf 1543626759) (lf 1543626759)) (node (lf 104465417232526) (lf 927853686511222860) (lf 104465417232526) (lf 104465417232526)) (node (lf 122059683872910) (lf 1098955282677383180) (lf 122059683872910) (lf 122059683872910)) (node (lf 1974385) (lf 134148203626534) (lf 1974385) (lf 1974385))) (node (node (lf 43433863553039) (lf 954870333050617872) (lf 43433863553039) (lf 43433863553039)) (node (lf 1515577) (lf 6715425574329711493144) (lf 1515577) (lf 1515577)) (node (lf 65426781003799) (lf 882783599672721422) (lf 65426781003799) (lf 65426781003799)) (node (lf 16711884985) (lf 1099008059235991602) (lf 16711884985) (lf 16711884985))) (node (node (lf 963870386419851410) (lf 878304192522305566) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 4228309023) (lf 17247879206) (lf 4228309023) (lf 4228309023)) (node (lf 1126020867820241098) (lf 1125982378402562070) (lf 1126020867820241098) (lf 1126020867820241098)) (lf 2105597)) (node (node (lf 30239724216359) (lf 1116988376039227438) (lf 30239724216359) (lf 30239724216359)) (node (lf 119310502109321) (lf 1098953083654127624) (lf 119310502109321) (lf 119310502109321)) (node (lf 1990851) (lf 1126010965704917018) (lf 1990851) (lf 1990851)) (lf 3375401))) (node (node (node (lf 110511187370117) (lf 3277173) (lf 110511187370117) (lf 110511187370117)) (node (lf 16174686383) (lf 981897981551394894) (lf 16174686383) (lf 16174686383)) (node (lf 14027432137) (lf 9002956940865608237068) (lf 14027432137) (lf 14027432137)) (node (lf 2007157) (lf 135247849635878) (lf 2007157) (lf 2007157))) (node (node (lf 82209907429036952849072140) (lf 810737553325326360) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 12416622745) (lf 9298077833243826683932) (lf 12416622745) (lf 12416622745)) (node (lf 9076798002144061571222) (lf 1107963581578461198) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 140204578660539) (lf 9002920942854914785348) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 50031738740763) (lf 783718705078321192) (lf 50031738740763) (lf 50031738740763)) (node (lf 516129) (lf 630578717172793352) (lf 516129) (lf 516129)) (node (lf 16980353237) (lf 90162503909402) (lf 16980353237) (lf 16980353237)) (lf 3178761)) (node (node (lf 10920724719606218145800) (lf 837769597188259894) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 8634058124478159274122) (lf 639588115450806284) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 909351) (lf 945846087204519972) (lf 909351) (lf 909351)) (lf 3326259))) (node (node (node (lf 122891) (lf 3342715) (lf 122891) (lf 122891)) (node (lf 4094074931) (lf 1144030864524427348) (lf 4094074931) (lf 4094074931)) (node (lf 120410953375891) (lf 78070023405582) (lf 120410953375891) (lf 120410953375891)) (node (lf 9150688575524852891828) (lf 134148204118054) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 14161207443) (lf 1134996726496591896) (lf 14161207443) (lf 14161207443)) (node (lf 94905178124558541550665754) (lf 8855392017465150701620) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 14564384969) (lf 7453223278585886048278) (lf 14564384969) (lf 14564384969)) (node (lf 139105067245757) (lf 1126010965704917062) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 86441664369572614550798358) (lf 1134999476013858856) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 46734412161093) (lf 675614712641273864) (lf 46734412161093) (lf 46734412161093)) (node (lf 8523603999) (lf 7382286362) (lf 8523603999) (lf 8523603999)) (lf 3293461)) (node (node (lf 3288703013) (lf 900827140340645946) (lf 3288703013) (lf 3288703013)) (node (lf 130305886871749) (lf 882782497342177292) (lf 130305886871749) (lf 130305886871749)) (node (lf 136355549610152) (lf 8707745998485074772004) (lf 136355549610152) (lf 136355549610152)) (lf 3260741)))) (node (node (node (node (lf 1597587) (lf 3227987) (lf 1597587) (lf 1597587)) (node (lf 1433647) (lf 954873083104755784) (lf 1433647) (lf 1433647)) (node (lf 43435743043599) (lf 909804095509151756) (lf 43435743043599) (lf 43435743043599)) (node (lf 8855504637150434525356) (lf 9224434976534976888868) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 112710479126669) (lf 756694357259911184) (lf 112710479126669) (lf 112710479126669)) (node (lf 65424633258007) (lf 5829855753602429288464) (lf 65424633258007) (lf 65424633258007)) (node (lf 9003002018649834406084) (lf 1098956382188912654) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 2039929) (lf 137447141326898) (lf 2039929) (lf 2039929))) (node (node (lf 10256777044239291965446) (lf 1080953531236483100) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 12685058221) (lf 1098968476816801825) (lf 12685058221) (lf 12685058221)) (node (lf 67626072629275) (lf 1098960780235522070) (lf 67626072629275) (lf 67626072629275)) (node (lf 140204578693311) (lf 9224480033421971603530) (lf 140204578693311) (lf 140204578693311))) (node (node (lf 1351717) (lf 837765199141748782) (lf 1351717) (lf 1351717)) (node (lf 5302181895) (lf 9076536749378697986056) (lf 5302181895) (lf 5302181895)) (node (lf 1827025) (lf 111055641034778) (lf 1827025) (lf 1827025)) (lf 3408159))) (node (node (node (lf 4764917767) (lf 3244397) (lf 4764917767) (lf 4764917767)) (node (lf 3288719401) (lf 981896879892283468) (lf 3288719401) (lf 3288719401)) (node (lf 7583965263) (lf 7748515293456293724172) (lf 7583965263) (lf 7583965263)) (node (lf 13577380161132188794928) (lf 909834881834975270) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 81605370723245044522893318) (lf 981891930814890000) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 8120639543) (lf 7600878297068635340824) (lf 8120639543) (lf 8120639543)) (node (lf 103367511432038939215151126) (lf 78072708120590) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 69827377979451) (lf 137447141654578) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 84628054252200188107210760) (lf 927848736225869854) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 8523341855) (lf 134148203626529) (lf 8523341855) (lf 8523341855)) (node (lf 8389369947) (lf 9224281846451064619030) (lf 8389369947) (lf 8389369947)) (lf 3195139)) (node (node (lf 3691323431) (lf 819754099167117364) (lf 3691323431) (lf 3691323431)) (node (lf 972891882211803272) (lf 882780301137838088) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 1941733) (lf 1108000964973576218) (lf 1941733) (lf 1941733)) (lf 3522857))) (node (node (node (lf 110512261243017) (lf 3375481) (lf 110512261243017) (lf 110512261243017)) (node (lf 11879653521) (lf 1135020366734786638) (lf 11879653521) (lf 11879653521)) (node (lf 14027399313) (lf 9224434963340837355532) (lf 14027399313) (lf 14027399313)) (node (lf 68727329169461) (lf 111058056986662) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 97316511015053) (lf 900809545872900120) (lf 97316511015053) (lf 97316511015053)) (node (lf 16711622809) (lf 6863008537417445982238) (lf 16711622809) (lf 16711622809)) (node (lf 1777753) (lf 82466727739414) (lf 1777753) (lf 1777753)) (node (lf 9372081034554964132026) (lf 9002956971651933814852) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 1286173) (lf 837761900606865448) (lf 1286173) (lf 1286173)) (node (lf 96718788214909369626001440) (lf 7453115184498247565320) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 16980353181) (lf 909817289648668698) (lf 16980353181) (lf 16980353181)) (lf 3293453)) (node (node (lf 101716168319113) (lf 927848737836482614) (lf 101716168319113) (lf 101716168319113)) (node (lf 59928551710733) (lf 639588120282644492) (lf 59928551710733) (lf 59928551710733)) (node (lf 16712081637) (lf 882795691481907236) (lf 16712081637) (lf 16712081637)) (lf 3522871))) (node (node (node (lf 614411) (lf 3441021) (lf 614411) (lf 614411)) (node (lf 3825639461) (lf 1117010366271782998) (lf 3825639461) (lf 3825639461)) (node (lf 8929206032956583854226) (lf 1107963581577773070) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 69827109511255) (lf 1126034055449444390) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 5704687641) (lf 756694358065217564) (lf 5704687641) (lf 5704687641)) (node (lf 16778772667) (lf 9297996782744185028662) (lf 16778772667) (lf 16778772667)) (node (lf 16711885013) (lf 9002749780780306956310) (lf 16711885013) (lf 16711885013)) (node (lf 139104664527037) (lf 1108000964973576262) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 122606218043535) (lf 810742501865848876) (lf 122606218043535) (lf 122606218043535)) (node (lf 178126521466949) (lf 7231799291609604079624) (lf 178126521466949) (lf 178126521466949)) (node (lf 14967070879) (lf 107756703334426) (lf 14967070879) (lf 14967070879)) (lf 3375385)) (node (node (lf 7315234829) (lf 927848738104918074) (lf 7315234829) (lf 7315234829)) (node (lf 130305886871693) (lf 1062926485121351692) (lf 130305886871693) (lf 130305886871693)) (node (lf 137454793089226) (lf 945846087204782116) (lf 137454793089226) (lf 137454793089226)) (lf 3342663)))) (node (node (node (node (lf 13221568645) (lf 3359063) (lf 13221568645) (lf 13221568645)) (node (lf 4228243495) (lf 981894680869027912) (lf 4228243495) (lf 4228243495)) (node (lf 100949364644900102929432590) (lf 1107962482066243596) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 7584211023) (lf 9076897052742051069988) (lf 7584211023) (lf 7584211023))) (node (node (lf 7526974222789667537028) (lf 810737552788455440) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 93696104730989123407855638) (lf 6715317487938654404632) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1098999269653364932) (lf 78070023602190) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 13872528070710259286072) (lf 1098989367538040882) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 118209782161559) (lf 1144003926019784732) (lf 118209782161559) (lf 118209782161559)) (node (lf 16980091053) (lf 3355754529) (lf 16980091053) (lf 16980091053)) (node (lf 138003542139083) (lf 9002893895968383074326) (lf 138003542139083) (lf 138003542139083)) (node (lf 9445881521099733975230) (lf 1099008059236008044) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 160532187643941) (lf 927837191689322542) (lf 160532187643941) (lf 160532187643941)) (node (lf 48933166964805) (lf 945830694041731080) (lf 48933166964805) (lf 48933166964805)) (node (lf 9445732885817342951584) (lf 134148203790362) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3522847))) (node (node (node (lf 40133852209159) (lf 3375473) (lf 40133852209159) (lf 40133852209159)) (node (lf 3288702993) (lf 1135019267223158860) (lf 3288702993) (lf 3288702993)) (node (lf 5436448785) (lf 909804095509413900) (lf 5436448785) (lf 5436448785)) (node (lf 16174948529) (lf 1098986069003108390) (lf 16174948529) (lf 16174948529))) (node (node (lf 113811198828687) (lf 1144003925214478352) (lf 113811198828687) (lf 113811198828687)) (node (lf 3825541145) (lf 6346391615862070296604) (lf 3825541145) (lf 3825541145)) (node (lf 119311441748119) (lf 7748542316153569624078) (lf 119311441748119) (lf 119311441748119)) (node (lf 1702428837122097210) (lf 1062957271447289924) (lf 1702428837122097210) (lf 1702428837122097210))) (node (node (lf 972878685320454294) (lf 963877533244899358) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 17114325179) (lf 1098986069003108385) (lf 17114325179) (lf 17114325179)) (node (lf 8389369933) (lf 9224317875248083648534) (lf 8389369933) (lf 8389369933)) (lf 3293443)) (node (node (lf 3691307015) (lf 927840490224205876) (lf 3691307015) (lf 3691307015)) (node (lf 1486237360156401674) (lf 74774173237256) (lf 1486237360156401674) (lf 1486237360156401674)) (node (lf 16443613413) (lf 134148204118042) (lf 16443613413) (lf 16443613413)) (lf 3309867))) (node (node (node (lf 900812294652502148) (lf 3473785) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 1378133375436881971) (lf 963886881576763476) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 50033618231379) (lf 675618012786769934) (lf 50033618231379) (lf 50033618231379)) (node (lf 1675407238955171892) (lf 115456103563302) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 114910844559503) (lf 927848735823216664) (lf 114910844559503) (lf 114910844559503)) (node (lf 4228341811) (lf 9297978755151535980574) (lf 4228341811) (lf 4228341811)) (node (lf 5973401625) (lf 1062931982679490582) (lf 5973401625) (lf 5973401625)) (node (lf 68727732084845) (lf 9003074065242245660740) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 85837127663781805736280076) (lf 927833893154439208) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1548473) (lf 5534662808028219293704) (lf 1548473) (lf 1548473)) (node (lf 6376087631) (lf 1098968476816801818) (lf 6376087631) (lf 6376087631)) (lf 3408145)) (node (node (lf 12416524425) (lf 963877534855512118) (lf 12416524425) (lf 12416524425)) (node (lf 59928551661581) (lf 675616913275142156) (lf 59928551661581) (lf 59928551661581)) (node (lf 16712081609) (lf 1062939679261081636) (lf 16712081609) (lf 16712081609)) (lf 3408193))) (node (node (node (lf 1155085) (lf 3359103) (lf 1155085) (lf 1155085)) (node (lf 134702859460773) (lf 1144031966183538774) (lf 134702859460773) (lf 134702859460773)) (node (lf 64327135158341) (lf 738668408912248846) (lf 64327135158341) (lf 64327135158341)) (node (lf 8523800663) (lf 945863679390810162) (lf 8523800663) (lf 8523800663))) (node (node (lf 151738242203672) (lf 819744752848519196) (lf 151738242203672) (lf 151738242203672)) (node (lf 4094124061) (lf 630578723279699976) (lf 4094124061) (lf 4094124061)) (node (lf 16711884953) (lf 909809593067290646) (lf 16711884953) (lf 16711884953)) (node (lf 9445872513900345000124) (lf 1108015258624950342) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 999903581619609750) (lf 918828892922937388) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 8412670172896167502018) (lf 8707538817509052563464) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 17114587343) (lf 129749620244506) (lf 17114587343) (lf 17114587343)) (lf 3522841)) (node (node (lf 97318390243469) (lf 963877535123947578) (lf 97318390243469) (lf 97318390243469)) (node (lf 130306960629957) (lf 738667308058443788) (lf 130306960629957) (lf 130306960629957)) (node (lf 62129722466349) (lf 1107975676206039076) (lf 62129722466349) (lf 62129722466349)) (lf 3539273))))) (node (node (node (node (node (lf 1204357) (lf 3293515) (lf 1204357) (lf 1204357)) (node (lf 130303739076749) (lf 1135009371618508858) (lf 130303739076749) (lf 130303739076749)) (node (lf 8117504253868195217548) (lf 8707601870102859120652) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 139104127639757) (lf 9224281854147646013476) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 42334217805837) (lf 3506559) (lf 42334217805837) (lf 42334217805837)) (node (lf 134153036538020) (lf 1117024659922944112) (lf 134153036538020) (lf 134153036538020)) (node (lf 119311307530437) (lf 78068681326606) (lf 119311307530437) (lf 119311307530437)) (node (lf 136905775308983) (lf 1126007667169984562) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 47832447000599) (lf 918823944650850332) (lf 47832447000599) (lf 47832447000599)) (node (lf 4094009373) (lf 82472029437974) (lf 4094009373) (lf 4094009373)) (node (lf 51133398212635) (lf 1125982378402299926) (lf 51133398212635) (lf 51133398212635)) (node (lf 115457138711704186634747998) (lf 1126035154961088582) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 270361) (lf 981879287706239020) (lf 270361) (lf 270361)) (node (lf 47834058006599) (lf 74769341038600) (lf 47834058006599) (lf 47834058006599)) (node (lf 778321) (lf 107756837699610) (lf 778321) (lf 778321)) (lf 3326235))) (node (node (node (lf 1543577607) (lf 3408225) (lf 1543577607) (lf 1543577607)) (node (lf 104465417232526) (lf 1135017070347386952) (lf 104465417232526) (lf 104465417232526)) (node (lf 114363102478478) (lf 945832893065084940) (lf 114363102478478) (lf 114363102478478)) (node (lf 8523735087) (lf 115454224252966) (lf 8523735087) (lf 8523735087))) (node (node (lf 1171471) (lf 927831143100301328) (lf 1171471) (lf 1171471)) (node (lf 135252682408119) (lf 9297870665461944008728) (lf 135252682408119) (lf 135252682408119)) (node (lf 52232641470487) (lf 882783596988366862) (lf 52232641470487) (lf 52232641470487)) (node (lf 16712130745) (lf 1098993765584617522) (lf 16712130745) (lf 16712130745))) (node (node (lf 963857191877664914) (lf 810737553727979550) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 4228341791) (lf 17247551526) (lf 4228341791) (lf 4228341791)) (node (lf 999920078253867210) (lf 82470754631702) (lf 999920078253867210) (lf 999920078253867210)) (lf 1056889)) (node (node (lf 8412490009117514285188) (lf 963877534318641198) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 14027399365) (lf 74771488718856) (lf 14027399365) (lf 14027399365)) (node (lf 1990891) (lf 111058056986650) (lf 1990891) (lf 1990891)) (lf 3309861))) (node (node (node (lf 9740061028098951421958) (lf 3506545) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 11879702701) (lf 963883580894396494) (lf 11879702701) (lf 11879702701)) (node (lf 14027448521) (lf 8707773006888699510796) (lf 14027448521) (lf 14027448521)) (node (lf 16846348531) (lf 129749620408358) (lf 16846348531) (lf 16846348531))) (node (node (lf 1187857) (lf 878296495538143256) (lf 1187857) (lf 1187857)) (node (lf 12416639129) (lf 6863008536317934354460) (lf 12416639129) (lf 12416639129)) (node (lf 135804653068439) (lf 9224317870850037137422) (lf 135804653068439) (lf 135804653068439)) (node (lf 140204713140411) (lf 7748542345840383574084) (lf 140204713140411) (lf 140204713140411))) (node (node (lf 32437539397643) (lf 1134996726899245086) (lf 32437539397643) (lf 32437539397643)) (node (lf 17114325167) (lf 1098993765584617505) (lf 17114325167) (lf 17114325167)) (node (lf 16980353243) (lf 1125982378402889750) (lf 16980353243) (lf 16980353243)) (lf 3482023)) (node (node (lf 22542605918217) (lf 1116991674574110772) (lf 22542605918217) (lf 22542605918217)) (node (lf 8043708269824413548682) (lf 1098953083654619144) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 15369543845) (lf 882795691481808932) (lf 15369543845) (lf 15369543845)) (lf 3227955))) (node (node (node (lf 106507) (lf 3244411) (lf 106507) (lf 106507)) (node (lf 31339638579237) (lf 1117009268907638868) (lf 31339638579237) (lf 31339638579237)) (node (lf 133605092925651) (lf 738668406630465550) (lf 133605092925651) (lf 133605092925651)) (node (lf 9298276040563618513108) (lf 1099008059235991590) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 7674638256168252850316) (lf 981874339165716504) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 8254873651) (lf 7822320306140008218676) (lf 8254873651) (lf 8254873651)) (node (lf 5973286937) (lf 738672804811276310) (lf 5973286937) (lf 5973286937)) (node (lf 114852675792886373586534460) (lf 1062960569982206022) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 990895282853224588) (lf 981877088682983464) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 1663171) (lf 639585918575034376) (lf 1663171) (lf 1663171)) (node (lf 6376054815) (lf 4697931802) (lf 6376054815) (lf 6376054815)) (lf 3178773)) (node (node (lf 163831125213194) (lf 1135014320695902262) (lf 163831125213194) (lf 163831125213194)) (node (lf 130306155323595) (lf 738667307118837772) (lf 130306155323595) (lf 130306155323595)) (node (lf 136355549839528) (lf 882795691616272420) (lf 136355549839528) (lf 136355549839528)) (lf 3547567)))) (node (node (node (node (lf 1335435) (lf 3359055) (lf 1335435) (lf 1335435)) (node (lf 1062946280693858444) (lf 918844288233209928) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 8707854109071898083468) (lf 76969169698828) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 139104127393965) (lf 9224317882944665042980) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 9887797121271134789642) (lf 734172510832263184) (lf 9887797121271134789642) (lf 9887797121271134789642)) (node (lf 65425170161715) (lf 1144050655733727352) (lf 65425170161715) (lf 65425170161715)) (node (lf 134704470319301) (lf 945833992576614414) (lf 134704470319301) (lf 134704470319301)) (node (lf 1117028513516011702) (lf 7382548530) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 47832446984199) (lf 963859940924637212) (lf 47832446984199) (lf 47832446984199)) (node (lf 12685107373) (lf 8657354778) (lf 12685107373) (lf 12685107373)) (node (lf 67626072694859) (lf 945838390623223830) (lf 67626072694859) (lf 67626072694859)) (node (lf 115457138711701987074490430) (lf 9003074068540780544074) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 1319065) (lf 1144008874291871788) (lf 1319065) (lf 1319065)) (node (lf 4899528711) (lf 738665109035188232) (lf 4899528711) (lf 4899528711)) (node (lf 106390194915959185433296928) (lf 1098986069003108378) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3473693))) (node (node (node (lf 2617368583) (lf 3514795) (lf 2617368583) (lf 2617368583)) (node (lf 12752117902) (lf 954875282128011340) (lf 12752117902) (lf 12752117902)) (node (lf 1712209) (lf 1107962482066341900) (lf 1712209) (lf 1712209)) (node (lf 13577380161132323242032) (lf 135247849472038) (lf 13577380161132323242032) (lf 13577380161132323242032))) (node (node (lf 25840603750407) (lf 963859940119330832) (lf 25840603750407) (lf 25840603750407)) (node (lf 3825655861) (lf 7896017195049270280216) (lf 3825655861) (lf 3825655861)) (node (lf 65426780905495) (lf 909805195021041678) (lf 65426780905495) (lf 65426780905495)) (node (lf 9445854497302812229816) (lf 1126029657402867762) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 1253401) (lf 900809546275553310) (lf 1253401) (lf 1253401)) (node (lf 8523341879) (lf 4698030113) (lf 8523341879) (lf 8523341879)) (node (lf 1126021967331868874) (lf 7748542320551616135190) (lf 1126021967331868874) (lf 1126021967331868874)) (lf 2105593)) (node (node (lf 25841275035655) (lf 1135002774548742190) (lf 25841275035655) (lf 25841275035655)) (node (lf 13490495625) (lf 1107960283043086344) (lf 13490495625) (lf 13490495625)) (node (lf 1990819) (lf 1062964968028782618) (lf 1990819) (lf 1990819)) (lf 3424553))) (node (node (node (lf 92919001391241) (lf 3309941) (lf 92919001391241) (lf 92919001391241)) (node (lf 11879686313) (lf 1080977171206242382) (lf 11879686313) (lf 11879686313)) (node (lf 16174948557) (lf 1062926485256241164) (lf 16174948557) (lf 16174948557)) (node (lf 68727597867093) (lf 137447141326886) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 82209907429036952849072136) (lf 819744752580083736) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 16711622837) (lf 9298113862040845713436) (lf 16711622837) (lf 16711622837)) (node (lf 1108004270019068054) (lf 1125977980356378638) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 9372081034555501134042) (lf 9224281871739832057924) (lf 9372081034555501134042) (lf 9372081034555501134042))) (node (node (lf 10404224882845128286218) (lf 878297596123529256) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 499769) (lf 630578717978099720) (lf 499769) (lf 499769)) (node (lf 14832803997) (lf 90163309215770) (lf 14832803997) (lf 14832803997)) (lf 3211529)) (node (node (lf 10920724719606218129416) (lf 900819991971561526) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 1679437) (lf 639588116256112652) (lf 1679437) (lf 1679437)) (node (lf 974919) (lf 90167335764004) (lf 974919) (lf 974919)) (lf 3359031))) (node (node (node (lf 5033287691) (lf 3375485) (lf 5033287691) (lf 5033287691)) (node (lf 3557187621) (lf 981902377450422358) (lf 3557187621) (lf 3557187621)) (node (lf 8929206034056162730178) (lf 909805195020681230) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 9298262528114529304756) (lf 135247849963558) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 14094090387) (lf 1135014318682636312) (lf 14094090387) (lf 14094090387)) (node (lf 12752224443) (lf 9150539922645040398388) (lf 12752224443) (lf 12752224443)) (node (lf 16711885015) (lf 7748371183765775745046) (lf 16711885015) (lf 16711885015)) (node (lf 139105067180253) (lf 1062964968028782662) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 86441664369572614550798350) (lf 1135014319756378152) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 1459212463857270853) (lf 6051207670890045292552) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 14967070935) (lf 134148203528218) (lf 14967070935) (lf 14967070935)) (lf 3326229)) (node (node (lf 4094009381) (lf 918836589504331834) (lf 4094009381) (lf 4094009381)) (node (lf 112713566560397) (lf 76970511777804) (lf 112713566560397) (lf 112713566560397)) (node (lf 16846266603) (lf 882795694300626980) (lf 16846266603) (lf 16846266603)) (lf 3293509)))) (node (node (node (node (lf 873787397950750852) (lf 3277139) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 3288719399) (lf 954873085252239432) (lf 3288719399) (lf 3288719399)) (node (lf 61028197556239) (lf 1062926485121449996) (lf 61028197556239) (lf 61028197556239)) (node (lf 9298240007368015970476) (lf 1098968476817408036) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 112711552868493) (lf 878294295977984016) (lf 112711552868493) (lf 112711552868493)) (node (lf 65425170161703) (lf 6420151563962208682000) (lf 65425170161703) (lf 65425170161703)) (node (lf 990910679573217476) (lf 1107963581577871374) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 13872528070710259515480) (lf 945866977925742642) (lf 13872528070710259515480) (lf 13872528070710259515480))) (node (node (lf 87421443301523) (lf 1116982328255512604) (lf 87421443301523) (lf 87421443301523)) (node (lf 12685058205) (lf 1098968479837356068) (lf 12685058205) (lf 12685058205)) (node (lf 104576584825608357357895706) (lf 1107967979624480790) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 140204310257855) (lf 9003074072938827055186) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 29140078370853) (lf 900815593925050414) (lf 29140078370853) (lf 29140078370853)) (node (lf 5839052807) (lf 74770146443272) (lf 5839052807) (lf 5839052807)) (node (lf 1810649) (lf 115454224416794) (lf 1810649) (lf 1810649)) (lf 3440927))) (node (node (node (lf 4765048839) (lf 3309933) (lf 4765048839) (lf 4765048839)) (node (lf 3288719377) (lf 981896882039767116) (lf 3288719377) (lf 3288719377)) (node (lf 5436465169) (lf 8707745985290935238668) (lf 5436465169) (lf 5436465169)) (node (lf 16175177937) (lf 945863679390810150) (lf 16175177937) (lf 16175177937))) (node (node (lf 96217938927759) (lf 1080953530431176720) (lf 96217938927759) (lf 96217938927759)) (node (lf 3825639465) (lf 7896026202248525037592) (lf 3825639465) (lf 3825639465)) (node (lf 103367511405016791359471638) (lf 1098956382189174798) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 68727731871803) (lf 1108019656671526962) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 119307280507017) (lf 954852741804097566) (lf 119307280507017) (lf 119307280507017)) (node (lf 12819325111) (lf 135247849472033) (lf 12819325111) (lf 12819325111)) (node (lf 6241820749) (lf 945838392502534166) (lf 6241820749) (lf 6241820749)) (lf 3227907)) (node (node (lf 2751782919) (lf 837768497676632116) (lf 2751782919) (lf 2751782919)) (node (lf 1663051) (lf 909801896486158344) (lf 1663051) (lf 1663051)) (node (lf 2007269) (lf 1126015363751493658) (lf 2007269) (lf 2007269)) (lf 3162411))) (node (node (node (lf 756688309946753156) (lf 3408249) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 16174686377) (lf 1144027565989544014) (lf 16174686377) (lf 16174686377)) (node (lf 16174948497) (lf 1107962482066833420) (lf 16174948497) (lf 16174948497)) (node (lf 1675407239156768852) (lf 1107996566926999590) (lf 1675407239156768852) (lf 1675407239156768852))) (node (node (lf 114908697059469) (lf 900827138058944536) (lf 114908697059469) (lf 114908697059469)) (node (lf 1531963) (lf 7379517371482252951582) (lf 1531963) (lf 1531963)) (node (lf 5973401685) (lf 82468069916694) (lf 5973401685) (lf 5973401685)) (node (lf 9298289549712696230074) (lf 9076743947946906239044) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 1946378253) (lf 900812295390167080) (lf 1946378253) (lf 1946378253)) (node (lf 1564861) (lf 8707493781512778776584) (lf 1564861) (lf 1564861)) (node (lf 9298154428528259072156) (lf 945846087204503578) (lf 9298154428528259072156) (lf 9298154428528259072156)) (lf 3326221)) (node (node (lf 12416524453) (lf 954863187500105782) (lf 12416524453) (lf 12416524453)) (node (lf 44535388872717) (lf 9002650696090946486284) (lf 44535388872717) (lf 44535388872717)) (node (lf 16175112393) (lf 90164651507748) (lf 16175112393) (lf 16175112393)) (lf 3391803))) (node (node (node (lf 9597722763) (lf 3473789) (lf 9597722763) (lf 9597722763)) (node (lf 4094074917) (lf 1135024764781297750) (lf 4094074917) (lf 4094074917)) (node (lf 8929206034056095482002) (lf 1125977980355690510) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 69827109511223) (lf 1126035154961088550) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 5704687645) (lf 774708756574732316) (lf 5704687645) (lf 5704687645)) (node (lf 1548349) (lf 9371783759039157452854) (lf 1548349) (lf 1548349)) (node (lf 14564368537) (lf 9076536757075279380502) (lf 14564368537) (lf 14564368537)) (node (lf 139104127525053) (lf 1126015363751493702) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 122608365592727) (lf 819749701120606252) (lf 122608365592727) (lf 122608365592727)) (node (lf 117111747322053) (lf 675614715594063880) (lf 117111747322053) (lf 117111747322053)) (node (lf 14967038159) (lf 4698030106) (lf 14967038159) (lf 14967038159)) (lf 3424537)) (node (node (lf 59927477723173) (lf 954865386523361338) (lf 59927477723173) (lf 59927477723173)) (node (lf 130306155323589) (lf 1098955282677186572) (lf 130306155323589) (lf 130306155323589)) (node (lf 1941613) (lf 1062939679261245476) (lf 1941613) (lf 1941613)) (lf 3375433)))) (node (node (node (node (lf 11074117765) (lf 3424599) (lf 11074117765) (lf 11074117765)) (node (lf 3154436111) (lf 981894683016511560) (lf 3154436111) (lf 3154436111)) (node (lf 114912858300559) (lf 1125976880844161036) (lf 114912858300559) (lf 114912858300559)) (node (lf 7584210991) (lf 9224471005331995918372) (lf 7584210991) (lf 7584210991))) (node (node (lf 7527046280383705464964) (lf 819744752043212816) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 93696104730989123407757334) (lf 6420178589958019465240) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1098999269854716100) (lf 909805195020877838) (lf 1098999269854716100) (lf 1098999269854716100)) (node (lf 13872528070710125068344) (lf 1107996566926999602) (lf 13872528070710125068344) (lf 13872528070710125068344))) (node (node (lf 100615985488019) (lf 756694358199435294) (lf 100615985488019) (lf 100615985488019)) (node (lf 16980091037) (lf 8657453094) (lf 16980091037) (lf 16980091037)) (node (lf 122610245066955) (lf 9076680872263355498518) (lf 122610245066955) (lf 122610245066955)) (node (lf 1153061709118423230) (lf 1126034055449444462) (lf 1153061709118423230) (lf 1153061709118423230))) (node (node (lf 160532187676709) (lf 927848737299611694) (lf 160532187676709) (lf 160532187676709)) (node (lf 40136939708425) (lf 1062924286098194440) (lf 40136939708425) (lf 40136939708425)) (node (lf 1925349) (lf 135247849635866) (lf 1925349) (lf 1925349)) (lf 3178789))) (node (node (node (lf 22541666230281) (lf 3408241) (lf 22541666230281) (lf 22541666230281)) (node (lf 7583703085) (lf 1135019269370642508) (lf 7583703085) (lf 7583703085)) (node (lf 7583965257) (lf 1062926485121712140) (lf 7583965257) (lf 7583965257)) (node (lf 1153054011597390000) (lf 1107993268392067110) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 783713206245908618) (lf 734172511369134104) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 8120639529) (lf 6715326497336932417564) (lf 8120639529) (lf 8120639529)) (node (lf 135804250415255) (lf 8707773007988211138574) (lf 135804250415255) (lf 135804250415255)) (node (lf 1702429936633724986) (lf 107759522070596) (lf 1702429936633724986) (lf 1702429936633724986))) (node (node (lf 7969822190145161576584) (lf 981874339568369694) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 12819292335) (lf 129749620408353) (lf 12819292335) (lf 12819292335)) (node (lf 6241755165) (lf 9003074039953478221846) (lf 6241755165) (lf 6241755165)) (lf 3318163)) (node (node (lf 10846928735012546469894) (lf 954862087988478004) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 1486237360290619402) (lf 1098953083654291464) (lf 1486237360290619402) (lf 1486237360290619402)) (node (lf 15906676933) (lf 135247849963546) (lf 15906676933) (lf 15906676933)) (lf 3326251))) (node (node (node (lf 900812294652559497) (lf 3506553) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 168228903354419) (lf 981901277938794580) (lf 168228903354419) (lf 168228903354419)) (node (lf 185823237144659) (lf 675618014128947214) (lf 185823237144659) (lf 185823237144659)) (node (lf 139104933028053) (lf 1098993765584617510) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 114908697043081) (lf 954852741401444376) (lf 114908697043081) (lf 114908697043081)) (node (lf 34638576115739) (lf 7822230229749414133804) (lf 34638576115739) (lf 34638576115739)) (node (lf 5973385289) (lf 82470754271254) (lf 5973385289) (lf 5973385289)) (node (lf 114852675792889672658419804) (lf 1098986069003452484) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 121508719730829) (lf 927848736896958504) (lf 121508719730829) (lf 121508719730829)) (node (lf 1548465) (lf 639585915622244360) (lf 1548465) (lf 1548465)) (node (lf 8523604059) (lf 1107975676205760538) (lf 8523604059) (lf 8523604059)) (lf 3440913)) (node (node (lf 828759099802157192) (lf 981884785264377910) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 100344827939109294114947140) (lf 675616914617319436) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16712081577) (lf 90167335862308) (lf 16712081577) (lf 16712081577)) (lf 3440961))) (node (node (node (lf 24740957888523) (lf 3383707) (lf 24740957888523) (lf 24740957888523)) (node (lf 103366442524836) (lf 1080983768276009050) (lf 103366442524836) (lf 103366442524836)) (node (lf 5704933445) (lf 7453223274187839537166) (lf 5704933445) (lf 5704933445)) (node (lf 8523800631) (lf 1062957271447273522) (lf 8523800631) (lf 8523800631))) (node (node (lf 151738242203676) (lf 837759151358033948) (lf 151738242203676) (lf 151738242203676)) (node (lf 8389107771) (lf 78073982828558) (lf 8389107771) (lf 8389107771)) (node (lf 9150562459341049888920) (lf 945838390623125526) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 9445872513899808129212) (lf 134148204118086) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 999903581619609742) (lf 927836092177694764) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 7822338331541218279556) (lf 675614718278418440) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 14966972575) (lf 7382384666) (lf 14966972575) (lf 14966972575)) (lf 3162395)) (node (node (lf 130304007577765) (lf 981886984287633466) (lf 130304007577765) (lf 130304007577765)) (node (lf 121509793800333) (lf 7231862344203410636812) (lf 121509793800333) (lf 121509793800333)) (node (lf 68726792233005) (lf 7748542328248197529636) (lf 68726792233005) (lf 68726792233005)) (lf 3162443))))) (node (node (node (node (node (lf 1335429) (lf 3342667) (lf 1335429) (lf 1335429)) (node (lf 130304812884109) (lf 1135014320964337722) (lf 130304812884109) (lf 130304812884109)) (node (lf 8707800064226900869260) (lf 738667312084975628) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 139104396091597) (lf 8707809048879858073636) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 9887652997286160605194) (lf 3539327) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 1499191) (lf 1135039058432458864) (lf 1499191) (lf 1499191)) (node (lf 134704738771155) (lf 882783596853903374) (lf 134704738771155) (lf 134704738771155)) (node (lf 140204310192311) (lf 111055641034802) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 30238650327047) (lf 927831143905607708) (lf 30238650327047) (lf 30238650327047)) (node (lf 8389107757) (lf 1107967979624341526) (lf 8389107757) (lf 8389107757)) (node (lf 67626341195859) (lf 882787994900512790) (lf 67626341195859) (lf 67626341195859)) (node (lf 115457138711704186634747966) (lf 945866979804856394) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 270353) (lf 1080958479508570156) (lf 270353) (lf 270353)) (node (lf 5302198343) (lf 74770146344968) (lf 5302198343) (lf 5302198343)) (node (lf 778273) (lf 909834881834975258) (lf 778273) (lf 778273)) (lf 3375389))) (node (node (node (lf 2617319431) (lf 3440993) (lf 2617319431) (lf 2617319431)) (node (lf 12752126127) (lf 1144024267454660680) (lf 12752126127) (lf 12752126127)) (node (lf 999913480378728590) (lf 1062926485121548300) (lf 999913480378728590) (lf 999913480378728590)) (node (lf 7449731119) (lf 129749620244518) (lf 7449731119) (lf 7449731119))) (node (node (lf 25840603766799) (lf 927848735286345744) (lf 25840603766799) (lf 25840603766799)) (node (lf 135252279746710) (lf 9371657641756916432920) (lf 135252279746710) (lf 135252279746710)) (node (lf 65426781003847) (lf 7453367389375915655182) (lf 65426781003847) (lf 65426781003847)) (node (lf 16712114393) (lf 1108000964973576242) (lf 16712114393) (lf 16712114393))) (node (node (lf 963870386017198226) (lf 819744752982736926) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 8523341883) (lf 7382286369) (lf 8523341883) (lf 8523341883)) (node (lf 1126021967399051474) (lf 1098960780235685910) (lf 1126021967399051474) (lf 1126021967399051474)) (lf 1056881)) (node (node (lf 8412526037914533249156) (lf 981880387217866798) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 114912455598217) (lf 945830694041829384) (lf 114912455598217) (lf 114912455598217)) (node (lf 1925315) (lf 1098989367538040858) (lf 1925315) (lf 1925315)) (lf 3326245))) (node (node (node (lf 9740205152083120300038) (lf 3539313) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 11879702697) (lf 963883583041880142) (lf 11879702697) (lf 11879702697)) (node (lf 16174948559) (lf 8707809035685718540300) (lf 16174948559) (lf 16174948559)) (node (lf 16577880275) (lf 7382548518) (lf 16577880275) (lf 16577880275))) (node (node (lf 9346855575561) (lf 783715955561054232) (lf 9346855575561) (lf 9346855575561)) (node (lf 16711622839) (lf 9297996768450533867548) (lf 16711622839) (lf 16711622839)) (node (lf 1108007568621101266) (lf 1062927584767868942) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 139105067032763) (lf 8707773037675025088580) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 50029725442059) (lf 1144003926154002462) (lf 50029725442059) (lf 50029725442059)) (node (lf 17114325151) (lf 5534653800828964536328) (lf 17114325151) (lf 17114325151)) (node (lf 14832853149) (lf 9076897045045469675542) (lf 14832853149) (lf 14832853149)) (lf 3514795)) (node (node (lf 89462576903014139050622984) (lf 1135006073083625524) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 8634004080183119200394) (lf 639588114645499916) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 974959) (lf 90164651409444) (lf 974959) (lf 974959)) (lf 3277107))) (node (node (node (lf 5033271307) (lf 3277179) (lf 5033271307) (lf 5033271307)) (node (lf 3825639475) (lf 1135023665269669972) (lf 3825639475) (lf 3825639475)) (node (lf 133605361361107) (lf 78067875921934) (lf 133605361361107) (lf 133605361361107)) (node (lf 9298276040563618513076) (lf 1108015258624950310) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 7674638256168252850312) (lf 1080953530968047640) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 67623924949019) (lf 7896134304032744914996) (lf 67623924949019) (lf 67623924949019)) (node (lf 8120901657) (lf 738672805616582678) (lf 8120901657) (lf 8120901657)) (node (lf 139105067245805) (lf 111058056986694) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 1302559) (lf 1080956280485314600) (lf 1302559) (lf 1302559)) (node (lf 1728707) (lf 7748272096877392019464) (lf 1728707) (lf 1728707)) (node (lf 8523604047) (lf 111055640772634) (lf 8523604047) (lf 8523604047)) (lf 3227925)) (node (node (lf 163831125229578) (lf 1144014371850010678) (lf 163831125229578) (lf 163831125229578)) (node (lf 114912724082829) (lf 76968364294156) (lf 114912724082829) (lf 114912724082829)) (node (lf 131956697792680) (lf 7453367401470543560740) (lf 131956697792680) (lf 131956697792680)) (lf 3178821)))) (node (node (node (node (lf 1597579) (lf 3457359) (lf 1597579) (lf 1597579)) (node (lf 1062952877965025420) (lf 927851485340483656) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 1695823) (lf 882782497342275596) (lf 1695823) (lf 1695823)) (node (lf 9298240007368016167116) (lf 1062939679395774500) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 112711552835723) (lf 878287698908119056) (lf 112711552835723) (lf 112711552835723)) (node (lf 30239992635415) (lf 1144052854756982908) (lf 30239992635415) (lf 30239992635415)) (node (lf 134704738771141) (lf 1062927584633077774) (lf 134704738771141) (lf 134704738771141)) (node (lf 1144050661371592886) (lf 134148203790386) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 10256632915856673923078) (lf 963877533110681628) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 12685107357) (lf 8657453082) (lf 12685107357) (lf 12685107357)) (node (lf 50033349713947) (lf 1062931982679687190) (lf 50033349713947) (lf 50033349713947)) (node (lf 140204578889951) (lf 1098989367538335818) (lf 140204578889951) (lf 140204578889951))) (node (node (lf 1319057) (lf 810743601377476654) (lf 1319057) (lf 1319057)) (node (lf 5839118407) (lf 738665113061720072) (lf 5839118407) (lf 5839118407)) (node (lf 1827037) (lf 1107993268392067098) (lf 1827037) (lf 1827037)) (lf 3490077))) (node (node (node (lf 4764852231) (lf 3539297) (lf 4764852231) (lf 4764852231)) (node (lf 1450033) (lf 963882481382768716) (lf 1450033) (lf 1450033)) (node (lf 5436465229) (lf 1125976880844259340) (lf 5436465229) (lf 5436465229)) (node (lf 111225898279995991998988336) (lf 137447141163046) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 43432789794823) (lf 963877532305375248) (lf 43432789794823) (lf 43432789794823)) (node (lf 3825655849) (lf 9297969744653746339864) (lf 3825655849) (lf 3825655849)) (node (lf 103367511432038939215151174) (lf 945833992576876558) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2056315) (lf 134148204118066) (lf 2056315) (lf 2056315))) (node (node (lf 1677910025) (lf 918823944785068062) (lf 1677910025) (lf 1677910025)) (node (lf 4228243487) (lf 10805100594) (lf 4228243487) (lf 4228243487)) (node (lf 1810525) (lf 9002920917566147346454) (lf 1810525) (lf 1810525)) (lf 2105585)) (node (node (lf 3154452519) (lf 1135014320159031342) (lf 3154452519) (lf 3154452519)) (node (lf 14027399305) (lf 882780298453483528) (lf 14027399305) (lf 14027399305)) (node (lf 1597603) (lf 115456103563290) (lf 1597603) (lf 1597603)) (lf 3457321))) (node (node (node (lf 110511187435657) (lf 3342709) (lf 110511187435657) (lf 110511187435657)) (node (lf 11879686289) (lf 1117005968225271886) (lf 11879686289) (lf 11879686289)) (node (lf 14027432081) (lf 9003074034455920082956) (lf 14027432081) (lf 14027432081)) (node (lf 68727597867061) (lf 945866977925742630) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 82209907429036952849055752) (lf 837759151089598488) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 12416524441) (lf 6715425577628246376478) (lf 12416524441) (lf 12416524441)) (node (lf 1108007568621101206) (lf 738672804676976662) (lf 1108007568621101206) (lf 1108007568621101206)) (node (lf 9372081034555501134010) (lf 8707809066472044118084) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 10404369013426366930954) (lf 810740302842593320) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 1056825) (lf 7231754255613330292744) (lf 1056825) (lf 1056825)) (node (lf 16980353229) (lf 882795691481792538) (lf 16980353229) (lf 16980353229)) (lf 3178765)) (node (node (lf 97318121808009) (lf 918834390481076278) (lf 97318121808009) (lf 97318121808009)) (node (lf 59928551710789) (lf 639588117598289932) (lf 59928551710789) (lf 59928551710789)) (node (lf 974887) (lf 1098968476816818212) (lf 974887) (lf 974887)) (lf 3424567))) (node (node (node (lf 221195) (lf 3391869) (lf 221195) (lf 221195)) (node (lf 64324987412517) (lf 981902379597906006) (lf 64324987412517) (lf 64324987412517)) (node (lf 8043744303020015894674) (lf 945833992576516110) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 9298276040562678857908) (lf 137447141654566) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 3557007385) (lf 1144003925751349272) (lf 3557007385) (lf 3557007385)) (node (lf 137451705696443) (lf 9298113875234985246772) (lf 137451705696443) (lf 137451705696443)) (node (lf 14564384921) (lf 8707601875600417259542) (lf 14564384921) (lf 14564384921)) (node (lf 139105067180221) (lf 115456103563334) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 86441664369572614550765582) (lf 1144006675268616232) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 178125984563269) (lf 675614713446580232) (lf 178125984563269) (lf 178125984563269)) (node (lf 14967070927) (lf 135247849373722) (lf 14967070927) (lf 14967070927)) (lf 3211543)) (node (node (lf 3020201997) (lf 918841538850160698) (lf 3020201997) (lf 3020201997)) (node (lf 130306960629963) (lf 909804095509053452) (lf 130306960629963) (lf 130306960629963)) (node (lf 15906726091) (lf 9002893903664964468772) (lf 15906726091) (lf 15906726091)) (lf 3342661)))) (node (node (node (node (lf 9463472261) (lf 3293523) (lf 9463472261) (lf 9463472261)) (node (lf 3288719375) (lf 963880282359513160) (lf 3288719375) (lf 3288719375)) (node (lf 61028197523471) (lf 76973196230668) (lf 61028197523471) (lf 61028197523471)) (node (lf 9298226494919463764140) (lf 1107975676206366756) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 112711552835717) (lf 774708755769425936) (lf 112711552835717) (lf 112711552835717)) (node (lf 65424633159703) (lf 7600743184681767469072) (lf 65424633159703) (lf 65424633159703)) (node (lf 1098999269854716114) (lf 1125977980355788814) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 13872528070710259515448) (lf 1062960569982206002) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 100615985504407) (lf 1134996726765027356) (lf 100615985504407) (lf 100615985504407)) (node (lf 16980091061) (lf 1098968477689872420) (lf 16980091061) (lf 16980091061)) (node (lf 121510733439179) (lf 7748515298953851863062) (lf 121510733439179) (lf 121510733439179)) (node (lf 1153061709118619870) (lf 1108000964973805650) (lf 1153061709118619870) (lf 1153061709118619870))) (node (node (lf 1315079681447624741) (lf 918829992434565166) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 12027664488512367419398) (lf 882780298319020040) (lf 12027664488512367419398) (lf 12027664488512367419398)) (node (lf 1810641) (lf 129749620408346) (lf 1810641) (lf 1810641)) (lf 3473695))) (node (node (node (lf 1122313) (lf 3342701) (lf 1122313) (lf 1122313)) (node (lf 7583703087) (lf 1080976071694614604) (lf 7583703087) (lf 7583703087)) (node (lf 5436448841) (lf 882782500161093644) (lf 5436448841) (lf 5436448841)) (node (lf 16175177905) (lf 1062957271447273510) (lf 16175177905) (lf 16175177905))) (node (node (lf 113810124972175) (lf 1116982327450206224) (lf 113810124972175) (lf 113810124972175)) (node (lf 3825639449) (lf 9297978751853001097240) (lf 3825639449) (lf 3825639449)) (node (lf 103367511432038939215052822) (lf 1107963581578133518) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 69827243499579) (lf 1126034055449444402) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 119309428007063) (lf 954870333990141982) (lf 119309428007063) (lf 119309428007063)) (node (lf 12819325103) (lf 137447141163041) (lf 12819325103) (lf 12819325103)) (node (lf 8389369941) (lf 9002956946363166375958) (lf 8389369941) (lf 8389369941)) (lf 3252619)) (node (node (lf 3691372583) (lf 900818892459933748) (lf 3691372583) (lf 3691372583)) (node (lf 50033081294923) (lf 945830694041993224) (lf 50033081294923) (lf 50033081294923)) (node (lf 1876165) (lf 1099008059235991578) (lf 1876165) (lf 1876165)) (lf 3244331))) (node (node (node (lf 900803498022609028) (lf 3424633) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 16174686353) (lf 1144027568137027662) (lf 16174686353) (lf 16174686353)) (node (lf 8855378520966094717072) (lf 675618011176157198) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 1675407239156768820) (lf 1126010965704917030) (lf 1675407239156768820) (lf 1675407239156768820))) (node (node (lf 97316511015049) (lf 918823944382414872) (lf 97316511015049) (lf 97316511015049)) (node (lf 4094124083) (lf 7600878300367170224158) (lf 4094124083) (lf 4094124083)) (node (lf 5973401673) (lf 909809593067192342) (lf 5973401673) (lf 5973401673)) (node (lf 9372076526007534436538) (lf 9224317900536851087428) (lf 9372076526007534436538) (lf 9372076526007534436538))) (node (node (lf 4093878299) (lf 900827139132686376) (lf 4093878299) (lf 4093878299)) (node (lf 1564857) (lf 630578722004631560) (lf 1564857) (lf 1564857)) (node (lf 1826911) (lf 1062939679260966938) (lf 1826911) (lf 1826911)) (lf 3293455)) (node (node (lf 11342749833) (lf 954870335600754742) (lf 11342749833) (lf 11342749833)) (node (lf 59929625468997) (lf 9076437672385918910476) (lf 59929625468997) (lf 59929625468997)) (node (lf 16711983305) (lf 909817289648783396) (lf 16711983305) (lf 16711983305)) (lf 3350935))) (node (node (node (lf 13624254603) (lf 3506557) (lf 13624254603) (lf 13624254603)) (node (lf 7852171301) (lf 1135024766928781398) (lf 7852171301) (lf 7852171301)) (node (lf 1744981) (lf 738668406764765198) (lf 1744981) (lf 1744981)) (node (lf 8121147447) (lf 107756837699634) (lf 8121147447) (lf 8121147447))) (node (node (lf 151736094523416) (lf 783715955829489692) (lf 151736094523416) (lf 151736094523416)) (node (lf 4094124085) (lf 8043735281518988918842) (lf 4094124085) (lf 4094124085)) (node (lf 16711885001) (lf 82466727837718) (lf 16711885001) (lf 16711885001)) (node (lf 9445872513900345131228) (lf 129749754937414) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 855771900802154638) (lf 837764099630121004) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 125907840344261) (lf 7453160220494521352200) (lf 125907840344261) (lf 125907840344261)) (node (lf 17114587351) (lf 111055640870938) (lf 17114587351) (lf 17114587351)) (lf 3473689)) (node (node (lf 59926403915789) (lf 954870335869190202) (lf 59926403915789) (lf 59926403915789)) (node (lf 114912724033677) (lf 1125976880844062732) (lf 114912724033677) (lf 114912724033677)) (node (lf 68727060930637) (lf 90167336026148) (lf 68727060930637) (lf 68727060930637)) (lf 3424585)))) (node (node (node (node (lf 13221601413) (lf 3391835) (lf 13221601413) (lf 13221601413)) (node (lf 7449468967) (lf 1080973872671359048) (lf 7449468967) (lf 7449468967)) (node (lf 122609439694991) (lf 882782497342373900) (lf 122609439694991) (lf 122609439694991)) (node (lf 69826572574799) (lf 107756703334438) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 7527046286980976582794) (lf 837759150552727568) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 135802102669463) (lf 6641539518842936737816) (lf 135802102669463) (lf 135802102669463)) (node (lf 1761367) (lf 945833992576712718) (lf 1761367) (lf 1761367)) (node (lf 16712130805) (lf 1126010965704917042) (lf 16712130805) (lf 16712130805))) (node (node (lf 118208171532435) (lf 878294296917508126) (lf 118208171532435) (lf 118208171532435)) (node (lf 1564735) (lf 4697931809) (lf 1564735) (lf 1564735)) (node (lf 138003676356819) (lf 909809593067552790) (lf 138003676356819) (lf 138003676356819)) (node (lf 1153061708849987774) (lf 1126035154961088622) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 99517413531813) (lf 954858789453594670) (lf 99517413531813) (lf 99517413531813)) (node (lf 12101460473106039095364) (lf 74774172975112) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 1990885) (lf 137447141326874) (lf 1990885) (lf 1990885)) (lf 3195173))) (node (node (node (lf 40133852274697) (lf 3441009) (lf 40133852274697) (lf 40133852274697)) (node (lf 3288670225) (lf 1144026466477916236) (lf 3288670225) (lf 3288670225)) (node (lf 5436416017) (lf 76973196492812) (lf 5436416017) (lf 5436416017)) (node (lf 16577896691) (lf 1126007667169984550) (lf 16577896691) (lf 16577896691))) (node (node (lf 927828394321764490) (lf 734173610880778264) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 8120639513) (lf 6862963500321660567580) (lf 8120639513) (lf 8120639513)) (node (lf 135804653068499) (lf 909805197436993550) (lf 135804653068499) (lf 135804653068499)) (node (lf 140204713140467) (lf 1098986069003124804) (lf 140204713140467) (lf 140204713140467))) (node (node (lf 972878685320454280) (lf 981891931754414110) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 12819292319) (lf 10805428294) (lf 12819292319) (lf 12819292319)) (node (lf 8389369885) (lf 9076861016248450646038) (lf 8389369885) (lf 8389369885)) (lf 3326211)) (node (node (lf 1384489) (lf 963869287243235380) (lf 1384489) (lf 1384489)) (node (lf 120410416455883) (lf 9002956938666584981512) (lf 120410416455883) (lf 120410416455883)) (node (lf 15906676901) (lf 137447141654554) (lf 15906676901) (lf 15906676901)) (lf 3457325))) (node (node (node (lf 1138699) (lf 3539321) (lf 1138699) (lf 1138699)) (node (lf 168229171789875) (lf 981901280086278228) (lf 168229171789875) (lf 168229171789875)) (node (lf 185823505580115) (lf 7453160223793056235534) (lf 185823505580115) (lf 185823505580115)) (node (lf 139104933028021) (lf 1108000964973576230) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 114910844559497) (lf 954870333587488792) (lf 114910844559497) (lf 114910844559497)) (node (lf 4228341787) (lf 9372026949020989390894) (lf 4228341787) (lf 4228341787)) (node (lf 8120901717) (lf 1098960780235325462) (lf 8120901717) (lf 8120901717)) (node (lf 114852675792889672658419772) (lf 1126007667170328644) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 103364831715468) (lf 954855490918711336) (lf 103364831715468) (lf 103364831715468)) (node (lf 1515697) (lf 6051171642093026263048) (lf 1515697) (lf 1515697)) (node (lf 6376087583) (lf 1125990074983677978) (lf 6376087583) (lf 6376087583)) (lf 3457297)) (node (node (lf 3959808045) (lf 1080963977066709046) (lf 3959808045) (lf 3959808045)) (node (lf 100344827939109294114947084) (lf 8707538819708075819020) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16174882985) (lf 1098968476816916516) (lf 16174882985) (lf 16174882985)) (lf 3473729))) (node (node (node (lf 24740957921293) (lf 3408255) (lf 24740957921293) (lf 24740957921293)) (node (lf 1098981675520925860) (lf 1117012565295038554) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 7852433491) (lf 8707601871202370748430) (lf 7852433491) (lf 7852433491)) (node (lf 69826975031351) (lf 107759522054194) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 1237015) (lf 878304192388087836) (lf 1237015) (lf 1237015)) (node (lf 4094074925) (lf 78073982926862) (lf 4094074925) (lf 4094074925)) (node (lf 1794139) (lf 82470754369558) (lf 1794139) (lf 1794139)) (node (lf 9445872510601273245884) (lf 135247849963590) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 8191210140627843072142) (lf 954857689941966892) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 8412634141899923931268) (lf 9002686722688942260232) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 17114587295) (lf 134148203626522) (lf 17114587295) (lf 17114587295)) (lf 3244315)) (node (node (lf 130304007577741) (lf 981891933633462330) (lf 130304007577741) (lf 130304007577741)) (node (lf 130305886822541) (lf 738667309400621068) (lf 130305886822541) (lf 130305886822541)) (node (lf 1639378441600868428) (lf 8707773020082839044132) (lf 1639378441600868428) (lf 1639378441600868428)) (lf 3195211))))))
set_option maxRecDepth 524288 in
private def p36884 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xc0c80c4fa186c6408a7c8c187201d3c863938fe4958f0d8c7dc418983122b1a560c2c915811cbe1b18fa086ff1cac7c840e9831e03a2071c18f01c503860c780e081cf063c073418b86c60dfa072c18f01c905860c5816082bf062c0af43c786ca0f1a0bfc18902fd05ee0c4817a8c7b1cbc31e437d86c60df21c1c363070511c61b3847088df0d9c237446d86ce11b2396c7271e410dee1b1837a88e70d9c239447586ce11d21e1c36507850f2e1b283ca827f063409f413b831a04ea1e2c36507890f261b283c88dff1cac37f471f8e521c7a356c72d0d5906960c881a4834f06440d341a38322068a0d4c191035105e60c4817882fb06240be471d8e521c7238dc7290e351c6639487188e2f1ca438b46fd8e561bf237dc72b0df51be639586f88def1cac37b5035831e40d27f8c3631fe1409e0c690269f8b151c7e247dd83960d4c3ee87ad90b21eb27c5c2610f8e07923f2c6d90da91f663ec83528fc70d4c3f287e2965709840f387c79f161f1a215c07501a20272212c0d1017908b62158593084908a61148359045921a62e88b2a900b1af443488048e731ce4000503d84de065a3abc8210ead219e41c88669f1311840388814900301cc40047fb80e63e223bdc7fb0ef53f663938fd8a077093c07250398ae21c7a81bc577098d40d622a825701cd40ce18e86fca063112c2a1859a8c631c9c318502f88a60392816c2370c5d40ae331854b0df505960c58164a0530c243714ff1803616dc7f8502782360b1480b50258b7a0dfa811c5bd070540862c785930811407e2758575088a166a80ec5db0bba016280dc36b086e0f823afc58d0ebe05ba80cc7230a6e194c372501789de04ea80ac04d0179404e10d8f768ec71d8c3fdc7e50ff540464228761905a1d82807c2430882032a806c63f201716d42d8500990ee1e3e416878e8f3717042d847498e921e6a803cf750c65401617481e4a0070c2429f86e11fbe1a621c0c5c507011ebe42187aea0030d4c09987dd0eeb21643ba4fcb8fba0d4a43ecfcb06a51f4e42f829d0e921f4a3e6c87d0f991e263c4815a9fff21743bcc82d0ef13ff611b86329ff701e400a4ff9823604f27f1c64f1fc53fde2c680cb0e8a20a23afc79110451d163a2875e907720ec3c8c87d0f213d4e22e8f5304b93f6e7ed83709feb06442e181a69fe73fb41b74ff1875a0dfa7f7c3731fdb3f6c0cd48418e921d8a30cc7451081185630c859d0c291fe642d866f90861fe2334c66f0b3e19a27f5c7f710b220fa3d9c7490f653fa61ba849c9fcf01dc00a4fe5848611043194fe386061b927f0c3090a7e1a743728fdf90aa21be438886e86db0db43f78fdd8f4e06727edc7a50fdb20843f64fd9848218ca7ebc06d07712056000881510721ce27eacf2310251d2e097800100921cc4430874a9fa709dc0ce4fd18a1a117a7e7c2e504bd3f36394857b0b352b1e19c817c958309340cf81dc957f2afc17e82f915812afe55f8307158d3f2e41587dc8e8716343a188269f8f16347e387089f9316347bd8fc790f6208a7e2c31502c7062c0b14fc3867a1a4242bc3530fba1d0e3a188570d353f060c5830f066a0d827dacfb50a493efe1af8fbd86ae089254ec0ab01522a727ddc4f1092d3ede1b184450ade3ee47db859b077e13c41c14fb98a82150c1c14aa99546029c55447db8fb60d4a7dbc44508453ed623784710c9214a27d9c36307013e9e7d383529f6306440ee4faf8c8a1a227d6c2e504c120ae3a188568f1316343c4887110491d1e3a3882b0b193eae2c884228f7f1efc42188749f530ab433f83531ef63e9e3ec887b90fa21ea706c3bf0a491dbe431876e9c0b38342878e049f4b05447d1c8130eff21443bf4fa18b6e0e027cfc5ed0c2d3e762f686129f370934189819f04113e6632285b0811f023c00a4f97862609fa7cac5ed0b6616c209cc18d027105de0c481769f271e3c1a987470fc13e462a786fe9f1f08847144f8d866a0bb27c5c8390f713e261dc8f879e7a07927c2c5bd0b6104f60c6813c9f07062419c81769f030eec7bfc7e7102521a641088688e1b1c842b1870c9efb1cbc305844d04a218f27bdc7210e193de643887889eef1c9c3188f7586a6210442187de9ee7204c432c85110c93dc62e185b0903721f440d4f6f9076203643e880c902f117c39ec8170cb61cf4426483190c220c23b8c8390ee13db67a183bc9ed701bc7b38f248e6b1cd40004f6980e60ef479e81e69ea301ac10e81e68f7b01d47a847418e821ef27b3c7bb0e77000439e873a90030ef479e8f248fcf214440047b78fce21843e147378f6e066439b87a08f4f1d043d34f6586ca007c1f683829ec71e743da4f619e6a20427afc0631e513cb60008f2d03391d9643087649ebb018c0aa814e9eb7097c7a9845e9eb3208440b4f57907220527aac46104c23d4e40b88210f913d4600f80149e9f055407e4f4d852209827a5c7c30f3b21843ce4f4984de097a3bec77d0e9f21843a74f4790721f1a7a2c3bb1e87000440088510e693d0603a80c09e7f01cc1dd4f3d8f763cee41088049e730f3c1dd47ff8fe21ffa79bc7fd1e6b21843f34f3380ea03440604f3183363cbe0008f2d8f3a21843984f2b80e207dc1e98f2982aa0232793c07500293c9603781e68fe3218c3f84f2390a21eda3d4c8630f513c8621e82410c61) (ReplayFast.packedGroup 6 0x147a7e0c86920613ede434901e8b3721a47db436190d23f02179c8690b350bc64348360850b0bc41aa82f285070a141ad828295b3005c09a913a958705a41498ad8955f2bbc55780f1158540fe81f845ea29b44343184fed9fda0dc28a5c3ed1fe13f1e0f99106957b15ac1998fc68ee30ccc385410fa11a1dc40874a9b957a040c54d514990f61c2a8a3c4630a4944ee068805695d744ec575478d82b63e443a2878ca28b00840d2474b804a1d2a8a1c8651e4607942fe86baa2830ba40f3513f851e097289ec7ed06e1200628982e9100144ee2fc8adc8857005c21551399e761e923b1c763074144de287845ea26b1f9c899c071077944c623d8370a25f3d1c12e512d80e63e1e7c38f3ea25720a4300512985da1b3a893c07901851d5e3ce819c81671d5c059512580ee0fb41e345d980aa176402b512386121e260408788a243060c18280850f11447e0b587490b19447613b819a8da701cc369511b8b7616c2369c6d3077144667b381e6a22f06fc0f481988f73219c3dc511580d21cea889c9b10c3e26a239bc73703c9444643787e0a21f3c848088f9090c7218c3dd5049879a11dc7f14b4180e60ee2030c06120912c960328f8a90d32c944348b40964b172c2e48b24a21b1864441510b8bda3dc2884c5ef00ee0fcc1e3510780ca078a882c06505ca3e2a881c5ef078d44062a08528a1ff00840c550fd868605f287dc053059e04fa87cc33d21ef0b1415250f5804e00c45ba50f38fce0ee2878c1a5034e43be0f48263055141d61719074a1db15ec21047558eaa201a875c86f0fb543a61e78373077611dc27f8472a1cf3d9c0f250e582aa02343a88734a1c7009c5dd50e186720bb286fc5b90b61437618582eca1b70c4c1228360a1b3106c7b78630a1af3d9c0f150d588f6196a869c29104b943461e983cf183d433e0008f352175433627a813aa197094431e50c9804e1cfa7d3cfa70e1541ae3f383ba9feb41ac82341d583aa09e613c8ff4831f113c0c7505d80e641743dd87c92049431e00e8f26a18b110c21350c3879a0e0a369c6d3100d43061718b2aa17f2e141718b94a0fb0eb483e50bd86e611dc23950bb879e0dca3dbc7b704bd42e613080a39e8e1ce204fc0a30006027a394c6d50d9e0d0439450b78dae1b3418886fea16b005c02d50b3862e1bfa858c2c70d5942be1498260a15b3c8c0f242a983ca1f1c12f42a785520d5c15350ab891a3eca854c4ff08e6429e23b90a5a0d60dca851c5c1091a0e0a850c29116e1425684a84728a3f146428f859aa13f007c0c5509d8daa1bfc1aa871ea13717040c55099891a425e2389095800a0e0a849c64908e9034e0698098a12307cc5fd508fa0d60dba846c0250e71422e226863ca113111c31e50879efe117a842c47f1b19402e320900aa08b143c82250839efe0ef23abc7570f75420600d8058a0ef173c83b46d38e82078a368c6d30b4a1b4283fc1c5033141f600d872ea0f700a45b750778b9a41da83cc3b90c46180283bc5c71c8d41d61488b2a86a71e641a95073881e059c061507189da1ab2837c3630b6e16c2836c26f04b941ae79a8000a0d3082c4c65067854a41961628124a0c707c40ce5061843a078a82fc0d100b141760108f591e76143c79f845f079a11dc7fe4111825e009408887710e71416e39d87c904b9416639f8807077119be412866f0741415e138825ca0ab17147f05053889e039a828c31d02c9413e42a886f0dc1413641387c2a0970ff41c15049818e022a823c3cf08fa0dca822c3bd1efe21c2821c50f10e23dfc79f5041804a1cea81fcf590f4940ee18d86fea07309b48154f5388fe09c47a950338c821ba436a502f88fa3ea2816c26f205709747a5cf4b03392a760398a9ca0530b8c7c5479b86c619043cd502585c6408e12f81e504c607a40d4501b88f61172801c747110917fe36c862b0bfd3ff62e283829fc7171401083829fc300840d44fa988ba3d841b94f71832219047b84aa987a60ee254ec50f05c60ef413087cb100d21c6287846090c73cec1de48618c5e216630c882490a30cb47d4484b8e46400a424c7231fc1210e54e8aa890731c9c81648338a6a406a416c723205120863928fe28faf1c9c7fe469d8e4a1a7234dc7250d351a5e39286968d2b1c9434a415b8306056a384c7210e111c2e390870a8e0b1c8438247078e421c1a064c18701911a6639286988dbf1c8c36f40cf830e033a065c187019518b6393862c8c671c9c3194133830a04ca370c7230dc11b9639186e48dbb1c8c36e46e38e461b8a317c7270c5d1e6641687988e7f1f5c39f47cb8fae1f2a3c2c7d70f091db63eb876c8eab1f5c3aa478390421e0a3b5c8210ed51d4e4108752901f210c407480b9086202a3e0c8430f81207642c881c8fef21643fb47cf90b21f3a40fc871103d202643888088fab21c43ea482f9072212a3c0c8390f011da641c876890532144419475190a21d423a6c8630e99209e43088488b1b20bc2c6482590521632411c8270b191f86412858c8fbf208c2c643538fc20d4a398c7df06a5000639880008e7f1cfc00047338e6600023dec3630f7905ae0c0816a82db06040b640cd830e03320b7c18102dd3f6621e8fd88e531ca481c472b8e5640aa80cc72b2065063e0c7903aa02f063c817500f831a405a1c0c02107013f961b190249f73)) (q (ReplayFast.packedGroup 6 0xf2c1e684ff230d4a2e27f928aa30b00cc254921723094a2e1e683c8a51303f47e9928782a607a40504815902a117a812c06f20492146390885090b31c9c42c5001830a4002803c187200d494e0c3925290c3061c4304857830a215a8c7c06d231d02ce03580b2a2ab13d48aa4abd83022af2890c53d224149b6190926ca4cb0abc9324743830a1d0a83ac06f20e945a617b91689ffb3ff41e3527d888649f293dc64324f549ae11b926aa3df0fac8f75201832248028b3c30722cd454e2db9152a277005c89d50998b82426292fc4e724bd49262209248a3bf14fc8ef521b8bde486a8e3c02f238d473e2b091cea3eb0ea48fa528589ce472a8fcc07723f145961629164a2eb17c48ba514f8be2453a416c53f105949c62df9270a43f0cfc90f51d38af6474a8ecc5bf23b147f61a391fca3930d1c8e450b189da42c28adc45522b5427e2de909ea2af0b4c8ab515f8a9e457a87dc4f921f543fe2e290fea033154c80c5283859e04ea940c31b0a961bf293fc26d033549f62cb8599088a062c1be85c1092d49ee2468471000a3eca93cc35906be0a8a296c53507bd14ae296858f0a5549de2a286faa4eb0914112527385960a02938c01d040a0692937c2370c6149b617b82ad0e6149ae3118630a4d3091c115c33d0455499e1af835d04f9499619884db020a19fc0d5926382660a743e68772a4c315c438e525f857e1a6a92ec0a50851496e43992598eea04ca91cc03f087e48e42c6500189ce0afc80052578c961a7292ac6490b61401e1218441200d3c8629986dc90b3110442c8f20a4a708fc01e82bb24a31cc43d781cca49f3d3c3b28000a49b0b8c14889ca8e7b09bc39e845ca49701dc1e446bf8d7e41ba924c2430c5d2186121844110c1491e2f7807707e60f22922cf67220d490e0eb81a4a48316d434f85e2a47f16d434f85e490af0afc2738856a473210491c47718ad61dc291ed04f0d3948ee340871ea473055406752379046207425947438e4a0afc2738742a46b1d1439852338fb21f3414e5075843e41d2918c0f506e548be2a19032a45b03fc22c80eca457151c0b1522988fe11f46f752278a8e45c289ad135102548960f78198a0c301ac83052238306061c0328086a44313d409f4b19966a09bc58c521f824215e40bd50b581ca42d4073521d80d21cfa247c48f09220bca90dc3eb079148660f891e6a42f01bc39f504580e2411290ac1e524273d8c0ce521189de13d4236520f862609f288dc63f2235483618d82450411079e32285ed0dad02ce05981e69f4b08442888fa4a4170f2422183caa19f01cc86752098bda190437386d4a40f150c2044f8780ca07cc1e98f86a40b1ce43b48f4701fa052412f5203900e0ef2900c20d12f547fe23e8f5786e21fac7ab91f2a3fb15fc38d504b803e412a8fdc665059a19b28fcc3ed078947de2f890b6a2f3110c32490db0c92424c8bc8472a3eb121439751f388fa117a1c0c363070147c60f78f4f033a1da43d14f27802e3c9a7b9c45f1ee61aea8f7d10323db15bc1e451eb844e02f27aac4a9051e3d5259fc6db090609dc32d4b29967e17442e48b28967f2cfc2e58b20a3d309b48f3cf4b04bd4796136825ea3c71a7c3334fcb8eea3f2a8f0c56b066605b28efc3090dc147762da869f0bd146b622491aca3b7167c2d28313062e185a01dc76b0fda1cec07d803b06e1476600e82050351451e2a0856d228d08462888460841b08341ae8210a31f00bc209918f0e69475e02d805509d6114c17951d58486110431851d386ca111c21044d1868615fc38f44cd89a2164426651d186ce0d942ba84230b32131a8e7c5690ace24ec1a38a7aa39b029c197816ea3970afc34c51c98afe05fa8e3c02d00462e62100c51108bd07f610181fd05e107ee0fd820105e13d8622e8f6106e147161a0857723871a1c38f472b862e1caa8e0c5f11f3146fe241837101f646f63b687eea377114c2f351b98ade10a28dbc6f90dfe163c2a2871f0dad327664e91b5a36a105420b8e86a36b3a642098e8ca3670d1c2bf817ca363151437e51af8c9e344a64ecca31936104464e51ad849202e407251ab849618428ccc34523313ff601085c51ffa0f2487f84f10ade150422282f2a32315b48c851a987a20dba8d3c01903a606928d2c01903a6069a3c2c785100d468e2a482f2a343069418981a688170c2c0d444078816165c203519f809a04fa8cec57b0e39466e1ce836ea33315ec38f5197825e01228cac56f0aea11d28c9c523212546462758fc0a31f1f9c7eb518d867e04842bc817ea317093418682f0a313120c1b85187a2fe0dca8c2c81908b9460e1e68372a30301ac39f517f9ec2117a8bec3cd013545ee2bc8178a2f313a48bbc57505e545d629183c896830f3c5a0517380ea034400b842b013645c618c8162a2df01e48b6c5f1079142c634290b0a2d703ac261864708e145a619082ad0fb5459e29f80850bfa056c80486e2a2cb045c09d51638572193c34c51618aee0d04343871aa2070fac881515f8636183437e515d89f60b4c09f515b84ae03a28acc4eb09f2049a8abc4fb0275455609d813f1fe2126424e80eb0986191c2a08474a2a70ea42f451518b4617928a7c5230c920f240058472a13f0ffc84f50db8a86152423950318142026c12780e6a03f343423d8d0690d321a486d451f90d2) (q (ReplayFast.packedGroup 6 0x372c23580eb161600bc035873b0f922c546a58ccf04e244fa58ac2e3161b09c412f4b0b805e09bc03591810e763cb43f787a50f9207b40f5819b1e920974157832105c617445858b0d23121f72235cdcb01d600bc2da859f0b3a002c7048b151ab633cc03582e31eae05a439a87c90efe42bc0a88e1b09fe11ac1e4846d079a429a704c5b5005e01ac39d87c91c120b8c8f24e098ba235b26e5cbc10b6a382401782710ba2372a72cc02f266d372e6e5806b0b663cb40f88e589c1300bc705826d00d63cb40f885b31e292e0e6678e091705044e2568112a6a309b40ce534f89060dca9a6c3cd25114d2e0198417044205a405953498ba237329a3c03500522e6a999c0292665497692e8d8aa68b07c41368f2ca6871eec0f2525d84da01ac0f88f2c958712b456151158f7641827abc02f22292f062dc84590b3a00145e0912507da49f49258f570ade49725e0cbc126354d062da85b31db54cfe6c882e31d094cf6171826d24314cee136929ea67309dc796533780d61cea961cdd325863a02831c26d20c54aee182815a9e3716d476e4edf805e4872768c0d101312f062dc8bc09b770b8c0f24bc19b762f022ebcd5b0bae35726ddc02f08fa460495e4bc18b6a3b44577818d07e60f342e885c917820dbc3f787a70f9638a46dd92bb1e3600a41378f492616423a6ddc36f0fde1f2c3d38edf0052423c6dd933584de3d24985c1e103393b7e5e2826f20c52f062e4839d07162f145e092b317513b6623d930a9da32bbc1e6818d0b922e3c014839d211e01bc6ac4aef8b6a3d5c0c68aef23fe172400585b30b6e3b747688e7f1db245d4137929f1dbd4cce0198b70a64f120c70a51bf8906377a577c5c90ba2167492585b315de2e7c2e485d1237e33fc0758e5aa37f17242e891bf1cd609bc70451bf9d5e386613b8e09825e46fa577c00b1c1238546ee8e0f22ea11a41418e190dee09c42418aee9eaf16d47ab531b8ba24c5e2e48e389eaf06347ab91ff1eae17242db859d26263b728ffc5c90b6e37b27abc59d249613fc7ab85c923fd4aee2d98bc0a3ff167492584ff25760e748ff52bba6262f12959c47b25753d5e2e48e15171e11ec1ce8f56905320a43004fef88fa09b47f752119bee172c6e345d984e203ea0c6d2b30016167c2ce80d126364c9c07685d9031a4c5c1e5841f24224a4a98bc3bf262d0eae1d582f290d71f2c4354aef8db62bba902c73f240a206422f532780161674068931b0bb2063408a8135017e107c94945d9800a176298dc0d1000a002c925931b22e54c3e2878071079e41ac8235189873a46221bbd30f0b1e164c2c89173264e0ddc2d98402a64f03440029326a663120c78a51bf873a46fa40ac50f00e22052997c50f00e211fc40a532d80e2143c9549202a6570d541ac932984164c12993d13b25074a0c02c53258886100c991c58f0b2e1082990c277090603ec8ded1bd06e504e609c8054a63f16cc776531d80de4bb298bc00b262d44ae89587e8a637151c04d53198b92174472d531781a24c3c2b980bea62b0924178530f80164c3a989c47f249613fc22f88110eca1e74944c005001609dc9444dbba42e36ea988c5c91c114c3e0688f33017e4c361a1817aa617002c2ce9186a0d741ac3f44139827204ec27c8058a61313a424a53078b1e16542645305813202742a88162a607100417953018ade440297fc25104ae027297ec3cb078e15b42a18526a0a7026482980a0a5f70c4c10550f380e643ca97cc4e909394bde019873aa5eb0c2c13f52f38db61aea301c19d0c0620a641487a09fdb0e747f64fc59f8a0282978c2e30f96485c0868260a5df028c12f52ed873a423a975c807070e0ee2974c2e324314b9e1d78058a5cb0c447c652e3866a0bc2949c3e725254b8604d92dba2e20272235c07708d612e41e483f125b54b7e1878162a5bb0b8c12f52db80ee45de1e5920b22ed4b6612e810501f52b862c7859109392b3e2cb859909392aae5708acf02062aaa635c57302f12b4629d8746955b31b4638841118d52a7e54f8ad102022ab262dcc5b05c6315a96bc2c502752a7e0858105153d4b4623892d108e94b562088cbca5a7328c1378cc8a5a3150424e52cf83e20db2897c19b225e1e8a966c3450e394b2e37f8f8d0d9d1bde2a286f6a593081c0ff82f0a58f15d421452c58fde1e9c961c1f11fa543ce1e790bb219e1fa41c990f2a5831c04345504da09a196a95fc50f05c63d6a40bc50f07751d5e2ce83cd249613fc22f8817102217f43ab52bb84de117439e88110f3a3cd40ce85fd06e54a2e3f68f5925752ba61e78ff5072a40ba572d28b06e5175e2cf827115d209741c5828715ca175c34652bd90321fbc95dc45d07160dc295cc5cf19954ade64892b58ba232ca959d2af0ba24ac62e58cb2a55f32442e48c88a55b15042a483c8a1ab3cd486a8372a5574aa440c8870a55301c439f51798a4645d48bc83caa54f1e743e18f48a54b01cc000873b0f3a1eec03981f103c606bc0cc52a38a1e01c47a2449b84de44fa24cc49b0b2a126286ac2770f3a209c7e985fd21a94a8641787a2a53f0b9490c529d80de0b8c94dc0a31e914a661438690a52f0b8c7a4528fa48e4a3a94ac7c909fe1fb48c183c8a51f01dc2cf859d251e0f22949c3f105e54a4617385111eb54a3e1f891f6a51b092c1125187878e) (ReplayFast.packedGroup 6 0x339c01985b30b6a376c8df8ed28baf16e41b680eb010e175c01985c919e11cb65f285b505c62c3460445d78b66175c0008765010e1cb46ab85b51c22120c585472d8bae1cfc3f7808707b60dcc2da85c9264d175e043846b0b9230e21d5c1f303c9044e0b4811286db16e404385d7262103de2da85b91c15021e2eb846b0e5a2b741b68bdb010e03ac669827723e2120c2db8d06810f11ac2eb872d06da2f6c0f7806515ba1674002800b1af244fc13b81550f4a2f7c8f887530ed61e0c72c80290906023404380f7079a031409683c9078e13fc2b78f5d05d22cc464f8ba71cf63aa420e80570a360eaa1b6cadd0e5a11ac137836d01d62e0c0f78bdf033a00d43d18f471e920b8c6684b8384de192c5ec82e3243216cc5e1436d95ba09bc2eb836d170607bc5ef819d0f463d1c7a482e3006a35a21b6cadd04de1cb42eb846b183e07bc5ef902b033a00a43d287a30ed61fb47a3882f1e920b94241836d01fa03ec1b8865b05620e6c92d882c983f09bc5f882e3243216cc6234add8e5a2b7460f8c2581d6312a60fc5d715ba2fae2da8ea497c30b8c8f44add8e5a175c56e81ef17c203ac136819d0f463d1c12f82e318492f860f7826d033a1e8c7a3825f05c6497256ec72d0bae11ac5f0472d88d600cc3968add17d6386460f8be90b7a01bc61381f126712fae56e872d006611ac5f5827717bd2fae0028be900de485c39d87390fde1e943b48483231209dc88e80fb06e22d340df812d259d2b76396803308d62b7470c91e495bb1cb40198beb00ca07bc5ef8add17eb16cc2da8eaa95bb1cd43a8873f0fde0f6c56e4beb8e5a11ac2da8c2a95bb48c4046472d806611ac3968add04de2f7c94e85b717d52e0e2eb846b26392b76396826f0c9600cc0c9846b0b3a002c94e8bdf17060a0c2418bf50fda0dcc1e685b3079208345f9846915b92fd63e4849b17cd2f7e03281ef1e592e0e396836904de192c0c985d708d60a0c24c84830b66311c1068add83e22b72396c03308d61cb49998b8317be01bc97b4bdf97ea17045f54b838f4a1f248318bdf0b8216ec61a472d80662e0c03292f70e5a07bc3dd8dbb25851cb60f780651e5a09943964b8388d6337c3d285b31705337e97b806f0b6a2fd25c1c5b51705312e2da8d1286db07dc1ed838d06d930962da8cde97b730940758bda97c3312c07585b517c138662db8d7300c616cc2da80011cfa3a043ce8e18a66b15f40bd533384da16dc9a081f71e5a018c2da8d8ca63b16dc61952cf8732016a961c5b30b6a36da94bc5b51e2949762da8db0a1cb018c8724c4b8b6a312a927c5b51d01479660f85c1185542162db8f1a8baf16dc84284590bae172473f514384ee3aaa89fc1ef1fa542168428065214f11f4830508588d611642eb85c9185141866e5873f25793ca60318277249d3b4e1ed90a49c37018c39f4e1983ee3f4a704d2f705c64d0a6e5c395071a3d82585c2711e9d175e2e48b0b0b7216dc6f68b0b0b9211ac2da8dcb18720f6c2db84990bad372e2d98ccf8b72383a2ebc5b90b6e48a494587c9050617347d4849f072a429403185d6987316e46034bdf97be16f45f5929718712f7e5f99297189d2f0e69e8cdb17be2f061378bbf85c62e260f791e696172c2c171806f08d616740058bbf0ea63d6439d839508c2117427f83c9079a16d42db8b8903de3ca25c4c47f17112efe3d287bb0f9216d40f28f490b6607bc5c14b0b8ba211ac2ce800b170e1fb47ac85b50b6e2c2c032873b072a0e3422e846109fe0f241e6836f21092c2e5f58b0b17e92e2661c847d25152e1e3d285b50b662e1c0f79350970f1e945c1826f033a07c460a4b83a0c6313a396c8350f4a17242e8873f00021fbc3a781f707b60664300836f2336022c11f872d16f7072c3d98846961711ec9454aef8fde2b9657291f28c0711f495e446b8b6e11aa0cbc79d032d11ae2dc8aef08d603ac3018d07006635cc037873b0f4a16d496185b31cf92bbe5e0846b0c0639ea3dbc1510f061f22301c5b9161603ac3db846b0b6a2bbc0c683cd07e62dec301802900662dca301c2710c061f9603782e325dd180e2cf859d1a9e362c90c929f03e20b546c886030a461f925bdcd8d1bde4d04667806f26892c2e23585b517823b4c2dc85b31bd23b3c137921905c636223dbc5b908d600bc035873b0f921edc138825f05c6353c2d9925c8f6f11ac2da8e091bdd11ae58587b701d611ac2da85b9031a2bbc99983cd16f6120c852806f19a6353470c8b8696f735fc98e8baa96171edc23585b50b7200bc03587390ed21cec3dd87a50e6a167400585b31616120c85283cd249645d494484ff1bc6376c6a68b6b85d2450a585ceab1bbe07c48308e2a8f6f16e43db846b0b6a2f040c68aef1d4a37645d383cd07e609dc241839d259e3a823dbc5b9178216d42358ea5005e01ac39d87a51bb216cc7e981f11d4111ae2dc85b508d62bbc0c683cd07e62efc0758b0b16d6120c1388b8306e60b8c3db4b6b84de2e24014803316d64ba45bd4b8989060dcc85287ef0f4e1f2c99a4b0b999e2c2c6ad931d17212c2e667826d161601bc8478f2d073a07c45e14b0b9b6e2c2c5c44ccf805200cc5bf4bbf8b6a11ac57783f3079a06345e08bbf262209bc9a787ef0f4e1f2c0ce8f49268e078439f4bbf9c162efc78a8b0ba3361fbc3d3906288d7)))) (q (q (ReplayFast.packedGroup 6 0x1fb401d88271e9e03ec07e837106e619640ac84e5086e0afc09983df10161dda7a8cf671ea13e0e0dd873a9e530a3c82d418d9e5200c40c680870b7235446ea8f8180de0b8c79bc28f21713ca60c680870b72371a3fcc69b0ff20e823c2c0730f0902ce0b482e3016539662dc8df29b370fe49814d1984ee120c1bb4b41825e3e048464b3183e2078a1bbc3d1166106367c18d9b1a3206340378f28831b34646cd8087090609dc7c180ff0056009464d8ba523e230840c683771d0e103c72c8b411e6e42ea794c483010e3ca4852873b000230841e687a50eca4a227c1cd9b010e35d26cdcd191b363e0c7eb803125393f5e04385b31c893e0e0438d978b66365a6cdcd9b1a313ce609780fa9b37366c14781f12059366e57480871ac9346668c8d9b1e7201bc14780310e761f24136825b85c6096a79ccf39170d3e063b480fa9e734cf46cd4e198b6638626cdc0870b6a366a3c2cf3f0f0a054278dc7b704c13c361ac820a9dbf41ac1b94ec98a1e44d48f94eb39dee172c7224e598b663a2a70cc5b51df136b671785cb1d65368639d91149ab3172c61f4d3da2560dca59fc47d15ca213459f4d19810e341e2da8e8e99df00ac11090d699bf388c667c5cb1d31312e2e58e8c98733a342e58e20984b40bc1b987ef0eda1f2c96c4bf58b9637da5ecc5cb1ab12b9600587ed1eb22b92576c5b51bf1205e0f88dba8baf1a341a0919c810f16e404341f580e2143c79c40f780e2205a043c08703ea16cc667408783ea2bb404380f70b66343c0758ea0810f07d457680f7010e2fd45ec8c250b7a175c73c4bf58b6603dc6bd8bf501ee021c74b847d1a792bb60fa8aed0b66309607b85b71cf92bb6576803303ea03dc5fa85b3090635ec0388f290e7200048528c270ed21e749a64beb8a4a1b5a5eccbd90b8216f47554bd99cfa16ec7404aed810e03dc0fa85b31d2d2abe23f845e83eb07d407b80871bae2bb46a68ce701d62abc6ec4aed810e07d407b8dd70066353403885b50b6e377c6e983cf15bb120c8524aaf8b6a16dc6ef8dd30eab0f3c5ec41f58b6e07d2396c3d31e561d541dd45d380e2104c76f920286db0ce40bd41f581ee021c0fa836d1cf2174c2ebcd731a0e03ac73d932f072a0e4c82245d381ee07d4927836d86da1cb424192c521750db656e80f718964c3c6128bea83eb03dc04381f506da39e401982770bad0db667781f58e5a07d4019807106d907d661c872d079e17d4325803301ee021c002800b04ee120c99082832176429409687ef00ce1db43d38be901fa3f4c944815303d207d404c844f080614bc2a4854f02b62abc3c58aeb1056174c2e6925f15d930e666f8c3899df03dc9274cdf8e5a00cc1b68071189703dc2da8d7e8e5b172407b80871d310e261e6842a81ef1cb42e2838901ee47fa396c38901ee17242dc8dec871316dc62583890e5a03dc66f80eb0b663b3a66fc5b31a31312e2db826d071203dc0438c4b08fe16cc76392bf1b15312e62583898b6e0e2457480f7010e361c6b18035254921c6438838f077930e62e48f1a8e5b16dc396803301ee30e494e80f70e5a16cc6c54c9f80e64bda625c0f7187316dc9a04b0d842641ca396c38904de1cb401985d695d307c43e3c2e31b761f1c7a4472d8b6e03dc04385c91d91175e0f880731e5911ae6358f8323921b5a1c4c0f70b92421207bc0f70712021c64f807308d6175c24190610b7216cc67745d781ee0e242358087193e120c78685b31cb111ae2d98cde81ef175c171872d01ee09c412f87c90f861dac3f688271c3103de2eb806f0e5a0e24043846b15d203dc07585b90b6a33ca2ebc389010e2c3424190f30bad2c361c48c388e5b00cc625806f05c61ce47a38b0d189601bc01987391e8e485c3f788071c1207cc07f8389010e11ac1e78b41174e466c20785b90712021c39685b517220ddc6414c4b80660e240438c390906433c2eb446b8b7211aa61cc5b90b6a356a2ebc5b91aa50e260438f810bae0e246d08c3905c6120c94e8f490f920e3489e4c39989603ac61c4da1810e3e042eb83890b6636b21c4c1f120c61e943d0879d0fda3cec7918dbb1b4201cc1e78b41071200026d0cda101d6335a6ddc06f1b753866241918906e2196407d85cd07360afc60fd25f17b73ffc09945d784da2f6c03992f70f924b742eb4b878b6638622ebc03304da2f6c0398f2d03e200043b292f70f921e9496184830936175c9a68b8697b700cc0438fd7183e4a745ed4c1f9fae021c60f4fd7810e07c4704838687130e241b74e0980de38227c0c5b308fa3e047eb807320c13f5e13680871b4601bc90280351ca13e0623e906325161e92703c06f05c6439a667c5c9199d36b66d680eb19b533be70380eb19dd3c36038827100664aa497b8001109e1f243b2865b0cb2097412f80fd01f60a4c173925f1fbe20b272cc5b91aad337e2dc8cde9c3316d47324d3d9b964cba66fc5b51c21327e2d985b91bfd312e2d99296987316cc2da8d3c983f16cc6d14bdb8b6616d47864bd980e2143c7c08bc388f644da5d3c02f243a104c4038fd697070f6c598d1bd1e9d2b7604385b50b923c3a2ebd08f0e7e4baa235c5b51c050e1e2e88d6686db1cfc3f78807079e0ee41c3836e810f0db4043846b00ca01bc2dc8be486db16e41b6808723fd0db62dc85d706da03ac043846b17f6) (ReplayFast.packedGroup 6 0x4ba47224aef86ca17c435c900b001a16d434f864501fe11643df8f8115de2c8472283cd20520f1c1e4828721e6146c7db868c8f7f1a7c2da86450dce2bdc0ab82630f7e0a1c345868d0e1e13a426447bf84ba40ac3e481e90fda460a35cc7bf0b721ae27fdc5750d212bbe1b98fa925e21fba435c26f1eb64a547a447c790322bba3dfc5f106ca3e640c886b98f7e11ec35c8dc704de0b8c5748f5b0f8e391427f81ef248e304235cc031253a48420a8c69f0c7e0b9c28882012522204c40c826310ca1f2c0ab82610db20a1c96086b880c7018c0a88e1a8d7b1af478086bd08fa0b9c10088190f9609841478e468d7b11f435e46bb8c7e41ac57b82630db2097c43586ba9f8b0d947fd4b838d3e41ac346868905822e0a35ec6bd0b96393235ec51105ce08044098f2310ca1af26e5c2e702a1055e31f91e2828b05140ab8fc50c0611f46e585c90e7e01cc6d24fc5828a36640a2917e9f3f1b9c7cf41579f8a055c0a2803b0ba240927e2c157028a00ec7e28d64a04b004c00885cd238235ba7e2c0130022173c8e08d9c9d33172474c4145a30e0512759c00500163f120a2c14518712b960168c5c828b461c572847d028a3b7c987414582ae05142f68eb2828b0044009803b02ae3e648128ae5028a00142e78f71109a39045e18e48a04b2b940a2803b000a3ba4287884d23e52b9623e81570be22b943e487bb204a05168c3921125ba09b423e86030eda1f2c07e825f028a480a96ec26d25ba11f40ab803b002600449a385cf268a17b47c192bf1dc94d1e95f8e40a68b4afc7cc8ee8a5bb09b423e81570be22b943e492dca30b11f48c253438b92394a9a0c5d11c594ce62e88d70a0473c8c7a39022a66717246be4157a666055c2e893378b9235aa999c1571aca4cbe2e58d98a2ff172c6b2505789d21a327a9c50d22fd30962e58ef68e87174462544a588fa09c47a98c2520ae12943e487c30ed61fb441380fd01f60dc432c853d086e1d0a993c44d263d44ae34f906b225613c42cc9241264317a498fc2550c7945fe8bf90baa40b129c22e415782ae461e23e91872579480e6e5920482af055c9018e4ca63b1724737520382ae172c780415782ae144490153138ba2485e2e48e28a40711f48f98819230f372c90b500590de1b92764c5ef20192dae0b980be95ef18fc34f866490cf3e04724418d9e8e219c0c6825e8f7f3bf42e58e48831b063435d415782ae0ba428891f310223cd440988651e4611f41b98b6b0d7b1af4312913c82af14448f9881305d20a14791847d08b20da42fa87bf0a562bdc24c864b1d92480c0ab4ec99d0e3a3476486271e493dce83b81591c951efe23e851123e6204479a8373079a204c791803b001611642f79187079215bc29385450c2e07a40fcc06f200905662e585cf1dfd055e037851104020ba44098f730efe3c8c7ae814f227a07940ac815704621b943df81f8a6233bf48068efe96d73bdc0378b6aa61f3b9c2e58e40a607129c2089044a5f7144477552f78b9a33e2975c6e70c1d3f1692383f3040a3f148ec52d984a6039a8dfc5770e2d3b2676491bf1b054b3e43586bca58b0b0c15252c3868e1c7a954c2e71e6d460e8c18616a32f19b433392ad232d4a96110806b22314a5e0098011251f19047ca528b8d9a1b54944c33b05d93e8e7d18f5c967f1b9c59f9208a30f11f48c352818dce19b292ec5f11ee1496e1388e10a4ab172c5e550878a1e421c07b4f3780623cda7c0c0311f01493e039923185ca42e290ec81b096d480e136847d252147fe2f085d6a3d3172c6df51e5836e09827a8c02d05ca01ac7a851bf8a1a47cc40987e7237b01cc1de4e578a1e395a8cdc2712521465e2798494a283093c97d48299052066289fc87d0d3144f60379140a26f15dc38e475785261d5a89ac28f0526397a895c69f20d6199c2a58494a05307c403790289f0707c440b806f05c61eec7c18f8a9b4301ac6d0511584c641aa2ebc5d70d1143ce34f92410bd2095484450d78cca0c5c13e50d58c4a1af2867cf2303d236ea683c06f1a0d309623e8c24a11f18fc83550859ef641ce0b787498e92221a835c69f0cd54186100884d9026213440c50258076001481250478c7e40be34f8688984b09c46124fff8a260eea76cc7bb0f92409272cc69f035219ac94086669b2f0b946b8415182a2041c1304d078e721cec7a387bb20492e0e1a082a2967f1b34597c33b0e3d2bb6012919695d709ec0d4484d9e461f2c812475799c20a3c6b7418d8db206322eac5f124a90636131866c8077021c01d8d97010e063401d85d508fa16746ba85b91aa2418c3d287ed15ca411c6c945d599aa03ac6ca403b831a021c2ce83690076342459780eb1d1211f4683864b0b6616e424c82831d16375476f827721aa3a1c5c188111db22cfc5728c2123e6117474987a5109a4c4c3ab84ff093e3f4c32d865907ce0fc4990928f03d21a4c0968fcd15d6175427e403b831a021c7ff80eb15da38642418271263e01bc17192bf00752bb699e8aec9be7172c7774aed81d6021c5768271090639646f982e30b3a002c12f92951eb52bb62dc8aec9be716e46f9502d84e237e26f9cdf3261e37c276fc50f00e20f3c76f4fff831a021c2d985b90b6a348c6748ae91a4d3f5e2e58d249b4300b46d04777868a467201dc48304e2097c3e487c30ed6)) (q (ReplayFast.packedGroup 6 0x13d4238530b84a603a297dcc8b1922104464441a1833e068433652f185d20b946a652438b72490a971c4e90a960bca886c35721370d5413e4ef5867e049c0bc4ee3824e05ea6cac2cb0275207e24a909b092d1d8e27180410ec603322c5c58b1b264bec771458b8b163bd42898d948b17143c2868d9e8a2b0edc29887e1103e14522c3d2e30d350e861c283a086a30e1420d434b8b160d441a585870c3e18c6318910d0e152c9e10e8b269193164c0be48c5a5ba23144648014a5c7072c3d9885e9193230c0ef88c6918b23140ef88c8a5bb233c4688014a5830c641045239867a4c52901c24f0411466e0ef8922926f24dc49a8014a05317140d2492b925224ac00a4fdf861e0bb25a2c09324711a767ef869c967711549014b3996762ce42418b44967711f423f8b3a9ff306546a94767862a09f23a8c7510ecd3b5e2dc90289d9b122c8f94ec5858a3fe241cc619043e20e272bc2c125c5393e37385ed24121b3c2b885410a492aae23f919a953f2a7c5554e0581be07641d7805c9b1331bc65d8513198935566aa8d890a1e14447664d899dae144c7624d559b2236242868d869aa737f46af8d550a1a354a6fece050a2614446fe4d699cde35ac2898e529acf359c7308d690a26393a6b3ce570a2214346b34e579cae35c28d1d2ad23454ace2a183bf0a514aae2a185289cbb35ac0b48cfe9c6b397471a847f1c753976241847d1cb94aa605e933501814a8617b9224a52b154c0b2527b8cf233d2935c54d02c548e62a88164a44b0ad43ec52238afa02dc0bc520384ae03928f9c64308e547be19e824b05e1478e309860f0636152c37d51c18c86123423851a389d245da8c3c54108c64c228c2c54109d215b4179518385ce06327d4cfa91f6545fe22685e2a2f3111422385e2a25711f44bf511780ce0f441dd51158bd243062f182551f61426619f82a4a0ff482c7e683caa0d7199c3468315058209f282fc34723394096185827ca00f19842f44fdd8aee1b5a7d4c383232211ca7b0c5a305920b342f44f2f936e26ec1c289be9e3b3ecc0c584e923453c4e0fb89789e074a8432b4dfb83220a0a6fcc3ed0315354610e82211cb512964d489710bf226b216ec47b0f8d04362e8828f0b9e12942e582dd0bde17c42d2859d021a0644147814508b20d946fc806500d630fc6598f011ee63bf400e8f2705ca39645dd826104c635426fcc5cb0b9e0da47948f3704c60b9478e912b1e3d35463e4847d025e1dac07d42dd851e0b742e784a485bb04340c88d50821b17445fa810d0b960b742f885ef1dee372e99d8f0085bb001c16e8d5186ca173c2e59310837b0a3c01881bc821b174408648518ac6214242cc18710b1218639388609a971c9c8034abd8e422af22eac3650ba933be1b291c097b317c48bc41578b6a055a5e1c5d102b12bde2da8af6970710cc9354b238b8249ea435c5ef23dd1f7632190988f53005c82f479d830e48e2086d211051e043439ec1c50d7709b489741bd80d61ccc79487a9043a06f40ca8da08d73172c5dd41e18b9e310a086c151021a017c03b807903c2352c6338be703de33bc6b541e182a21aec5ec410da42204341b28145002a16a43ce8c890056460439e410d86ca051400a81e1242212ac24f85a90b5a03fc3ce8e4b021a11dc23d86b91c9104362558e4b093e1f1c3d387cb0d7a0a1c086868d0e7e1a7c724826f261621aa39ec47d0f8d1ae62d685a31705078639e814506ca005435c81511aa216a42d184590f3a30445cc8bc30fba392423d826f10d61f1c0f08fdc8f3b16a4147847d204a1f1a39ec14506ca005435c921106ca051400a85a90b46116435d8c1117322f0c06887dd1c9211ec959873d1f521e7472286d9079a407430747dd8d3e11f43cec7c71ec23ea43d38399079a17a488b842a8d7709b479446b980ca1aec25586b90e7e16a43e3847708f61e742d685a31b8e37ec6fc91151e511e76000879d0e6a3c8c3a881ef17be4894911910703ca09941348233035e0c8c59187dc8d7300c408686b91b8d1aee6e580310e7e206435d4dcb82a235925e1c0ff099a0a9c725829313b12c7e10e8b2a90cf0c3417648118dce1b323dfc451219505468c281508eab0b8c12f87c51e4636ea35dc47d08b91ae60f790388937143c78943779e5e41fa16ec26f08f6126c79487cb00be1f1a0a8c1511ee5066e03890c082a303fc35c815103361aec012802b00621a7c2da82dd1b8e32245cc81d70032069c13c85e904c60ec409d847d06ee01540688c108d771a7c2da86452556205424f84771f5e1a34835871105820a8a16ec19b02a21ae407f803108fa116476f87bf1c890b660c88f9483371ae40cd886708f61d545e18815102200c40128f351b8e39145cc837303ae0f449388c108337143c03886bb08f62f0c137881510223d6c79480250f3a209c16e82d9163e2c8c0cd819d0cb20af411c87dc8d773924018847d1029054635c850f00e20544781847b17862054409881900621dfc3e58dcb1c9905462da863f0a1e01c40a8847720d6098c7948e4d05ce1aea794c0311e5105460a8881500623932781cf0325523922814c1d70032069a812c7cb0d7b09b412e46b98d7a1ae47c08e408f7f17b43df4b218b963b9a577c5cb180d1ae61b285f10d723dc490886b90b6a1914577847720d62bdc13186e71f02) (q (ReplayFast.packedGroup 6 0x37ea8e5cc150ba230f28a0c5ad05de051c2d18dfb0cca0b343b3c1910ecd434e326923c981706440f88c0aa067314c1728c269ea706445f78d569e43029c47b4ec78292370423d93769ca317442c54e37832236e40f88d5e9b8305246e082e51afd369e6d38db10a1a3702177c191050615142a781470aa60c5c3d181910cbe1bc437482ef04f92fce484836b12092fbe0f781f117e5235e0298fb085df00342d483c90b5a0044239835705920b2c16082ef11ae239452e80f11221235e003800d014206446a98d6711ae23d448a88f3117a23ec47e87250472071419082f910ae0a5c80048d78b46001c1c18d5517de2fc471b80f111ad38de04280f111852fc64bf808514592fbe71b89f502922fcc5f78bf11ea62fda71bc011000e0034078847d25ba05245f84dfd80fe02044bd47a3832237ec3d1854f0aa61bc472847a38626051c2d685a303220a5633282cd04f90a362d185e68363168c2d48191036208320a3c5a30b5206442a4854b0f46051c03d828d041a0c4c0d8c60f04a208220a3d0d30a8238dc2a6854b0a9216a400692ad04c6168c0c882951bf6185c325866103d2483c189835705560b2416582c1028e244448b88bd122a3b1c273869d1e41051e325852f228206c4545872505da278c4b58a81030614bc2d48191206628140a38d531ace0bec190815b03823e4a0d8c64b0b1e14bc2d483090dca21cc43b882b0f1e056c1769033028e277453f92850ce219d438d8a82828f06440a481471bfa359c4e5895303623cb28a0c011000e003447288eb06121b9443b878f02b6052417692dca1a715342a481910bea4e4c728ce510419109e05b84269d8f1abc35a82ef11f90a562a68549052a3946003800d0322026c8a080a0852b150471b85a9001a4ab423b82949c6f00440c88ecd05051e8e2cb858f0322123c141428d851a153447a854912f6020444b93930a8226142d485a30a96185c003800d01421e8c1e883b71c6e25f48d68971043a32a405b89210286362a3d1c1910b52003495685a30a96152430b9393051a25ec6f5847704c63b1c0ce87a50f461dac3f68f4706e20a0c2d485a30a96152430b800d255a4e4c74b8e510a9a0a3447a898b061211dc131852f0c961984372898910e603ec27190d31056472a9c9c28d0a96262c2a4897b0b52168c30b8597272317dc4c39387a71a18f2146c191051a0a0a6ffc19103de37ae6f583d11bfd0a561318c45188e309c95f8bf2851b16a42d1854b0a92185c003800d0a9a02842a092ad08ee098c297864b09164e1c14682f5061640cc14a939114762a04502808502922fca9c8c1910dca21dc3c79389010a28cc9c7c1ef1aa50a560c88911122e23f46a986b518a647c46dc428da70e198432585a90b46152c2a486170a9a14bc0c8827d05560b2416582c1271e245c48a88f3117a23ec39183070dca08e40c2887310f21f8c4159285052a0a34713538f832209f416082c9270e122c330864b0b52168c2a585490c2e001c006854d01421504956847704c614bc18293910dca21dc3c79389010a28cc9c78a38a72328ec4b589e3010a06cc60a53878cc24e1c2a58549000e00342a680a103224e2c9c88a3b010a4e4c9cac30b04fa0d5c17653938a82152c54085491476122c2d4800d255a40cc5028d5502920f3c5f753918a92152c2a6938b060a122c330864b0b52001c00680a10a824ab429781910bfa28cc51c938f061640cc4f68d530d6a05240fb8bf6a71f064413e835705560b2c46b84e7247a1abc35a82ef13d94e360c89266a717245c2fe8904a71331146238c27257e056a9c3c5970b1e16b400385a3091e0e0c2a78664a70b0ce486e5383848603329c0c35d06be0a029b7c125025613d49b74c1380e601946094bab8aa60c740b14b9197562e341388b90975709b413b8baaa6ff0e940c5530188e24c0423a537d8de219b29bdc643091a2ca29b0c36726c14de627484c6a6ef36d41728d7896532ca42384a0d941628342d84fa986160bc2594cb291f5148e659492389e3b2ca478e52e396524b8a8f7cb2923dd468e59491a2a0ff2ca483f5177965245da8c2cb292309395e5948e569b372ca46cd4bd996522f62949cb2925254b2659492c8891f2ca424741fb965207ea0fecb2903f9475e59491d6a3232ca48c8518b9652462a7fecb291ff921a659488688a3f2ca428f4fc196523f027dbcb291f6d166e594859a9f9b2ca47e642f396520bca178cb2905e140a601090290b7243fc9bac60b0bcd4dce03c886aa6e304949b7c2c5027d4db639f87f3072d45162e29144a6d716f41f591030006062a9b4c01b1f894d9e1319054a6cb0fac2f7860ea6c722740d5889886f300141bc4469800a11a41c153618c923e529a7c367269d3e7e2dd8f9ea4870064921535f8a263d123cec4e50f394d2e171934aa6bb08744b8535b805e1cea7c2c5ed06c63e129acc39907014d5e014873e9553019c554535588fa42929a9c1ef0ff542e616a90b89fcb0fac7f2437986f211ca9a8c1c51e613fb623d8feca23717b488d512d879a44b29a7c64905b1218e43181e2a69b07742f34097800e00242d8408f812e023a1bbc02706ed4bb601492eca0b301cc82c46d3843e104436947d38fa61a6a9a3c549092d4d162db85e8a66b4c4409d531589e611c237cc6f923623b3437e531189de) (ReplayFast.packedGroup 6 0xa6435bc0f512bd0a660a38273129e25ac18188f30b2e163c297800d0b524ab42a4854112b2259413b86e510ee1e3c1368e2b1c46123c2458e1f1c4a0f44287815a84e7051c1398277138e23e435b84770a82141c4e091f102920a644da46b78c96051c2ca89bd0c9a03c44e288cb22ae457416986ad20fa45ac71a4507828e271c2d685a90a9215044e086b70a0e152418681b100f60a6235bc0070b4600342d480a10c2e25cc265c1ef182909ce13984cb0a92150435b826d1ac11ade0a3852f0b5a16a44e388f913820c2437288770f1e056c03d81ef12e606c418685078daa26d435a8d708997051c2d685a30cda35b2139c1470b2a163c2d685a304e609b417188f9136a055414282990cda26f47328c191b36412c2aa85191c690a6614285ad000e168c00685a90a921504366833b05da0c340508617182909ce0a3852f0b5a001c2d1800d0b522c747158e27163619b4333848b255a15242a08e251c46185c307850f04a2244454089c10602055413980ef0dca3034472886d10f2026c8ab915d05a61f3407f80d125920c7c3f182990466277411589a685df09bc4da4295861a06c20a3c2950a8616a46fd8147245e0c2c17785ad09634a2436641478e020a542a191410b1e0a1425884cb0f0e141c35b8bf70d6a24440a381410f4624f20a3c2950a86051c26586b717ee1ad452e84b100221c042d690db03224ddc61783fb08fa07bc6a74c2f80f636d25fbd141052a150c38082850962132c3c3850700f600442d690db0b1e27f447e8bf7185e0fbc6dac1f31ea530be0c8938e97ef27f40088007001a050c3d1892a8a0f246c5418a0902921ad4283478789960a542a182850d6e1acc35889fc8d6f1c042589141050a141c35b815511f91ade0c881ef05c6378a283c1910a0d132e2589141052a150c142870105de064448b8a05150205242658a8f0d6e141e0f78d5e89970bbc0a38a67052a150c540801122820a142d690db140a245c0a4937708b629d42d18dfb0cca0b342c781910d02426c38d44b18022450414a8543050a1c042d690db05de051c2d18dfb0cca16542c7852f0962245c5338a0515020c140a4815b26ee2fdc3c3850708b61adc3c88a75151e1a04265871b23fa03fc18f816b128912c614a8543050a051c61784b113ea29740a486b517ed30be0089141052a150c14287010b5a436c2ca858f032223f448886b517ee302c6cd83f11aa60b8c0f88eac97ef0a5438085950b1e38dc6cd8bf689631c0418382950a8616b417781470b4637ec33282cd0b1e14bc0c884b1185e09f41aa8db50d6a1acc49e8a83064a050438d815b0d021a0c3c38a6d13ba1e442b2810b02d536d60c885ad05de051c2d18dfb0cca0b342588c2f04fa0d543808307052a150c142858f0a5e27f449486b10abe050c504815b0e361e1c33886810d06206c4fc89cb08b6042c26a84b2985f12c414a85430b1e30bc35a86b30f462a0a617c2950a860a142c789fd0d6228243d1c3470e3912c638083070022450414a8543050a16b486d82ef028e168c6fd8665059a192c3d185950b1e14bc0c891df10da21dc40d878f02b603c413e8355096227f44728141027e24f40be8c0b000e003476844b18022001c006814902864b744959157023203fc4fc855908b6135425885d11cc11c0614a85430b5a004486d91411bf6192c17787a3028e14bc4c588f5130a25fc1848c2f0e020a144bb81490d6a361e0ad900923bd30be17782950b5a051c2d18dfb0cca0b342d48191204a48ba380c2630e020a144bb4701930a23d40a486b523be360c6b88db510da0b6c22d80650f22260c7948ce301e2230c08c89210abe05aa14ad14105de1e8c0a38597000e168c2d483830aaa185c14a870112f6262c47a8977185e020444b8d870bee4b3c4c34d879b0e368e6d18ead05d235ea6d1c2e505c636e26c3c51b1b0e384c1718d8b07a2368a709ce7d07a23a5a6c3c3db07a639e41718d86985f1e8c17787011316450447a8309052a25dc4bd85a90b46185c003800d014237ec32585970a5e302c35791df10ee1e3c0ad93911bfd302e5f48c2f05c62fda5f4c2e905ca2fa2380c2950b52168c3d182ef0c2e001c00691410142051c2aa83830e02245c51d8a05010a384c5fe851b247a0ba46054bfd832207c45fe83cf180148f60c88bef17c9384e6ff8f528e030a5438089ed228224142978263028e0bbc6fd864b000e00343d180a10b52168c30b855509fe384c2cb923d0bf24e1c51b52cf84ae18f291ecf53028224bc8d98dff1bfa228c05a81df132d37fe1718c268e0316a42d187a305de185c003800d228202840a38555070617f4380851b1bfe472a380c52f1bf6192c2fe8263028e0bbc8a08007001a1e8c05085a90b46185c2aa84ff052a384c3808c53247a23f40428c27259e097a91ec2e91ea5384e18385ad0b521b3c91e8167272617f437288770f1e314c709891b141202148194e138bfa0c1c35988fd010a056c613825f00de1eda629ce1318a6021447e539393da28fc3598e1303e6302a709c191206607bc709523da47a24144f68a3f125e1acc0a08e36a47b0c1c2fe8f530dca21b443d8791247a246c47888fd0ad60c9c35987710e1239a483a8eaca47b02148198c27182a314c50489291f0215ac1998f5102dd0a5618582ef028e06442d685a3052a))))) (q (q (q (ReplayFast.packedGroup 6 0x163c2d685a3001a16a414a8b33255a1524333848f05a20324050809b03d209347d880d104da389c6d08ca0819309b406443df859e001c00680a1013609340268fb08193309c0f78e132401014602382730386051c2d680070b46003412a805101920b3c7d8804d0bba22e4333826d04ee03d453385491476026c0408c2a8193011c139805101de23aa028c723038609540238273028e16b42d185dd0bbe199c0288a210192162443a887710160f7c51c854901ea298a1efc78f0602060c2cb852f086e1d1c37a83df02b620cc2858a630a8229fa37ac07b010222dc985804d01de23a22c4cfb9105a298c35785410dea29fa064c0470602070c0df85970a5e162426b84dd09ca29cc53188e9230a15241678a7f14723ec401b804d116e032441686af0deb1ad41428a028193020443a88770e8a1e3c06480cf02b601ac11d81490e6d01462978007001a193c02884e309ce137c4698a13059e15247d88a0b009a026c45080810d3b09b461540478386051c29788f9008e1a7448b85dd0bbe245448084e300a11a76023814711f2001c006854f0c12028447a8b3703de0a1460588fc80a30ae4410864f0d39011e0a388f9038616542c785ad0022168c2d48191008e245c028860f0c22152486d854307de366c126866d121224441048653061a1b5447e8da70d6a0b8c75b4051828e23e402389170606244c0e1852f001a16a414a92ad0a9215044828051122210e41aa835d06b63ec47f886f5107a21bc37186e50d6a09bc47e8e13061a1e8a37ac7d7044e23da14ac5ad0b4619b459940519226241421c814711f2011c48b8303038614bc2d680070b4600342d48b330c9619b433386e50a820b4443a80510daa1b3419d918b05e2028447a824703de23dc41c8c1480a30a143ed4047828e23e40e185ad0022001c2d1800d0b5215142a5854f08e60f24488890907062cdc0238d5504da11f475040478b46001c2a5854f070624240a380110a8a24442d4800d079216b423988f9037e064437a86f10c2638d40f4824d0412355404d8bf303320314480879f00a21d345c88027008d070e0a385ad0022001c2d1800d0b5206440e185450a96153c23983c9070609cc47c890911e624144888b37032a0ad447a831b050a23f46b382f703820a5430489130e4e352c16f888d0c32093c398820b0de22ce2304c31b03221824170c25104150b7e21c8632852b0b6c16f4273961e09cc1ac835d05c20bb42a281471382152c4de85a3000e153c1c189b502920a52170c545028e27042a589bd0b46001c2a78383002216a400683c90b5a11cc14289b51aaa05241704b0f966e0a145878b378dd21bb4599c26d22852c3e2a5854f0b5200342a283c9161e1bc458dc26d04ee03d474d8eb71afe144c52e4b0f84da03d47568d7b0d6f0ba44fa42738b46001c2a5854f0706051c00885a9001a15141e485ad08e626f44e08273136a052414a8d5505c311f49bb42958dd21bb46db84831b1509ce0a3854b137a001c00885ad0a8a11cc2a7800d03220c4414286e90dda082c050897303de313c23f8c468387051c13986b70a820b8414a89c711f2253c18481830382070c5878285028e271c391852f0b5a16a435786cd0dc60cec43c87e30436089c4c74b0f86b22c7214ac2e10d6e15042a485a904e6168c14a81c1038606544b58617131623d44bd818316360cec5878b1d86ba0bb258dc985131616b42d4898d0d9a1ac41368eac961f0c0c2cb833b0c7a089c4c389710872087c809496b8b5a16a425842958b5a16a413682950f4612c618684b105091e8e00385a3001a16a430b80a1184d0a5603d81ef052a2522170c6b70a8209cc0a385ad0b521b54170894f12d623cc4a98b0f12c90b8600685410b5216b436a8549028e001c2d182e10c2e02843d18195131623d44bb8985161f052435a826d1b051e8e4da897303de40ca170c5490a8207040e187a3001a16a42d686d5255a051c17089c7122e2814540826d04ee05246bb8d831b8214342458d7885c3070c0e08541028e14bc39187db03060c2417089b51382052435a882d1b0621e416d87e285c31c8c0e181c104da09dc37288790fc6086c16f829913250b7e16f82e11b051f6e00685410b524ab40a388f911fa244413682770d6a3a7c6c18eb70a1e122c75447a38b5216b436a81470a5e0c7c1aa81b100f61e8c39187db11f223f4488830304da09dc35a8b3721d61b923edc723028e14bc0c183090fb621bc7bc86e5105a056c13b82e913691e8e0a3852f138e245c5028a81060209b40c18149161e3e4c0ad47879f1a0bb44ea83370356267a380c0070b460fec1c146b78d6e051c2d685a30cda09cc2ca8277138e23e44a789bd0c9a03c423f8483138a232c8ae915705a641f4356916b1cf63b3c38081b320711c062ca858f0b4616a40f481ef0c2e366c61946b784e6051c380894f0d6e23ca380c1470382070c3808787138e03d453347878306051c2ca852f0e460c24372886d10f2206c3f1831f04361e1c3d1826d051626f44d980f11196409c162916525ae17444df82a5124a03fc2b284d50ce212da3d1c5ad0b4619b42d48eab044e0a648d54787931e03d44cf4701838607040a385ad0b4619b447c891712120654181826d0e463ee447a8b3310f21f8c18f821b11ee0a66122822684e7051c139894f11e6) (ReplayFast.packedGroup 6 0x644106830d0b1103262d685a903221b546a94047828e16b4003800d0b52064402385f504ea1adc3cf81f112e6083406485410a92153495689c11372026c127820b061a26d436a82e305ca36ac6b883cf1b22122472840c98322011c2fa86b7028e1e7c0f88973041a16b400885a30cda26f482583a31372150c86d855107e223e4064830d04160d6417643a38b46064402385f50d6e051c3cf81f112e6083482589bd00f6271c13a852f0bee270c128820b05ea0c6418688f9136a0b8c172815b0f161e3c3fb887723be19344e285dd0bb6253c4db836b09ba10dc1d181c51ac51e7e35b80470bea051c00385a3001a16a40c8854f0a8a152c1f089b907920e0c106897303ee2ff235bc26d04eb011c2fa819104ea1e7c35b854f0a96154c1f0820d03e21fa23cfc275008e17d40a385ad0b4606443cf854f0a9219b44de81f112e608341f883fd1cf2120c74d479f808e17d40a381910f3e0f8410681f112e51e7e0a389b9008e17d400385a3001a06444e385f70bfa270c4b98251041a082c1ad8319061a23e404d848b0a822b1c4de8191008e17d40a38973041a165407888cb027e034402789b706d6387c6d08c9884eb09d402385f5028e16b400885a3032201cc0f88973041a1e7c1e6854321b6153c2a88549012a0ff4245866d137a0b541868e3503ca1fec10587bb0f6a103c1228f3b10623d044c79079043a328a3cfc1910bea08340a385ad000e168c4dc83e1079e271c2fb89c304a2082c18c830d09161504563866d137a3a0423f86db1cf61464742448b936a23e44e385ad0b52270436a81490d6a360a13ac0470bea001c2d182750916141c0f8920121a20e0c24882771855141e2fa81f707a64802245c275008e17d42d68007001a16a40c883e1104209dc23b85410a9a028404d824f04160c3436a85070922122c2d685a90daa20f46b9879f1b0520f641c8e851dbe3aa2283c5071d6e20e628987a287c3001c00681910aa6028404d831b07c1208613a85a3000e0e0c02381470b5a004433682771d020f3c516847d01ea3a94482854708e509d602385f5028e14bc2d680110b4606441e690db0a9e15442a4866d04ea09dc7528e2b03e236843f4820d00f602541fe8e8108fa3b7c69e88a90f1a24223f4c97f01ea23d235bc277008e17d40a385950b1e16b400885a303221adc2a490db0cda3a9474d81f107d24a4c740820d22551ade13b80470bea051c2cb858f0b5a001c2d1800d0b5206443f4882101360284127820b061a1adc336848f0916465c2a08e950daa3a7c6bb85110f470ba44fe46b784ee168c00685a91d364ab47b287a307923a0475b85171d4a141c23e86b69043051c2d685a30b5215342a3866d24963a6a3f4c277008e17d40a385970b1e16b42d1800d0b521fa4336848f0916465c73c8c2303e20f6c90047e9808e17d400385a3001a16a474d8c2b03e24ab4900838307b63a023d1c5950b1e00342d492930a360f223cfc07303e20f3c85d8a3b14661fa435a90ac8b13026c1f0c24f041509ce70f85cb1cfd01460a385ad0b464df2023c1470a5e16b400880070b4600342d48191008e15342a885470aa619b41c1847307920144307861704a207a4960807b012209cc4de89c107c2162423e8ecb0a1e36322c4cea50eaa36c21f0c0470aa2051c297854d0a8e154c2d685a30cda16a402886170322183c12892c100f6024413989b9113610ec0038383002211cc4de8e35138e19344e285dd129e07040e280cf0eb6202441985db136d09ce13b85a9001a0f242d6801108e60f84283827304da3a92139c50f04e5141e1368d7e87c309b474d42739502297451988b106061b9421d8875101611f41f041c38f761e0c0a74051808e16b42a685a3028e154c3368b33008e15442a385ad0a9a004423985a3000e0e0c0a385530cda26f4028847d26610146767847f1db5011e0a381910386011c13980510a0e1e8c4de8821049a0834105830d0b12150c3cf4821828e01443d189bd002216b42d1804704e619b428389c7038625cc0f787db21b6208478a8c4f08fa412c76d4821937a001c2d1864d138a17847d9848308fe3b3a3edc0070b4600341c180a1186a120c62747a38a0e011c139814700a2271c0e181bf000e00342a485410b120b544b58973014207bc3ed87a3189e4a9c88e47db8b5200349568477061214bc325848b0dca21dc3c793888b1327044e385ad0b5226d436a81490d6a36e2283c04704e6168c2d485890a92150430b896b028e014402382730b5216242a089c1138e16b44da86d502921ad48f485068b13011c139814700a2271c0e185ad0b4616a40c8866d0e0226f42c4824d0fb6082414a83551042183c4dc85dd0bbe27144db82270c9a0dac4c78e3b043e3b72410c1470b5a004486d854307de0322270c4e1057e193442447db828e26f42ca858f1b361e7e1ef86f48b13051c02889bd008e162437ac0f111950a560c8824d052916260a38051038643ec4db8595059e04fc026889b087e00dc4de85a3008e09cc4e383090a5e16a430889730bba07bc0f589c5019e1934802875a8a17064414ac30d041103264e085ad0b5226d436a8ec71aa9014602382730386051c2ca858f0b5a168c2d4819100a2032430786110a92150c6cd83ef049a0824336830d0daa2c6a064c007028e011c13981c30b2e)) (q (ReplayFast.packedGroup 6 0x14677a817c808f081c2d480510a96168c2a480c9028e185c003800d0a9a028495683a3008e064448288f52716376c6028deb0922496a103c26b040e16a4028854b0b46152406481470c2e0e8c023819107be0f8692d8dda87bf03240a385a9001a014495685490746011c0c881f312f60f4c1fe426b80a2081c248826b032216a4028854b0b46152406481470c2e011c10381551aad09ae06481470b52003402892ad0a92011c0c881f312f60f6c1e98de6840f01442a480c9028e001c006854d0142011c0c88aef17f1032602885410192081c1358839002201442a08ecd0b520034956878a84d70044028854101923b342d685a90a961b541d180470322378c1388e1c84cf28243148992840f0044028854101923b341d18047032235340aec2711ab5056e8fe8347098605ea0a3c5a900a2152c2a085ad096103262d4800d00a24ab42a58541008e16b436a80c90b1227f2028c0470b5a004400385a3001a16a40c881470a9e15141c183c908e6014435b8a5d02b625fc0ae86ed07c208320aec1911aa5056e0a3854f0322011c2d18007070600442a985ad0a8a11cc02886b7145a242400681e9010a028424540518b5a00440a3854508e616a4006854f0792168c00383830aa6011c0c886e900a20f84142820d1aa62444519898513fa02145fe8be918a5051e1d18047028e16b42d181910cda05740ad82070fd2099c35b904b0e020832133c3a3002205742d6804702b603d42398519050a162447e420782b6146c0a380110b5a168c33680470b5206440f482071c22185c38090db0d6d081e1d18191028e00440ae85ad0b4619b4023851b02b603d40f9938b1812436c82586b682b70e8c02381910b5a051c2d1866d0a36377c008815d04d614bc533890902b6081c70881f30bfa3024516854321b60fc452e8e0b1c0614342878d86840f056c0f48191028e00442d685a30cda011c28d85a90c2e150c86d83ef14ba382c701850f1ab5056e13383a30322051c0ae85ad0b4619b4023851b121203bc46e8a671bbe09ac6e7852f12fe154470886e50c1621dc3c7815b181205546ad415b921201ec10383df02b6257c171878713e915464bf82670c560e8c0c88147000e05742d685a30cda011c28d890901de23746e78595001a17d410682e11b42412c1ad8c831bde04fc69e80d122f9099e1d18191028e00440ae85ad0b4619b4023851b1212299c6ef826b1b9e14bc530855112fe099c2fa85f7041a3684516807b2096436c1f880951bde382c70188a91dbe1e32133c0470b5a051c2d1866d0a36299c530855112fe06446ef80110746099c1358b171626373c29785a91c221b9430783ef10f2150c86d84011c06297403980c905aa142c7c5822f05161f8a2a8c5a30b5206440f485f90c223842170c19105c1146e02387fb02ba0e8c28d85510f3e15541f880c90802051c41081910b5a168c336904b0d6e299c2cb85a91aa61b3419d82ed06ba0c344bf863d044e29844cf85f9043e383a28dc1471042064402387fb0b5a168c336879f20961adc1d18a670c9e298c2d48543145a20f44fa85890a3609c46ec8dd71a9a212430788150bba06d44af48498322375c6ed83cf1ba520f6003800d0ff61e7c0ae85430142051c4108191008e16b42d1866d20961adc1d18a670c9e298c2d4830d04ea183c2ee878712bd20861d18047032209c46e147fb8746011c2d6801108e614641428589140a194c4fa4589832216223cfc147000e05743fd85ad0b4619b41d180470b5206443cf8543158e1adc5338909145a2fc441087230606193c0c180810362183c53188a906aa0c342ee915b13ea257c01b82b50532267c191823324a11e7e0ae87fb00ca15541e6879f10420fec1d18047032209c46e18dd3214a00d46ea48218ff60e8c0238191041a25fc0f982711bb51e7e1d1865301ea245a2a8ca810ca629720aec5ad028e168c33683a3008e001c0c88551070605746e982711bdd05762d680110a8e11cc2d180070aa20e0c0a3866d008e06443cf86b7145a29741e8815d09171fec604415d8b5200342a385510792011c2d6819102ba122a3fdc3a3008e06441388bfa8f3f16a400685470aa20f242d681470b4619b43c5c3a3008e06441fecdd704e2380a1d1c3a3008e051c2d68011000e168c00685a90322153c2a2854b07060f244e08473137a1adc3748d528747011c0a385ad0022001c2d18191074619b44de83fd0aa2151c1c184730d6d122e9458d5287fb051c1d189bd0b5a168c3368047000e0644245828507fa2b1c28c86b687fb0e8c24582850d5e051c003801111f226f42d685a30cda271c0238191138211cc2aa86b707f60ff47d9820d12e603c4465878b124a050c6178be48f17011c0a38595032245943c589b305560b4c4e2864d09be212c6e782911bbd1e2e02381470b2a064409d813f0232013c4df889b08b601fc601448b828e001c1d189bd0b5a168c3368047032226d42458ac70d6e14642c4d2f10b111ade9148de90906382a2c4c1911bc60b8c6af448b828e26d447c89c7008e16b42d4819113821b540a486b51abd0e8e02381470b5a16a40c885410a9a0e8c4da848b0daa0b8c1728d5e8747051c2a48541138e168c2d483a312d6185a1d1c1470a9a23e42a489b9008e001c006819104ea25cc05085fd010a301213ac007001a) (q (ReplayFast.packedGroup 6 0x146e01c80470d560bcc074851b16e21aa400882c705a600f4629889d114a1a942ed88b510a215dc2bc8b1b1176048c4488fbf0c3e040467581ab19fd214601e889d0b5a00440068191024e22b40828d5f0cfe22ec2b8857f08ea02fc4888fbf035633aa074c35f007200dc073800d05a20b1c169835b06ae03a44668b170afe2392074c35f007200dc0738b8f16362dc412080e90a361aa402385ad002200342d4819105a20b1c1ad8357030a36c42bf8573016a0bb41e584750dae1bec6c18b0f1b6a292453689a71506188c4284db59ace07146a94b0f81de2c3a6d8c00d06be0d5c58b4d8385ee0c0c5024b8f86be00e401b80e7001a0b4416382d306b60d5c5c788cd1b062c5c472c5ad002200342d485790ae602d417683cb08ea239445b8da78dae359a5c7c6a506be00e401b80e70a362dc435482d1058e0b4c0218b8f0bb62fe46d381050202285c2bc892c9b4f16b4008800d15de030c4ca857902e615cc0d58a1708ea24426c1c00d06be0d5c2bf8b16971f16b4008819113be2c6c0938a71020a357c33f8a890ae211d448881c50522339a28dc03700722dc402382cd058e0b4c1af88cb0a36010c44d89b701ce13dc1798b8f0bb6270a5c7c9bb119626cc008835f06ae2c6c09389bf020a089c4c781ab0c4633fa41dc83b02dd2c6e006835f06ae2c6a01ccb71059a0b4c5c780391196146c021889b08a626da5c7c2d10b4636c45c784550bcd2e3e16982cd05a2360c5c782c713662dc41af83571b4d36c616982cd05a2360c5c782c713662dc41af835708a6369e1138d91913626ec006898f018206ac0558b609b07001c02a845300b533ae463803d113100e616982d116e20d7c1ab8227058e360c67585930d5200342d481910d4a1c7c6c8839908a6112c06083c71b4e222469e88bb113200e464e92fb0c5209640358e6b253637326d3c03d11b2361c4634d918b4600342d485e708aa113462980c1078e236446388891b0f02ac97d4d83919a2fe401e8453113933ae45b81ab008600f44ca84531131320e10f899097e7277c887889c97532e545d0826f17152e3e354819117212dc63548047000e064416882cd058e0b4c1af8357129e320c3528d8312b62dc42c98d9123ae089c38f894b12de18a45c78d8717512dc61688d8312b61a943548b7119060b4c4608185059a253c1638951008e004400685a903220aac17985571b4e176c4b38727086636c4093896317e6136c6af81330cfe1dcc3ba896f0f22208c2b8857f0796259448e8ceb0a0a0cac0b54db192ce256c4608951002206442bb857912de048c48e861f0202344467f82911abd369e003819100b62e426c1cb71059a0b444a786a90b460b1c1698d2f1b052dc664182cd05a2253c3548007058e0b4c27684f700b62dc2697c4451a17111c2f34ceb9a5e33ac1378d0a9b0f09bc5e24b7f9126001c02a895b11822544008800d0246247405f810101522d6a5b8c8c1002206440938bf316db2db45b8826f16fd320e3528c829ab7259c449895b001a06444b7861f044e252c06080ab25a63202641c2d105a623046c38d5b12b6164c16389510b460d7c1ab82270e3e252c4b786291b4e179c4aa84551905369e4a5895b001a16a4229844b112603041e380ab193a32441488cca9b23164c4608951002206441ab812712c62fcc6af867f0e3e25ba6c3c6ab059a0b444a782d311820b1c4a886a9008e16b4008819105e61a946c3812712c62fcc6af867f12de15c423a89111b1b0a446c5cd09094e34326c3c6ab0d521a9416882d3058e0b344a78d8312b6011c17988c112a200441af83570af215dc091891d12de04046c389550bb6259c30f8d431a220a4467f4d87806e168c0068399007e179c4498b172069360e02382f30b5a3f347fd88c112a2011c008819105e63f342be857512de048c5f489631af719fc6afcd1519ea09bc6a34d5b889211146aac8931a9f00fc4aa4d4d85260a3c5d14d3d941e114c4524cfd8082234a64cc3cd000e168c00685a9032207a40ca80830bfa027430b8c04990700fc4494c53807a010c4504c338aee1b3237ac8f90dea26f2617c0070b4642aa615c14119a5308e4a5819512e12fe64a8804313992fde2bc84c697e72544082896297e325f41c2898297d32fa44ec810112712fa60818105124d2ce6480890d070a241a59bc0f301de242258dc579162f089c0614b1381723efa587c19112a221dc7fc89dc95df0d7c4b5c357044d244667c8d03094e33f245bc8c10356231a43bc975012223ea425c971012223da424c579107b048c26642db85b615ac17182e50e9305ac3a4870890431c9c12087d88ff715942b58a788fd3194415c86988f3f064413e478f825615323c5c33521ed1e1e2e88e908eb7174465b821d0452266c20a8efe8dcb16b400886e48e034e340c8910d044d1bb64ec838513991b9627884eb08e115561ff83828aa7004409290f9025515462d6801108e215b4239454d9a0615062e58d428a5f07bc922451b807e00f44db85e1129d12c621d853b01961b8c437875a833b3f6c0ce449188860272245c0f501e622f21fec7e912e50fc62d685a303220a0c16590d687bf0044003800d13fa050c49543a38b46112c8bf426b8b4613e416790c0840f0044093819114c6296446e89d5020a49ea0a3c24d1f61032652783851441) (ReplayFast.packedGroup 6 0x13262c985990991401622682f29ff70f8c1794ff98c8216ec94046f38ade15cc061459d8d3e167492085e904aa0772334c6f30cca476c33448118c8217b44084ff3891a47ca247d37300f2123c20e91029fcf01e45ec4fe189120bca7edc09b244e02727ecd2670f113ef62228453017d3ee67d99241089a123a7d5c41d078d0de62e0848d0c860dec1bc8fb288df0e740148397077a127c27f837108ee11ba7d2c07707da0f227c9c19121bd21c62878f3b1eb221c25b3c56d0a512d6e5b38b5b16c605445ae4f8b85ca0aa27b7c44f0c25034e03a80d29ea70d947f34f4183a20692794c5991f553bd62b98ef50a4e14ac03c80bb0a860f1a78ac245041644241044ef58ae643f276dc39708b60ef2767c2f704b245a43ea82ea9d9738d40e286b69caf0cdc8c547898616395a21dc43b0f113b1e391842f22453ade3618fae9d5b15bc22182f29d5701dc5ec4ea589e6415a3cdc5f10f353a861aa835d04493a6e01085c51fc2069413181bf1e722bb423b93589d2f191c23984710a2e12e41794e8580d205a42548fa49d03491c884856f07e6007c7f285bd24fa3e842788ac705e539f613781ef205539ee1238fbd03b939e610f91069cc30b04152835504fd38ee12980e09c6f2074440429f80720a7c3464e1d875e015a709c35d06be09fa701c39d038a3fca6fad1a308e537be06c80be9703148c23946d1868e2e022a3cbab02c6151c3684c358ac630d2589c563162537ae3c8816a9bd3045c0bf4de784aa0b0c17842d9841e0b641044de3855e06ac14e4ddf887e308a1a8c43106a12dee7ec804116f5375e2b580b10c5242126e9c2cf03b920ee5c180b1065e20ea6e0c43321b1106e219862317063dbc20d4db78b82190c84a471b868a1c6a0aec26d02b936d62448db70706425400185a51b6936e6307920d0c2536de244859d0b3e11cc0058db587924c8a1e2c3c3078a167400183829b6313ac179475da3aa4044220434f8eba1d143ba8825069e04ca168c2d105e110e6390862108723f226c8c1830a7e44444164d7b863a2d12397c3a90e5d355e35182f29a9b0d741aa871d0dde18f269ac6a705e534be192816c99fb181c31e4c358ce61c225f7c65d0d592f965f78be503e6355a611c0a7046a03323f4c101056204ca26fc4df0fd12fe60c0843501522ea25d6c45b0ab248da5d4c5690ebd0b4e16984fb02792e3e08b8b818afe05ea5b8c54916db112c1794b6b802e01d4215831901352c6e27d82d30d592c4e33f8708961f10e431743518ac20d42541c68120e111062209382926f24dc6fa81f317fd24de0f881ef18790df61e685fd06d618541be8c3491df191c25f8474916f3544646487786160cdc1784849a20616f490d859b1fc9211e24282f28d530fb47fe41cd8822087c7b4403985a20b3416382d3002216b43548b71007207342b7857d0af615d458b8475108e21dc4668bf90bb6212243bc5ad0d2221dc5f488bf0216238243bc19110ee22dc01e88cb11de35ec47048b7832222ec4568d7b113521de0c88b1310ee07140d58cf5136219fc4d14877832224446728cf71a02212e13789be909316b43488191119a279c4ec89df17d200f444e8b131322188448881c519e1211e0e685910d520b1c01c857b0b5a15d434880110ade11d41698b170afa2dc4023800705a20b34423805500b60eb458985db0926212446689dd13ce27644c889df13aa2fa4310845b1a6921262d6869103222c6c0d5851b131e26c44d18be91af5211e0c888470f662ea454f8b6e908f064446689b317d22db241fc4f70d57111417946a59a160bca0e6c039008e168c16886ab1a5e0bca0e5cc5319fa2222074ce6b04de38a201cc0e900721aa4023800703220b4416682c705a61aac35282f3162e072c0e685db00b61ecc5c889b28f672c3c8508b80839b22dc16982c7059a0b443548b7101d2072c155835b06be0d5c0e647ad848208e44c341cd808e0644113851b10a21ecc0d589a9048210cc42381cd0f5a20fc31985f50dfe082c25248478356263c0c88c23032a0824077884a8f6706444d989df132209045c188470f6607340ca8975041203bc43b41cb81d22dc4354800703220b4416682c705a60aac1af8357109226cc4e88ba900b6176c4ef824103961eb441f8b83044e2642424c8b70072011c35582f30d4a03a45b886a90022001c16882c705a60d7c1ab8a8300b60eb449b8849093a15425afc99b149a188452a4937844e011c1798b5f0b5a004449b857125a22c6a462c011000e00344624b1b808e2c6a49bc00d0186011c2d68011000e16a41e58475092638d4520899f126e02c497d4b5f808e16b400885790afe15cc23a82271637124c71a88dd14d6267c9328a58962f00440918579024d2a0e00880e7172a35345b78173024522de01c80470d560bcc35280e916e21aa4003800d03220b4416682c705a6015445b8b95175226cc6c88d4d1f7e2dac5b748b7950622da587cd4d052e2eb245bcb71058e3efc9b182c716e23efc42882d305a2001c02a80e90d52064416688b7136626440558b6916be09bc5b148b783222e446c8485193a206ac4cd451b916e2332074c03916e2011c16882c705a61aac17980e90a36233446c88890082234c2ed88e715063efc45b8850950700341af835711cb089c06048519f7e33ac31180ab1921)))) (q (q (ReplayFast.packedGroup 6 0x29ac4c681951391137626e84d714b122be51f8a3b0ee221fc43791df1fbe2412455c53b0a7a245a2a1c92f147e25644dc897b03021fec19982b50472209a21bca2d125e150c51f43df87be05240a0893c87af10dc1b58a59115224d45308a6b09ae061c2b290331596220c1eb861924910df6042837c912b1c9c3928a8490c3282c4bc8a13114224b44808a17143e14e42b284d50bf62182447c00d0b5210a48f6822c91171c2c3b88563127121de1a283370d9d21ce5498c8c831315cc0c4486986520cb456f479d8aee2cba004c6e70b76190433280091ff21e7455247e18daa15c43674633886618ca3cec313059a442a394c38508351c1e19a82a4839b316c0e646dd868e030a2a1c4dd157910ee0b3849f17d2042c4664401923623dc5e28906857716542cc8404834315ac839870682bf150c2928593080900267fc8aa50c821b9c2dd8665059a483c7fc8aa5062619042dd86e70cca0b34004825105e20c7c2ed85dd0c161a9c57b800f06ce004c2f685f50c961abc0c9927102be068436a86cf0e5215c48e98869206e4b0c061812b1676455c15d88730802234450389f313d623fc4f784e50e4610bc6c84401880222ac44580f1111d100656484010e4629a448c80f111d910060c3840110de1b7451289af123228f447684d7046a0bec3ce843a88031f8420082fd144921ce8e7856512651f86200895724a62352200c18709ae1f8215dcac9127628c453b8a5b148e22bc50c89fb121e06042b4814109ba3b1a0d0caa50012182c3738ff9062619042dd86650bba49c40af8ac9059a094417885db0c6a1a9c57b836700260d942fa864b0d5e0b5419d83390f120cdc40884ff112a14942ab856d0ade04ac5508877216a068436e886d10e61e443ba82bb127626944ed88af0802238a44ac2d506ce004c1b282cd0b1e4c8c263887702562cec8ab81a10dba21b443987910eea0aec49d89a513b622bc53d88e30ad6100608091cc85770aec50a890301e2235215dc36509ae2a640e68843112a010c15d81328343289454889af12da279453b88ed20ae4992004c6410dce3fe42dd8665059a2a941b183650bda183c00481a103fa49c42f3844b080a150c917833b1021002637385ed0b76183c32086650d4e2bdc1b18365154a3fe41668ad515ae179c1d78009259210142c78543167d002632085bb0dce19942f6860f06ce3fe41668aa50d4e2b5456b85e7075e2adc009800906260d641048401012a366c02a8ab10e261b3c3c48aa095af2a9437385ed0b76183c32086650d4e0d9c00980091ff20b342f0824d1f3610041fc80951b362adc02b8ab121be2a8256ac5ed0c1e2b542f3824d03b92b561b1844b076521a61a288688f9b1f341948de2956f13b455988110d0240da559c5430ada0bca43bc00f018602fc1248876954b3e7c2f685bb0dce184422686410cca2a9457b86a7167e150c1794aa5954a00242f685bb0dce184432086651ff20b342ee8637034a2ac42b890250d9d2ac640892090e263ea254bc4ab052e276254acd650b9a35ba549cc67190a31640a88c869087210c54b8a9301622a520e6cc5f18c231640e68c5c954b17b42dd86e70c2219043328ff9059a2a94408920906760c2c87c4aa58b7619042f685b1008e1b9c3328ff9059a2a9488e4aa79cbe1d6c7844aa58c8217b42dd8f9f0dce184422686650ae234d2551c5430ade3832550c4fb22ae04ac2b982f2953734a4698841318c51c3633f8e370e192a6654d810b020a2a8c5508a9922462a9254dca9b15aa15940818aa715622acc55b87210862364256acad715aa2b6c891c56108621c8c6c8511d8d9e0c2c885d10b04f943e631b82f0a1bf17b4373864121be15c4367830b1f19437e166881106821c3c152504d847a10f4319406183e601822ffcaf70bfe49027a5d04d04bd3b6e7a58f488fe71cfc3f988071db64af286cc5f10a460f0a86bcbc903e631fa620c2e304de41347a44bff97da31046108c3d15d22ffa868c3eb0b7a3f9427883828d8309c434e46bf8d821afa856c64708e93e8e2888fa30401070e0fc82e9038540fe81f8fd2a1573fc483e83ad24863b5c0eb809500ba428616590cc9d6701dc00e81911d66005284dccf90b9233fa842c07501a24aa283cc247067a089a814c1d7075a40a27d3c0290e751ba637386e90811382e0358b309bb302fc98680c09a6f002c0018d1b8b824dea55cce0b04e23762553cab902162a9a679ccf31a3611f469b4cf388fe120c68b4cb799e609c46734af99102207425b412982fa04a23b9c81b0ee51c3633f870c8fc310fc3f04acd870a02a465b4acb8ac63e9a564cacd159214dc29c8aca95932b34564853f15f12b3629a853b0a7a2b32213c365084d415e020804311153f260c387468a9719742a584929baf153c6eb494d84da09dc689491f9d962e4244ac91f112a029c4a64fa78e423f2232fc3170cbd375e30384029aab27244dd8925131e2f161978dd696ff03bc07889bc906704b46aa8b7e904f1c847d3480b8a6a1374412880b1065195e413865697672ecc2418bc48e1b0cb43864e379c6e12ca0cac1950d6d1a7634e8c08980331140f88c00a0731c841939149254118162a786050df9197e166865f04fd40ce1998708a0570f1c290883ea02746442b6801f07ee3c72804c4eb089612fc57b854f05e5) (q (ReplayFast.packedGroup 6 0x181c447419581ea16b434885a9032a0bae97286d6832b06447d780f50cbe16b434886710022001c00686af0d8e065418f8359067a030c175892b1272251c49889251246158c3848629110618641a5891d046640e45938b00869717745c1894085d700e43fd82eb1f6200dc2f085dd11da10048198881110622143fb86190f320d2c4cd8a0f149a10f4937434b8696268c4ca84d708620e821a5c34b17062802200c7fb14f229544d88a27151202c439442eb8ff606040c8865f05d6282452a89c912de26c411980b108024a843c88d2f02822eac48d440195fe172c58142eb830206443909033110a21ec3cc82eb048202c4314834b1902324465189b512a609a40e082650fb109064c7894b094a090411c89a90c1225c21a5c0b10c5234bc1718ca285d727c44dd895b133608cc950419581ea1b1c0c88faf0cbe00e42d686910ce21abc15180ff032a0bac0c087fb069610dc39083332066221443d879902de029411484011aaa0c74178822f094a2f144f892a112b512964c992a1129510de50489c9123625bc19282f7063a0ad421b860923de10d221bca5503022a24410879102de0294058822913610d2e17580f51f5e00e4357834b1412246c18e82f1049a091c21ac98d07af077c4d8434b8ff616b43488039054603fc3388047066640cc44188850c321e640b780a524d2100418e82f11bce08bc12988ed0d3e1bfc2fa862d116a02a452642eb83223ebc07a865f007219c40088007001a1abc4958939128e23c44988925064e158c18e870905e221ec175891d049a091c8cd892085d708bc39083272542061c1a5889104ae25020cac0110b5a1a447d780390546049407f80f50d8e19c4003800d0d5e065417584a50ac610d41eb86710d5e0ccc8198141110a27c43cc8bc502de264c0528228886b1abc33880ff094a158c0ca8011024a3ebc003800d06c20f5e49583270e12220c3a28931001a457487d8037009e247444880bf086a08fc11480cd0156248a175c67101ea1b1c2d686911f5e00e415180ff0d5e06544a38a550d8e28240a083250d5e0bec2d686911f5e00e415180ff14f215940b587930faa0bac3cb86191f5e00e42d683d705e208bc81780470dfe176c2fa863315110f5e0c886eb062e05744e44195832a29e44a38a0914aa289c2b2832502820e1426b816b096e20743ca419587ae12940ca89e9086e24b2252c93913f210de0a08360832b0044003800d09ae06544958931064e0e1457c8708832b135c1b09033028222044f8881d070a12da07acfaf007216b43488671008e00442d486af0d9e1b3419a82a301fe049427d81951d5a03d47ef843707ae16142528a2314ea251452984d7070a2be4819458591e224341eb8b39120240cc26b8af887af160c1eb44a581ea011c2d485ad0d9a3ebc008869100721b3c19a82a3024a13ec0ca8ead0ce21abc0a9853f086e12941ebc5850ac6159c1eb8a16894b3ebc2d485ad0d9e1b343488335002200e4151812509f606540238ead02a610dc29f8309030603d439080ff0ce21abc3a48333206621fc442886f0f321b8c0b782ed10ce0d7405285f50b460644115908b094a179c5e280a703ba01344524749927224c41be892c886f011c7568fc10a420bb4433835d0896011c00385a3001a16a42ed8611044e481c20180c306ea41f482940f5808e16a42d686cd1f5e004434880390d9e0cd4151812509f6065475680ff0ce229e44a38a8f14aa15940c0872305da0c2c18789c9123614fc1be8a270896147c07a8a6b06ea40bc249437d89ae0e14218921d0fbd06562d686910b521b3c19a8b1d03290d863fd83330e9106560ca85a30b523ebc01c85ad0d9e1b34348833510ce185c00882a3024a13ec3388047000e003435783610f12089c05088af11aa23b42b782f3107e10b40c5869f09262b2447f837d086e28321bec007121e0f844de89c711f226dc1be8972921f12944818621130d240e2fd85fd150d0f860c88b3307c123fe535891b01ea2722457c5ad0d2216a436783351f5e00e445782a291db2d7c88986290c462a221ebca4512620f5c52a48afa2d6004409280390d3e45521ebc4d7157906562d48faf007216b43678691066a00441518125032a45ac1eb915490c3331c5e983db1955150e0c892f4832b168c2d48faf007216b43678691066a0044151812509f6011c00381950706125c1ebc5ad205d06562d6902f0d5e3ebc2d485ad0d9e1a4419a8039054603fc366886707ae150c2d186170022049427d8671008e003424988ed05da0d7417a830b061e089c8ae88610bce40ac02785250aae15bc0ca8d551242251448e8c991121218627d80390bc2467c43041958302457427d8047092619c42d1800d0b521abc2f381952056013c19985250ade35546ad82b50f5a209a2a1c0390b5a168c2d48191141a24bc4bd8a3b060e22bc32585e125ea150a1ebc5ad205e0e6400385a3031616a47d780390b5a1b3c348833500220a8c09284fb008e12747d780110b5a1a4401c85a90d9e0cd41518125000e168c1cc818b0d9a219c30b82870ce20034357847111da179c83c88ff06c23ec40508ac9009a240c1eb8a37087a10da481c1911cfe37b476e8e7d186d0f5e1b583d714d60cc44cf48ff83b24572476cb1d11ab011c00685a90c7a42242c988d1878e14920cac19112de) (ReplayFast.packedGroup 6 0x2b63fd82e300de272c5048261054e0ccc81987c901fe154c442873b13261e64056816e834306543fd85ad002216a435781c1064e1b3c0d0812b13ce27648198885110e21ec3cc89cb05b610ec85089b305ee0ccc390818105c6478405290cd05560b3c7df87e3042e09020d0c5a90b5a0c9c36b84ff0d9e070423b819501ea004435782a701fe154c09282c509ea0a945f7831f06aa0d6421e84a305c628244c9821f043a0682251c6d9032237441718c411ce21b9c733820b03e225da21ec7fb030206441b0816b14f226c45048a8d0f2a1e4439284d910562074259845f10321f2c12e82f705721f6434c821504de3742193c0f500220c9c21cc43902550c9e16a81c1032a1fec07a86af054e279c81988850f32079c19391e11ade10960358b1e864f070407a82a7032a276421d90a113660644251806f1e6d0c361328269104d079e3fd82a713ce40cc44287990666340c0b780a5043a079c4c841c1832a060407a801103220a1c195812b064e29e40858d03051210f4186898d084a357c0e089c8884b064467a81f103d62c24357864b094a2a3c18390eb0dbd0c36681800d03220c34433835706b20cdc10489b1035608744b78c63084a3ec2252c19119ea0c4437382ed1a7e0d640f89068887b16b42d481910d9e282412c843d13910c9e23b87fb0b5a16a40c886af2066220441584a51a0633d41b0832705120b6c36789f90db231046a3865d1406136434c44a583220404085828f11c23744850826d137d0c9e3fd9033110a1e6419581911a0633d40b780a5043a07040f3826d131d079e19b8ea105d907060c89394832b03d40c886af1272251c0ca893503ce0a9c493832d0cfe2c4c4408775094a0c9c0e088bf17d2136c15881331a0633d40e2826d123a24941649024838303d44a38195126a079c252832712721abc1538927065a2c4c443867f0e42428449284b7054e249c1568191160e340c67a82690fc608540f581c11246248448e82cf1cad12de49c82a7124e19fc0c8828f094709b46e8432785aa24e435782a7124e0cb458988850cfe1c842b18011166a34545f488bf09ea3a4425484a3064e464c849851f1b023a7427f86c7085a1e145688944894b24e4357894701ea079c1538927065a2c4c443867f032a24d439085ad0022001c00685a903221b3c49584a517d222fc850892505ee0ab412c8b351c5a37843f1822f03d60704490891d0c12374c026894104862242252c011001a001c49582a7124e064468a8259124a10f6331828283cf065449a89470e4224e42b180f50b5a0044003800d0b521abc07f8553025604944918287058a13d419887070d9e1b5c4958bef09fe250c33984d9186a2204443882b103a12cc0f38e2d043e3ac20f3c19108be20643e5825d05720bdc34c8b1904de1f8c10a8dd0832b251c49c80f50b5a00442d4847708e2079c0ca86d7127a116c19382a70873419438343279272004409589270cfe3a9c175ce5f051e34e20f3c947127203d42d680110b521b3c4a281e700721c1c09589270cfe0bac32586530a862492175c4770b5a168c0c882eb204a19b20f3c94508ee24e42d680110b4619944a1864d0ce6079c175878b02550bae75a8e71054e351c147892683cf004409288bf054e2fa46a34195802216b423b84711272251c07a8007001a1abc363892b064e06544a18673186a220441584df124a079c09288bf054e2fa4942847f1a71079e23b83f0832b251c008800d000e1b1c495893901ea064401c81e70cfe065449341e78322197c4928011001a001c363892b0b5a11dc238893901ea079c095892704b2345475384a91d21079e008800d000e1b1c4958191007203d40cac2a7054a154c092835506b2248c58d86e70416077c49040f58b5a0044003800d0d5e19c43488faf01ea06540f38939128e158c3908439126a135417586c712560c9c38488850d4615bc0238ead05e624bc21684490a6a3f2444842eb8b5a16a41754439832a03d47d78047002219742798439215a125a21cc4f30cba011c00385a30ade3ab441f82f303162b3a0f3c19501ea3ebc01c85ad0d22011c2d7801103ce0cf4151812509f610e42b78ead05e610047da8011024a00e432e9154887316b434880f503ce0cf42d486d7086f0c441764401883a08a20f3c19503223ebc07a865f007216b43488671008e0044003800d0b521abc0f38355063a0c4415186d701fe04942b784fb107e0bcc756842d089202f41169193103e10dc47f41e78b5a1a447c681e71f5e03d40ca87fb030200e433880470b5a004400385a3001a16a40c886af0dae15bc41f86a305e63ab421684470892062c05e822d076a464c2a584010d3e1bfc2fa8613049a08240a3807b006e10e4819887f110620243a28619087a14b44cf8c23115110f651b87d7132d10e65448a27147e29ac393880a886f0d8421b89f50282242221bc437157a135426e8a16886f14e429a890488031fec0c0895312de258c4a5895512be259c4ac832509ae14d421c434b837e0a320f3c5ad205e06540068faf01ea0d2c05e81bf007216b434880470b461bfc2008f8d03ce15bc41f85e68803112412b86a305e20bcc19a856f03cd0d2e7d780f5032a0d2c0df80470b4600342d4822d08020f2481585e6880306542d686910b520efc7c686d68697011c223869f0dfe))) (q (ReplayFast.packedGroup 6 0x26fa21ec2a713b227e449c8259137e1d9c4868141086910e615389d913f224e45368195029610d6668829119c10a6e49c80f513f20c940c085a306ae0d7c155803914e60a6c4708435137e0b244b1843d08720be417e898314ea18242f2443d8466089c4d1443989ce1c940c887e310be495c14144358536238401c8a730e4a0d7c1ab893901ea27e419282f7086a0a9c161867112c6089c4d1823310ad10d6131829b11c200e453980f513f202b42d685a313b22fa43468259032a1b0c53a83d78cce46ba14dc03914e603d44fc80ad0b5a168c16282cb13b21a344df8259032a1b0c53a86670c9e344c10bce2b052e3ad20cac9f9127229b40a58d8119a60a5c6b040f5815a1b1453a80f5042e0a6c5f488e107ae00e4165819487af03d405686c514ea085c14d8be911c2192c2a189bf0ca6433452c4217927202b419d86cb14da0d342af86c514ea14cc357821714e600e415189d9065608e44df8303055a068211cc30b0f3d085e07a8939015a0cec3658a6d069a157c3628a750a661abc1eb89d917d20cac15988e10472068417a83030f3e26fa0d0c72303021b8443688790f221f8c0b6822f014a085c0d042398e46060416582cf137e258c18186e110da21e43c887e302da08cc11c80a5134649d44c143d78d8a29d4391833b03020a9c93c82a3058619c43c4822705560b144b189bf13462384181832f046621f4942436197d2455c470429b854e49e43418789032b29cc32789be81eb24e4056833b0d9629b41a686c514ea06541b089d90c9603d414d434d82860bb4187890c85370cac2af85330d5e05ac3c9879510de1f3c370834d20ee0a6a1b0c0ad127206544ec80f503220d8414189be86c306440f3c94d19cd06563658a6d0d8a29d4299833b030216b42d186af054e49e415186830f12089c1558a73137e199c4d1864f06060cbc1b08d0081eb0cac14386cb14da1b1453a8533067606040c886af01ea065414481e71bf626fc181836104de172c67843618e461b846a08879043e1f8c4d1822f044d079e2af8a750a66079c86e89be83cf192c53a8723030216b42d182630606199c370803910da21e43c887e302de08bc10a80a503430bc475089a2832b16b4681868d00721a7c0c88ce51a02150c42540f585224bda056c0f5015a079c0ca8a79054e19f44ec4195832a079c53c833303421fec07a85ad002216a435780ff0aa604ac09289a3058a1c1c36789f905c6077c0b589830f3218244428a710c421c2a17fc9b10ce626aa120ca090ce6280a0f3c1a1015a03d40f382410cf60a9c19382eb007216b400889e705220a4c17f89c90a861984238891085ff06441368ce4848302b407a81e7054e0c9c17581a10b5a16a40c886cf0cbe09044f38a0904b22722120c67b015908c615389d5136603cc46641e7834202b40ca87fb01ea16b400885a903221abc07f8553025604941628707054a1b3c18f835506b20d84373820b03ce0f5c118865f048226d2118c3d70302098c120899312ee08c417f84350ee2209c44282b50f32254c8e68fb1009a227a21ac99304ce18844f8908914010906390818105c605ac3cb87910f321d1430c88850e1610d412089711f62235c02685dd006e265444c89a9209a08ec21f81f3019d10d60ef86290c4225f4844898687af10d450441e783ce10e433983d7141110e650181df13550d8607a80110256049416282a506b20c7c383855301fe068405681950ff606040c88b1b1cc210e41b081dd096e1c843398a03135625a4171843c896f060450489b1151a25bc1718725087b08cc6f592a086c302b407a8011024a2c6c09581911cc210e416282a506aa011c2d485ad0e0e1b3c37f86d703420d8421e84a7094b09b481643618022049409a83610a3d10f60c8826d157110e64e4867313890d862d68011024a4c4423880070b464b449b783a704c30fd40c541a1815a17340d041e7931a19cc4c441a1834202b40ca80f504c2079a193c6730cf2279a175ca8d0cfe27820f3c2a71a12079c21d89e70ce6455c4f04261834202b407a85ad002216a40c88553025604941628707054a1b3c1aa83591baa0bac4d8867313562c6c3738e8b041607c44b841a1815a03d40d082610aa6268c175ce21043e3a32130c2a713b2079e68482971c4107062d68011000e168c0c8812509ea13e409a84fb07e229647d9826b137e19ac48f8962834317340564109808e4b7a056c0f5015a041e9a08e90815b065407a8011034202b4083843905aa00442d684710ff61abc15381e713ce276481988850f3204248f081c10952109472541c1884a397a084c6af054e27640f3810900de42e2083c0110b5a0684238819501ea011c00385a3050e04ac175854d0202042c14788e1020e05440b48e3d192a0e0c7d983cd089613e482182f31caa148420f8580820f06543fd86af01ea02b416a8011050e04ac2a6810b14f240cc442879903220a3c6e88107065606048f0806b0e7244647a38221042e0c3412f40ad81ea00440d08195015a0a1c09581c113f2042c2a641c184b21534080810b11c226fc8ab83f0815b065407a81910d5e02b46ae8d6f038206f410e836119c2154c4d841c18b5216b436b80f5002206842388db31ade13fc0ca87fb0d5e36740e08d2f0f32221481989e7054e154c4d8821f1b7907065048f5506c1) (q (ReplayFast.packedGroup 6 0x340c8906b26de058456780dd07ee3f6a118c047000e003426c84d7122a2884229844b1fb605820b5c0ff085a0044118826b0aca0504192816b0f261e54437881d0966136426b8a8b1442477c9b7864b074e2b3a135c183085a250c4a2872509b214fc91b85611262110c2238449045a24bc4a08891014a17dc040910e8463060c4948a03140a159439284d90a7e48da103c5a30b52110c223860e821b029c62d40f5808216b400880f50256081c118826b09f64c4434682bd0b9e16b427d868d00224c4415e854d000e168c27a8fb30b5a004498880310ba23bcc7608e91021a0a3c77489cd13aa01cc1b5845b1e890af6488834d1c9612a472f426b802203d40958041015a011c2d6800d0b520bcc7e6870f0ae21c4c23a907f06c2030c15e891104d60d3625584ad1c8509ae1358aa6857b011c05682f30e1e2f0a14bc291052e362a118c207002203d40958041015a011c00685a909f20b5c1798fcd0e1e15c4389907f06c2030c118892713a226440588bc325f508c6118810b126232741478293226a09ae2548e4a846324446c6854c840f02b407a834d0082085c008812b046209ac11882bd040e02b407a834d0082085c008812b096e10e4488843b19f112de15e8207015a03d41a68041042e00440958d151a12362c21dc0c9232643b221cc2911a5203248cc89ab043e350a135c6790a9908c602080f5042e004409585ad032208c484984710a3e121c141826b136508c607a88cd057a278415f804109b6249c2b28207139a168c2f485e304aa06fc056834d042e00440958191122208c42c8843913a246644c8871f08520cbc1ab80a503ba05bc01b92590f2910e60c883851a121aec6744231808e0bcc7e68438840f0af405680f5069a010410b80110256011c00386af05ae08c436186cb0ae20bcc26984f10e5e0ec410388cd13c227544f189cb057e0bf429b90d2840f16b42d18665122212dc3d9843b09ba298c1038a670cf207143278d291fda347226ec4b7203e11ec1488d1c8877344c1488d468463010407a8217015a0d34008812b05ae244415e8047000e00342d48191087641fc1e583c909e21cbc1d89199079a08c425b87b30a5a116c53f89a70cf206ac68a84dd19e914b653182070cf2071468a84dd9fde3472118c911032227744ea823108b6098c6768d211a2e380c5bc443b922215346c5829113ba43b421d44b79a720a44686443b9222011c003819113a210e417984f10e5e0ec44ea823108b6098c6768d2d1a42345c5bc83b71c0510e64e88927001a1c4c1b08991018602c41ebc21f18c10d860068360857b02b407a834d0082085c008812b008e16b415e82f30ae211d45e1891086c3089c1148249017d0af62d68011000e0644279872f0d4e11c414182bc869b011c2d6870f1aae1a3216bc01121261b9428f421788762fa445f40f5808202b402380110b460d0407a835f00720b0c16082c5024a0a9c38782f3044e085c37285e8842f16b42d1819122a617a427883b10cd6085c15eccf3137a09ae4a68cb6842f06440e082170d6e38d410f8bb3038a247408188c0842f24d408188dc8383248c08188c681eb02b41a080470022168c15182a5024a1c3c34182f309f2037e09a826b0bd1010605680470b5a004407a812b024a0d0416282a50e1e0104179931103810106056801101ea04ac1a08125058a0a943418a730ce2037c020829b042e3ec214dc5a30bd211448a8421786ba268c49c80070b4600342d48de704a6093453888ad017a260c1d180a7145e184c04e85fb01062f42020c42d001a08a483c8227049202947de8963045e22b450b82bd0ec6138c02085d10b0d037e056801101ea04ac1a081951346037c0ae81a183420f5c64241a1843a3e3a0aec00d096d037e49c80ad002203d40958341024a0b14152819513460cbc3418a7303221abc06f89f90d8a1b2c7ec8a7514da26fc29983030c9e157c1a682b90341037e01b842d14e61c9449c818103220c9417182d703be260c90789bf05720574178822f01be1cc44568745184505764df85ad0b46064418d866702b906561b0822681eb24e405680470b5a03d44fc829b032a1c3c38882a313b21a3410b810111c213ec16982f3087209646ca89be887b35ac2e48d648873003421c8e29087a089c4d18221190a12de06c80bc887b38a400680df06c202f44d18221190910e649c810111c2003421c8227134606ac10e821f12c640546514439801a037c1b089a3017a08741ebc21f19450d8606f8007001a08a41238fbd00b1085e14d80ad032a1c4415189d9127203d44fc83250322085c6738cf71a22087c4d182270532091c124824b1306258c4568a7103e207b41578d4a842f065414d80ad0e220a8c4ec80f513f224e412c89bf042e05043b3890c842f03d44fc8195053602b438882a313b209644df8cd119ba087c38089a2832b03d44fc82a713b20654539821706c20b8c21a4361832a29cc10b8d150b9e33da10bc2a706c1065615389d9053603d44fc8939015a0f5c10b86c314da06540a58756842f1a4c15389d913f216b42d18a75087226fc33382590c9e085a21cca7512720a9c4ec810111c21a4c4fc85ad0b4642843b38a590cca243432681410eae35fa1ebc29b01ea27e449c80ad08721b0c21e83d70ece30ac48643d794ea1a4c2d685a307ae) (ReplayFast.packedGroup 6 0x34c00684ad818246ca181c0cf048608d44d4429f832223d459c893681a7001c2d185a9044e08a414c824701a618441d0415d844a01041a385990b2616b4006844708aa09ac06091c90c760a7c181868d0252057409f4303801a1154223834704d603042c986831bd20c0a14fc5ad053d0e860c889631292256c09e895486071154003845100ae0a2e7d8829a84d7092c11342258082164c961419597fa2f420b5c191115a225c45288a1027b0e1449b410d86423b3a07ac28b246902b60e2875c80a723f447c88fb1672096474840418b4602b402080f520ee05ac09e803900a60a9c2a6821705a600dc0ae83af0bce01340ca8345233204320cac239060504360068191048e07746f7822480a704f401c816b01ea010405687110d06014c0ca826b07420434255c247044d04362248445088610b400880070b4600342d486af047208b490586c30d96183c0868941125e251449585f71a1e0b8c66d410d896e043425584ad132512ae2b2818118b6029c4ca8997135a135c17e84aa821b280408689a8896f15940c088a3114222e444f84d705fa22d4255c53b0e4e17dc88886e287430d8411c83a11262266c5268727046e12ac45284ad814e0f5e1eb8c58895727444cd83290302064406282531a7a077417884d7006e013417a88d90fd20ac47e543a186c208e42168191095610e4229825303ba0bc401b804d05ea12b40588991132a231c26b83a10ef61fa2256c9271246250445f8329046e188c0c282b11eed10e621c892301562242255c00d0b52317462c8c61070a104410f8c5f132a0cbe22583c684d703d40b5813d015a1c443418053032a001c135832f25cd10e605880a911310cbe0b5813d01ea02b434180530e2206542d191ba84d7168c16991bb001a16a41468fbd088a112c11483c7065e10e4255826b007a33ac4528623116909ae5b78b7504d62dda255c51b1086316221cc19119fe33c40e28b7c865f08a448e889312ce256c4a58623015231820cac00d0b52111c226845508a20d841e3815d05a617740ca81cb16de2dd45bb8b7d04d710444284195906623020aec455000e4072029c0ad027a1a0c388816b01ea010410b82d3006e06540ae826b00a601342ee83038606248c496889112820cbc4988623070a02ac659432f846a10b40088007001a16a43578443045a24bc90586c30d962514495853b0bee0bf437188750e8a18640668221161d0c0e216800d0b5206042b2810b1322277c4e6889d0e4e135c0538ddf0eb21d14406882506062744221822d139e482c29d86c313c50c0e311835084d7057401b842d000e0cbc118826b021626444ef830300b2273422484d713a20e847f58b828607114c222889d13a2029c311875c84d700342d48927124606ac1468453088a112c4488931078e361a118c00708aa114402c413d82d603d405685ad046209ac181816b20ee03d42cc8041054e085c14d82cf027a00dc029804d0872042c4e6889d0876111c56689d08877168c2f144398872168c4938943125a0acc2f1842d088e24c41a6c3850ff109ae0b580f50b2609ac056432f92a2042c48e426b84720d14135430382d641dc2a6816b01ea02b42d682318e2208c2135c5ad0e3e089c93c868c8473003405e8449018508c634682a305860a6a0b5d07701ea16642168041015a011c2d680110b4616a435780ff025604941a082c5054a1a0c0b5847504d61b5411882390e46199c181893d14fe27040c0856509b2458c42e87470a6e125c52e43038b3210b42998303069a136426a832e869b060429985590e46011c4118bad10560cbc8b1849713790cbe023849714c50c0e4a1892509b20c0c8b1864f209d09ae1a085a30d5e1b148bc83a3001a16a4905842d000e0d84061834d08aa1144304809d04d624f45248a1b116228cc4c283850152020c5e7426b801a030c135832f128624bc496893111221c94298818706f90cbe21c832f0e4a280c064814b16210d36135800d0b52482c216843b08a60d3426c8a7f1286280c4d58a4f14722a140a583b70c4636921a6c895069a0034061832f125e24c44a0889112460edc31180ab197d10ee44a800d018609ac21c834d065e24bc49689311282248c29883b70c462d0c1be432f83020cbc4f88a2902960c94298911e865f06041978993132e052c28a443989b2135c510432f83020cbc058875f155a14142818cba869b24f45248a7d1076269a118c599085a16b42d185a90daa2a0454582390ab21c9426c86670462110c2268361087508c64a28181008e28ec2988bad092e299a0b5c0ad002204ac1a08125058a0a9434180ff20ee03d402086c302d608c421c834d0b32164c2168fc108861134227836104d6225421d84ab126a224429b81870e9112ae0c084b7095629842568a4c896f284c4ca8a0f114214dc1978bf889570604255899f133612b629b837c89570604197883b1482229429b80a70ebd10ee4a28a53150e20ec4d644398b46164c023800d0b5214948bc83c6874f11142f1434d89b21354531426b8aca158449842318b26011c2928599008e001c00685a9092a49f41f183c682d702b436586c3002204ac1a08125058a0a9434180ff20ee03d402086af08b2464c8b5816b046209ac47889170302159448a8725085a12cc40d87df0a760e8c482426b8022011c2d680070b46)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x10402c80d3007216642d681910d5e07fc34886ad0a7e12ac1068559095a12c42af8585980e07c4626455f8322083425684b1126e16b4348842d0a6e23b4222855f0b0a2a2453888b5143e28dc4ef886912261c842b1818709ae2c4c29e90028b0b17ec51f8621132d157e6288c15184e0a446414537801a16a40c882290a7202941e38c01082222945268a290bf6443a258c5ad0d2226344c1898712ea19fc62a85370c3e14e44be44ad895a12c44bd4559808e16b42d481650dd60c3c36744ab8b26001c2d1800d0322027404d831904160d64126824502fa179c22280c083ff034c01c8041000e168c19f82a3022e07fc255844500ae152e0a385e68a7f168c2d492ea8957010419f81ff0532164c00683a7818205f20aec56702b907fe0698041067e01642c980470b5e16b400885a3001a16a430981ff078e0e9c060822706ba3e3436786d70dfe19747da43a780820cfc46441ff800e01040698039067e0a8c08b844500ae168c2d48613054a016402385ad032240bc2f381dd06ba4b2a069c059008216b434480d3065e0bac0ff83a70a7e12ac476453f888a10ea29cc0bb045114de4c689870c4225c21d3c5a309560e9c19344ab844a4542193c00d01820c9a197c33f21ed0c9e00685a919963bfc736821d1346266c1c28413132a0cbc78842eb864e0bac539417f83223ac470b8eff04da3cba069c5a301a616b402c86890082004400391510956049c70e85930322089429b817f06ae0d640ee4327864e29e433a89d889570cfc9624225868612aa0aed14d0e090166020822502ba016434191b322a2168c83c80d30a6f168c00683a7018104f60c888e111a604f4461453597e225e2299c8f512e603bc46144b1895a12c447a4505997a32a41e88bd083ff168c069c4530bc501661128041068e16642c985ad00221a3401c91b31dc6016406c813e80b301041a385930022003406986c30d8a07fc77191b30b5a11d40c882250d1a197c01c815d0b32001c35785050a660a6418d80c105e211141268059027d14ce2d4800d241614b428a8443120e229452689f113a229244dd818304761c9c0a4810c8a5b261c4ba88f512ee225c4b989850e4e090c190818302923b3a28ac5a30b52184c0068007013206445f284ad180214542878c4703e2300a28aca3313fa29f42fd8dfe8a0b01041a385930022003477191b30b5a089434680390b32001c20780c1044e091c973813e895b12b403f8504895b2234041890483ff01040ff91b286ff227412c889e860f08b452689df1402270c12c8c9c83ff089402080d30b5a1a3401c8347063a0bc40239295060e07fc34f86fe860f036c00685ad0d1a16642c98007013a366c34f837e81a701041a380d323660c1c02384ad01aa0582256c047000e0034256809d02c112b6023800d08860304113837d86ba058a183c04722e1034e0ae80070b4600340c880d3037e0df42568307041a46ec04d430782ba034c0df85a3060e11142f345058962228a1a5c191182a30140e28b54860f001c357804102ba034c256800d01420df42d48191078e0d2c22985350a0a223447a8907122e24dc04183071802104c29645058b5200341e38535000e02840c884b10a6e16a400683c70a6a12c400380a10322141449b85fd0b923132282c5a9001a0f1c29a800701421abc44b898712fa14142fb86cb188a13561db8984896337f40428896869705741a580d2895b06fc2d1812886fb06fc2d185a90c1e04a622585e681a716b4112868d0072057402083470b4616a41be80d30c1e1844225918b0519034e006837d0d9616b4112868d02ba01041a386af0252110c225844f01a612b2184c24d051904a600885ad08ea00e42168007001a064413a80a102520c244518a37145e28ec4828a3324021c9c2fc8dfd0ab224dc62384a11b210c2601c8007001a028409485a9241600442d684750a2a135411680a501760c2447a89170476240c041830709610c266fe8533130e262c12185f7061212c2299c23b12060c146268c150962087c4d644d58072001c00680a1025216a4905819108ae17844ad88f3129225941db8dfd180104a61a3859308a6112426a83a1239204a40268e3a8a2b064445a88b9111a22c444b85f7010a30048b3850f188d0df62d682250d1a05740208347008e001c2d1800d0b521abc36a837d08a61114225902b0c1e026c29a8505112612ac28a45058b52168c3078191041a141447a8907126e240c04185328a0b16a42d1860f032208346fe85050a6f262c5298937120614ca282c5a90b46183c28280a5236514d62d485a30c1e0644003800d013608344518a37145228ec48292010bf237f449b853398021044626437d82ba0104003800d0d5e0df42218449040e026c8d980a5017614cc4f6899703be4802299c191000e003404d820d0a2a14cc47a8abf122e020c2964533832208346fe8505131628144818dff17c914160c8820d1bfa22ac184852d130e25dc28285f71bfd14b611d8903096114560c8820d1132227c0ef88968a0b261c47a8dfd0f1912de44b803f11850df62d682250d1a00e40ae867100820d1c2c985a30b5212dc227860f09aa472409480ff09ba259c4b1895912b6255447987270ac222ac0c1837c89bb0644129804d03b913560c880db01b203547d8820d074112de020834702ba) (ReplayFast.packedGroup 6 0x440bf868d171e46cc33880ff09a6001c2d184f10abe0cbc01b805715b2076409980b702c2178c17887790c7a353442e85f50d3610da197c5a321810b86020815d068e16b409b83a700b2011c179805301be00440bf868d171e19c407f84d305c20cbc278836d138a232c4db82bf183e010e01b8043007e253c44d82531f610db602c8047074e0bcc2788041068e16b4357813700a6037c008817f0d1a2e3c8d9867101fe134c2d1819104fa0a0c9c682f5062a0c5c32585e9000e168c7d885e3006e015c31e80b70bea10dc34a836d10aa23ac43786de886f29cc5278a21122a448c545436d8d2a0afc5ed432f8cc626f2170c04102ba0d1c2d68137074e016402382f300a6037c008817f0d1a2e3c23b866309fa232c170804703220ec40ee8b7f06ba058c47c42e1826e004402083a700b2011c179805301be05740bf8663068e16b43468b8f09fa168c335915322a209ac30c417f868e13ec3418ee282bb010409b83a700b2011c17980530962037e00885a32132037a029c04100b2011c1d382f306da16a42d686d10d9e05ec1aa8359067e1b5c0088053232613fc2519223154605fc0ae869102c6001c006819101360824256858482ff1b442d68691008e001c0068191065e0bac27b84f30cbe058c7ed8209095a0b820aec01100a6464c2d485ad00821b441d3836d0dae13fc0bd833f0d221b3c02c804705e6057421b8bab02fd128e36885ad02f60cfc348834306b205e402382f3001a16a46ec83c71af633f4476815d02fe10de21b8dbc82ff0644175865f02fd10de7368eff1a863c5c1718f5482ff16b4348832f086e0baa0aeceb11a223a8c54b8e2880a7010436885ad074e05ec19f86910b520db436b834306b20d543678059008e0bcc26981370b5e0044003800d032214942108fb50dca121c242847709e609fc37f816305d605740bf80530c12181c05085670c52128c6f08eb51d3a30b468c8e828947194c251462993a2264431489e68ca70554329456799c236043ab85668cc716b42d18191050609f4375866485c3001c02b800d01320b843314699917a230c03f88888cc7198c5f1812f16b1198e47088cd0cc60af233ec187030a222233dc00d049e0914060456793c227444f388fb12ea273c3928567085e4482331c2970ca72f8c1478c2c89631a8c7d740df824e456427d80de886f13cc170c48b05c10cbe33884fb065e0baa1d3c0410b5a16a42b9857f09621b3419c843685af39b43ad8f10826f0b5c1ad835700b2010402390e109620bcc09b817a864f072c4498d4f11810b5e01c85a300820d5c008835b21c212c477182c30bd200e4193804106ae00441ad90e109623b8c16085fd0586016402382f306be0b5c2788163074e089c245861889c3271446589c7137a138447c464d91ba257c01e88a88c77122c37a463383223abc1368e148c5b064476583b1172118662788191129e263c4de8ecb1c6a087c1d88bb28bfb16b42d186e70ccd157e2d185e8896316b42d485730afe1b5a245c48b166e2372193c059064e00e41af863d22a10e9e01c9152864f0d6c02083570b5a16a419385730afe0e8617686d6864f010400882c306ae3b8a170c9bf13660a5c15e429f83e220a20aec5ad0d1a0bac476817e818f1b0434e827717f5016602080110b26031c170805906ae0d6c01c829b1bce3b8a02cc0c708aa001c22882e100ae18ec0ae844d0b46062c2d4800d088e0f1c02c81911f620a7c1938609013a04f42ac83a118a612b41a58b53169e2d445a58b4916ae07c41e786d2853f031c31d8455000e114417080571f62057422685a3031616a40068447078e01642cc8593008e16bc2d68011053e1b3424e8fb4853f1154003845100ae11342d1818b088e011c00681910c121bfc859809d063a04f41d0829f18a603c45678b9113790b86063863b02ba115422385930082011c00682e1064e1bfc1aa8227074d0c9e0638455088e0164069804085c3031c223845500b2010406984b1018e18ec0ae8455089a01640208007001a182437582e1013a1562170c44d08aa0b842568007001a027422385ad05e20cfc1a186910abe177417583270b0b172c60d455f8b3208c409f44b180720b3c14d43f986b60d5c2d685a92251057631a80c681a716b42d486cf06720572063c593008200442d1819101a600e406384530bce137412981dd01b2014209ec13d11b107fe25583fc82bb16b400685a90d9e1b340c490e101820d7411340c78082016406980390b3210b42d685a3001a16a40c886af03fe110c22584b107f216142fe86110cbe1b9c37786ad0ce21a442f3833f0546045c11282f11c0a23b4060822f0abe031c45d88b502ba2292063c0c71672186403f8c28818f2eec61f80c7196518660c88f2f167201fc360455f8abe225a2fec5ad0b521834367833910cd12c60ff844b00b2034c01c80070b46003425885850132161c2fbc5e70b5a16a48c5824d0d9e0c6c178458783220d5478645858896110c2c98041008e00342c280c102fa0d540b145858082168c2c244b183fe112c02085a30962161611285e68963010402c81ff0886112c2588191041a05ac2c98047001a03042af807f053e05941aa817c8abf23b44c68983130e25f44bc89710ac6090c5f880ab1b8112c60c8820d051a08944768c3f0a6a12ae0c8858483ff)) (q (ReplayFast.packedGroup 6 0x64433282828087064402181ff0505092e231914709260f8c0c541ff80860164003805703fe168c0c8824b0cbe17a2125c0410af2010c9c28059000e015c0ff85ad0b4600342d486cf0daa0d1c146923b0cca46148a3823f888e11341e3415f800e08fa029c5a30322057a021c0530086001c02c823f80ae08ee2d181910876057e01c934c80a7001c02c80410af2011c2d685a3001a16a431d84e905e6111c22683c70316207c8a3849d00a6199c37590e10dae1b448d984c309a20302029c0410b5200342bc804709d20bcc2268447078e451c2d6865d0daa1b3419c923a808701640208579008e168c006835902fa010c12a824b0182111c17984ed0bd1010e1ae90e1008215e41ac817b06be014c0f48059008e16b42d48043087648ec36786ff0cba18ea021c0410b4616a406486110c26010c0038041008e16b42d185a91f66072c2768a8320e20bcc36b84c307ca057a0e5c00700ae01fe2d1911480a701642d1805300fe093412885e682ff011c1798443040e10ec29f817e80a7014c02c800700ae23d429981ff0b46064414180f1200e25fa064c041008e168c2d486e700123e7c30884e9200901fe02c800700ae01042bc85af0b5a16a40c8820d01920b64285835506b61bbc0ee86cf00fe03d6541855e80ff010491d85fc80a7016400380570cfa014c02085790b5e16b40c886af119a234c44488bd00fe230c10685f50192232c156830101ea0b64285835b0dde233c0ee88eb06422304391882d047e43aa07ac22f049a091412888c10a362dec47340c983220c4c9c6820880ff234c444843f117a001c02b867d00fe03d40ff88c103960abc06441ff83220b249c681dc81eb222445e807f047607a4469843f000e015c33e88cb01ea072c46081ff1f620d5c1ad803902fa438447480a5119e1c94065874524d907fe1ae824721c223120bfc039000e015c2d1817f0c12152a0bfc00700ae06444bc8973096e2e42064cafb019103d60c880f504da2d2209bc191171607bc5a540f583222e340f78b4c819f0a3c1488c1e81930c1411d807f019e2d2c07a8b4c8087010c9714059869a016415f80410af2011c27582f308a207fc0bf80c90b5200347db844b078e014c2d681910d5e04dc87086d50dae46cc060920d0a5a145426192c2826f15e402384eb05e60d741ad813705150d3615f834b808e058202cc2bf03fe05fc02080c90232011c2d685a300b21b0c3338161008e18ec069c4631f75016615f81ff02fe01042bc804709d60bcc22584511f6e014c2d685a30b521a2c06986c70696184c02c835906ba46dc335846317ed0d2e02380411f6e15e427582f301a60afc0ff85af0b5a0c6c16c824d05350afe02085a9001a011c2bc84eb05e6112c22880070b46026c15f8bab0c1d0bf611b824311310afe003800d008215e402384eb05e6112c04e809b06323edc0c882be83ff03242d4800d008e01047db857909d60bcc22583c708a2001c0c881ff0136027418c82b9057f161c105867b02f90ae601c80410af2011c2d685a90a7e4b248388a830672130c5f541ff808216a400680471f6e15e427582f3089611442d785ad0b4606440ff860f0c2636e437782d901820d640be41ff82fe01040238fb70af213ac179844b08a2064410682b906ba0afc06986ff0ab2197425681ff11da0b8429b893685c325f44c3861f131907fe0c8820d03fd0afe15c8359008215e491d42b9808215e402c82b7868e48ea02cc191041a01042bc804709d60bcc22584511f6e003402c80d3018223b41309051095909860c8820d17a612ac9ae8c1682ff010400680471f6e05fc38080c082ff01042bc8191221a05f20aec5cb18290326020857901920d640bd413789d60ebc179412181062ff41a540dfa2f60102064c0410af2011c7db800d00b203040bc40598686089a029c0410af2011c0068121231a0cfc93c80531f6e13ac179845311c9014e0208121054e0cfc15182c30d0a157a021c047000e168c56782610dfd010602c8047074e0bcc2698137008216b400881910d5e014c07f80df0ce2057422c9193212611c498886e5090e121427982830d123adc21086cb02fe010c53989c50192076625282b71d1d010e0c88283008e010c53a89bf13f2458c17e864f10aa21bc36f86e10bea14ec2018a2e80870afc0c8828303b20ae44db80431e5e04cc3b984b4857306443278a2314a60e1425282b784ee37520ecd28510a6215440d886f096a12cc79785830ac2360c3708a5282ff064414188e111d2232c46988eb11b2193c1c284a51d1d0576020815d068e16b409b83a700b2011c179805301be00440bf868d171e46cc33884d30b460b840ec88e111d20ae415b911511a6001c01b8057016e2364218834c856f23a413180a5008e16b42d184f111ba19ac26f865110b618cc3a282b720f2177c46388e70c46236405b888908823e4401b807b028e058434c42b789e2237413185a30b5a19ac1b688c083b301041a385ad0d5e04dc1d38059008e0bcc02980df002205fc3468b8f03b213f41d8813700b2011c1d382f300a61abc02080df236600440bf83470b5a1a345c781d909fa0adc13185a30cd600342d481911722122c079816302c22eac187864d01261b5405b88d086db454c31642b7808e0ec47d8835d02c6122a0ecc2b7068e16b402382f301be) (q (ReplayFast.packedGroup 6 0x17d42ba82f3088610b432f840f01ae01ec2d685a905be395c11484010dae029427f828b17e60a642e88dc905de370a14cc1911be20bbc6ea426585b2010412a86090b46011c0568fb70bc6064418d85e7049a082c37390b100722a0c06b92c9063e001c0a380370bea00342ba82f30886026c216865f0d2606fc36c807b03d2010c17b829906020b7c72b8229014a0a2c5f9826504b209a41bf8d4b14010b7e4d48899132e0bf416f901106050c060068213044202f410f8c9285ef011c2d685a905ee4b7c36b42f7808e01042ba82f3081e010c27f86c70692084c20082f70ba23a1c039886285ef388c0cc807322720ef216cc04104aa18242d18047015a3edc2f181910636179c126820b0dce42c401c8a83000e17d406b800d0aea0bcc221809b2592197c207807b008616b42d482d9014a08e420e828b17e6084c72b86d709fe0bdc07483010ba23a32180c26f04b23da478742f7832238046ee82ef84b23da216cc043008e08a496f8348853309bc781903c815b095418d86090086011c0068191017e08a4086829911da32046488ca305b2161c105903b06be093491f82a519960a4444e89df015a254216cc043001a02fc114810d04aa182414c88ed1946064464080d700f617d43738cc904de0a0c145429984aa182402080470b4615dc179829908ae178c306858724750a6600680470b52010412a86c322ee15dc17986c5008602fc114810d0636182406b807b075e112c16c835723860a6216cc0410aee051c8a88a83247614fc2c34299875e0e640c8835f0072082c14d85f515820c1c8878298856b4ae46484299913634f41bf8c9c84ab035c0238007001a064406d82f304aa113497f809b063218d41054255808e036c17980d70082168c12a8587053206241d18039247617da14cc0d701b609542c38041000e00340c8809b0632082c12682952476454214ac5ad0b523f7c36742558b4616a46cd860e831301042758188845f110c21442079e3a101206dc0410b5a16a42b68c3281af036c06b8191041a18340c482070b464dd2103c191041a035c306860b008216b42d185a9052a09343f086cf04120d5402c41b184aa10ea0c4c041008e16b42d4844b232230cc17940db8322083406b860b01b6010206bc191041a010402385ad0b52035c30482510362142c960835506261f8436a8299031211541799185038b13bc31d41898b5216b436786d50fc2010c00680bd03120f1c10384288313010402385250e3e011c25c817f8c6a0bca06bc191041a01042d785ad0b4616a4307831b05b20d6406b856d0aee0e82086c43912622294053899a81af010402380d705e6036e27684eb0875035e0c8820d0a7e16b42d785a90b46183c18d82d91c2609341178359008636e400680db017a17d40f48041008e10b42cc886702ca035c0c481c504760bbc0868891113222d444d8181064a088439382f6821b010c21c85f5030e043419280a711ee263c4d48301056a352a086c0430082011c3578941124a24c43938fb702fe0434762892685df0c140c382ef1282248c492872704420c8c17bc2b505ee3dd431743059122050444642ef82823c8211dc929113e029c4c941c5832208342d485a30c1e0c6c023816506b2219c06d8db9047607145e48c7905c623f444f808113d907160c88e13049a0d7c02385a305de071414d85e719222a0c7db88ec85df2d8c5b482e305dd08ee0c88c6716ba07146324189923a224c4a5895912ce253c4a988f3014e0bdc0a0853d01021e3206bc00725cd010e02180d7008208ec18281890b52003400380470af2038c22783c7032245ec0be914702320d541ab8161057309f431d418981ae08ec0c48043008215e40238007001a0c24179844f057202840be91b306aa151a15cc5a9001a0c1402180410af2011c18482f3089e0f1c229845501ae45ec0be8587057210ea19cc2830c750c2602084eb09da166418280d7047606242bc80470b5a168c00685a922f605f48d984bb06b21b3c29283c719fa178a182c0d7008601042bc82bf889210a2071c2f309de038a15bc0390bc5038e07280e304a6475a11dc0d7008215e42d685a902fa46cc19c86d683ff0a3c67989bd04b227d207ac1630c7501fe1ad807e81bf07fc31d40db83220c6c90140d781ae01042bc80db068e03d206bc04101b613ac2d184ed0bc6010c06f80d701a2010406d84ef0b3213a40c8863d00120a0c1a5863a81bf010c02080db09d6001c2d1859909da003421d825722b617a419783f91756182467e80a081b7010c0208579008e0bcc229845501b6036411d4059a476178a021c2b7008215e4023804309de0bcc08c80590b4600342f1829b088e089406080de856f0104021811922ad0a2e44d910f1385010e02085790b5a16a40c88043056e197c9c2828a856f0164003805700860abe2d18f612229057e5e58bcd05222f5a07ac17b097a1c7a021c0431756010c02c80410af216b42d185a901ea057c333810905170adc367424b89d2092a0afc04109d2011c2d680070b4616a40b092df093a1b54809818a81eb001c02b8041008e16b42d185a9032219b40b192df06ba0d6c36781dd01e9010e02c800700ae01042bc80470b4600340c88043013602640af82510c16113410582f306b613b40a385e882bf0c240af42558072152a0ffc5ad0b46) (ReplayFast.packedGroup 6 0x184c3ed89b917fa0ff2063c191018d057e1a580470082014c07a8575015a010c0c8815f05e613a4277833882bf168c2d481910892111c11c84ad0c26098410389711352265c2fd83e102bd081e110821f179507160c8824712d607720cac21d1b9905b649080a7112d051e0418194821315d421040f5808e04240b081090082014c2ba804708860bcc27784ed1f6e001c2d1809300ae4454021800d06ae0d7c8f580f4821301040298575008e110c17984ef09d2064419c40f5808215d41174053815a010c02080470b5a168c00685a90322014c1148361017e0d541ab8337068a21dc13f80df0dae1bfc07a918502c6011c0e282f281eb11547b7409f843e32aa02cc19104aa3202029c00d0086030c02080470b46027c06f805300b204341458455206a095c59d80e105e618f488484e909da06c42f481db0cc6051c12c8929132602c44f84059801a010c06180ad0322016463c81a112e207c40f78ca1179a44240d84059813e003402180c3015a093c02c80f512e2248c4cd89910ad20cac0c082f903220b8c6338c6515fa05b414481eb06a503d6171821f18cd01664c9862713e1014e04f800d0086030c056805300b203d40848207049f31c464882e31326052e0db89ca8213003402180c3015a168c2d4819118f2328c0d08c69021225c4491814b03e2269c65086c30c21081e084820712fa077c4cd4207840e261c0ef89a8840f0644311899104b2057e141898e821328044c9862313e103d62d688ed0d1631c46518c91249a332a02cc00d0086030c02085ad0b520644349803915061b3c47686d918e2328c6408cc905c60ad2029c09f01be010c02080470b460434070805300b200e454183490bce094c1784059808e010404f80df00860434070843a80a7011c020809f01be010c08680e10b5a168c2d4835500a60c5c02c86ce80a70d6c1ae80470082027c06f8043021a03842d68011000e168c2d4843b09da2a0c02982f30d9e1b5c2f3824b063a0134091827481c313ac22982f281bf01042d685a90ada3f7204fc00d0086030c0568041000e168c2d480df01ea027c07088ed0c260cec91d82ed06ba0c3c0508109202e178a084c007001a02840618191021a12b45e68bd517922f445748bc681c3003406180070212028459d810d095a495204fc0f501be038402180ad0082164c2c8857701b623b4314831105da0d5c1ac815f0bb61ab42ee84c522ae003406181b1008e001c103805b216a0a3c0b1809f095a0c9c5a3415f91da18a402385ad0d164b7c0af4207840e08842e48923118e040467c4207801a030c97d800d0186266c49888d902020f5a0afc00d0186001c0508b3b021a12b40af40f581be010402380f50aee036c47683110c0e1bfa07ac0df0082011c10382f309d213bc12782ed06ae150c07a424f86160c3c31d4207889a23b419d923b0745038602180410b5a004400685a917b20f1c1e586cb031223b42268ab281bf003402180c3008216b400885a90322038406f8bd907961b2c0c48ab3089e0f940868cc718e2328c6408ae91991062627684ef0d1620f206fc0e1079a062400680430186010402380070b464adc086844f049e036c179820709d213bc04984ed01bd093e00680c303624adc0c882b706220bb41ab8543049e051a15bcdcd0ba237da127c26f1dfa463c7874147931e26ec058892481c306240068043018602b402380070b4616a4070824f0dfe184c08480a11676051a15acf4904de195c3e1424f801a010c06181890b520f1c07082ed06ae150c19d85a3015a010402385ad0c2e1b348a392df000e168c008800d014209d41308123095a137459d85e681c302b402180410022001c2d1800d0b520d741ad831106160c3c30b80a104c212b40728b3b01c2093c13a8123009a179a13ad00f0c75093e2cc85a3000e062c023849c831302b4021827506ba0c441878189049d09d60208043015a0bb41ab83590a8613ac00680c3093e011c2d48163049e0f3422591911fd20bcc8bb855104ea0434073804f0c7509d66388cbf2086330a127c00d0186001c0509017028f04342568bd281af0a3c21240ad8086010402385ad001a16a40c880d7015a093c04a8091028e3edc275845305e615b42bb80db0dae182418d827505da3e3429f8357066e3e5c06188ed01ce013c31d80110246003406185a9078e011c7dd88ef03620b5c15a828b05220a4c67f428b924e27440588990828f035c056814701ba001c04a85a30316024402080470b5a16a40c8828b0bce178c02684ed05e615b42bb80db0dae197c13a86e7093a18ea145c0d7015a051c06e80910082011c30480db05e613a427684ef01bd06c664e81a11335051e0d882b7028e0a2c1ab826a856f035c05681b10452035402080470b46179c2f4860909da036c17941b1815a06c406b80ad0122010c02080470b46003411c80c30aea0bcc27685e909de13a4560863a853303c446341b18b4640d40d8428b8b460adc0a3426584ca0a2c14c839d043e321a14cc21f19110a2e50f8623141d02b606b8041008e001c2d1800d015a13b427784eb00ae17a42f181471efa0d6c0b1809a84cb087c5b040ad808600340c882d904ca02b41098221017a095610f8c76815b099402082550c12168c02380ad1f6e178c0c8831b0bce093410586e7216200e45418147006e)))) (q (q (ReplayFast.packedGroup 6 0x32040f88cc681a701fc0638053015a010c02385a305e6032409485a3001a034c7de85e681a716a400683c7045209544b8409d80fe031c02980ad0086011c00385a3001a16a406982f3019211541188451089a02fc0c583c704520272069c0530082164c2b6857701a5038619b928c8197435c0f781f117a10276003800d013a252c4b889970242226203fc00d0086084c0b680c30196031c02980ad0082011c2d4805901c20bcc2ab856d0aee036c06f807f22ee20440a3819711da32fc66381f112fa13544bd4197808215dc029856d01a7204403f863d06b2034a0a3c2d500a6204400680430426030c05680470b5a168c0c886af0806065c1ba814711da422c1af85db04fa19aa0a3cc91035e051a0cbc0070b463ecc0cac65d0bd103860068043042605b406180cb018e014c05685a30b260324070844d0251038600385a3001a16a41e380e1013a037422984550316099495b40e1800e168c9bf80e082db031c020804702bb168c7db85750d49032e1108053015a0104023800d0b52032c2ba856d0aee45dc4088194819708740ae822100a602b4021804705e6032473181f1124205b4058844912f9031e02980ad00860104023800d0b521abc0df80c70426032c2c985570aea15b42bb80df018645dc40882d5263e23b40a3819582ba08747318e531c8e07c4209897c828f068402c8cbf198e3244580807303e2086c10a81e5131a1ed418681968197031c1098053015a010c020849f008e004400685a905e6032411c81a1028e032c5ec917709fe072c02c861d198e330c0ca8c70839700440068bd90342010424f822102ba08746a88d6b1cc606562308fd5102d057611081910329032e02180c70426011c179823900a602b40648041000e168c006819101963edc2248443013a062c070816d044212ac0f781f31c1d0386109805902ba081c0f7897b0a0a0f4c1ed8ca68197051c02180c70426011c179823900a602b40648041000e0034065839901c2112c086809d00b20574103862312fa34f40418a2882bb331c65f850704c1032e0a38043018e084c02382f30472014c05680c902ba032c12785fb047a084c08680b1089e24ba065c043015a014c063804705e603240a3815d0426032c0868221089e28a42fd821d1cc5032e02180ad00a6031c02382f30192051c0ae82130472032c2278a290bf6323c10f8cc68197010c0638213008e0bcc11c80590082014c05680c9028e05740e582370c5610b422b88a5080e01ec0658761108a283c0f8904c839718ac00385a31f6630bc920937882bb084c11c892112fa02c431192b525f5051e02180c70426011c179823900a602b40648041000e168c00681cb047e05742ef844708aa062c086809d00b2051c4bd897d10c2087c97d4147849628a40a388a482bb084c11c8047000e168c0068941130e28dc13a8fb70892062c04e88b502ba020c2554275949a02c411e423f842608e4862844d089e29344c3810d047b092c02c41cb80a602b4064804705e6031c0218041002200345ec81cb089a08f20e5c2130472011c00385a3001a16a41e38fb70892111c0c5809d1282261c45a8a37014e020c1038860818f014c0568041008e004400685a9018e072c5ec91770a420bcc0648275047e26a213ac04705e600342d4917712e2001c13a899b1d5a11244cb8899013a17ec04191ca84eb18ac02382f3001a16a420783c7047b112c92084c68397010c0638923015a25c402980410d5e072c2c985570aea15b42bb899b102226c4199931f135223b411e84330c61072e05680c712e2014c021804705e6032411c81cb089e11542248255932e26a44cd85fb049f093c12a8ef7082a3b9212ac41708263c2a127c191049631fa0e5c23912e206440e590c5133604341258c8118fa104463d424b849607c4658424b83e24b5466341cb913225c400385a3001a02744cb808309564dfc0aec08317fa0572063c053015a010c02385ad000e168c00685a9032208a412381c5044e0d541ab8345066e21dc06f86d70dce0bcc7de80d9017e42248798ead0bc602745f7865f02ca12b406385d102bf41dc60d411b85c64462063c191126e0ff203fc0db0622037a029c07f06ae014c16180c706b6010485880470b4617a427582f301a70bb406f40c780fe014c161804121620a6a03fc04100a6471403f90b1015a011c063835906ba49e415284c5023612f426182f301a61bfc14a84970c75034e2d185a90c720e8c30940c7818e16a42d6805305e20cd436b807f0082151c02380070b46057c069824b2309057e813863a81eb15ac0b740c780a6010485880470b5a00342d4835505460a94262811b097a130c17980f506221b5c292815f018d03d60298355054a010415184c5008e12f417984c3023642c42d685a90d9a149407a815f889e112c0e540f580a60a9402082a3098a011c25e82f3023642c400685a9018f0f1c7db8449039501fe02085ad0b52064470982c11cc21e2413f8687062e1b3a029c0ad000e003402980f5018e0274224807f258e010203fc04100a615d40238007015a003407a80c7013a112417984ef09da3edc89d807f000e02b400680f5018e011c0b180a0817302e411440c7808202b402980f50696057c8d684ad000e011c7db85a3031615d42d4819105064be431d84ef05e6031c2238401137a) (q (ReplayFast.packedGroup 6 0x3a2417cc51113f90b1e2d68011001a16a46fa84748363161c020828503620b1c17c86130aa30104023856f0a510be674382c79d3206c402385ad0022010416393010aea14a430542c7808214ac30582f8836301040d8852b05f2183c2e882c685f3010429582851aee154417c89fc858f161c02082850bee14544fe41b18b0e010414281b1058e3a1c309c61313fa144c6ba461380821452307c58700820a1441c8d60858f06c416385510c17161c020828510724cca2a8c58705d235da163c1b100820a144fe85d10b0e388c2898d608363010402385290ae215cc2b685510b0e010414282c714f227e428a86b314ea06c482385cd020d0b1e30582c68c1b01041428a0514460e1428a460ba08e06c402082850b0e18241c78c388c1327c452a86b314a506c60208047001a1bec1aa835d044e030c0d842c78b0e010414281070c1227c452a86b30cfe19cc52989d1149e0b1c0ae4609871e173c71045fd808e001c2d18fb3070613ac5b642778bf6161c17482768bf701042c441e783220a0c0088007001a26d449589f925ba040c0f345f78a1a144c6bc45df8ba2145213bc2771afd16ee0c8828300820a1428a81d9136916be19e83608b0f01046d645858b5a004498884bb00a204922c1c06d08264db22b4c3cd08ee0eec7bf8fd0848b091411383550415159e3238e970a3a11ca2acc0771fb51146223845126d5152e2e0848d0fba3edc1bd4547803e028218dc2e704bd051e2de85ef028e486c18d86128a8716f429e453f874a0dea29ec5ef23c50c0e20e830286370c6c93b453b8442087c6454537843e22da28bc0eb098205cc9b743c58a2e36d41e2429b85363c02299c48905b20bcc1e484ad001611d2297cd51198514b69b8812a8a4b152442340b5816a43f2290c48505b1146e8af86fd062e415228ac51505c60ba474945159aea0b946cf4313a702083e189820e8a1705540e14507891a190c23642f785ee1fd2128c2510bd514162748fe089fb3c0477b86db1df913c600e8f5289bf0d5c0ee44d585e616dc268c4892095132685b879d21391316002803b1f6512de258848921b21aac0c544b58082402a258c3e91ff50fbe2f783ef07ca2acc8bb44af80824d82256c56d0aea0f0a255c0791f551296246800887f716f432483fb0912146484a43f58b7a47d425183f526fd128e32482f30a3e130423a431d900e0c7224ed1c90139123e0f98dba85b3147416c448b87de0f941794481a67e118617482e51ae5115e17280d6887307cc0f78e10886f2dbc5cd8151170910d67a082f081171eec3da87531062022c3ae8600886709ec178442781a22daa203c07907d6434490d8383158e123c24b44058f7613fc3f690bc87fb2c1491943f9981207c462743e18c821bac33342d19f664d1c0c5424d849a0b421dec0190349078695684f105e5057e0af85d103c10ec60f88736875f16cc8e543a785220b8c21243a18c8e0b5423a437f8ae2411c570437584de4a7a1b6c32106a70acc3e9434f89020e6c1b8434d8e461c9432a434b8fe60dac95e433b802e3d4a192ce190ba22e1a191c7350e7e1f9c18ec7ef21d10c662bc811902f50c462778ab2861f13b4186c44f15650c260268122831f02540c740998132026c0f4912c860f10541108f68860b00ec0058f650252449495684f10607107c179403b8b6e00ea180c06f00ca2fb217ec74d15d90be617c8ea90a263a5217cc50f0a223a7a059c22101650bde40d84ae816700ac059423da1062aba043c47f04ee01bc0f88fd3047a1e943d0876b1e4603f40a481e480770bdc01d80871ced0bde01d82f70b6600ec0438ebb0b6a00ec0438ebf0076021c5748d8485ef16e40438de485df0f3484342ed9e561df47ae42df8bd24c9c2f1409f85be027c64342df843a088471c42d98a2e0bca16bc3cf21760dbc23b83990bfd0b5634f90470d1a0d0493042b58afa0142124c24504924c1214dc2e50db63d2a14ac0650a5d09d60c2834e84cb393c00442618562498a089c033022506c611681b08497092c21a42558ac61c320e1c06f0385093e0388870849703fc3ab423f8b7619a211ec47f207d08de0388ffe846301cc598415b8afe056a063c5c5018d03d619980f48437113467e420786ca3aca0e5c57d084d065e2468db6832b0cfc6f4416d8c922e020aec4f317dd051e2de93648253007c6fc412189e22dc2070c69f0c7e16d43328317211d037e34685770d1503260398f6c818f427c1ff820524e247642ef8f9d228a00847d090ff0e56177c30a40b980ca3b4a056c18b1f72490434f8593263e4d1204ec6910d164c1c264857909da0bca029c56f2565010e05c805680830104056804300a6164406484ed0b4613ac2cc807fa642178a021c043013a02940b6807f018e115406dc2290219034e490897d0152225a063c053015a031c7cf807f02da02740528043008e0bcc06f80e1259e0432063c07f02da027405280c700a6010c02080470b4600342d4844d15660bcc8bb80db01be375c069903501c20432069d07d075a065203fc16d013a029403f80c7015a010c02080470d5e034c17985770452252c491899b135223b44d887ad086645343b840d382da164c069409d818e0104023815d00fe014c05680430082003404e80d30ada15dc06f88110242030c19b836082430644114897111da) (ReplayFast.packedGroup 6 0xe144fc846301e627d2071c041050a16b400885a3090e11c44fa84ed0cca2eac057c0f111f9020605781a1015e084c2fb81b10082011c2d68011020e149c09083032622064407185f7008e01040578213020e149c0d88121060600442d68471090e0a0c0298285000e00340ad80b70ab2058404092dd136a03bc47e4081808e038c2fb8041015e084c0838527036204841818053000e15640b08191002216b42388487050609dc60589b911f2020444d415b8322038c2fb8047008202bc10981070a4e06c40908303002216b42388487050613cc2eb8717050a049415381e705d609dc54f8d148243038c00885ad0bee011c02080af0426041c2938471036216a4142800d078e03043078121089e27a44f889f905e60e1424385ba820f003437940e3815e084c2fb81b10082011c00681910ada149c23180e3077e041c06180c1089e0c3418884bb02f60d541ab8b450571041e0d080ae81c706c42fb8047008215b42938463002202bc083856705e612ec15385ad262200342d483c71f6e038c10982850b46064444791bf02b6095c31e85e904e602dc1a48299210a076c0b082f1047e0ce214cc1b10bee02bc02380410ada149c071800d0b520f1c7db85a302b6084c08382f30976223c12b85e90b5a0044988846303220abc0ee835b245618ea139c007001a0644954805709bd095e006835904ae4aa20adc1b10bee011c057800d0b520f1c7db80e30875041e2d4810681c715b402385a909da0bcc071810789560682071c213001a0efc18780c1034102be2fb81b100820a1400685a90322038c057856d020e0f1c0ad84ed07de4a4c14f415b81c6010414285f7015e00340d885a9020e0f1c501815b07462aca0adc5f7015e011c020856d0a4e0a140718993097212ec38d82a71412272c33a8d811c5a3a4403780352231041e020828501c617dc05780470ada149c23189f50b5a00442d180071652014c7db89ed13d20dac13940af80820a1407189930bee06c402385ad0022041c057856f0802149c98a82f2815f010414280e30532282408389f913e202bc0ad83910bb6280430f8f6b1af90a7e1068977053e42446ed429f83e207bc613415b815e0e6400681b10b520f1c1e685f7020e038c2c38041050a168c0c88d75227a1eec3f68f5906de0a7c73b8f6507d6056a057c0e300820a144f8800d036216a41e389f9053228242b187210bee041c4c985870b5a004400385a313d2135c1c28431165a35d4710913d0f761fb47ac829f1f6611c44fa8e771dea3a2423c892b1ed60ccc05780310ebd0a7e1e6847709e608041b98e891cee0f8c16c42998bee041c020828501c627e44c981b1008e16b4008800d0b5206442b887770a4e0f1c4f88471024213cc4f4848b25260e140adc937028308344bb410780820a1407189930bee041c2b892cc820f010414280e313f216b43448241020d038e2fb81b10b0e16b400685a901c6056c14c83c70c1e15cc17081410d12154c15382eb053d050600681b10b520f1c30785930bee161c0208047007205042ed84610c0e1bdc37e90190d3e0d5415282fe88c3010414286090082145423086b30c1a29d2230ca79070a289a0a0c5f7001a06c42d483c70c1e15cc28e85930b0e01042d685a3032208a41b080bf06aa0cf45a28f150d220bfc3088da302821acc54485f913190506008812b14ea278c48b8945057a0a5c0a08d8085ff00e42fb80470022064432f815d154218ea170c04102b60a6428a899b071e268a14cc15b01c617dc0d885870082011c2d680110b4615bc029852708e20a644d886b3135a0b84279865d05e61bdc223853c85c3056c4d180e30b0e16b434482ff053f0ba46c04299808217dc0d8856f002216b4023852708e2078420082f3262213cc021415b8bee06c42c38041008e16b400880070b4615b42938463165211840ad80531f6e186420082f3262213b4021c0070b4617a402181c482b7161c2fb80410ada038c2fd81b1001a16a41e3919102b626c435989ad22be25c40fb84ed091607c46d141f78b46178c30382de82b7011c2fb856d036217ec07185870b5a010429380110b46001c2318b2908c200342d483c72322056c17984ed079a178c2f4862b037e07dc1f9829f1b4507de2d180470bee15b417984ed2322178c18885ad0082149c008800708c62ca420681610bea181c380866504ee13820adc0410a2a00342d483c7032216641f383e5089a113c3058c0b041a368c1ce81f7130e225c11482e1014a1d72071c5f70362161c02080470b5a004400385a3001a16a42b885270c26118c59484610c3a0f1c071871b0ace1a041d140e38b0e16b42fb8047008215c429380110b46001c30984631652118430e800d036216a41e3815b224e267c1748c69021a113c071809306220a6447b461d808e01042b8852708c6014c3bb8fb70c33265c4cf836b1329184e2fb8047008215c429381b10b5a004400685a908e2145430783c70eee268c0f0838b1329078600685a9088a0782307c0410bee011c29380110b5a11c428a85fb036206441df81210c1e122c949860b1b46302c10681f717e1183e02080110b5a11c428a8191090e0a0c13b8f2e8c1701040c8848b2526368c605820d1e2517de2fb81b1058e161c020828526661e8c28885d11c4917de0d882c70b0e01041428d750a2a))) (q (ReplayFast.packedGroup 6 0x8a44c980cb016203941f383e501560502058c041050a024c4f880d7001a16a41e383cb0452264c06589f909fe020400880070a3a15c42b98a0904ce24ac0588cb301b6330c07f84a71789039602080470b5a0044293931105e502ae0f4800d0b520f1c0c883e7089e0f9422580ab02d5032e0068191062213bc1f783e7089e083444f8977015702ac06540d78452039402380410a5215c4008800d050a001c06b892b13e2264c13380b1256d0396008800d00820a1400380d7125627c4049804713fa0394277813d0aee0bcc114899301621c5c3408151076e0e8c4f641518a7632fa09ec041050a0044006800701ae24ac114815a821b010414289fd010216b4008870b1ef61ac433882910cea28146b38a0302ba11ca072c22900820a1400885ad08ea034c4c9821f0279035e020828513e2024c04085ad039a035c06980e522f605dc4fc833f139612741478297153503960208285039a27f404980d7236628244f885ad0232045c4fc86911396162c33f810d01ca126c78c410d98e6104c6d440e59072144478440d78b5a0044072811908e9024e02082850022001c006809301ae04340e0822902a227c4495899304ce07344fe8d69027b0104142821d0279073602080470ae614a20a8c09302a107060208011236604948b08122821b035c04980410022059c0928123021a4584114815102b506c6040804105c60b946df415b80820a144f8899304ce02c409ecc71197e20e466640d7812601041428011000e003406b80e5027a4b744f8892b02b627f408689f9020608a44c980b10399068612a89ca82b7010414289f10022003407280071256056c4c980b109fe06c40e089cb0202068441c8c5e8383010414289f10022003407280071256264c05885ad08ea45841338aad107232fa0d8c9f1132602c40208c97043e33320adc4ff00220034020828501ca001c49580471d4203c44e5810102b6068666b8c57082633520adc3df02c623f209ec09302420544078808100820b8c1728dab18ea35c4147813d13a10546040804105c60b946d58c751ae208744cd813d88261452090c08105c6020402082e519c50436020804716cd03ce0e089a281e349e411540e58b5a0044635917b08e9035e04980d722f605dc19f834301ca034c02082850022001c00692dd13f2272c4c98105043a0f5a06bc0d3008214ac04082850022001c00680e513fa24ac06b80ef0a2614446968457197503be077850f198a05a469d40ef998205a469940d780820a1429589fd01a602040778ce301ae31d2077c0ef18de115c66c40ef8a1a335c06b8c6c81cb034c040804105c60b942c48ce3037a31d2069c0410a5602041428d6713fa0b8c6cb40938102010414280470b5a004400685a9079603bc29392fd0ae215cc09280930d22034c15e89f913b20b8c12540d38126010400685a901de4bf400883cb008e149c2b98125010203cc06940938126010400685a901de4bf400883cb008e149c2b981250ae216442c984ff078e02042d68191054e49e4344822b0072176c15188ed06aa036c0868b4501ca0fb416a813c81a700342d483cb09fe08a4020828501a6087c4cd89930a2a105c62d40d38102010414280db1a8a0b9410e89928127010400685a901de4bf400883cb008e149c2b981250ae2164c27f83c7010216b400380d301e2015c12980e507da024c090822911da036c09b81510d220a2c07982911a85054600880470082149c2b981250b2216b40c882a705860a8c16a8355027b124c13f863a826f02040208e6f1ad6391c72d8cff05ca3a12090c00d0b520f1c00380f100ae0f2c023804101de149c2c980d304a603941f692fd002215cc0928571010216b42ee8689054e0bac0908e3d1cbe340c0a88d6e8243004409282a701021504079cbe9051e085c55a40f181a6010400685a901de4bf400883cb008e149c2b981250ae216442c984ff078e020414285ad000e168c0c88e7b25b2043406d88ed0bba4c7c157832f03ee2124161866710e618a424a81fe81b701046598ccd1986318464882e51ea9034e00385a300b6034c81a85e681a7001c02d8041001a16a407792fd00220f2c02385270ae604942b884ff0b46064419385e90bce00e406d812101e604a410680d3019614d45b240d3832208342d6810d01a63a848f78937026e1a443d980f08243020402082850b5a2d6c21b810d1d4247bc34887b3139603c428a40db808200342d483cb008e149c2b984ff000e212407980db16b503ce040804109022ebc5cb8b731eaa2ec2077c5a9001a0f2c1e380470b46147407782f309623f042459293089a113c0b080f308c6179c00380570b46178c01c8fb1271a18ea079c047000e0bcc22780570322083422680410b5a0044028813d25a204941d18039051a3ec473d869f24f2043438b8be911da3182077c5a9001a0f2c37283c7008216b400885a3032203bc243847109da19ac3328317236209f430382c9051903be37280410b5200341e5851d0b0a038c28a8599010216b4008800703220a0c07784711e5e13cc12c80f1054e49e4344834105460b0c02d90b5064e2e42078c6ed13a103be0c882830b5200341e586e50b320f1c023846309da18ec0b0922b07e60d7431e843a81c71b942d4800d079601041428011000e06444f492dd13e2038c14185bb136a) (q (ReplayFast.packedGroup 6 0x4c0423a8529039a041c495836102160cf44e540438102010414280470b5a0044003800d0b52014c4c980430b2215d42b6857922ee24ac1b08357067a272c04180ff02020a3c467933501a5020e0208285008615b44fe85910b52011c00691770106034c2608cd11a0a144c67d408380820a140218577141201440528011001a001c2bc892b01ea1e644428797101e1e544158793101215d4029899306c20d642c989f10106187c500863d0bea0cf44e5872106aa0ccc0c0856d13fa155c040804705220a2438486b1140a1bec10d864b13da1a5c21783b70a62280c20c83dd1752176c1cd89e88107010414280531326010c2ba857906c20cf44e583570aee2824008800d000e24ac199856d13fa16442d4804722ee155c02880a5010204346b48885051e1e6407a404380820a14029899300a2011c2d1804305e6020c22a845301b207142f3408380820a1404189f100a6264c9668a0900a202940088007001a376405f889f02e2089408c826b12a64b74049ca01007a187c3ae4083808e010c179842d00820a140298993259a28243908051014a0044003800d06063edc2248447088614e429489e9113e28044f6892b13fa061c12185310ad6024c467807b1fee3e44271875914061e4401c80f501fe403a03dc9ed0b4616a40c8807b010636e412289768127061c272803f0b1a2104220404380820a14029899309de13b4275804300820a14003800d002213bc96e805313264b3450480ab13960cb404985ad09da1a2c2748047099a11cc071852881570104142805313260cf490f80ab06c1014e0288041050a011c0088007001a16a41098053243e030c11c80bd01de15d427784e925ba27d4055835501960a9c25d80af0841032e02980510426003490f80c301de02ac1aa8041050a001c00884ef25ba13a44fa8575017a08e402385a909720424057c52707922d1405740ab89da011c7db80ab05460b0c2af40ab89da011c7db85a3097a4b142f44053842601440208285008e014c46784ef015603bc2bc831905e60d1c06540ef808e003406182390aea0bca055c041050a052a029c041050a272c194821300a2020402385ad0022064409681850562014c0918b1702e244dc504872101260bcc05580cb0a520a440d589fd12a6157406784c30d16354c10f82151ef6221c3f182f503da09344bb40cf8082033c10f8f1f0a2636f2067c21f1e21024e07f808100820a1402384d3097a12ec27484ed09d6149c2fe8a0313d227f433a809301de033c6c78ee10a223b52077cd9d1e0a144477940cf85620e74067409384c238f41ce8e4a80a7010414289cb0102011c0088007001a014c080828f052624ac36885791412024c06582f30972189473640cb80820a14504821300a2011c055852913fa35a4133862113e2111c50040ab801a16a4255841d089e0302049c6d10b5a02742664053865202040c881b719a2339467f821900a606440658ce480a70ac40c2875503da171c1fe405180820a140088007001a014c0ad805122f602ac96e892b0126272c080822913260f5c110821d1cb9024e0558041050a056c07889930126011c0288fb713d215d40a880070b4600342d4822f0792062c4f6852708c6027c1b589f48157020402082e3015501460ad8053012601442be822901e603bc09040f38126014411480b10afa056c0298041050a040c4c983d70442087409b405182a2014c0498041050a16b40088051028211c40f080f313f2040c4f4815b010201041c58c5d1a563d4467c40f380a60044028815b0242057407880ef81e6020402082e301dd040e0088007001a040c96e4141812605040a8416b8b5a1a8c346415d97d2085c470415b80a6024c008815b0126011c0b58fb70b46342c0ae416b812615d4029801102d6048c0be835906ae011c7db80070322077415f805682d7024c0238fb702a2014c003815d0892111c06b805709860a341618fb106b24b120aed2c70125056e15a8124820727e4081892a82a308b404940ef81de016209ec5cb0361014e1148053008204f40558041050a264c10e82211ad504f6029808100820a1463a8c6705ca264c10f8c7081df0b9410e8c7480b302040208d9680a7024c11680ef01020b8c0498041050a011c2d68011000e168c0a8845926220b1c1798053088e1114200818b13da28044f48993013e0dac4fa846313f2135c02c91b3027a1884504405981020b8c02082850126011c07785ad0022054498882f3088a27a4163805313da168c003818b0802264c04f836b13ea118c4fc84d7088e2804224889f00de0034495823b0aca01642f381bf0762443c1ec885882a303bc049814181ae10a209ec0ef01020b8c0208285236605e40ca8a0901fe0682077c08105c6024c0208285008e00342d485910aea15bc2be80b113f227f41ef88fd01de0f241148993027a116c4fa849507da058209ec5370a5d03be020828501020b8c049856f13fa02c42bd85750b5a034c07788390a2232ec1d3842525323c22077c0930162034c008800d00820a1404082e3000e15f4495856f13fa15d4077812b050e1094660850f1b11036e2b780e481af0104023800d0b52164c293920a819709b404040b18b5a00448ca40938102024c1718093008202ae28a808105ca4ce2049c09300820a1400685a9032227c406b83c70796) (ReplayFast.packedGroup 6 0x1c278413b800e1e6a09bc0071ea5023e003808e825b001c9b44121800e431a08bc0071f8904360038f988217001c2ea4109800e33ba083c0071e4d04160038f948207001c83740f5800e4032079c0070f790056003801481e3001c2d840ef836a06ec89740e59e6206cc82d40e3804e3fd206fc5d1265d036e131815681b3130c07580af08e9035e017858281a712341bc8b2306f615b495540cf800e3e12066c6010ab6106a065c3d12149030e039832281830b94035929a816f001c947405b8036016c09a82d0816b001c1b1863f0d3e40342ce934506ae0b0c16480df0d16055c35f871c80bb3b5c83e90a103ae3fc41d6902921564084292844f00b902c62838b230fba411c2b88fc0815f001c1b383a1201a1b2482340ab873a0dc2052c3871b25024e00383651d91021600393610b6633bc32286e70d3e490413281570bd218dc3c4830b05921a2c38882f0810714647664081800e0cea03dc00722350166941805680a719242068409091a12142f8907f23ed0146148828f1a61011e1728e2a808709b497740418ada36c201fc18d0e7100f62e48e628073166409d401180ca07bc873400d8b922e7a003c00d027a001a006c00701020b8c02c400780a201041428011008627e4029803d000e003438b8a09007202ac4e5812b0cfe153201cc041050a001c00687171412010c4fc803f048219fc01c9099139500fe0038041001a1c5c01e828513e2014401f8171008e2f0c73640479412099c30f826b140100fe0038041001a1c5c142803d13e2014c6a1817b0686099a006c007007a014c0208285008627e402880810b5a004401f89cb001a282433f80470ae605cc23a89fd049635242888d38808f0104142804313f200f401f89cb00a2001c0068a090cfe014c008878e801b0104006857f0e320d140614007807a010c02885ad001a001c01f86910afe1c541b080c2807f01440558173015d001e3388041050a00f44f8804300a202942d68011000e003401f8a090d221a24055833f015e045c96e8047016a41e4135889f0126254a023c041050a014401e803f1412010c4fc89f10ac20294023800d1326030413383311ef6220c407835113d2114c27b82f2807f0104006871d259a1b7201ec04300a2010402385ad007a00fc34887770af646741a3823902d60bca01fc051007e107c0588bc301a500fe0208285008627e401e89cb010a282433f85630e42020c01f8051014a011c41f89e909ae02dc18182f30aa2033c2168449088e110c4fe8993113e28044f6807b030e090c2988ff6816f010414289cb00a6010c04080470b5a004427d84f3024e11c41258d491a72149c17c40858af61c5a041c041063e0cb48ce8a08807f0104142803d140600fc467804313f2272c33c82b309b2014404080470022020c09580bb016e264c44f81870196033c11a8085060603344da40cf8086010414285ad0022154498080d3019e27f2066c4f507e1032e0c88dd1043e385a042c72504de09a489f408380820a1402189f9007a272c33c80530a9900fe0208285008627e44e5867900a6004409681270a9900f60298041050a010c4fc805101020044003800d0322020c05d80b7067e02bc4c9889f233a045c11a8a0925ba1c84198803f054a4b1401c82c112a601545018241136a00f48008269172500fe0208285008627e4003800d0022020c057811725ba136c02880bb13260cfc8ce8a090662158c05b889f046a15f402980a5008e16b433885d7107e27a421f803f019a1d6413a887b10361c2425984590a02149c4fe408380a60104142804313f2014405280470b5a0044003800d12561594041919d14120ccc07a8799110a021433885d71ef600e4151812509f60c0c98085cb01a502160089067054d020e0208285008627e4008800d000e24ac2b2805300a202942d685a3063e0d541ab8341067a05bc5048993047202f43c88799110a020c153812501b6137423a89fd010a13e427d85e8810b014402080470606034c2c580cf043e129c4458daf0a263c1a041ca090e4227e42b281810082011c2d681910ce2175c7bd862114021774823895304fe1bec11989b51b064892029c041050a010c4fc80510102011c2d68011001a064407f8053051e272c1539279010602bc08180ab058a103c2a893010bae0a8c4fe82d306aa0cf46a98993017a162c10f80d1095208240b28c491e0e25dc47e808526a502be15385ad0da20cfc3448039054502ae00685af0185020e02082850102014c14789cb00a2011c00685a9010602ac1e585270ae616bc08340ab81fe0104142808100a60a3c4e582a70086014402385ad0606175c01c84fb05460cfc081408381fe0104142808100a60a3c4e582a70086014402385ad002211c4041830309e6175a041c0110b5a11d428e8051008e00342d480ca80a703fc0208285008627e402880470b5a004400685a900a6020c0558475015e032e1e38dd9089e0bcc07280e2815f010c00885ad01fe014c055847100820a144fc8051008e001c0068303262213cc96e85d7020a0a9c4e540ab80a2010c020828513f2020c00385a9008e16b42d1800d057a149c06b83cb05e6175c27986a109ee27d47d98e34810716a42d6800d083e0f2c28e85730ae2041c15e8fc306c1014e0208285008627e402880470b5a0044003800d01a6))))) (q (q (q (ReplayFast.packedGroup 6 0xfb40d683c8861f32bc0a28ca485a3144c168430d86ce190c2da80f086170fcc215430584fe37c217fd1f509a90be630290a285b30f0429f82d885eb143c0048477210e117c1e68813219e3e7a177c38f26590bae1c48f3e84e700ec002825f1eb61f2423b8f3b04e507e6002800b05d201bc0fc9287029d0b8617282de85170b94145410f804a04bc08742df84da2e220b7c41102dd0b761368fce85ab034400b813885a7034400b805485a307bc285413f8b321a8c1d4807e809713e4025813e854703ac15142c79fce17c40c88052858b11fc2ec42c388ee3ce215fc27f24210abe1b380eb055d0ae61fb937e856309d415842b58b2215d42be852c82270a4c08942b387521a8c16f42b1a20621ac0a38451085105be381851302dd0abe03c80148547130c856416f85d205ba04dc01b0b7a0ffc03a80d1084e026a14fc3d320b10a661f585bd0bde19248ba914f048a000c2c98248852f01941d542918b8216641d486a700fd0a3617385111eb90a2e03281f321cd0a261f6842a84ef019413b427f8b924d2210cc5b700360eb47f8821905be1a8c16842779ece3f1a11cc005001608e4424427587d6123469b82310a96440a09bc01f026d09ce86183ba84d700b456e426985ce3e8a133c1bb03722caa132c7c51e463c920cdc2e90a26066c0b7425b8a260ba47c342598a260ba47ae40a580e601bc05241cf839e0ef2031d1171006201c3c08f4700c505de8d98177067e1a4212bc0532325095632380f084a70b8c952424d85ca4a92059c4150165092e3e487bb05ca079412f81e926cd03062f980f08047008c0604249890a12da122c4850a65090e07583f4844b18fc11240d38b82034a057c0af215909061f58542828f0fac0a3423fa30e0dfa11dc35d049108e62de840681b3191c06c42358a9e146a118c3e9078908be01d8468839711240e54069832601a2112c5b91cb102b62da80ac83eb07bc10e419b8c4a200204dc38324d6026a051c0a304b5036e287807105c6066c54e8b0d1e3501ee3e087d080d317440ae8743044a01a403d80da8237123483e407b80e207d40758013023600c46928d2704da41d49748d2900f6348a08dc73b02361eec10f88171dfa4a5c77b40db80d208943a18df301b600ec00281e1004e3e0c0fa81db177a4a5c5dc4085875a021410c422ba3ba1efc91f421b80ce08c2082c549092901a62e88069020a05742e58e8d05c607d413692191dfa129477b41058ba208d2034c5d100d2057408280711896172c5dd8027045d01a6104810504360574038822b00d237cc1b38649020e07d42e784af126e36ec3dd87410e760c740188d231df6036477c421b80d2041411a83670c92041c7468c21043e0f440f7821b080a441a11ac22b1be508c639f880707a242a488b422b8e860574115822500e208c40fa85d103b608bc0138bbc84630574112807104561d0c3208f830ba2076c1178027019e2ee2117c2e30e76046c3e491e484571744112874301b605720fad29d029709bc07740db85c6143c06d81570296172c77e40db84123e0c2e585cf03ea3bdc77f80ef0dce036a0fac071102a1cfc23b8807001207d461242258ba204160828b20843b09bc76d421b83de445c79e8e78843316d41d6801b015901a6034815c839b01cc0e64217837606d435d42158b96174477342098b96174475e41ff89fe3db20bec36302f907de2e7878683bb17b432086e710ed065611881f1242501a62e8806903ba326c13692e9095e32c2034c5d103ba01a401687351e4612bc2e5819483b73fc40ed907c83bb17440ee41ed8b7a0dea0f3c50f0ba507766f981dd2561078640a847707060f349514195832a3bda0eec1051642143c034802d0e7e201c10e91bd023646d20edc47705dd073613680e480a7192429185f10016001401d91750796014c1f4846d1f6e3eca0e2c5d11be506c60d88fe683833aac0d8c03b021506b600f859b0251041606f85d1020a2fd20d0d24707e61562073d03106fa039a029c64907c615241f585230342002c02941a18a463fcc8c98505033315dc8fb41058ba204120cac21d1c1506461f684ab060906360138b6482af172c75e4105832a01dc1b285f1096a06345e1864502060424082803b0332041c0d6819100de009c0ab873f04de0b7473b419183222e920ccc06f036206640d041b19df207c40e2418b803e0fb4892924b0b6e166c0c5419980ee051416e81990e7d06b677c8bbd03e201bc1bb41a19d7607c40e04199804e06820cac5cb06ca17c425a818d060206c43228103020a24dc0d68199032a39da0d6c301126e0ddc0e281c1035a2ffa0e2cda1196906c62e581b0833301e477e82dd0f4e1cfc0da81988383368465241ad88f606b440c87ef109e406c22f837322620d34284850307aa0f6c26b8b3d0cdd06b63d387411c36066401681ad1f8e32c20d8c3650be212d461f8efd1dfe3a341488e7c8357009c5d741a1805a02045b241959f063aea0c8cf83177106362e58eef06ca17c425a84af1dee3bf45748e8c830f03ac079418581d6128a0c0c03500522e120bec01b002905ee3f7883705ad05e6322810482df20148de416b83ca1ee4979416585ca06320aec0df0879056e83e85691fe1055e013935080b70eb402d415188ee45aa0a5c26f08f63d6a0a0c28f0e7904f61ce8aec800f) (ReplayFast.packedGroup 6 0x3c040f9806505ca44140dd90e6819718fc35084870cc902c609380b080c3018410a40c78b8608ac0d24061808a018408281b70b86032c06385ed0dce002410286170a924d3c98485d102b21c4482340cb808a05dc06585d1008a018408281b702ae2f0c03980450c821a7c388868b0542044439d873f106a172c3f782d71ded032e2e88073036e01845e18045020a0d6400e85c3057218f406586410d3e02b4388923f07321a2c0df82a10222172c3998bbb05fa3492093c4bf0565041600e81d50b8607ec0d581a903a210ca066c1fb039e089a065d24303ae3b5c83e83ad2196049a04bc0731f15018610a85d1019a01142e181b700c204bc0048477020a3e7c04b85cb0406075405b8ebd187e07f41e880650196077409f412f819a01842e8804506fe0c44104812f02ef0f5c5e1413f83722662097c0670b96173c13b812f1dd901860db84af0ba2172c5e18349187e018412886b8825f2edc77990c902f5033610a80cd06c601142e883490e8602dc2e5826a824f19842f5410d83a609e2066c2150bea0332085cf5f0ea23d3a073c2e7065d038e038935e811f0eb40eb92431fe2063c840408b8b8a0f2a022c5d10b96011404585bf011e1d0c5e181c51dfa042423f82711e024a446cc408f808a0eac045c5b9011617443a185cb008a2f0c77b8eef1dfa042423f82710535022e3a18045011616e408585d10b963c0477e84fd05ca09c418e408b8ba2172c02285b9011e007403b808b1d79023e02285b902161d0c2e885cb187e3af47808ef700ca07cc882802103760e6a045c3ed0462023c0458f64811f0ae47f880e68117121411883ed060647e429080d50ab101261b3810c808b085404780450116012400e85b901c6075c9218ed724e2468414082cd06ed038e3a185d10b96063407191d904c61f946cc404980e617442e5874300924d3c6598349041204bc77e404980e61744024837d248607a415482e51b4232e2024c5b900e617442e5818d0092049c780408f842a022c0478045011606d42e284d1003a19249a78bc3045a04fc15c82b30e1e147c0c284bf02ed06d604580c70b96174474683a700930e2419c4045842a0114045804900e601d42e885cb003a06d48ec9271040a0b241408315019e02841e68209038a09de13b8bba836b038c0da801d03ae3b5c8d0927305a5038e2e880730b963af40e28ef701c62eea024c7430ba2172c024934f04d501263a18073009217442e58d9905c60ec2024c073069201241e78208808b08540458045011f1d0c2e885cb003a0f52022c187011e01cc22c85d10b9634940228bba836b168401d8120821b03ac09040cf80ea3b42047c3672156490c7f880eb011d022e10a8073011606dc2e585d11d1a033c2df85cb0ba230fc107820907a24d3c24c85ed03ae2f0c77e810d09062b740da8960819f4d3c039837f019e17442e5820907a20a7c8718adc853f3bc45de8277804e4d52067c5d10b960084067864907a906de2e585d105ed022e10a85d106fe03341888277069201cc2e885cb03e601846d0808b1f8e06e40db905b04e20df45de42778ba2173c7458e9100c209445d240cd86fe17442e5834900c2083c5dd406180e6174401390c9100e20dc03980010e9e0f4c0f98277053e01840668f3e86ff17446ac431187a60c42024c5cb0ba22eec77e804904110bde746826b87123c020f1c5f106ca3dc20d7c035005a32c20d5c01d06fd04be1e7826a822300d487a410f806a06aa024c02715b9011601385cf06d204bc820908d0e661eec3b4874d1d3607a40f181af036e01240228111021e135c21f856505ee0e7a1edc06518750f6619b831385e207ec0e74251a4863b5c1eb83128197172c065420fa052075c9218ed7075a41f4189820f0cc209421ebc1d70456490a1eacd991dce0bfc77740cb81963b9a1e5c0531a3606621dfc4a5077d0666324829900a606640b643c589122ca21dfc641091a346c8518fb301d6014c810844b240e102437485070b2a199434f84ce877b0a8434540978c8217b404b42bb800600145ec42878a460a8a082c2bb0209087e39d87c905ca44647a6821f1dfd049e39d87c905ca3eb479b825f21ce4464143826303d2087c0d481a31a4a0014261916b024e0b3c91043a78be60e9a1d8d24321de3b5a1d5c5ef075509561b3825487572f0c1d3c3670c8e3e4a1d1c413082a3af21d0c035006234221cdc7390e6a0b948114391806a009c5da438f88ee41821c4c07305ca099c1728073249e06dc88c4387805a32b21c2c5f123ee15dc264437f83f606921bec2631dad0dde2f287bf0bd10d8603b835d8be21aa21adc2e31f0d07f60fe843486a300d40188ae4831b00b40c6434d84de0cb21a5c5f302050d262e88c2486773cec7ac8f3f20923f420c6c0350319016e2e281d700b50ce62e785d11e090cce2e78f0485ff171482e42b3803e0bfa121c5b7056506b61fd8242832306440d64231891208c20bbc1770b01056e286815a85630d9c32185c101e1091613a85ef056216f41f580031f4214f4228824484af07c490a4249882601b4017873f0696463a0ccc4890a46095c0cc824886631a7c321866501c21be2073c0e725b640c2197c5131eb90cb61728b88864f17042468f64863b120c7a54319803e16f42aa4317803e346a188c3d11d7506b601d800b224a)) (q (ReplayFast.packedGroup 6 0x1ec43d787790e6204cc17d802b21cd003e02c804506ce0d94007804f099a0af401c92af045a0d941058a468073003c1b38059008a013c15e84cd009a16ac2d3836500ae0d1419b80bf007215bc6d38a6e8073003c1b38059008a013c15e84cd21360344026821f13b6015c1a1893b0202238c05f83650072108202bc11f1e65013e007804f013a013c068804d043e01642d58365068a02fc34881d726463edc3d4404f84520164022804f255e0d94116836504162672027c36500b20114957824704160924104404d8b420164022836706c604bc0fd83130456033475084991c6a26844fb81df1301003e2d08059001e075c0d5400f817601640228365006e0c7c06792af009a05d41a1833f068e013c007820b133a295c4e98a470cfe0884736404fa55e03fc1b3836523a204645fb84d309da082c5288a5713a6236c33a8260809b02ec1b380130372013402b8059008a0d9c05d80cf255e168400983630b560d9400b80a702560c240918189034a013c26380950b1e1254123820b142228ac1b58a42814f0d94957835501fe48e419a820b039626744998a5713e6094c2e682da809b015c06e80bb019e169c02c804506ce004c1b185ab06ca3ca48e88423025604942c7856f0af60cd4026804f092a1b5c6d39271143a27fc52f840309020dac51a405780b2011405d80cf255e004c1b2805702560cf41168365014d015e05d8017015204d427580568153474402c804506ce4abc2d585a706ca40dc263856d0152369c11380a78416267445380a7126502a6525893f015222ca067c01301a205c410f812b027213bc09140cd80b2168400b81fb0626033c0d440bb839202fc08f8365039202fc99180d100b2004c00b80bb019a087c0958fb703ae1ea2066c5a1019a01620e4c365045a168402c8229008a4abc105899d0ce203fc0c9803703ae06ac4ae82a1046607244e987cd0f5508ae02c85a1002e07ec2058312844f168402c8ea107b1072e1b28e231c42104c7148221133906e61a081b9025604d481b41b9868e0d04091400f801e0d9400b84230b2e112422192e08177003c1b28343039602ec2be92750922108a02cc22b06ce004c1b185ab001e0d9400b823f045a4c8c068811f15de02ec8b9823b0886089c21090ed043e44342c8857502561a4424a80590371047e1b2822d01a24c8c00780bd0afa047a11fc22b06ca02fc12892ae817f003c00b80d11e6602fc1a1823e84a308a4123820b04122674124c2510492094e1108e4684a314ec729420b84a2082c7204251882e104c729424784520d9411692af06c638cc04f83a3133906e61b383630b56168433581b8847f08ec113413986ce004c00780bf025615d4263405980b2178409c422b81aa08aa04ec3670b56003c0689085017a087c368809c84570d941b3852b050a177c4ff836706ca3942067c315019d087e007833d067e02f210ad3431c81082e20a8e4684130d9c1b2822d116e2672015c02b00624aba0b9c06f0735051e1f59103028e111c0b9420787121d0a04bced72486098c0f48096840b45ac151823f2201080e07586490a460a1c8c98231070907f603992ec833316dc2f882bb031606620f6c0d5255d077601487e4833f0f0c233819e834f0b2c16781a681170aec1b0808a839f00d41c341bb87d612140f641b9899a38d415e8a5a836f0fac7f841b580e21cb20cfc497268e2b1c1e1418f80e6092c286833a82f701146f280691d8503b6017918080eb01d40768e4503e22f846b240ed801a00a4076411d9c0e359203ac075023a005c2db8219229647d415c84d10c8e06141a5411d832601d408e817b043101d60c98075255e063c7238e450442418c7b18e0a831f00bc076411da55e05dc08e80ed8b9235ac0768e06831b396c2e48e4282ef00bc0158cf882e70f248dc83c6823b322408ace4704a63592076c1f11cc501d603a80d101da045408e80bd1e6605cc991811f8842110c8b9411d81a201d400b8176822b034403a8017022a3ccc05e857d084216642228058822b06340688075044e0d541a1820b017e4c9421540ed81a201d400b8117007603b40bb80bd1e66047c08a811d05a644ec2f0810920be1a3a076c017022e05ec076418d86be091c16a417b81a201d400b8367020e03ac0bb932b210905de11d822706aa4ca20acce290b9238820abd31b1c61002672480091c99054e0a78e470b9a39b20a7c5c91ee50266068801700ea144c1748098827f01cc0358cac824f056c5d240998132054c0a781c30f0207a440182ea81eb01cc1ed40d580d2032e02282be816b3fcc8e085c1091a0cc402280b515ee0e94378804080ff45ac15185172201018621c83f8808b2f0c0228127020a0d641aa806100ee081c00e836501ea0f5c06385f1044a067c03f9053203249ac57b407f827e018402285c3024e0074103810506d20f5c1b280f50be20894063819f00fe17442e5812700c20d947778145024101fe1b280f50be21a7c1aa8077260a035403f83b30b2a1bf4065413f97860114093810506aa0184103801d06ca170c07a80c70be208940cf8209014301dc1f68f6524d60282097c01d021a170c0fd8aeb0625049e030812706ca011409785cf0ba2024c05b8c431e0a01941728267043d04be0938061008a024c0fb412780c20d94022925d0e8617442e58ef7187e) (q (ReplayFast.packedGroup 6 0x3ac0ad80b081ef17446b0850f047a1044714409b80e2174410a9337007600141278ed880e3051406080eb1872057403782e301ee03ec02280711bca05ec75c804305a23d440878c3101320c3a038c0fb01ee057461c80cb05c601bc038826d008648645df81cf07223b9404d8c3a81f703dc61c814502ba0b8c03780051c8238c428782ff04e609b46e340f7987205140ae82e3018203ac01d8005001603dc0228ed91c621d4c3c182391c8a03ec60881f3051a3d747af8e4d09fe0f348b640fb828a01147188c3900760014005835d1eca0e3c72640f7987205140ae82e3018203ac07b8dc71c62037411c92191c8903de0ae8c3901820b8c037814501d603dc6f2817b04da3e0c0218f51177e1d5475d810f061e30c40f4830a81ef03ac11c82bf05c601bc1368f8300862efc3aa81af004e30f40f48289177101c6038803b000a01a40f0802701ee049c74940f7800a00ec10b81e081e307cc7af40e780520782071c0ef25dd038613d83e0810717b404140d38ba20852060d09b0ba23f5a046c15503e6070a033c5b30bde030202ec3d11c9a019c04687fd1e6a0dcc23b800908f60172046cd6501ee0176721836700b9019e03383d11c8a03841dd81f301a620d441b87530e82023414b81491ac9034e0f9806707a20ee4069860081c31ff405483d11e6a0dcc23b91a9073220c472285ff09060182069c61b1c8d033607080cd01a6390a066ce4d1c8e0c6423b83ff000608540398ff11732033467c81871912082c0cd8d6481c30d8c02e40d39aca0c6423b84591d020854287845f10260d8c02e88651e463934174913d21aa391a067c06f1ac9033601a8061168209c471040c184aa02a2058ce25028a387a041c64901e101767238179029d014e14c820280a300d40308c9f0f9238a458a8d6a809701745cf40418c9203ac1e28184807f03ac1b18121041e01fa01ac04b0106337c0258041079a020c01a80530d5e190c24680d302ba4644037847301d600fc67b8e2100664d7a025c48d20fa01041e68083006a014c32185c1091a012c0228381042a40240608a94809701041e68083006a014c35786430b821234025801f062e0fdc809828502ba03ac15991f501620b9c2bb8579054e030410a805115e22b4c57a81430d622b145d58af28183144c060404b8082020c01a80530d5e190c02580eb09823fcc86d85288097020c02982e50096033415f80430ba2304a066c11101c1012e07a804b1b8e3cdc674404b80960b7c5a8404b84da010c5c4802517b9010601a848d0b820dec27581970ada13fc851801f045e3f8c04180530c86033426783a5008215148fd86650cda0574052804b0bb6098c13e920f06aa1854152812302ce033c0fb82151c4e096c60640cf86360b9c3db40cd806a12340cb856d0106014c35785290a8a2bda041c0cd0106065a066c2b1006a0f041bc84eb096212fc05440358c8617042468507212e033c01a40c1846e460c401403f8742038c0ae4035a382014c24685c10c86425c28383cd09fe03ac0ae80c1014a00d411b88031e86460c1d04035999e0b8c01f8f37006a347a060c0530d5e170432183630182123418c815d0b82190c84b83cd0a0e13fc029864b042a08dc40187812306485c06640e1806641ea05ac04f1e59020e13a82910b82123416c82b080a702d4029806da63a3932029c0b50236014c252848d0b82020c0f6806d07320e041bc84c506f6057427f8317079a08545d380e080db039c04181ed00da03ec1e68053238e1cfc403820b077103ee04181ed00a6129424690a30fba065c7f1801f093e13fc0ae8215238e038420983970ffe44ca073c21500a712340b6832700a5020e04180a9094a12342e0801f1f66428c2258243016103761368e208107123432185c1077e00147f98471010603741d2804081bb17041df80051fe613fc163802102ba129410a80dd01c3391460881b51b8d03762e083bf000a0084163848d06f612947f983cd09fe057415f8215014a0eec06e9357100d03765a58b9d217e0bb205ac0d50ba2123483e80b50665033e1e082b0816b17042468af7016a0954070800505f103366088e2101ce002205fcdc50022303a05dc061057e07d460840a99786054a001c2990005029e3dd848f1db20074608409d9c8a371c83b826d20c6392c0ca87a51e76391c03a86271552304204ac1f302d502462e48c1680c3015c735405983e60f4c08540578b923922023c231008e17c43248299058e022c0c58203255e08340308d6d02c23064680846b02d2055455d404780ae08c40018e731cca011c60c807707da35b4174806f21ce07a40f885471b9e058c18a9054808f000c7328e7300ae01940f9804721cd015e724802f005200cc9578ba11a02006c15740038bde0fac0db82750b7a01549578147048a000c005864721a20e0c1208465033e114421482b50afa0a9c0a78e6d1c5233fc7238ac31ad501562f783eb046212ac9b982f3075206ea027c1f1099501368368f49064219dc1a94039890609bc8c487ef0fd61db43e5882f1e7203ec12f825d0cb204c41b6400f801e041a00bc017002a003e00b80370b420d8c1b380590326011400783570556074c0d391a7021a4694169805503d2024424c8e3505820b3493a92af121626844eb88df12c229940358183065208cc39284e7038e) (ReplayFast.packedGroup 6 0xcc87381f30079002601983b501ee01b4957808b01a211dc0048025182e4d2c5f34025817200f2004cd63269638e2003c00701020002003c001000e00240008005057e039c00ac5cd263602a401c808900e900260608005006600040e0806d05ca001c5c5804300de2e12002c0010182002403b8015004a00145cc4015800200240e0806d05ca033c00a80431b8d00560008009038201b4067801d0b720e6a004c001018230440048c11005a0b9400a8dc700ca1cec87387c903e642bc7228e4b0bde16fc12a402d876a393407b811503d900560f7811c801300041da80c106ce00b4012807901ee2e6400a82e50032371c06e8b88800303040258031042a00046e380091aca304402e802500a101765cc8019182201742cf86491db201b43c1825880bb2e6400c82e3182201f4718805d00c501f601a85c5017a018476c84770ed62c2a028c2e300e61cec70387c903e642bc7228e4b0b7e191c76c8021010e38c2004c04b006200046e3821500e60304004873b0f9201447228d6505c642bc725864701be38c42e280a680a335948ec82630fc900261b380a500590006018804b000230446b280dd177d00060188215009603040008b99001e4abc72380b31ac90006018821500e6012c06090410f9200041498e4b00120b740364009806201d41b38178800301cc01280010eca1cfc3f7880720821f24927906d1c9a018432480351c620234722800901ba0b0a018c04b01820a3c0188051019601f40078097249e05045da409780d20734775407d818200c4147813f246201f2028c0c100620a3c02580f50e76172c3e48fad008a3c0403482b68097174406080af0096018401980f904fd012e10a8051009602162e4931b173e021404b806c80971724028804a815f014406080330c8600d410a85c9263602a40438b9f015e305c24f84b9097e003c95780830c86030c06b80c91cc60e6427f9241016205fa028c0c10066034c028864b006a190c03985d100021ccc39a87390b923cd43f887e71c72036c046839d061a0dbc1b883251cc617b41db847702ca01b2028c0c101a603ec0228061006601cc00085c91e6a01448c4931a80a3011402880c082033b646b540fb84fe1744030803301f34a740ae40f7842a06c4036402d805a0d44957407d80d232e4034807d1a5503ce33282351fc503c628780f1208a0e4c7c440f1872a0bba075c47d1dbe359202ec51300b9005e01480a51695001600280168187001406140e7800a04da070c00502f9037e0028322815f001405740db800a11ba068c00502d90316002812c817b001459440b1800a3b32052c0050241028e002811681370014968400f800a003a04cc0052325023600290e8802b001400a408981260182043c0050435021604385c9010a0f3c0fe8b9e810f172476b8263248607a471487551ad502169a78e62800f00140034081800a020202ac0550489020e10592fa80fb06f43a1407b9f021d0a038cf510e85016e2e180e0805b00b40bb401f803e0ae201dc045042900ae00280f2801700345cc4005801648b4002401380fa4aea002c0050e860014015800b051e00c4136801301bd00ae0658004802701bc051400582b2004c15f802b266e002c019803b000a341a015ce211b8e3594171806f001600ec0028ed921e241040eb8b988027056421e807100b60b8c037800b0076004c002802b004a00cc5cc80dd1712095c6088e4501a2068410a809901063932038d319038a390a02dc26d0fc9002e02d800b018203ac0e2405b80160304075818c8017057402d80710ba2021410a8087049e1eec2e48dbb03d60b8c79285d10016079c12792af0f92036c12f85cd055a0ca4111807b0539021e03885d1010a085406080eb016200ec00281e10052076c5ca408580e217440a2803b010a055c0c88f650be211dc043809b1c5d021e04280c1028a01c42e8805b02ae03ac11c80750151021602d80710ba205140ab85d1018203ac11c804f010a2f8471340858ba203040758239009e4cf4606808700c20214174813b1c5d0216037801103ca00bc3dd92af0ea61e0c7af8f5d079a13fc288916f1c5d016e038808504fe01c42e8933700b617440a2803b000a002c046808906ba02940f481a904c6490c0ee8b96814b17c4009875504e23dc403040898112303c05281e90eaa09c409d8060814b00ec00281a904c6490c0ee8b4a8113001401d8ed90f061d4c171806f001605547ae8f57029a13fc957816722de0f347af808903d203140d480bd04c6084c132825e811b001402d803b00de0b8c8788ed90f061d4c42685d1028a0304075808d1c7e08e473480a509fe039c23b845d240a127c2508e7501e230740c8812923f216948ff40f18f061dac171806f03e605545928fa701f20534195826081cf00ec00283831eca0f340788c1c814b117c7ae84771eca3072046c00500762134108839502e5016e2e880c101d600ec0588d610472389c02d8e2f0a22026c23b8f65011a303204dc2e90a22117c7d18813181a1dfc79183ed03f1016e2e880c101d602c411c8e271ac2002c1ae85f1181a3ff40f983cd21ca00a45ca813b00b5021603885d1018203ac01d8005042a09fc04d80b11ac202140738b94810b030403885d10136358407580b1014a085407b806101f638bc7149303010a38b207dc0c10ba2)))) (q (q (ReplayFast.packedGroup 5 0x145400880e100be038a008c035095e0062001c00d006a12bc00880150006005c00cc06100da03341a68c10802f12bc2e58f0100e232ca001c0150022174400192af042a01ac8e38413002d00569898c38802300449898009002300340c98035095e30e4000802b0022019c07a81d9006a0054036832d1821005600a85cf25de0b947824015804e2e640a58bbc802312bc323805500fd00362578011001a30e406582151b8e01b40668073049630443c182591ac900460658002801b1744002c15906d20012004c5d1001a09fc00480110b922e7c00c9243014607a46b592af005e381a008c009001a09fc0028369010a0852004c005073a00a4000800d04fe002439f87ef015205441b8400986ce0022006c00d002a1724008401580520014000873f0fde02a40a880aa80230034002836900ca01cc60b8015042900362e4800d255e00bc03580ed0fde213c002873b0f92000407f80a922d6036423b806101d219641a7804c801b001400685c90002003c60b81ef015245ac06c847701d206741c68bde800b001413f801100461744006802500c200d498d4025805209bc5ef85c9263600ac60b40238ba20044002827f255e00bc012802d006a0664001804700da0dd40118b9c805b4abc71c809f052a093460781c100d90096957802f042a01ac0418017800202a40ff82a28023001413f800100221744957802f263600d41d6806104de0a0c00b822d01062b8c054838b09862b9a00bc03500c209bc070805f0102000c05a40118ba2003c002827f002200d4030815d17820242008c00f000a09fc607826d177e358a002c367008a00149218ed703d2098c00880a5041e1d546b14011808a023c98b4005808a0d9c002800980d6019403792af014a2f9a002c5b9008a00041b3931b006a00848fa8061000a192402981ad008202f410a83a508ee43fc1e68007001200a400b8181173a09c402c4009808a008439d85c90201001e10a92af010600bc82c4005808a01b4125800526b64aba002c04500da008400082af007e08540028b85174605bc5cf40059f4e092a000c0c10002001403d932e800b1744000c001076a03040028033000e002401285f5000617bc13f801101ee01b495780d1230211dc3f7802d079a0dcc6b182e3017d00b6068809909d217bc1b384ad02f2133a008c03305ca00441d7825502bd009615f804f1c124cda004c007018200140008009000616fc04880250b9201940198e391ad638243f28733073607a4131874d0032068c5cf81bf027900960328033076a0d9c07b806d255e1ccc2e4876f1ad605e40898e6c8013001c060800500020024048806505ca) (q (ReplayFast.packedGroup 4 0x4a446b24005800e1744002821501e24cda003c001263100160009313000a00a401b85d10b9217347368e5b000e01842da80930212398c036933b05ca0a2c15f8c17020a00741aa80c7044a2b04131825f01421f2c301931a800f00142e485d1262600a413887e51ad500162e8800b000217242e88e5b000a429c00480a90b9217440008e391fe20eb400d8219079a3f940034009800200142e485d11cb6429c71c8ff120fa03141e68477042a421c21e40058b921744032806b255e003c60b40038ba2172c0348f01015207c41038ef701264c3a000c0050006000477b8e47008a1d0c15b80691b9500060548011001230e400080d9054613fc0018515060200540228e4500ae304404a8e4c802b004400485151872000406c85cb017500460048c39000245ac1518647000600442db801f020614842f94011987200040048647098645ac00880d9013500462c884f31d4a1a24150871c801330e400082a309fe000c29180090022005402482bf00d201d200acc3900020a8c291800909fe03540018e451aca0d6c608401183da0354183800d85c63592004c215007601a41824003800a30e40008003095e00241da82050151002605485b3000a09542f7930e800b00249894003801a0014001400d8ba2000e01a800d0326000c61c81d9095e) (ReplayFast.packedGroup 3 0x38c4721800901ba09c46e3806103c6085407582f51c890026000800505c6390c0038e3108fa4afc12f82150f921f2c2f8876b0f8e3d3c03b8c10800f0004002800700c2390c138847f0012085400584ff1aca4a4458a806d0f9217c43b58f4f1f4a3042005c001000a390c003806108fe09c40068f5a801300040028e43000e018423f8271257e3592003c001000e01b409d821500e60d8c05b8641000a02a404e869f0432008402d81d51732031c05681bf03a20e64178874b0e220ef467c4007800a001c6e3933b05c239140668c10800f0004054863f0d3e001472186af0b8200840c7821501260894079826308ee))) (q (ReplayFast.packedGroup 2 0x9b400680070b9e11fc5558aaf058a03f432c865b0a02497c35a8855043a3de4009400180020714003400f8f960026004927e801b002c00380ef01c9002e0658006801306cc35e4007800a359400080051c86001c718847d001201b4555929104d2080403080dd1822371c00e85c3109900260008005000e) (q (ReplayFast.packedGroup 1 0x30e4003800b00d200142e5826d00121dac7ac800d109e3c040008efd05ca000c8f3400d8016001c3d3800e8013002c00387a50f920022000c0010016) (ReplayFast.packedGroup 0 0xa)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36884 : (runProg 6 (evenMask 217) (s36884,get4 s36884 0) p36884).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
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
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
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
  have Z1466 := (m.sepC 28 (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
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
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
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
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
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
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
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
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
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
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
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
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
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
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2469 := (m.upC 47 0 [39, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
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
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3128 := (m.lowC 60 0 [61, 62, 56, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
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
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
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
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [63] 0 0 (by decide))
  have Z6111 := (m.poolC false [6, 12] [63] 0 0 (by decide))
  have Z6119 := (m.poolC false [6, 18] [63] 0 0 (by decide))
  have Z6153 := (m.poolC false [6, 54] [15] 0 0 (by decide))
  have Z6155 := (m.poolC false [6, 54] [63] 0 0 (by decide))
  have Z6243 := (m.poolC false [10, 18] [63] 0 0 (by decide))
  have Z6285 := (m.poolC false [10, 58] [15] 0 0 (by decide))
  have Z6287 := (m.poolC false [10, 58] [63] 0 0 (by decide))
  have Z6297 := (m.poolC false [12, 18] [15] 0 0 (by decide))
  have Z6299 := (m.poolC false [12, 18] [63] 0 0 (by decide))
  have Z6307 := (m.poolC false [12, 24] [63] 0 0 (by decide))
  have Z6315 := (m.poolC false [12, 34] [63] 0 0 (by decide))
  have Z6389 := (m.poolC false [17, 57] [15] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6391 := (m.poolC false [17, 57] [63] 0 0 (by decide))
  have Z6393 := (m.poolC false [17, 58] [15] 0 0 (by decide))
  have Z6405 := (m.poolC false [18, 24] [15] 0 0 (by decide))
  have Z6407 := (m.poolC false [18, 24] [63] 0 0 (by decide))
  have Z6413 := (m.poolC false [18, 34] [15] 0 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6415 := (m.poolC false [18, 34] [63] 0 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6433 := (m.poolC false [18, 54] [15] 0 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6497 := (m.poolC false [24, 34] [15] 0 0 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6521 := (m.poolC false [24, 57] [15] 0 0 (by decide))
  have Z6525 := (m.poolC false [24, 58] [15] 0 0 (by decide))
  have Z6529 := (m.poolC false [24, 60] [15] 0 0 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6557 := (m.poolC false [33, 57] [15] 0 0 (by decide))
  have Z6581 := (m.poolC false [34, 53] [15] 0 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6613 := (m.poolC false [36, 54] [15] 0 0 (by decide))
  have Z6641 := (m.poolC false [40, 57] [15] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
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
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h2 h9 h10 h21 h50 h51 h57 h67 h74 h77 h83 h85 h89 h99 h116 h119
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u51 (R u49 Z2495 49) 51)
  have u33 := (R u51 (R u49 Z2497 49) 51)
  have u17 := (R u51 (R u49 Z2498 49) 51)
  have u115 := (R u51 Z2575 51)
  have u52 := (R u116 Z2628 116)
  have good : Claims4 f s36884 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u9 9) u17 17) u33 33),Z3665,(R (R (R (R (R u1 Z18 1) u2 2) u9 9) u17 17) u33 33),(R (R (R (R (R u1 Z18 1) u2 2) u9 9) u17 17) u33 33)⟩,⟨Z1138,Z4538,Z1138,Z1138⟩,⟨Z1970,Z6951,Z1970,Z1970⟩,⟨(R (R Z2757 u50 50) u53 53),(R Z7542 u119 119),(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩⟩,⟨⟨Z262,Z3883,Z262,Z262⟩,⟨(R (R Z1356 u74 74) u89 89),Z4702,(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,⟨Z2150,(R Z7091 u119 119),Z2150,Z2150⟩,⟨Z3031,(R Z7694 u89 89),Z3031,Z3031⟩⟩,⟨⟨Z518,Z4150,Z518,Z518⟩,⟨(R u32 Z1531 32),(R Z6153 u119 119),(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2301,(R Z7329 u83 83),Z2301,Z2301⟩,⟨Z3211,(R (R Z7793 u99 99) u119 119),Z3211,Z3211⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4344,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1762,Z6777,Z1762,Z1762⟩,⟨Z2453,(R (R Z7442 u77 77) u89 89),Z2453,Z2453⟩,Z3446⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3756,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u21 Z1164 21),Z4578,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R (R Z2024 u99 99) u119 119),(R (R Z6983 u89 89) u99 99),(R (R Z2024 u99 99) u119 119),(R (R Z2024 u99 99) u119 119)⟩,⟨Z2796,(R (R (R Z7579 u83 83) u89 89) u99 99),Z2796,Z2796⟩⟩,⟨⟨Z298,Z4010,Z298,Z298⟩,⟨Z1405,Z4927,Z1405,Z1405⟩,⟨Z2191,(R Z7123 u89 89),Z2191,Z2191⟩,⟨Z3081,(R Z7713 u89 89),Z3081,Z3081⟩⟩,⟨⟨Z557,Z4194,Z557,Z557⟩,⟨(R u32 Z1573 32),(R (R Z6414 u83 83) u99 99),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2335,(R Z7363 u99 99),Z2335,Z2335⟩,(R u48 (R u32 Z3274 32) 48)⟩,⟨⟨Z922,Z4396,Z922,Z922⟩,⟨(R Z1843 u52 52),(R Z6815 u83 83),(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R u113 Z2509 113),(R Z7461 u77 77),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3491⟩⟩,⟨⟨⟨Z160,Z3829,Z160,Z160⟩,⟨(R u32 Z1219 32),Z4622,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u48 Z2050 48),(R Z7006 u99 99),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u113 Z2924 113),(R (R Z7597 u83 83) u99 99),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R Z349 u67 67),Z4058,(R Z349 u67 67),(R Z349 u67 67)⟩,⟨(R u96 Z1440 96),Z5100,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2228,Z7151,Z2228,Z2228⟩,⟨Z3133,(R Z7739 u99 99),Z3133,Z3133⟩⟩,⟨⟨Z621,Z4238,Z621,Z621⟩,⟨(R u96 Z1605 96),(R (R Z6588 u99 99) u119 119),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2375 112),(R Z7392 u119 119),(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3328⟩,⟨⟨Z990,Z4450,Z990,Z990⟩,⟨Z1905,(R Z6874 u119 119),Z1905,Z1905⟩,⟨(R u113 Z2556 113),(R Z7487 u77 77),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3540⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3866,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z4658,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R Z7064 u119 119),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨Z2988,(R Z7617 u83 83),Z2988,Z2988⟩⟩,⟨⟨Z400,Z4098,Z400,Z400⟩,⟨(R u21 Z1481 21),Z5592,(R u21 Z1481 21),(R u21 Z1481 21)⟩,⟨(R u48 Z2255 48),(R Z7305 u77 77),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3181,Z7768,Z3181,Z3181⟩⟩,⟨⟨(R (R Z719 u74 74) u77 77),Z4288,(R (R Z719 u74 74) u77 77),(R (R Z719 u74 74) u77 77)⟩,⟨(R u96 Z1658 96),(R Z6735 u83 83),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2406 48),(R (R (R Z7412 u77 77) u83 83) u89 89),(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3397⟩,⟨⟨(R u21 Z1050 21),Z4502,(R u21 Z1050 21),(R u21 Z1050 21)⟩,⟨Z1950,Z6929,Z1950,Z1950⟩,⟨(R u116 Z2674 116),(R Z7520 u89 89),(R u116 Z2674 116),(R u116 Z2674 116)⟩,Z3618⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3672,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1142 u85 85),Z4550,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨Z1974,Z6956,Z1974,Z1974⟩,⟨Z2775,(R Z7548 u119 119),Z2775,Z2775⟩⟩,⟨⟨(R Z269 u2 2),Z3974,(R Z269 u2 2),(R Z269 u2 2)⟩,⟨Z1362,Z4718,Z1362,Z1362⟩,⟨Z2167,(R (R Z7098 u83 83) u99 99),Z2167,Z2167⟩,⟨(R Z3046 u115 115),(R (R Z7698 u89 89) u99 99),(R Z3046 u115 115),(R Z3046 u115 115)⟩⟩,⟨⟨Z530,Z4162,Z530,Z530⟩,⟨(R u32 Z1535 32),Z6287,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2308,(R (R Z7344 u89 89) u99 99),Z2308,Z2308⟩,⟨Z3234,Z7801,Z3234,Z3234⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4358,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1772,(R Z6790 u77 77),Z1772,Z1772⟩,⟨(R u48 Z2465 48),(R Z7446 u77 77),(R u48 Z2465 48),(R u48 Z2465 48)⟩,Z3452⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3761,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R (R (R Z1197 u83 83) u85 85) u119 119),Z4590,(R (R (R Z1197 u83 83) u85 85) u119 119),(R (R (R Z1197 u83 83) u85 85) u119 119)⟩,⟨(R (R Z2028 u99 99) u119 119),(R (R Z6988 u89 89) u119 119),(R (R Z2028 u99 99) u119 119),(R (R Z2028 u99 99) u119 119)⟩,⟨Z2807,(R (R (R Z7584 u83 83) u89 89) u119 119),Z2807,Z2807⟩⟩,⟨⟨Z309,Z4022,Z309,Z309⟩,⟨(R (R Z1412 u83 83) u89 89),Z4971,(R (R Z1412 u83 83) u89 89),(R (R Z1412 u83 83) u89 89)⟩,⟨Z2204,Z7132,Z2204,Z2204⟩,⟨(R u116 Z3093 116),(R Z7717 u89 89),(R u116 Z3093 116),(R u116 Z3093 116)⟩⟩,⟨⟨(R Z563 u67 67),Z4210,(R Z563 u67 67),(R Z563 u67 67)⟩,⟨(R u32 Z1577 32),(R (R Z6434 u83 83) u119 119),(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R Z2345 u77 77),(R Z7368 u99 99),(R Z2345 u77 77),(R Z2345 u77 77)⟩,(R u112 (R u96 Z3300 96) 112)⟩,⟨⟨Z934,Z4406,Z934,Z934⟩,⟨(R u116 Z1858 116),(R (R Z6835 u89 89) u119 119),(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R u113 Z2517 113),(R Z7466 u77 77),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3500⟩⟩,⟨⟨⟨(R Z165 u2 2),Z3842,(R Z165 u2 2),(R Z165 u2 2)⟩,⟨(R u96 Z1235 96),Z4630,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u112 Z2065 112),(R Z7018 u119 119),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u113 Z2936 113),(R (R Z7602 u83 83) u99 99),(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨Z375,Z4068,Z375,Z375⟩,⟨(R u96 Z1450 96),Z5158,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R Z2237 u99 99),(R Z7167 u119 119),(R Z2237 u99 99),(R Z2237 u99 99)⟩,⟨Z3145,(R Z7744 u119 119),Z3145,Z3145⟩⟩,⟨⟨Z628,Z4254,Z628,Z628⟩,⟨Z1624,Z6717,Z1624,Z1624⟩,⟨(R u112 Z2385 112),Z7397,(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3339⟩,⟨⟨(R Z1012 u52 52),Z4466,(R Z1012 u52 52),(R Z1012 u52 52)⟩,⟨Z1922,Z6887,Z1922,Z1922⟩,⟨(R u51 (R u49 Z2587 49) 51),(R Z7493 u83 83),(R u51 (R u49 Z2587 49) 51),(R u51 (R u49 Z2587 49) 51)⟩,Z3560⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3871,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨Z1312,Z4668,Z1312,Z1312⟩,⟨Z2116,(R (R Z7071 u77 77) u89 89),Z2116,Z2116⟩,⟨Z2995,(R Z7626 u83 83),Z2995,Z2995⟩⟩,⟨⟨Z405,Z4110,Z405,Z405⟩,⟨(R u21 Z1486 21),Z5632,(R u21 Z1486 21),(R u21 Z1486 21)⟩,⟨(R u112 Z2269 112),(R Z7311 u99 99),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3190,(R Z7774 u99 99),Z3190,Z3190⟩⟩,⟨⟨Z735,Z4302,Z735,Z735⟩,⟨Z1712,Z6745,Z1712,Z1712⟩,⟨(R u48 Z2410 48),(R (R Z7416 u77 77) u83 83),(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3417⟩,⟨⟨Z1095,Z4514,Z1095,Z1095⟩,⟨Z1955,(R (R Z6935 u77 77) u89 89),Z1955,Z1955⟩,⟨(R u116 (R Z2678 u115 115) 116),Z7524,(R u116 (R Z2678 u115 115) 116),(R u116 (R Z2678 u115 115) 116)⟩,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3697,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1146 u85 85),Z4560,(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨Z1989,(R (R Z6962 u83 83) u99 99),Z1989,Z1989⟩,⟨Z2782,Z7558,Z2782,Z2782⟩⟩,⟨⟨Z287,Z3982,Z287,Z287⟩,⟨Z1375,Z4732,Z1375,Z1375⟩,⟨Z2179,(R (R Z7103 u83 83) u119 119),Z2179,Z2179⟩,⟨(R Z3051 u115 115),(R (R Z7703 u89 89) u99 99),(R Z3051 u115 115),(R Z3051 u115 115)⟩⟩,⟨⟨(R Z536 u9 9),Z4170,(R Z536 u9 9),(R Z536 u9 9)⟩,⟨(R u96 Z1549 96),(R (R Z6315 u77 77) u99 99),(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2314,(R (R Z7349 u89 89) u119 119),Z2314,Z2314⟩,⟨Z3250,(R Z7813 u119 119),Z3250,Z3250⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4374,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1783,Z6803,Z1783,Z1783⟩,⟨(R u112 Z2473 112),(R Z7452 u77 77),(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3460⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3810,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u32 Z1203 32),Z4600,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u48 Z2035 48),(R Z6992 u99 99),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R Z2865 u52 52),(R (R Z7588 u83 83) u99 99),(R Z2865 u52 52),(R Z2865 u52 52)⟩⟩,⟨⟨Z320,Z4030,Z320,Z320⟩,⟨(R u32 Z1419 32),Z4992,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2211,(R Z7140 u99 99),Z2211,Z2211⟩,⟨Z3108,(R (R Z7728 u89 89) u119 119),Z3108,Z3108⟩⟩,⟨⟨(R u10 Z580 10),Z4222,(R u10 Z580 10),(R u10 Z580 10)⟩,⟨(R u32 Z1581 32),(R Z6506 u89 89),(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2350 48),Z7375,(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3317⟩,⟨⟨Z944,Z4418,Z944,Z944⟩,⟨(R u116 Z1864 116),Z6841,(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨(R (R u113 Z2521 113) u115 115),(R Z7471 u77 77),(R (R u113 Z2521 113) u115 115),(R (R u113 Z2521 113) u115 115)⟩,Z3514⟩⟩,⟨⟨⟨Z186,Z3854,Z186,Z186⟩,⟨(R u96 Z1242 96),Z4640,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u112 Z2073 112),Z7029,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2962,(R Z7607 u83 83),Z2962,Z2962⟩⟩,⟨⟨Z380,Z4080,Z380,Z380⟩,⟨(R u96 Z1457 96),Z5241,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R Z2241 u99 99),(R (R Z7294 u77 77) u83 83),(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨Z3154,(R Z7750 u119 119),Z3154,Z3154⟩⟩,⟨⟨(R Z644 u9 9),Z4266,(R Z644 u9 9),(R Z644 u9 9)⟩,⟨(R u32 Z1639 32),(R Z6722 u99 99),(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R u112 Z2389 112),(R (R Z7402 u77 77) u99 99),(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3375⟩,⟨⟨(R u116 Z1028 116),Z4482,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨Z1931,Z6896,Z1931,Z1931⟩,⟨(R u51 (R u49 Z2591 49) 51),(R Z7499 u83 83),(R u51 (R u49 Z2591 49) 51),(R u51 (R u49 Z2591 49) 51)⟩,Z3577⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3875,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R u10 Z1317 10),Z4678,(R u10 Z1317 10),(R u10 Z1317 10)⟩,⟨Z2133,(R (R Z7078 u77 77) u119 119),Z2133,Z2133⟩,⟨Z2999,(R Z7630 u83 83),Z2999,Z2999⟩⟩,⟨⟨(R u10 Z472 10),Z4122,(R u10 Z472 10),(R u10 Z472 10)⟩,⟨(R (R (R Z1517 u77 77) u85 85) u89 89),Z5658,(R (R (R Z1517 u77 77) u85 85) u89 89),(R (R (R Z1517 u77 77) u85 85) u89 89)⟩,⟨(R u112 Z2279 112),(R Z7316 u119 119),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3201,(R Z7779 u99 99),Z3201,Z3201⟩⟩,⟨⟨Z767,Z4314,Z767,Z767⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),(R Z6768 u89 89),(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2430 112),(R (R Z7422 u77 77) u83 83),(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3427⟩,⟨⟨(R u21 Z1102 21),Z4522,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨Z1959,(R Z6939 u77 77),Z1959,Z1959⟩,⟨(R u113 Z2724 113),(R Z7531 u99 99),(R u113 Z2724 113),(R u113 Z2724 113)⟩,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3706,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u21 Z1152 21),Z4568,(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨Z1999,(R Z6968 u83 83),Z1999,Z1999⟩,⟨Z2786,(R Z7563 u119 119),Z2786,Z2786⟩⟩,⟨⟨Z294,Z3994,Z294,Z294⟩,⟨Z1381,Z4904,Z1381,Z1381⟩,⟨(R Z2186 u74 74),(R Z7118 u89 89),(R Z2186 u74 74),(R Z2186 u74 74)⟩,⟨Z3075,(R (R Z7708 u89 89) u119 119),Z3075,Z3075⟩⟩,⟨⟨Z545,Z4184,Z545,Z545⟩,⟨(R u96 Z1559 96),Z6393,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2327,Z7357,Z2327,Z2327⟩,⟨(R Z3259 u119 119),Z7832,(R Z3259 u119 119),(R Z3259 u119 119)⟩⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z4388,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨Z1818,(R (R Z6809 u83 83) u99 99),Z1818,Z1818⟩,⟨(R u112 Z2481 112),(R (R (R Z7457 u77 77) u99 99) u119 119),(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3465⟩⟩,⟨⟨⟨Z149,Z3823,Z149,Z149⟩,⟨(R u32 Z1212 32),Z4610,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u48 Z2044 48),Z6998,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2882,(R (R Z7593 u83 83) u119 119),Z2882,Z2882⟩⟩,⟨⟨Z336,Z4042,Z336,Z336⟩,⟨(R u32 Z1426 32),Z5001,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2218,(R Z7144 u99 99),Z2218,Z2218⟩,⟨(R Z3128 u57 57),(R Z7733 u99 99),(R Z3128 u57 57),(R Z3128 u57 57)⟩⟩,⟨⟨(R Z612 u74 74),Z4230,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨(R u96 Z1601 96),Z6541,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2361 48),Z7381,(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3323⟩,⟨⟨(R u51 Z955 51),Z4434,(R u51 Z955 51),(R u51 Z955 51)⟩,⟨(R (R Z1894 u33 33) u53 53),(R Z6851 u99 99),(R (R Z1894 u33 33) u53 53),(R (R Z1894 u33 33) u53 53)⟩,⟨(R u116 (R u113 Z2552 113) 116),(R Z7482 u77 77),(R u116 (R u113 Z2552 113) 116),(R u116 (R u113 Z2552 113) 116)⟩,Z3522⟩⟩,⟨⟨⟨(R Z190 u67 67),Z3861,(R Z190 u67 67),(R Z190 u67 67)⟩,⟨Z1255,Z4650,Z1255,Z1255⟩,⟨Z2083,(R Z7055 u83 83),Z2083,Z2083⟩,⟨(R (R Z2970 u50 50) u57 57),(R Z7613 u83 83),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨Z386,Z4090,Z386,Z386⟩,⟨Z1472,Z5252,Z1472,Z1472⟩,⟨(R u48 Z2248 48),(R Z7300 u77 77),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3158,(R Z7759 u119 119),Z3158,Z3158⟩⟩,⟨⟨(R u10 Z678 10),Z4278,(R u10 Z678 10),(R u10 Z678 10)⟩,⟨(R u96 Z1645 96),Z6729,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2402 48),(R (R Z7407 u77 77) u119 119),(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3392⟩,⟨⟨(R u116 Z1034 116),Z4490,(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨Z1942,(R Z6917 u77 77),Z1942,Z1942⟩,⟨(R u116 Z2670 116),(R Z7515 u89 89),(R u116 Z2670 116),(R u116 Z2670 116)⟩,Z3614⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3879,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1348,Z4690,Z1348,Z1348⟩,⟨Z2141,(R Z7084 u89 89),Z2141,Z2141⟩,⟨Z3009,(R Z7689 u89 89),Z3009,Z3009⟩⟩,⟨⟨(R u10 (R (R Z481 u2 2) u9 9) 10),Z4138,(R u10 (R (R Z481 u2 2) u9 9) 10),(R u10 (R (R Z481 u2 2) u9 9) 10)⟩,⟨(R u32 Z1521 32),Z5800,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u112 Z2286 112),(R (R Z7323 u83 83) u99 99),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3206,(R Z7788 u99 99),Z3206,Z3206⟩⟩,⟨⟨(R Z772 u77 77),Z4330,(R Z772 u77 77),(R Z772 u77 77)⟩,⟨Z1756,Z6772,Z1756,Z1756⟩,⟨(R u112 Z2434 112),(R (R Z7437 u77 77) u89 89),(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3437⟩,⟨⟨Z1121,Z4530,Z1121,Z1121⟩,⟨Z1966,(R Z6946 u83 83),Z1966,Z1966⟩,⟨Z2749,(R Z7536 u99 99),Z2749,Z2749⟩,Z3656⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3666,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1139,Z4542,Z1139,Z1139⟩,⟨Z1971,Z6952,Z1971,Z1971⟩,⟨(R (R Z2759 u50 50) u53 53),Z7543,(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩⟩,⟨⟨Z263,Z3884,Z263,Z263⟩,⟨(R (R Z1357 u74 74) u89 89),Z4706,(R (R Z1357 u74 74) u89 89),(R (R Z1357 u74 74) u89 89)⟩,⟨(R u10 Z2156 10),Z7092,(R u10 Z2156 10),(R u10 Z2156 10)⟩,⟨Z3032,(R Z7695 u89 89),Z3032,Z3032⟩⟩,⟨⟨Z519,Z4152,Z519,Z519⟩,⟨(R u32 Z1532 32),(R Z6155 u119 119),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2302,(R Z7330 u83 83),Z2302,Z2302⟩,⟨Z3222,(R Z7795 u99 99),Z3222,Z3222⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4346,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1763,(R Z6779 u77 77),Z1763,Z1763⟩,⟨(R u48 Z2456 48),(R (R Z7443 u77 77) u89 89),(R u48 Z2456 48),(R u48 Z2456 48)⟩,Z3447⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3758,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1173,Z4582,Z1173,Z1173⟩,⟨(R Z2025 u99 99),(R Z6984 u89 89),(R Z2025 u99 99),(R Z2025 u99 99)⟩,⟨Z2797,(R (R Z7580 u83 83) u89 89),Z2797,Z2797⟩⟩,⟨⟨Z299,Z4014,Z299,Z299⟩,⟨(R (R Z1407 u83 83) u89 89),Z4929,(R (R Z1407 u83 83) u89 89),(R (R Z1407 u83 83) u89 89)⟩,⟨Z2198,(R (R Z7124 u89 89) u119 119),Z2198,Z2198⟩,⟨(R u116 Z3086 116),(R (R Z7714 u89 89) u119 119),(R u116 Z3086 116),(R u116 Z3086 116)⟩⟩,⟨⟨(R Z559 u67 67),Z4198,(R Z559 u67 67),(R Z559 u67 67)⟩,⟨(R u32 Z1574 32),(R (R Z6415 u83 83) u99 99),(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2338,(R Z7365 u99 99),Z2338,Z2338⟩,(R u48 (R u32 Z3280 32) 48)⟩,⟨⟨Z931,Z4398,Z931,Z931⟩,⟨(R Z1844 u52 52),(R Z6816 u83 83),(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R u113 Z2510 113),(R Z7463 u77 77),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3493⟩⟩,⟨⟨⟨Z161,Z3830,Z161,Z161⟩,⟨(R u32 Z1221 32),Z4624,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u112 Z2058 112),(R Z7007 u99 99),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u113 Z2927 113),(R (R Z7598 u83 83) u99 99),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R Z352 u67 67),Z4062,(R Z352 u67 67),(R Z352 u67 67)⟩,⟨(R u96 Z1444 96),Z5125,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2231,(R Z7154 u119 119),Z2231,Z2231⟩,⟨Z3134,(R Z7740 u99 99),Z3134,Z3134⟩⟩,⟨⟨Z622,Z4242,Z622,Z622⟩,⟨(R u96 Z1606 96),(R Z6613 u119 119),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2376 112),(R Z7393 u119 119),(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3333⟩,⟨⟨Z991,Z4454,Z991,Z991⟩,⟨Z1918,Z6875,Z1918,Z1918⟩,⟨(R u113 Z2557 113),(R (R Z7490 u83 83) u89 89),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3553⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3868,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1307,Z4662,Z1307,Z1307⟩,⟨Z2110,Z7066,Z2110,Z2110⟩,⟨Z2991,(R (R Z7623 u83 83) u119 119),Z2991,Z2991⟩⟩,⟨⟨Z401,Z4100,Z401,Z401⟩,⟨(R u21 Z1483 21),Z5609,(R u21 Z1483 21),(R u21 Z1483 21)⟩,⟨(R u48 Z2259 48),(R Z7306 u77 77),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3182,(R Z7769 u99 99),Z3182,Z3182⟩⟩,⟨⟨(R (R Z720 u74 74) u77 77),Z4290,(R (R Z720 u74 74) u77 77),(R (R Z720 u74 74) u77 77)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6737 u89 89),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u48 Z2407 48),(R (R Z7413 u77 77) u83 83),(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3399⟩,⟨⟨(R (R u21 (R Z1065 u17 17) 21) u53 53),Z4506,(R (R u21 (R Z1065 u17 17) 21) u53 53),(R (R u21 (R Z1065 u17 17) 21) u53 53)⟩,⟨Z1951,Z6930,Z1951,Z1951⟩,⟨(R u116 (R Z2675 u115 115) 116),(R Z7521 u89 89),(R u116 (R Z2675 u115 115) 116),(R u116 (R Z2675 u115 115) 116)⟩,Z3619⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3675,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1143 u85 85),Z4554,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨Z1975,Z6958,Z1975,Z1975⟩,⟨Z2776,Z7549,Z2776,Z2776⟩⟩,⟨⟨(R Z270 u2 2),Z3976,(R Z270 u2 2),(R Z270 u2 2)⟩,⟨Z1371,Z4722,Z1371,Z1371⟩,⟨Z2168,(R Z7099 u83 83),Z2168,Z2168⟩,⟨(R Z3047 u115 115),(R (R Z7700 u89 89) u99 99),(R Z3047 u115 115),(R Z3047 u115 115)⟩⟩,⟨⟨Z531,Z4164,Z531,Z531⟩,⟨(R u96 Z1546 96),(R (R Z6297 u77 77) u83 83),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2310,(R Z7345 u89 89),Z2310,Z2310⟩,⟨Z3235,(R Z7808 u119 119),Z3235,Z3235⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4362,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u51 Z1773 51),(R Z6793 u83 83),(R u51 Z1773 51),(R u51 Z1773 51)⟩,⟨(R u48 Z2469 48),(R Z7448 u77 77),(R u48 Z2469 48),(R u48 Z2469 48)⟩,Z3454⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3762,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R (R Z1199 u83 83) u119 119),Z4592,(R (R Z1199 u83 83) u119 119),(R (R Z1199 u83 83) u119 119)⟩,⟨(R (R Z2029 u99 99) u119 119),(R Z6989 u89 89),(R (R Z2029 u99 99) u119 119),(R (R Z2029 u99 99) u119 119)⟩,⟨Z2840,(R (R Z7585 u83 83) u89 89),Z2840,Z2840⟩⟩,⟨⟨Z310,Z4024,Z310,Z310⟩,⟨Z1413,Z4979,Z1413,Z1413⟩,⟨Z2205,(R Z7133 u119 119),Z2205,Z2205⟩,⟨(R u116 Z3098 116),(R Z7724 u89 89),(R u116 Z3098 116),(R u116 Z3098 116)⟩⟩,⟨⟨(R Z564 u67 67),Z4212,(R Z564 u67 67),(R Z564 u67 67)⟩,⟨(R u32 Z1578 32),(R (R Z6436 u83 83) u119 119),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R Z2346 u77 77),(R Z7369 u99 99),(R Z2346 u77 77),(R Z2346 u77 77)⟩,(R u112 (R u96 Z3306 96) 112)⟩,⟨⟨Z941,Z4410,Z941,Z941⟩,⟨Z1859,(R Z6836 u89 89),Z1859,Z1859⟩,⟨(R u113 Z2518 113),(R Z7467 u77 77),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3508⟩⟩,⟨⟨⟨Z182,Z3847,Z182,Z182⟩,⟨(R u96 Z1236 96),Z4632,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u112 Z2067 112),Z7019,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2946,(R (R Z7603 u83 83) u99 99),Z2946,Z2946⟩⟩,⟨⟨Z377,Z4070,Z377,Z377⟩,⟨(R u96 Z1451 96),Z5163,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2238,(R Z7168 u119 119),Z2238,Z2238⟩,⟨Z3147,Z7745,Z3147,Z3147⟩⟩,⟨⟨Z634,Z4258,Z634,Z634⟩,⟨(R u32 Z1630 32),(R Z6718 u83 83),(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨(R u112 Z2386 112),(R (R Z7398 u77 77) u83 83),(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3351⟩,⟨⟨(R Z1014 u52 52),Z4470,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨Z1923,(R Z6888 u83 83),Z1923,Z1923⟩,⟨(R u51 (R u49 Z2588 49) 51),(R Z7494 u83 83),(R u51 (R u49 Z2588 49) 51),(R u51 (R u49 Z2588 49) 51)⟩,Z3561⟩⟩,⟨⟨⟨(R u21 (R u1 Z206 1) 21),Z3872,(R u21 (R u1 Z206 1) 21),(R u21 (R u1 Z206 1) 21)⟩,⟨(R u10 Z1313 10),Z4670,(R u10 Z1313 10),(R u10 Z1313 10)⟩,⟨Z2122,(R (R Z7073 u77 77) u99 99),Z2122,Z2122⟩,⟨Z2996,(R (R Z7627 u83 83) u119 119),Z2996,Z2996⟩⟩,⟨⟨(R u65 Z447 65),Z4114,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1489,Z5634,Z1489,Z1489⟩,⟨(R u112 Z2273 112),Z7312,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3191,(R Z7775 u99 99),Z3191,Z3191⟩⟩,⟨⟨Z747,Z4306,Z747,Z747⟩,⟨Z1723,(R Z6764 u77 77),Z1723,Z1723⟩,⟨(R u48 Z2411 48),(R (R (R Z7419 u77 77) u83 83) u119 119),(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3418⟩,⟨⟨(R u21 Z1096 21),Z4516,(R u21 Z1096 21),(R u21 Z1096 21)⟩,⟨Z1956,(R Z6936 u77 77),Z1956,Z1956⟩,⟨(R u116 (R Z2679 u115 115) 116),Z7526,(R u116 (R Z2679 u115 115) 116),(R u116 (R Z2679 u115 115) 116)⟩,Z3637⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3701,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1148,Z4562,Z1148,Z1148⟩,⟨Z1990,(R Z6963 u83 83),Z1990,Z1990⟩,⟨Z2783,Z7560,Z2783,Z2783⟩⟩,⟨⟨Z288,Z3986,Z288,Z288⟩,⟨Z1376,Z4734,Z1376,Z1376⟩,⟨Z2183,(R Z7104 u83 83),Z2183,Z2183⟩,⟨Z3052,(R (R Z7704 u89 89) u99 99),Z3052,Z3052⟩⟩,⟨⟨(R Z538 u9 9),Z4174,(R Z538 u9 9),(R Z538 u9 9)⟩,⟨(R u96 Z1556 96),Z6389,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2315,(R Z7350 u89 89),Z2315,Z2315⟩,⟨Z3253,Z7817,Z3253,Z3253⟩⟩,⟨⟨Z883,Z4378,Z883,Z883⟩,⟨(R u51 Z1784 51),Z6804,(R u51 Z1784 51),(R u51 Z1784 51)⟩,⟨(R u112 Z2474 112),(R (R Z7453 u77 77) u99 99),(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3462⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3813,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u32 Z1206 32),Z4602,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u48 Z2038 48),Z6994,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R Z2866 u52 52),(R Z7589 u83 83),(R Z2866 u52 52),(R Z2866 u52 52)⟩⟩,⟨⟨Z326,Z4032,Z326,Z326⟩,⟨(R u32 Z1420 32),Z4994,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2212,(R (R Z7141 u99 99) u119 119),Z2212,Z2212⟩,⟨Z3109,(R (R Z7729 u89 89) u119 119),Z3109,Z3109⟩⟩,⟨⟨Z590,Z4224,Z590,Z590⟩,⟨(R u32 Z1582 32),(R Z6521 u89 89),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2351 48),Z7376,(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3319⟩,⟨⟨(R u51 Z945 51),Z4422,(R u51 Z945 51),(R u51 Z945 51)⟩,⟨(R Z1866 u99 99),(R Z6844 u119 119),(R Z1866 u99 99),(R Z1866 u99 99)⟩,⟨(R u116 (R u113 Z2549 113) 116),(R Z7472 u77 77),(R u116 (R u113 Z2549 113) 116),(R u116 (R u113 Z2549 113) 116)⟩,Z3515⟩⟩,⟨⟨⟨Z187,Z3858,Z187,Z187⟩,⟨(R u96 Z1244 96),Z4642,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u112 Z2074 112),Z7030,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z2965,(R (R Z7608 u83 83) u119 119),Z2965,Z2965⟩⟩,⟨⟨Z382,Z4082,Z382,Z382⟩,⟨(R u96 Z1458 96),Z5247,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2242,(R (R Z7296 u77 77) u89 89),Z2242,Z2242⟩,⟨Z3155,Z7751,Z3155,Z3155⟩⟩,⟨⟨Z671,Z4270,Z671,Z671⟩,⟨(R u32 Z1642 32),Z6723,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2390 112),(R Z7403 u77 77),(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3378⟩,⟨⟨Z1029,Z4484,Z1029,Z1029⟩,⟨Z1934,(R Z6897 u119 119),Z1934,Z1934⟩,⟨(R u116 Z2665 116),(R Z7512 u89 89),(R u116 Z2665 116),(R u116 Z2665 116)⟩,Z3579⟩⟩,⟨⟨⟨(R u21 (R u1 Z213 1) 21),Z3876,(R u21 (R u1 Z213 1) 21),(R u21 (R u1 Z213 1) 21)⟩,⟨(R u10 Z1321 10),Z4682,(R u10 Z1321 10),(R u10 Z1321 10)⟩,⟨Z2134,(R Z7080 u77 77),Z2134,Z2134⟩,⟨Z3005,(R Z7631 u83 83),Z3005,Z3005⟩⟩,⟨⟨(R u10 Z475 10),Z4126,(R u10 Z475 10),(R u10 Z475 10)⟩,⟨(R (R (R Z1518 u77 77) u85 85) u89 89),Z5661,(R (R (R Z1518 u77 77) u85 85) u89 89),(R (R (R Z1518 u77 77) u85 85) u89 89)⟩,⟨(R u112 Z2280 112),Z7317,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3202,(R Z7780 u99 99),Z3202,Z3202⟩⟩,⟨⟨Z768,Z4318,Z768,Z768⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z6769,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2431 112),(R (R Z7434 u77 77) u89 89),(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3432⟩,⟨⟨(R u21 Z1105 21),Z4524,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨Z1960,(R Z6941 u77 77),Z1960,Z1960⟩,⟨(R (R Z2731 u85 85) u119 119),(R Z7532 u99 99),(R (R Z2731 u85 85) u119 119),(R (R Z2731 u85 85) u119 119)⟩,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z3716,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u21 Z1159 21),Z4570,(R u21 Z1159 21),(R u21 Z1159 21)⟩,⟨Z2002,(R Z6969 u83 83),Z2002,Z2002⟩,⟨(R u51 Z2793 51),Z7564,(R u51 Z2793 51),(R u51 Z2793 51)⟩⟩,⟨⟨Z295,Z3998,Z295,Z295⟩,⟨Z1383,Z4909,Z1383,Z1383⟩,⟨(R Z2187 u74 74),(R (R Z7119 u89 89) u99 99),(R Z2187 u74 74),(R Z2187 u74 74)⟩,⟨(R Z3077 u52 52),(R Z7709 u89 89),(R Z3077 u52 52),(R Z3077 u52 52)⟩⟩,⟨⟨Z548,Z4186,Z548,Z548⟩,⟨(R u96 Z1560 96),(R (R Z6405 u83 83) u89 89),(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2329,Z7359,Z2329,Z2329⟩,⟨Z3260,(R Z7843 u119 119),Z3260,Z3260⟩⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z4390,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨Z1820,(R Z6811 u83 83),Z1820,Z1820⟩,⟨(R u112 Z2487 112),(R (R Z7458 u77 77) u99 99),(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3467⟩⟩,⟨⟨⟨Z150,Z3826,Z150,Z150⟩,⟨(R u32 Z1215 32),Z4614,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u48 Z2045 48),(R Z7001 u99 99),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u116 Z2885 116),(R Z7594 u83 83),(R u116 Z2885 116),(R u116 Z2885 116)⟩⟩,⟨⟨Z346,Z4046,Z346,Z346⟩,⟨(R u32 Z1430 32),Z5058,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2219,Z7145,Z2219,Z2219⟩,⟨(R (R Z3130 u53 53) u57 57),(R Z7736 u99 99),(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩,⟨⟨(R Z614 u74 74),Z4232,(R Z614 u74 74),(R Z614 u74 74)⟩,⟨(R u96 Z1602 96),Z6557,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2362 48),Z7382,(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3325⟩,⟨⟨(R u51 Z956 51),Z4438,(R u51 Z956 51),(R u51 Z956 51)⟩,⟨(R (R Z1896 u33 33) u53 53),(R (R Z6852 u99 99) u119 119),(R (R Z1896 u33 33) u53 53),(R (R Z1896 u33 33) u53 53)⟩,⟨(R u113 Z2553 113),(R (R Z7483 u77 77) u119 119),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3524⟩⟩,⟨⟨⟨(R Z191 u67 67),Z3862,(R Z191 u67 67),(R Z191 u67 67)⟩,⟨(R (R Z1275 u9 9) u17 17),Z4652,(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,⟨Z2084,(R Z7057 u89 89),Z2084,Z2084⟩,⟨(R (R Z2971 u50 50) u57 57),(R (R Z7614 u83 83) u119 119),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨Z389,Z4092,Z389,Z389⟩,⟨(R u21 Z1477 21),Z5256,(R u21 Z1477 21),(R u21 Z1477 21)⟩,⟨(R u48 Z2249 48),(R Z7302 u77 77),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3163,Z7760,Z3163,Z3163⟩⟩,⟨⟨Z695,Z4282,Z695,Z695⟩,⟨(R u96 Z1648 96),Z6732,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2403 48),(R Z7408 u77 77),(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3393⟩,⟨⟨(R u116 Z1035 116),Z4492,(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨Z1943,(R Z6921 u89 89),Z1943,Z1943⟩,⟨(R u116 Z2671 116),(R Z7517 u89 89),(R u116 Z2671 116),(R u116 Z2671 116)⟩,Z3615⟩⟩,⟨⟨⟨Z247,Z3880,Z247,Z247⟩,⟨Z1351,Z4692,Z1351,Z1351⟩,⟨Z2144,(R Z7086 u99 99),Z2144,Z2144⟩,⟨(R u51 Z3016 51),(R Z7690 u89 89),(R u51 Z3016 51),(R u51 Z3016 51)⟩⟩,⟨⟨(R u10 (R (R Z483 u2 2) u9 9) 10),Z4142,(R u10 (R (R Z483 u2 2) u9 9) 10),(R u10 (R (R Z483 u2 2) u9 9) 10)⟩,⟨(R u32 Z1522 32),Z5955,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u112 Z2287 112),(R Z7324 u83 83),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3207,(R Z7789 u99 99),Z3207,Z3207⟩⟩,⟨⟨(R Z773 u77 77),Z4334,(R Z773 u77 77),(R Z773 u77 77)⟩,⟨Z1759,Z6774,Z1759,Z1759⟩,⟨(R u112 Z2435 112),(R (R Z7439 u77 77) u89 89),(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3439⟩,⟨⟨Z1133,Z4532,Z1133,Z1133⟩,⟨Z1967,(R Z6948 u89 89),Z1967,Z1967⟩,⟨Z2750,(R Z7537 u99 99),Z2750,Z2750⟩,Z3660⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3668,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1140,Z4546,Z1140,Z1140⟩,⟨Z1972,Z6954,Z1972,Z1972⟩,⟨Z2768,Z7545,Z2768,Z2768⟩⟩,⟨⟨Z267,Z3885,Z267,Z267⟩,⟨(R (R Z1358 u74 74) u89 89),Z4710,(R (R Z1358 u74 74) u89 89),(R (R Z1358 u74 74) u89 89)⟩,⟨Z2164,(R (R Z7096 u83 83) u89 89),Z2164,Z2164⟩,⟨Z3035,(R Z7696 u89 89),Z3035,Z3035⟩⟩,⟨⟨Z522,Z4154,Z522,Z522⟩,⟨(R u32 Z1533 32),(R Z6243 u83 83),(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2304,(R Z7331 u83 83),Z2304,Z2304⟩,⟨Z3232,(R Z7796 u99 99),Z3232,Z3232⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4350,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1770,(R (R Z6780 u77 77) u83 83),Z1770,Z1770⟩,⟨(R u48 Z2458 48),(R (R Z7444 u77 77) u99 99),(R u48 Z2458 48),(R u48 Z2458 48)⟩,Z3449⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3759,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R (R Z1195 u83 83) u85 85),Z4584,(R (R Z1195 u83 83) u85 85),(R (R Z1195 u83 83) u85 85)⟩,⟨(R (R Z2026 u99 99) u119 119),(R Z6985 u89 89),(R (R Z2026 u99 99) u119 119),(R (R Z2026 u99 99) u119 119)⟩,⟨(R u51 Z2805 51),(R (R Z7581 u83 83) u89 89),(R u51 Z2805 51),(R u51 Z2805 51)⟩⟩,⟨⟨Z300,Z4018,Z300,Z300⟩,⟨(R (R Z1408 u83 83) u89 89),Z4935,(R (R Z1408 u83 83) u89 89),(R (R Z1408 u83 83) u89 89)⟩,⟨Z2202,(R Z7128 u99 99),Z2202,Z2202⟩,⟨(R u116 Z3087 116),(R Z7715 u89 89),(R u116 Z3087 116),(R u116 Z3087 116)⟩⟩,⟨⟨(R Z560 u67 67),Z4202,(R Z560 u67 67),(R Z560 u67 67)⟩,⟨(R u32 Z1575 32),(R (R Z6416 u83 83) u99 99),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R Z2343 u77 77),(R (R Z7366 u99 99) u119 119),(R Z2343 u77 77),(R Z2343 u77 77)⟩,(R u48 (R u32 Z3283 32) 48)⟩,⟨⟨Z932,Z4400,Z932,Z932⟩,⟨(R u116 Z1856 116),(R (R Z6830 u89 89) u99 99),(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R u113 Z2515 113),(R (R Z7464 u77 77) u119 119),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3495⟩⟩,⟨⟨⟨(R Z162 u2 2),Z3831,(R Z162 u2 2),(R Z162 u2 2)⟩,⟨(R u96 Z1229 96),Z4626,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u112 Z2061 112),Z7011,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u113 Z2930 113),(R (R Z7600 u83 83) u99 99),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z353,Z4064,Z353,Z353⟩,⟨(R u96 Z1445 96),Z5127,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2234,Z7157,Z2234,Z2234⟩,⟨Z3135,Z7741,Z3135,Z3135⟩⟩,⟨⟨Z626,Z4246,Z626,Z626⟩,⟨(R u96 Z1607 96),Z6641,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2377 112),(R Z7394 u119 119),(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3335⟩,⟨⟨Z992,Z4458,Z992,Z992⟩,⟨Z1919,(R Z6878 u119 119),Z1919,Z1919⟩,⟨(R u113 Z2558 113),(R Z7491 u83 83),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3557⟩⟩,⟨⟨⟨(R u21 (R u1 Z200 1) 21),Z3869,(R u21 (R u1 Z200 1) 21),(R u21 (R u1 Z200 1) 21)⟩,⟨Z1309,Z4664,Z1309,Z1309⟩,⟨Z2112,(R Z7068 u77 77),Z2112,Z2112⟩,⟨Z2993,(R Z7624 u83 83),Z2993,Z2993⟩⟩,⟨⟨Z403,Z4102,Z403,Z403⟩,⟨(R u21 Z1484 21),Z5610,(R u21 Z1484 21),(R u21 Z1484 21)⟩,⟨(R u48 Z2260 48),(R Z7307 u83 83),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3184,(R Z7771 u99 99),Z3184,Z3184⟩⟩,⟨⟨(R Z723 u74 74),Z4294,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6739 u99 99),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u48 Z2408 48),(R (R (R Z7414 u77 77) u83 83) u99 99),(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3412⟩,⟨⟨(R (R u21 (R Z1067 u17 17) 21) u53 53),Z4508,(R (R u21 (R Z1067 u17 17) 21) u53 53),(R (R u21 (R Z1067 u17 17) 21) u53 53)⟩,⟨Z1953,(R Z6932 u77 77),Z1953,Z1953⟩,⟨(R u116 (R Z2676 u115 115) 116),(R Z7522 u99 99),(R u116 (R Z2676 u115 115) 116),(R u116 (R Z2676 u115 115) 116)⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3680,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1144 u85 85),Z4556,(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨Z1976,(R (R Z6960 u83 83) u89 89),Z1976,Z1976⟩,⟨Z2780,Z7551,Z2780,Z2780⟩⟩,⟨⟨(R Z272 u2 2),Z3978,(R Z272 u2 2),(R Z272 u2 2)⟩,⟨Z1373,Z4726,Z1373,Z1373⟩,⟨Z2170,(R Z7100 u83 83),Z2170,Z2170⟩,⟨(R Z3049 u115 115),(R (R (R Z7701 u89 89) u99 99) u119 119),(R Z3049 u115 115),(R Z3049 u115 115)⟩⟩,⟨⟨Z532,Z4166,Z532,Z532⟩,⟨(R u96 Z1547 96),(R (R Z6299 u77 77) u83 83),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2312,(R Z7346 u89 89),Z2312,Z2312⟩,⟨Z3236,Z7809,Z3236,Z3236⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4366,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u51 Z1775 51),(R Z6795 u89 89),(R u51 Z1775 51),(R u51 Z1775 51)⟩,⟨(R u48 Z2471 48),(R Z7450 u77 77),(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3455⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3763,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R (R (R Z1200 u83 83) u85 85) u119 119),Z4594,(R (R (R Z1200 u83 83) u85 85) u119 119),(R (R (R Z1200 u83 83) u85 85) u119 119)⟩,⟨Z2030,(R Z6990 u89 89),Z2030,Z2030⟩,⟨(R Z2862 u52 52),(R (R Z7586 u83 83) u89 89),(R Z2862 u52 52),(R Z2862 u52 52)⟩⟩,⟨⟨Z317,Z4026,Z317,Z317⟩,⟨(R u32 Z1414 32),Z4985,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2209,(R Z7137 u99 99),Z2209,Z2209⟩,⟨Z3101,(R Z7726 u89 89),Z3101,Z3101⟩⟩,⟨⟨Z565,Z4214,Z565,Z565⟩,⟨(R u32 Z1579 32),(R (R Z6497 u89 89) u99 99),(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R Z2347 u77 77),Z7370,(R Z2347 u77 77),(R Z2347 u77 77)⟩,(R u112 (R u96 Z3309 96) 112)⟩,⟨⟨Z942,Z4414,Z942,Z942⟩,⟨(R u116 Z1860 116),(R Z6837 u89 89),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u113 Z2519 113),(R Z7469 u77 77),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3510⟩⟩,⟨⟨⟨Z184,Z3848,Z184,Z184⟩,⟨(R u96 Z1238 96),Z4634,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u112 Z2070 112),(R Z7027 u119 119),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2958,(R (R Z7604 u83 83) u99 99),Z2958,Z2958⟩⟩,⟨⟨Z378,Z4074,Z378,Z378⟩,⟨(R u96 Z1452 96),Z5176,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R Z2239 u99 99),(R Z7169 u119 119),(R Z2239 u99 99),(R Z2239 u99 99)⟩,⟨Z3152,Z7747,Z3152,Z3152⟩⟩,⟨⟨(R Z639 u9 9),Z4260,(R Z639 u9 9),(R Z639 u9 9)⟩,⟨(R u32 Z1632 32),(R Z6720 u89 89),(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u112 Z2387 112),(R (R Z7400 u77 77) u89 89),(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3352⟩,⟨⟨(R Z1015 u52 52),Z4474,(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨Z1924,(R Z6890 u89 89),Z1924,Z1924⟩,⟨(R u51 (R u49 Z2589 49) 51),(R (R Z7497 u83 83) u119 119),(R u51 (R u49 Z2589 49) 51),(R u51 (R u49 Z2589 49) 51)⟩,Z3572⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3873,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u10 Z1315 10),Z4674,(R u10 Z1315 10),(R u10 Z1315 10)⟩,⟨Z2130,(R Z7074 u77 77),Z2130,Z2130⟩,⟨Z2997,(R (R Z7628 u83 83) u119 119),Z2997,Z2997⟩⟩,⟨⟨(R (R (R Z455 u74 74) u77 77) u89 89),Z4116,(R (R (R Z455 u74 74) u77 77) u89 89),(R (R (R Z455 u74 74) u77 77) u89 89)⟩,⟨(R (R (R Z1513 u77 77) u85 85) u89 89),Z5635,(R (R (R Z1513 u77 77) u85 85) u89 89),(R (R (R Z1513 u77 77) u85 85) u89 89)⟩,⟨(R u112 Z2274 112),Z7313,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3192,(R Z7777 u99 99),Z3192,Z3192⟩⟩,⟨⟨Z748,Z4308,Z748,Z748⟩,⟨(R (R Z1733 u33 33) u50 50),Z6765,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u112 Z2428 112),(R (R Z7420 u77 77) u83 83),(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3420⟩,⟨⟨(R u21 Z1100 21),Z4518,(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨Z1957,(R (R Z6937 u77 77) u99 99),Z1957,Z1957⟩,⟨(R u113 Z2712 113),(R Z7527 u119 119),(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3639⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u67 67),Z3703,(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨(R u21 Z1149 21),Z4564,(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨Z1993,(R Z6966 u83 83),Z1993,Z1993⟩,⟨Z2784,(R Z7561 u119 119),Z2784,Z2784⟩⟩,⟨⟨Z289,Z3988,Z289,Z289⟩,⟨Z1378,Z4737,Z1378,Z1378⟩,⟨(R Z2184 u74 74),(R Z7105 u83 83),(R Z2184 u74 74),(R Z2184 u74 74)⟩,⟨(R Z3073 u52 52),(R Z7705 u89 89),(R Z3073 u52 52),(R Z3073 u52 52)⟩⟩,⟨⟨Z539,Z4178,Z539,Z539⟩,⟨(R u96 Z1557 96),Z6390,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2319,(R Z7351 u89 89),Z2319,Z2319⟩,⟨Z3256,Z7824,Z3256,Z3256⟩⟩,⟨⟨Z894,Z4382,Z894,Z894⟩,⟨(R u51 Z1785 51),(R (R Z6807 u83 83) u89 89),(R u51 Z1785 51),(R u51 Z1785 51)⟩,⟨(R u112 Z2477 112),(R (R Z7454 u77 77) u99 99),(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3463⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3816,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u32 Z1209 32),Z4604,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u48 Z2039 48),Z6996,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u116 Z2878 116),(R Z7590 u83 83),(R u116 Z2878 116),(R u116 Z2878 116)⟩⟩,⟨⟨Z334,Z4034,Z334,Z334⟩,⟨(R u32 Z1424 32),Z4996,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2213,(R Z7142 u99 99),Z2213,Z2213⟩,⟨Z3115,(R Z7730 u89 89),Z3115,Z3115⟩⟩,⟨⟨Z600,Z4226,Z600,Z600⟩,⟨(R u96 Z1599 96),(R Z6525 u89 89),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2359 48),(R Z7379 u119 119),(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z3321⟩,⟨⟨(R u51 Z946 51),Z4426,(R u51 Z946 51),(R u51 Z946 51)⟩,⟨Z1871,(R Z6848 u99 99),Z1871,Z1871⟩,⟨(R u116 (R u113 Z2550 113) 116),(R Z7473 u77 77),(R u116 (R u113 Z2550 113) 116),(R u116 (R u113 Z2550 113) 116)⟩,Z3517⟩⟩,⟨⟨⟨(R Z188 u67 67),Z3859,(R Z188 u67 67),(R Z188 u67 67)⟩,⟨(R u96 Z1245 96),Z4646,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u112 Z2076 112),(R Z7032 u119 119),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R (R Z2967 u50 50) u57 57),(R Z7610 u83 83),(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩⟩,⟨⟨Z383,Z4084,Z383,Z383⟩,⟨Z1466,Z5248,Z1466,Z1466⟩,⟨(R u48 Z2243 48),(R (R Z7298 u77 77) u99 99),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3156,Z7752,Z3156,Z3156⟩⟩,⟨⟨(R u10 Z676 10),Z4274,(R u10 Z676 10),(R u10 Z676 10)⟩,⟨(R u96 Z1643 96),Z6726,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2399,(R Z7404 u77 77),Z2399,Z2399⟩,Z3380⟩,⟨⟨(R u116 Z1030 116),Z4486,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨Z1937,Z6898,Z1937,Z1937⟩,⟨(R u116 Z2666 116),(R (R Z7513 u89 89) u99 99),(R u116 Z2666 116),(R u116 Z2666 116)⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3877,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u10 Z1324 10),Z4686,(R u10 Z1324 10),(R u10 Z1324 10)⟩,⟨Z2135,(R Z7081 u77 77),Z2135,Z2135⟩,⟨Z3006,(R Z7632 u83 83),Z3006,Z3006⟩⟩,⟨⟨(R u10 Z478 10),Z4130,(R u10 Z478 10),(R u10 Z478 10)⟩,⟨Z1519,Z5662,Z1519,Z1519⟩,⟨(R u112 Z2281 112),Z7318,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3204,(R Z7781 u99 99),Z3204,Z3204⟩⟩,⟨⟨Z769,Z4322,Z769,Z769⟩,⟨Z1749,(R Z6770 u99 99),Z1749,Z1749⟩,⟨(R u112 Z2432 112),(R (R (R Z7435 u77 77) u89 89) u99 99),(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3434⟩,⟨⟨Z1113,Z4526,Z1113,Z1113⟩,⟨Z1962,(R Z6943 u77 77),Z1962,Z1962⟩,⟨Z2734,(R Z7534 u99 99),Z2734,Z2734⟩,Z3652⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z3719,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u21 Z1160 21),Z4572,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨Z2007,(R Z6970 u83 83),Z2007,Z2007⟩,⟨(R u51 Z2794 51),Z7565,(R u51 Z2794 51),(R u51 Z2794 51)⟩⟩,⟨⟨Z296,Z4002,Z296,Z296⟩,⟨Z1385,Z4923,Z1385,Z1385⟩,⟨(R Z2188 u74 74),(R Z7120 u89 89),(R Z2188 u74 74),(R Z2188 u74 74)⟩,⟨(R Z3078 u52 52),(R Z7710 u89 89),(R Z3078 u52 52),(R Z3078 u52 52)⟩⟩,⟨⟨Z550,Z4190,Z550,Z550⟩,⟨(R u96 Z1561 96),(R (R Z6407 u83 83) u89 89),(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2332,Z7360,Z2332,Z2332⟩,⟨(R Z3261 u119 119),(R Z7850 u119 119),(R Z3261 u119 119),(R Z3261 u119 119)⟩⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z4392,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨Z1822,(R Z6813 u83 83),Z1822,Z1822⟩,⟨(R u113 Z2507 113),(R (R Z7459 u77 77) u99 99),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3488⟩⟩,⟨⟨⟨Z158,Z3827,Z158,Z158⟩,⟨(R u32 Z1216 32),Z4616,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u48 Z2047 48),(R Z7004 u99 99),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R Z2890 u119 119),(R Z7595 u83 83),(R Z2890 u119 119),(R Z2890 u119 119)⟩⟩,⟨⟨(R Z347 u67 67),Z4050,(R Z347 u67 67),(R Z347 u67 67)⟩,⟨(R u32 Z1431 32),Z5061,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2225,Z7147,Z2225,Z2225⟩,⟨(R (R Z3131 u53 53) u57 57),(R (R Z7737 u99 99) u119 119),(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩,⟨⟨Z616,Z4234,Z616,Z616⟩,⟨(R u96 Z1603 96),(R Z6581 u99 99),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2363 48),Z7389,(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3326⟩,⟨⟨(R Z957 u17 17),Z4442,(R Z957 u17 17),(R Z957 u17 17)⟩,⟨(R (R Z1897 u33 33) u53 53),(R Z6853 u99 99),(R (R Z1897 u33 33) u53 53),(R (R Z1897 u33 33) u53 53)⟩,⟨(R u113 Z2554 113),(R (R Z7484 u77 77) u119 119),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3525⟩⟩,⟨⟨⟨(R Z192 u67 67),Z3863,(R Z192 u67 67),(R Z192 u67 67)⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z4654,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R Z7059 u99 99),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨Z2984,(R Z7615 u83 83),Z2984,Z2984⟩⟩,⟨⟨Z392,Z4094,Z392,Z392⟩,⟨Z1478,Z5436,Z1478,Z1478⟩,⟨(R u48 Z2253 48),(R (R Z7303 u77 77) u119 119),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3179,(R Z7763 u119 119),Z3179,Z3179⟩⟩,⟨⟨Z717,Z4284,Z717,Z717⟩,⟨(R u96 Z1649 96),(R Z6733 u77 77),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2404 48),(R Z7409 u77 77),(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3394⟩,⟨⟨(R Z1036 u83 83),Z4494,(R Z1036 u83 83),(R Z1036 u83 83)⟩,⟨Z1945,(R Z6923 u99 99),Z1945,Z1945⟩,⟨(R u116 Z2672 116),(R (R Z7518 u89 89) u119 119),(R u116 Z2672 116),(R u116 Z2672 116)⟩,Z3616⟩⟩,⟨⟨⟨Z255,Z3881,Z255,Z255⟩,⟨(R (R Z1354 u74 74) u89 89),Z4694,(R (R Z1354 u74 74) u89 89),(R (R Z1354 u74 74) u89 89)⟩,⟨(R u10 Z2145 10),Z7087,(R u10 Z2145 10),(R u10 Z2145 10)⟩,⟨(R u51 Z3017 51),(R Z7692 u89 89),(R u51 Z3017 51),(R u51 Z3017 51)⟩⟩,⟨⟨(R u10 (R (R Z484 u2 2) u9 9) 10),Z4146,(R u10 (R (R Z484 u2 2) u9 9) 10),(R u10 (R (R Z484 u2 2) u9 9) 10)⟩,⟨(R u32 Z1523 32),(R Z6111 u77 77),(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2292,(R Z7325 u83 83),Z2292,Z2292⟩,⟨Z3208,(R (R Z7791 u99 99) u119 119),Z3208,Z3208⟩⟩,⟨⟨(R Z774 u77 77),Z4338,(R Z774 u77 77),(R Z774 u77 77)⟩,⟨Z1760,(R Z6775 u119 119),Z1760,Z1760⟩,⟨(R u112 Z2436 112),(R (R (R Z7440 u77 77) u89 89) u119 119),(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3441⟩,⟨⟨Z1134,Z4534,Z1134,Z1134⟩,⟨Z1968,Z6949,Z1968,Z1968⟩,⟨Z2754,Z7539,Z2754,Z2754⟩,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3670,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1141,Z4548,Z1141,Z1141⟩,⟨Z1973,(R Z6955 u119 119),Z1973,Z1973⟩,⟨Z2774,Z7547,Z2774,Z2774⟩⟩,⟨⟨(R Z268 u2 2),Z3886,(R Z268 u2 2),(R Z268 u2 2)⟩,⟨Z1360,Z4714,Z1360,Z1360⟩,⟨Z2165,(R Z7097 u83 83),Z2165,Z2165⟩,⟨Z3044,(R (R Z7697 u89 89) u99 99),Z3044,Z3044⟩⟩,⟨⟨Z529,Z4158,Z529,Z529⟩,⟨(R u32 Z1534 32),Z6285,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2307,(R Z7343 u89 89),Z2307,Z2307⟩,⟨Z3233,(R Z7799 u119 119),Z3233,Z3233⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4354,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u51 Z1771 51),(R (R Z6782 u77 77) u89 89),(R u51 Z1771 51),(R u51 Z1771 51)⟩,⟨(R u48 Z2460 48),(R Z7445 u77 77),(R u48 Z2460 48),(R u48 Z2460 48)⟩,Z3451⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3760,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R (R Z1196 u83 83) u85 85) u119 119),Z4586,(R (R (R Z1196 u83 83) u85 85) u119 119),(R (R (R Z1196 u83 83) u85 85) u119 119)⟩,⟨(R Z2027 u119 119),(R Z6987 u89 89),(R Z2027 u119 119),(R Z2027 u119 119)⟩,⟨(R u51 Z2806 51),(R (R Z7583 u83 83) u89 89),(R u51 Z2806 51),(R u51 Z2806 51)⟩⟩,⟨⟨Z308,Z4020,Z308,Z308⟩,⟨(R (R Z1410 u83 83) u89 89),Z4936,(R (R Z1410 u83 83) u89 89),(R (R Z1410 u83 83) u89 89)⟩,⟨Z2203,Z7129,Z2203,Z2203⟩,⟨(R u116 Z3092 116),(R Z7716 u89 89),(R u116 Z3092 116),(R u116 Z3092 116)⟩⟩,⟨⟨(R Z562 u67 67),Z4206,(R Z562 u67 67),(R Z562 u67 67)⟩,⟨(R u32 Z1576 32),(R (R Z6433 u83 83) u119 119),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R Z2344 u77 77),(R Z7367 u99 99),(R Z2344 u77 77),(R Z2344 u77 77)⟩,(R u48 (R u32 Z3284 32) 48)⟩,⟨⟨Z933,Z4402,Z933,Z933⟩,⟨Z1857,(R Z6832 u89 89),Z1857,Z1857⟩,⟨(R u113 Z2516 113),(R Z7465 u77 77),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3496⟩⟩,⟨⟨⟨(R Z164 u2 2),Z3832,(R Z164 u2 2),(R Z164 u2 2)⟩,⟨(R u96 Z1232 96),Z4628,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u112 Z2064 112),Z7017,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u113 Z2933 113),(R (R (R Z7601 u83 83) u99 99) u119 119),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z354,Z4066,Z354,Z354⟩,⟨(R u96 Z1446 96),Z5146,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R Z2236 u99 99),(R Z7163 u119 119),(R Z2236 u99 99),(R Z2236 u99 99)⟩,⟨Z3141,Z7743,Z3141,Z3141⟩⟩,⟨⟨Z627,Z4250,Z627,Z627⟩,⟨(R u96 Z1608 96),Z6715,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2378 112),Z7395,(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3337⟩,⟨⟨Z1010,Z4462,Z1010,Z1010⟩,⟨Z1920,(R Z6886 u77 77),Z1920,Z1920⟩,⟨(R u51 (R u49 Z2586 49) 51),(R (R Z7492 u83 83) u99 99),(R u51 (R u49 Z2586 49) 51),(R u51 (R u49 Z2586 49) 51)⟩,Z3559⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3870,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u10 Z1310 10),Z4666,(R u10 Z1310 10),(R u10 Z1310 10)⟩,⟨Z2115,(R (R Z7069 u77 77) u83 83),Z2115,Z2115⟩,⟨Z2994,(R Z7625 u83 83),Z2994,Z2994⟩⟩,⟨⟨Z404,Z4106,Z404,Z404⟩,⟨Z1485,Z5626,Z1485,Z1485⟩,⟨(R u48 Z2261 48),(R Z7309 u89 89),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3189,(R (R Z7772 u99 99) u119 119),Z3189,Z3189⟩⟩,⟨⟨Z724,Z4298,Z724,Z724⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6741,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u48 Z2409 48),(R (R Z7415 u77 77) u83 83),(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3415⟩,⟨⟨(R (R u21 (R Z1068 u17 17) 21) u53 53),Z4510,(R (R u21 (R Z1068 u17 17) 21) u53 53),(R (R u21 (R Z1068 u17 17) 21) u53 53)⟩,⟨Z1954,(R (R Z6933 u77 77) u83 83),Z1954,Z1954⟩,⟨(R u116 (R Z2677 u115 115) 116),Z7523,(R u116 (R Z2677 u115 115) 116),(R u116 (R Z2677 u115 115) 116)⟩,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3684,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1145 u85 85),Z4558,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨Z1977,(R Z6961 u83 83),Z1977,Z1977⟩,⟨Z2781,(R Z7557 u119 119),Z2781,Z2781⟩⟩,⟨⟨Z283,Z3980,Z283,Z283⟩,⟨Z1374,Z4730,Z1374,Z1374⟩,⟨Z2176,(R Z7102 u83 83),Z2176,Z2176⟩,⟨(R Z3050 u115 115),(R (R Z7702 u89 89) u99 99),(R Z3050 u115 115),(R Z3050 u115 115)⟩⟩,⟨⟨(R Z533 u9 9),Z4168,(R Z533 u9 9),(R Z533 u9 9)⟩,⟨(R u96 Z1548 96),(R (R Z6307 u77 77) u89 89),(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2313,(R Z7348 u89 89),Z2313,Z2313⟩,⟨Z3249,(R Z7812 u119 119),Z3249,Z3249⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4370,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u51 Z1782 51),(R Z6802 u119 119),(R u51 Z1782 51),(R u51 Z1782 51)⟩,⟨(R u112 Z2472 112),(R Z7451 u77 77),(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3456⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3764,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1201,Z4598,Z1201,Z1201⟩,⟨(R u48 Z2032 48),(R Z6991 u89 89),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2864,(R (R Z7587 u83 83) u89 89),Z2864,Z2864⟩⟩,⟨⟨Z318,Z4028,Z318,Z318⟩,⟨(R u32 Z1418 32),Z4989,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2210,(R Z7138 u99 99),Z2210,Z2210⟩,⟨Z3105,(R (R Z7727 u89 89) u119 119),Z3105,Z3105⟩⟩,⟨⟨(R u10 Z567 10),Z4218,(R u10 Z567 10),(R u10 Z567 10)⟩,⟨(R u32 Z1580 32),(R (R Z6498 u89 89) u99 99),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2348,Z7374,Z2348,Z2348⟩,(R u112 (R u96 Z3310 96) 112)⟩,⟨⟨(R u51 Z943 51),Z4416,(R u51 Z943 51),(R u51 Z943 51)⟩,⟨(R u116 Z1863 116),(R Z6839 u99 99),(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R u113 Z2520 113),(R (R Z7470 u77 77) u119 119),(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3512⟩⟩,⟨⟨⟨Z185,Z3849,Z185,Z185⟩,⟨(R u96 Z1241 96),Z4638,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u112 Z2071 112),Z7028,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2959,(R Z7605 u83 83),Z2959,Z2959⟩⟩,⟨⟨Z379,Z4078,Z379,Z379⟩,⟨(R u96 Z1456 96),Z5235,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R Z2240 u99 99),(R Z7293 u77 77),(R Z2240 u99 99),(R Z2240 u99 99)⟩,⟨Z3153,Z7749,Z3153,Z3153⟩⟩,⟨⟨(R Z643 u9 9),Z4262,(R Z643 u9 9),(R Z643 u9 9)⟩,⟨(R u32 Z1638 32),Z6721,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u112 Z2388 112),(R Z7401 u77 77),(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3372⟩,⟨⟨Z1027,Z4478,Z1027,Z1027⟩,⟨Z1930,(R Z6892 u99 99),Z1930,Z1930⟩,⟨(R u51 (R u49 Z2590 49) 51),(R Z7498 u83 83),(R u51 (R u49 Z2590 49) 51),(R u51 (R u49 Z2590 49) 51)⟩,Z3575⟩⟩,⟨⟨⟨(R u21 (R u1 Z211 1) 21),Z3874,(R u21 (R u1 Z211 1) 21),(R u21 (R u1 Z211 1) 21)⟩,⟨Z1316,Z4676,Z1316,Z1316⟩,⟨Z2131,(R Z7075 u77 77),Z2131,Z2131⟩,⟨Z2998,(R (R Z7629 u83 83) u119 119),Z2998,Z2998⟩⟩,⟨⟨(R u10 Z471 10),Z4118,(R u10 Z471 10),(R u10 Z471 10)⟩,⟨(R (R Z1514 u85 85) u89 89),Z5636,(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨(R u112 Z2275 112),Z7315,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3193,(R (R Z7778 u99 99) u119 119),Z3193,Z3193⟩⟩,⟨⟨Z749,Z4310,Z749,Z749⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),(R Z6766 u83 83),(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2429 112),(R (R Z7421 u77 77) u83 83),(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3424⟩,⟨⟨(R u21 Z1101 21),Z4520,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨Z1958,(R Z6938 u77 77),Z1958,Z1958⟩,⟨(R u113 Z2713 113),Z7528,(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3704,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u21 Z1151 21),Z4566,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨Z1996,(R (R Z6967 u83 83) u119 119),Z1996,Z1996⟩,⟨Z2785,(R Z7562 u119 119),Z2785,Z2785⟩⟩,⟨⟨Z292,Z3990,Z292,Z292⟩,⟨Z1380,Z4743,Z1380,Z1380⟩,⟨(R Z2185 u74 74),(R Z7106 u83 83),(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨(R Z3074 u52 52),(R Z7707 u89 89),(R Z3074 u52 52),(R Z3074 u52 52)⟩⟩,⟨⟨Z544,Z4182,Z544,Z544⟩,⟨(R u96 Z1558 96),Z6391,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2326,Z7355,Z2326,Z2326⟩,⟨(R Z3258 u119 119),(R Z7828 u119 119),(R Z3258 u119 119),(R Z3258 u119 119)⟩⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z4386,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨(R Z1787 u33 33),(R Z6808 u83 83),(R Z1787 u33 33),(R Z1787 u33 33)⟩,⟨(R u112 Z2478 112),(R (R Z7456 u77 77) u99 99),(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3464⟩⟩,⟨⟨⟨Z141,Z3817,Z141,Z141⟩,⟨(R u32 Z1210 32),Z4606,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u48 Z2041 48),(R Z6997 u119 119),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u116 Z2879 116),(R Z7592 u83 83),(R u116 Z2879 116),(R u116 Z2879 116)⟩⟩,⟨⟨Z335,Z4038,Z335,Z335⟩,⟨(R u32 Z1425 32),Z5000,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2214,(R Z7143 u99 99),Z2214,Z2214⟩,⟨Z3121,(R Z7731 u89 89),Z3121,Z3121⟩⟩,⟨⟨Z601,Z4228,Z601,Z601⟩,⟨(R u96 Z1600 96),(R Z6529 u89 89),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2360 48),Z7380,(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3322⟩,⟨⟨(R u51 Z954 51),Z4430,(R u51 Z954 51),(R u51 Z954 51)⟩,⟨Z1873,(R Z6849 u99 99),Z1873,Z1873⟩,⟨(R u116 (R u113 Z2551 113) 116),(R Z7480 u77 77),(R u116 (R u113 Z2551 113) 116),(R u116 (R u113 Z2551 113) 116)⟩,Z3521⟩⟩,⟨⟨⟨(R Z189 u67 67),Z3860,(R Z189 u67 67),(R Z189 u67 67)⟩,⟨(R u96 Z1247 96),Z4648,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2079,(R Z7053 u77 77),Z2079,Z2079⟩,⟨(R (R Z2968 u50 50) u57 57),(R Z7611 u83 83),(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩⟩,⟨⟨Z385,Z4086,Z385,Z385⟩,⟨(R u21 Z1471 21),Z5250,(R u21 Z1471 21),(R u21 Z1471 21)⟩,⟨(R u48 Z2247 48),(R Z7299 u77 77),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3157,Z7753,Z3157,Z3157⟩⟩,⟨⟨(R u10 Z677 10),Z4276,(R u10 Z677 10),(R u10 Z677 10)⟩,⟨(R u96 Z1644 96),(R Z6727 u119 119),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2401,(R Z7406 u77 77),Z2401,Z2401⟩,Z3388⟩,⟨⟨(R u116 Z1031 116),Z4488,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨Z1941,Z6899,Z1941,Z1941⟩,⟨(R u116 Z2668 116),(R Z7514 u89 89),(R u116 Z2668 116),(R u116 Z2668 116)⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3878,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u10 Z1327 10),Z4688,(R u10 Z1327 10),(R u10 Z1327 10)⟩,⟨Z2136,(R Z7082 u83 83),Z2136,Z2136⟩,⟨(R u51 Z3008 51),(R (R Z7688 u89 89) u99 99),(R u51 Z3008 51),(R u51 Z3008 51)⟩⟩,⟨⟨(R u10 (R (R Z480 u2 2) u9 9) 10),Z4134,(R u10 (R (R Z480 u2 2) u9 9) 10),(R u10 (R (R Z480 u2 2) u9 9) 10)⟩,⟨(R u32 Z1520 32),Z5733,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u112 Z2285 112),(R (R Z7321 u83 83) u89 89),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3205,(R (R Z7787 u99 99) u119 119),Z3205,Z3205⟩⟩,⟨⟨(R Z771 u77 77),Z4326,(R Z771 u77 77),(R Z771 u77 77)⟩,⟨Z1750,Z6771,Z1750,Z1750⟩,⟨(R u112 Z2433 112),(R (R Z7436 u77 77) u89 89),(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3436⟩,⟨⟨Z1114,Z4528,Z1114,Z1114⟩,⟨Z1963,(R Z6945 u77 77),Z1963,Z1963⟩,⟨Z2748,(R (R Z7535 u99 99) u119 119),Z2748,Z2748⟩,Z3654⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z3735,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u21 Z1161 21),Z4574,(R u21 Z1161 21),(R u21 Z1161 21)⟩,⟨Z2018,(R Z6982 u89 89),Z2018,Z2018⟩,⟨Z2795,(R (R Z7578 u83 83) u89 89),Z2795,Z2795⟩⟩,⟨⟨Z297,Z4006,Z297,Z297⟩,⟨Z1396,Z4924,Z1396,Z1396⟩,⟨Z2189,(R Z7121 u89 89),Z2189,Z2189⟩,⟨(R u116 Z3080 116),(R Z7711 u89 89),(R u116 Z3080 116),(R u116 Z3080 116)⟩⟩,⟨⟨Z551,Z4192,Z551,Z551⟩,⟨Z1572,(R (R Z6413 u83 83) u99 99),Z1572,Z1572⟩,⟨Z2333,(R Z7362 u99 99),Z2333,Z2333⟩,⟨(R Z3262 u119 119),(R Z7851 u119 119),(R Z3262 u119 119),(R Z3262 u119 119)⟩⟩,⟨⟨Z920,Z4394,Z920,Z920⟩,⟨(R Z1839 u52 52),(R (R Z6814 u83 83) u119 119),(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R u113 Z2508 113),(R (R Z7460 u77 77) u99 99),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3489⟩⟩,⟨⟨⟨Z159,Z3828,Z159,Z159⟩,⟨(R u32 Z1218 32),Z4618,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u48 Z2048 48),(R (R Z7005 u99 99) u119 119),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u113 Z2921 113),(R Z7596 u83 83),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z348 u67 67),Z4054,(R Z348 u67 67),(R Z348 u67 67)⟩,⟨(R u32 Z1432 32),Z5091,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2227,(R Z7148 u119 119),Z2227,Z2227⟩,⟨Z3132,(R Z7738 u99 99),Z3132,Z3132⟩⟩,⟨⟨(R Z617 u74 74),Z4236,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R u96 Z1604 96),(R (R Z6586 u99 99) u119 119),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2364 48),Z7390,(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3327⟩,⟨⟨Z989,Z4446,Z989,Z989⟩,⟨Z1899,Z6866,Z1899,Z1899⟩,⟨(R u113 Z2555 113),(R (R Z7485 u77 77) u119 119),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3531⟩⟩,⟨⟨⟨Z194,Z3864,Z194,Z194⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z4656,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z7060,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨Z2985,(R Z7616 u83 83),Z2985,Z2985⟩⟩,⟨⟨Z398,Z4096,Z398,Z398⟩,⟨(R u21 Z1480 21),Z5583,(R u21 Z1480 21),(R u21 Z1480 21)⟩,⟨(R u48 Z2254 48),(R Z7304 u77 77),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3180,(R Z7765 u119 119),Z3180,Z3180⟩⟩,⟨⟨(R (R Z718 u74 74) u77 77),Z4286,(R (R Z718 u74 74) u77 77),(R (R Z718 u74 74) u77 77)⟩,⟨(R u96 Z1652 96),Z6734,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2405 48),(R Z7410 u77 77),(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3395⟩,⟨⟨(R u21 Z1044 21),Z4498,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨Z1948,Z6927,Z1948,Z1948⟩,⟨(R u116 Z2673 116),(R Z7519 u89 89),(R u116 Z2673 116),(R u116 Z2673 116)⟩,Z3617⟩⟩,⟨⟨⟨Z261,Z3882,Z261,Z261⟩,⟨(R Z1355 u89 89),Z4698,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨(R u10 Z2146 10),Z7090,(R u10 Z2146 10),(R u10 Z2146 10)⟩,⟨Z3018,(R (R Z7693 u89 89) u119 119),Z3018,Z3018⟩⟩,⟨⟨Z512,Z4148,Z512,Z512⟩,⟨(R u32 Z1530 32),(R Z6119 u83 83),(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2295,(R (R Z7328 u83 83) u119 119),Z2295,Z2295⟩,⟨Z3210,(R (R Z7792 u99 99) u119 119),Z3210,Z3210⟩⟩,⟨⟨Z775,Z4342,Z775,Z775⟩,⟨Z1761,Z6776,Z1761,Z1761⟩,⟨(R u112 Z2437 112),(R (R Z7441 u77 77) u89 89),(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3445⟩,⟨⟨Z1137,Z4536,Z1137,Z1137⟩,⟨Z1969,(R Z6950 u99 99),Z1969,Z1969⟩,⟨(R (R Z2755 u50 50) u53 53),Z7541,(R (R Z2755 u50 50) u53 53),(R (R Z2755 u50 50) u53 53)⟩,Z3663⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36884 ok36884)
