import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1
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
private def s38767 : Store4 := (node (node (node (node (node (node (lf 1204363) (lf 3375389) (lf 135247849963540) (lf 1204363)) (node (lf 1062952877965025444) (lf 9371909843336049639448) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 112713566560397) (lf 9371765743541136310324) (lf 112713566560397) (lf 112713566560397)) (node (lf 15638257863) (lf 1157562554328760358) (lf 15638257863) (lf 15638257863))) (node (node (lf 927837190414786698) (lf 3277139) (lf 7305658340891777351716) (lf 927837190414786698)) (node (lf 12819292311) (lf 9371873816738053865500) (lf 12819292311) (lf 12819292311)) (node (lf 185823237144659) (lf 9372026963314640552008) (lf 185823237144659) (lf 185823237144659)) (node (lf 69826572574799) (lf 1157554860700041298) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 50031738724379) (lf 3539325) (lf 111063962566726) (lf 50031738724379)) (node (lf 8523341879) (lf 8043708244528061857822) (lf 8523341879) (lf 8523341879)) (node (lf 135804116066455) (lf 137449759055994) (lf 135804116066455) (lf 135804116066455)) (node (lf 1144050661371592886) (lf 9076545758776975998988) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 8191210140627843104910) (lf 7896134284241535614992) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 8486466157489772093634) (lf 8855355984270085161004) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 8389369933) (lf 1157509776696098838) (lf 8389369933) (lf 8389369933)) (node (lf 2089087) (lf 747680004065902612) (lf 2089087) (lf 2089087)))) (node (node (node (lf 13423149200) (lf 3309863) (lf 91269531746326) (lf 13423149200)) (node (lf 1450033) (lf 8855148809891132719132) (lf 1450033) (lf 1450033)) (node (lf 61028331806795) (lf 9371873831031705026614) (lf 61028331806795) (lf 61028331806795)) (node (lf 132506789404873) (lf 15838576673) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 7674638256168252850316) (lf 3514795) (lf 8707745998485074772004) (lf 7674638256168252850316)) (node (lf 12416639157) (lf 6862945487022662680606) (lf 12416639157) (lf 12416639157)) (node (lf 64327135158293) (lf 9372062994310682837068) (lf 64327135158293) (lf 64327135158293)) (node (lf 111225898279994892218925104) (lf 1157562559026380908) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 120409073901723) (lf 963883583041880142) (lf 129756465823826) (lf 120409073901723)) (node (lf 516145) (lf 9372026940224896368670) (lf 516145) (lf 516145)) (node (lf 8120901657) (lf 1125988426924900364) (lf 8120901657) (lf 8120901657)) (node (lf 136905775456441) (lf 9224254819355742208012) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 11544101029) (lf 7379400274593406222360) (lf 11544101029) (lf 11544101029)) (node (lf 13490512069) (lf 9298276000423524368428) (lf 13490512069) (lf 13490512069)) (node (lf 8523604059) (lf 1125988427595989014) (lf 8523604059) (lf 8523604059)) (node (lf 1153061708849987774) (lf 11006148628) (lf 1153061708849987774) (lf 1153061708849987774)))) (node (node (node (lf 95117487743115) (lf 3350935) (lf 7453367393773962166294) (lf 95117487743115)) (node (lf 11879653521) (lf 7527055294175667142684) (lf 11879653521) (lf 11879653521)) (node (lf 122609439694991) (lf 8043708259921224646714) (lf 122609439694991) (lf 122609439694991)) (node (lf 8255283307) (lf 1157536168062566468) (lf 8255283307) (lf 8255283307))) (node (node (lf 30238650343447) (lf 3309935) (lf 108862791794726) (lf 30238650343447)) (node (lf 12819325083) (lf 8043564129339985739806) (lf 12819325083) (lf 12819325083)) (node (lf 9003002018649834406084) (lf 9372062995410194464846) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1675405039931916340) (lf 675616911396077580) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 51131384569877) (lf 6862891436130552741904) (lf 16778215534) (lf 51131384569877)) (node (lf 1515681) (lf 7896107275837910876200) (lf 1515681) (lf 1515681)) (node (lf 52232909840411) (lf 1157552657113350158) (lf 52232909840411) (lf 52232909840411)) (node (lf 139105067032763) (lf 78072707710990) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 1384489) (lf 9297870665461944008728) (lf 1384489) (lf 1384489)) (node (lf 1486237360290627659) (lf 7600959373956556062766) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 14966972575) (lf 1157560354500165658) (lf 14966972575) (lf 14966972575)) (node (lf 3449251) (lf 1107976775717404692) (lf 3449251) (lf 3449251)))) (node (node (node (lf 43432789811215) (lf 3375433) (lf 127553684439066) (lf 43432789811215)) (node (lf 11363716799950966136852) (lf 7822257242551085383708) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 5436416017) (lf 9150503904843137646664) (lf 5436416017) (lf 5436416017)) (node (lf 13429734148749316948012) (lf 1157559257941311558) (lf 13429734148749316948012) (lf 13429734148749316948012))) (node (node (lf 819742003801809042) (lf 3424633) (lf 9076689888258703278118) (lf 819742003801809042)) (node (lf 12685107357) (lf 7896044219945569435678) (lf 12685107357) (lf 12685107357)) (node (lf 65426780905495) (lf 9150666044325327929434) (lf 65426780905495) (lf 65426780905495)) (node (lf 1684415537923154006) (lf 675616917301673996) (lf 1684415537923154006) (lf 1684415537923154006))) (node (node (lf 52228882915343) (lf 6715398548333900709904) (lf 9224434997425697816650) (lf 52228882915343)) (node (lf 117111747322053) (lf 9298239969427482083368) (lf 117111747322053) (lf 117111747322053)) (node (lf 122610245001371) (lf 1056788) (lf 122610245001371) (lf 122610245001371)) (node (lf 114852675792889672658419804) (lf 91268994875406) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 128105521160357) (lf 7822239225953552613400) (lf 128105521160357) (lf 128105521160357)) (node (lf 1679437) (lf 9298113871936450363438) (lf 1679437) (lf 1679437)) (node (lf 1810649) (lf 11141390374) (lf 1810649) (lf 1810649)) (node (lf 3227925) (lf 1098986069003108372) (lf 3227925) (lf 3227925))))) (node (node (node (node (lf 172045) (lf 3490077) (lf 6125012669280108625942) (lf 172045)) (node (lf 61026184060967) (lf 6198817663272125448220) (lf 61026184060967) (lf 61026184060967)) (node (lf 130306155323589) (lf 8855364995867386429492) (lf 130306155323589) (lf 130306155323589)) (node (lf 15503777959) (lf 13288128545) (lf 15503777959) (lf 15503777959))) (node (node (lf 26939175854093) (lf 3424597) (lf 107763145932836) (lf 26939175854093)) (node (lf 16577388695) (lf 8043744272225569259548) (lf 16577388695) (lf 16577388695)) (node (lf 118211795902611) (lf 8855365009061525962828) (lf 118211795902611) (lf 118211795902611)) (node (lf 69826438324271) (lf 1157560358258262098) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 1270064576834289691) (lf 3441023) (lf 13288456262) (lf 1270064576834289691)) (node (lf 12819325111) (lf 7896161313535881281566) (lf 12819325111) (lf 12819325111)) (node (lf 9076770979996205891734) (lf 9395511308) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 66528440393833) (lf 111060070252556) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 270365) (lf 9371900831738748370960) (lf 270365) (lf 270365)) (node (lf 1035945575865442498) (lf 9371873825534146887724) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 14832853197) (lf 10805755926) (lf 14832853197) (lf 14832853197)) (node (lf 69826975227999) (lf 1107967979624251412) (lf 69826975227999) (lf 69826975227999)))) (node (node (node (lf 10403029131) (lf 3457321) (lf 9076545764274534137878) (lf 10403029131)) (node (lf 3288702993) (lf 6862945485923151052828) (lf 3288702993) (lf 3288702993)) (node (lf 43435743043599) (lf 9371909859828724056118) (lf 43435743043599) (lf 43435743043599)) (node (lf 128108608430249) (lf 1319022) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 1269907) (lf 3228003) (lf 909817292064899108) (lf 1269907)) (node (lf 12416622761) (lf 9297915704756752678942) (lf 12416622761) (lf 12416622761)) (node (lf 64327672045589) (lf 8043744299713359953998) (lf 64327672045589) (lf 64327672045589)) (node (lf 1153054011597586640) (lf 141303753916526) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 8043492070650799079562) (lf 1135043458626453624) (lf 137453047332946) (lf 8043492070650799079562)) (node (lf 1056825) (lf 6715398561528040243240) (lf 1056825) (lf 1056825)) (node (lf 16711885015) (lf 1157507577135939598) (lf 16711885015) (lf 16711885015)) (node (lf 9445854497302006923448) (lf 9224281840953506480140) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 30239724216359) (lf 9150287705672744402968) (lf 30239724216359) (lf 30239724216359)) (node (lf 15638012103) (lf 8043591159733843034158) (lf 15638012103) (lf 15638012103)) (node (lf 6376054815) (lf 10335035418) (lf 6376054815) (lf 6376054815)) (node (lf 1056889) (lf 945846087204503572) (lf 1056889) (lf 1056889)))) (node (node (node (lf 112711552835723) (lf 3473729) (lf 9002920917566147346454) (lf 112711552835723)) (node (lf 12550856885) (lf 8043564128240474112028) (lf 12550856885) (lf 12550856885)) (node (lf 936862535504150670) (lf 8043735281518988918842) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 8255266891) (lf 107762944950340) (lf 8255266891) (lf 8255266891))) (node (node (lf 1252030385236410391) (lf 3482023) (lf 129753513033766) (lf 1252030385236410391)) (node (lf 1126004373065261210) (lf 8043591150937750011934) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 1098999269653364932) (lf 9298122900026426048596) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 136905641074869) (lf 909804095509004300) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 103914386186381) (lf 8043483056850111528976) (lf 891820485741428804) (lf 103914386186381)) (node (lf 2105505) (lf 7822347321140702724136) (lf 2105505) (lf 2105505)) (node (lf 67626072694811) (lf 1098966829294845966) (lf 67626072694811) (lf 67626072694811)) (node (lf 1144052860663447770) (lf 7231799294908138962958) (lf 1144052860663447770) (lf 1144052860663447770))) (node (node (lf 10920940896786848227364) (lf 9297915701458217795608) (lf 10920940896786848227364) (lf 10920940896786848227364)) (node (lf 120410416455883) (lf 7600977388355065577518) (lf 120410416455883) (lf 120410416455883)) (node (lf 761945) (lf 11007172644) (lf 761945) (lf 761945)) (node (lf 3383707) (lf 13556596756) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1216014783430770703) (lf 3539273) (lf 135250265948186) (lf 1216014783430770703)) (node (lf 12685058213) (lf 9150422815860589019164) (lf 12685058213) (lf 12685058213)) (node (lf 16174948559) (lf 9371873840927309676616) (lf 16174948559) (lf 16174948559)) (node (lf 139104127639725) (lf 945866983227408458) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 963870386419851410) (lf 3539321) (lf 9076743931454231822374) (lf 963870386419851410)) (node (lf 16980091061) (lf 9297996769550045495326) (lf 16980091061) (lf 16980091061)) (node (lf 119311441748119) (lf 9298276037806919712880) (lf 119311441748119) (lf 119311441748119)) (node (lf 140204444672231) (lf 90169349013516) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 52231030431767) (lf 8043564121643404345360) (lf 52231030431767) (lf 52231030431767)) (node (lf 116561924366530) (lf 7527055302971760164908) (lf 116561924366530) (lf 116561924366530)) (node (lf 138003407855771) (lf 108862456250388) (lf 138003407855771) (lf 138003407855771)) (node (lf 114852675792886373586534460) (lf 115458251046926) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 59926403915789) (lf 9371765728147973521432) (lf 59926403915789) (lf 59926403915789)) (node (lf 59929625469003) (lf 9298122879135705120814) (lf 59929625469003) (lf 59929625469003)) (node (lf 1777873) (lf 909818394999078950) (lf 1777873) (lf 1777873)) (node (lf 3277079) (lf 945864778902454292) (lf 3277079) (lf 3277079))))) (node (node (node (node (lf 565269) (lf 3440927) (lf 9002704744784033169430) (lf 565269)) (node (lf 97318524477583) (lf 6715326497336932417564) (lf 97318524477583) (lf 97318524477583)) (node (lf 121509793800333) (lf 8043618185729653817398) (lf 121509793800333) (lf 121509793800333)) (node (lf 66528037642281) (lf 13557309514) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 10035389090458612408334) (lf 3424599) (lf 127554355527716) (lf 10035389090458612408334)) (node (lf 3825655849) (lf 8855419025868775440412) (lf 3825655849) (lf 3825655849)) (node (lf 981901281160872082) (lf 8855401037858544992332) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 13503521126143666798638) (lf 1157559260223012968) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 120407060603027) (lf 878304192388087836) (lf 115462277578826) (lf 120407060603027)) (node (lf 12819292335) (lf 9298122870339612098590) (lf 12819292335) (lf 12819292335)) (node (lf 5973401685) (lf 1157532865769537548) (lf 5973401685) (lf 5973401685)) (node (lf 113643749955258445950943320) (lf 9396142092) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 1319069) (lf 9372026932528314974224) (lf 1319069) (lf 1319069)) (node (lf 57729259987013) (lf 9371909854331165917228) (lf 57729259987013) (lf 57729259987013)) (node (lf 16980353237) (lf 1044923634303172630) (lf 16980353237) (lf 16980353237)) (node (lf 115457138711701987074490430) (lf 10334978068) (lf 115457138711701987074490430) (lf 115457138711701987074490430)))) (node (node (node (lf 13624369291) (lf 3457325) (lf 111060741341206) (lf 13624369291)) (node (lf 7583703057) (lf 9371702679952213475356) (lf 7583703057) (lf 7583703057)) (node (lf 52232104501263) (lf 9372026953419035902006) (lf 52232104501263) (lf 52232104501263)) (node (lf 136904835670185) (lf 17248977012) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 29139004497941) (lf 3178857) (lf 9224317882944665042980) (lf 29139004497941)) (node (lf 16711622825) (lf 9297933719155262193694) (lf 16711622825) (lf 16711622825)) (node (lf 102762974726248130400518164) (lf 9371909873022863589454) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 9445818463007429755056) (lf 1126035157578367094) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 8043618172539877081226) (lf 6420151563962208682000) (lf 135255500439656) (lf 8043618172539877081226)) (node (lf 1564849) (lf 9297942731852075089960) (lf 1564849) (lf 1564849)) (node (lf 14564368537) (lf 1157516373229092878) (lf 14564368537) (lf 14564368537)) (node (lf 69827377979483) (lf 693632409685622798) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 100617059377319) (lf 6420178589958019465240) (lf 100617059377319) (lf 100617059377319)) (node (lf 14564270277) (lf 7896026214343152943150) (lf 14564270277) (lf 14564270277)) (node (lf 14967070935) (lf 1157533966220705818) (lf 14967070935) (lf 14967070935)) (node (lf 2105593) (lf 1125990074983677972) (lf 2105593) (lf 2105593)))) (node (node (node (lf 112711552966797) (lf 3178821) (lf 90170288537626) (lf 112711552966797)) (node (lf 12483739828) (lf 8043591149838238384156) (lf 12483739828) (lf 12483739828)) (node (lf 5436465229) (lf 8855419042361449857082) (lf 5436465229) (lf 5436465229)) (node (lf 137454793089226) (lf 1157562556342026308) (lf 137454793089226) (lf 137454793089226))) (node (node (lf 87421443301523) (lf 3277173) (lf 137450094542886) (lf 87421443301523)) (node (lf 8389107771) (lf 7822239229252087496734) (lf 8389107771) (lf 8389107771)) (node (lf 48934106488855) (lf 9372081013107238862932) (lf 48934106488855) (lf 48934106488855)) (node (lf 136355885252788) (lf 76973196083212) (lf 136355885252788) (lf 136355885252788))) (node (node (lf 990895282853224602) (lf 7526983229984559317008) (lf 9224480030123436720196) (lf 990895282853224602)) (node (lf 1663171) (lf 9371873823335123632168) (lf 1663171) (lf 1663171)) (node (lf 121510733439131) (lf 1157562552718147598) (lf 121510733439131) (lf 121510733439131)) (node (lf 1135045110511911098) (lf 7453178238191565750286) (lf 1135045110511911098) (lf 1135045110511911098))) (node (node (lf 128104447402149) (lf 9371720692151699734552) (lf 128104447402149) (lf 128104447402149)) (node (lf 120410282221707) (lf 7896134300734210031662) (lf 120410282221707) (lf 120410282221707)) (node (lf 729121) (lf 1157552658589745188) (lf 729121) (lf 729121)) (node (lf 3375377) (lf 901140) (lf 3375377) (lf 3375377)))) (node (node (node (lf 96217938927759) (lf 3260747) (lf 9076680874462378754074) (lf 96217938927759)) (node (lf 1499191) (lf 9371846795140289593372) (lf 1499191) (lf 1499191)) (node (lf 14027432081) (lf 9150548940839411433544) (lf 14027432081) (lf 14027432081)) (node (lf 132507057627309) (lf 111061479833674) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 84628054252200188107210772) (lf 3244411) (lf 111063828348996) (lf 84628054252200188107210772)) (node (lf 9298010295745849426076) (lf 9371846796239801221150) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 135804653068499) (lf 88520082333708) (lf 135804653068499) (lf 135804653068499)) (node (lf 136905775440055) (lf 8707601870102859120652) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 86441664369572614550798350) (lf 9297978747454954586128) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 1468220762757857351) (lf 9297978762848117375020) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 9224371956933029675162) (lf 141302814277652) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 139105067180253) (lf 134149948997646) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 97318390243469) (lf 7896134288639582126104) (lf 97318390243469) (lf 97318390243469)) (node (lf 100344827939109294114947140) (lf 9298140893534214635566) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1712289) (lf 1157552658723962918) (lf 1712289) (lf 1712289)) (node (lf 3408153) (lf 1062960569982205972) (lf 3408153) (lf 3408153))))) (node (node (node (node (lf 13490266257) (lf 3162407) (lf 7231862349700968775702) (lf 13490266257)) (node (lf 96768768655502) (lf 7600770212876601507868) (lf 96768768655502) (lf 96768768655502)) (node (lf 8117504253868195217548) (lf 7822347328837284118582) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1621361844068098088) (lf 17248698450) (lf 1621361844068098088) (lf 1621361844068098088))) (node (node (lf 11879456911) (lf 3408225) (lf 137449960325156) (lf 11879456911)) (node (lf 8120639541) (lf 9372026939125384740892) (lf 8120639541) (lf 8120639541)) (node (lf 48933972369429) (lf 9371927886321861476428) (lf 48933972369429) (lf 48933972369429)) (node (lf 62129722695761) (lf 141303082762348) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 102815008776339) (lf 927848737299611694) (lf 134153975529546) (lf 102815008776339)) (node (lf 17114325167) (lf 9298140884738121613342) (lf 17114325167) (lf 17114325167)) (node (lf 8120901717) (lf 1157552656979132428) (lf 8120901717) (lf 8120901717)) (node (lf 113643749955257345633878072) (lf 7453367388276404027404) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 29140078370853) (lf 5829873772398985314328) (lf 29140078370853) (lf 29140078370853)) (node (lf 12101532535098593321028) (lf 9371927868729675431980) (lf 12101532535098593321028) (lf 12101532535098593321028)) (node (lf 16980353181) (lf 141297311399958) (lf 16980353181) (lf 16980353181)) (node (lf 1153061709118619870) (lf 1098962979258581012) (lf 1153061709118619870) (lf 1153061709118619870)))) (node (node (node (lf 24740957921293) (lf 3391797) (lf 10067230742) (lf 24740957921293)) (node (lf 16174686383) (lf 8043555121041219354652) (lf 16174686383) (lf 16174686383)) (node (lf 114912858300559) (lf 8043699252721969889338) (lf 114912858300559) (lf 114912858300559)) (node (lf 1117020816129196200) (lf 16778215457) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 46732801187861) (lf 3244397) (lf 1107975676206366756) (lf 46732801187861)) (node (lf 67624193450011) (lf 7379481342685233922078) (lf 67624193450011) (lf 67624193450011)) (node (lf 134705007206611) (lf 9371927887421373104206) (lf 134705007206611) (lf 134705007206611)) (node (lf 66528305913909) (lf 78074720927756) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 51129237069845) (lf 7895891089861657165840) (lf 135255768875116) (lf 51129237069845)) (node (lf 1548465) (lf 9297978760649094119464) (lf 1548465) (lf 1548465)) (node (lf 1794139) (lf 891801246435426318) (lf 1794139) (lf 1794139)) (node (lf 13946306041455445885018) (lf 882783596853755918) (lf 13946306041455445885018) (lf 13946306041455445885018))) (node (node (lf 100067236446375) (lf 7822131139562495524888) (lf 100067236446375) (lf 100067236446375)) (node (lf 1663051) (lf 8043618181331607306286) (lf 1663051) (lf 1663051)) (node (lf 14967038159) (lf 1157554856941944858) (lf 14967038159) (lf 14967038159)) (node (lf 3285391) (lf 909818389160312852) (lf 3285391) (lf 3285391)))) (node (node (node (lf 918828892453707914) (lf 3227975) (lf 107762474844186) (lf 918828892453707914)) (node (lf 1482805) (lf 9297978754052024352796) (lf 1482805) (lf 1482805)) (node (lf 5436448841) (lf 9298239979323086733370) (lf 5436448841) (lf 5436448841)) (node (lf 62129722466349) (lf 1062958374515998790) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 118208171548823) (lf 3277175) (lf 882796793812254758) (lf 118208171548823)) (node (lf 8389107757) (lf 7379535385880762466334) (lf 8389107757) (lf 8389107757)) (node (lf 47834326425623) (lf 9372026971011221946454) (lf 47834326425623) (lf 47834326425623)) (node (lf 69827109511255) (lf 6124994649384040972300) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 17044242358287) (lf 6420241635954756255760) (lf 9076707920249398837318) (lf 17044242358287)) (node (lf 5167980613) (lf 9150548923247225389096) (lf 5167980613) (lf 5167980613)) (node (lf 122610245066955) (lf 91270269943828) (lf 122610245066955) (lf 122610245066955)) (node (lf 68727732019293) (lf 7453223274187839537166) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 15637749927) (lf 8855220865286147522584) (lf 15637749927) (lf 15637749927)) (node (lf 8043708269824413548682) (lf 9298086850338686091310) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1827033) (lf 1157560355171254308) (lf 1827033) (lf 1827033)) (node (lf 3490065) (lf 945863679390810132) (lf 3490065) (lf 3490065)))) (node (node (node (lf 113810124955787) (lf 3490125) (lf 9224263834251578359834) (lf 113810124955787)) (node (lf 12416639143) (lf 9371864809538799108124) (lf 12416639143) (lf 12416639143)) (node (lf 1728595) (lf 9298140907827865796680) (lf 1728595) (lf 1728595)) (node (lf 1080994218401956012) (lf 1107996569813041226) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 972878685320454294) (lf 3416479) (lf 13154238532) (lf 972878685320454294)) (node (lf 4228341791) (lf 9298077834343338311710) (lf 4228341791) (lf 4228341791)) (node (lf 135804116164759) (lf 141300800765985) (lf 135804116164759) (lf 135804116164759)) (node (lf 140204310192311) (lf 91268860657676) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 122608365592719) (lf 9371846788543219826704) (lf 122608365592719) (lf 122608365592719)) (node (lf 118211393167559) (lf 7527172396562072010796) (lf 118211393167559) (lf 118211393167559)) (node (lf 8389369947) (lf 141303619682324) (lf 8389369947) (lf 8389369947)) (node (lf 9445872513900345131196) (lf 882783599672721422) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 130304812884133) (lf 7896161310237346398232) (lf 130304812884133) (lf 130304812884133)) (node (lf 130306155323595) (lf 9372026949020989390894) (lf 130306155323595) (lf 130306155323595)) (node (lf 1892547) (lf 1157559255793827878) (lf 1892547) (lf 1892547)) (node (lf 3522841) (lf 1126010965704917012) (lf 3522841) (lf 3522841)))))) (node (node (node (node (node (lf 1597579) (lf 3391773) (lf 137447141654548) (lf 1597579)) (node (lf 1062952877965025420) (lf 9371927857734559154200) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 130306960629963) (lf 8043618184630142189620) (lf 130306960629963) (lf 130306960629963)) (node (lf 15638257831) (lf 13153894433) (lf 15638257831) (lf 15638257831))) (node (node (lf 927837191354318991) (lf 3293523) (lf 7453232293481722200100) (lf 927837191354318991)) (node (lf 16577454263) (lf 7896161312436369653788) (lf 16577454263) (lf 16577454263)) (node (lf 185823505580115) (lf 9298276015816687157320) (lf 185823505580115) (lf 185823505580115)) (node (lf 69826572574767) (lf 141301337931858) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 50031738740763) (lf 3359103) (lf 115462009143366) (lf 50031738740763)) (node (lf 4228243487) (lf 8855364983772758523934) (lf 4228243487) (lf 4228243487)) (node (lf 9076798002144061571270) (lf 1157503178955145228) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1117028512710705334) (lf 9224119711366920847372) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 8191210140627843072142) (lf 8043708236831480463376) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 963883583378350274) (lf 9150503889449974857772) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 6241755165) (lf 1157515274254319638) (lf 6241755165) (lf 6241755165)) (node (lf 69827243729007) (lf 10066509844) (lf 69827243729007) (lf 69827243729007)))) (node (node (node (lf 13423149208) (lf 3326247) (lf 7231871356900223533078) (lf 13423149208)) (node (lf 3288719401) (lf 9150296715071022415900) (lf 3288719401) (lf 3288719401)) (node (lf 44535523106831) (lf 7896161326730020814902) (lf 44535523106831) (lf 44535523106831)) (node (lf 132506789404841) (lf 15839010924) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 10403111059) (lf 3539297) (lf 882795694300626980) (lf 10403111059)) (node (lf 12416639145) (lf 7822176178857304195102) (lf 12416639145) (lf 12416639145)) (node (lf 64327403610133) (lf 9372081008709192351820) (lf 64327403610133) (lf 64327403610133)) (node (lf 132507057856721) (lf 134151224066158) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 120409073868947) (lf 963886881576763476) (lf 14093762642) (lf 120409073868947)) (node (lf 499769) (lf 9298275992726942973982) (lf 499769) (lf 499769)) (node (lf 103972048106303450790821912) (lf 88520215658510) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 136905641238745) (lf 7748542315054057996300) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 12080971941) (lf 7600761203478323494936) (lf 12080971941) (lf 12080971941)) (node (lf 14027399367) (lf 9372062976718496792620) (lf 14027399367) (lf 14027399367)) (node (lf 6376087583) (lf 738678859909857306) (lf 6376087583) (lf 6376087583)) (node (lf 2105473) (lf 882795691481792532) (lf 2105473) (lf 2105473)))) (node (node (node (lf 112709673787531) (lf 3375425) (lf 9076680872263355498518) (lf 112709673787531)) (node (lf 16174686377) (lf 7600842270470639566876) (lf 16174686377) (lf 16174686377)) (node (lf 122609439662223) (lf 8855364999165921312826) (lf 122609439662223) (lf 122609439662223)) (node (lf 7315742795) (lf 1157540566109143108) (lf 7315742795) (lf 7315742795))) (node (node (lf 47830836387863) (lf 3408241) (lf 111061815083046) (lf 47830836387863)) (node (lf 16845889723) (lf 8855220868584682405918) (lf 16845889723) (lf 16845889723)) (node (lf 990910679573217476) (lf 9372081009808703979598) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 1675407238955171892) (lf 747674506507747340) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 85837127663781805736280084) (lf 7379400270195359711248) (lf 135256305746036) (lf 85837127663781805736280084)) (node (lf 2105529) (lf 9371846801737359360040) (lf 2105529) (lf 2105529)) (node (lf 67626341195803) (lf 1157554856136638478) (lf 67626341195803) (lf 67626341195803)) (node (lf 140204578791611) (lf 1107963581577723918) (lf 140204578791611) (lf 140204578791611))) (node (node (lf 57727112241189) (lf 9371657641756916432920) (lf 57727112241189) (lf 57727112241189)) (node (lf 1486246156383649867) (lf 7896107279136445759534) (lf 1486246156383649867) (lf 1486246156383649867)) (node (lf 17114587295) (lf 1157562553523453978) (lf 17114587295) (lf 17114587295)) (node (lf 3482023) (lf 1125991174495322132) (lf 3482023) (lf 3482023)))) (node (node (node (lf 43433863553039) (lf 3424585) (lf 129752707727386) (lf 43433863553039)) (node (lf 93091568025198314593222676) (lf 7896044218846057807900) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 7583965201) (lf 9298077857433082495048) (lf 7583965201) (lf 7583965201)) (node (lf 13429788191944845393964) (lf 1157560357452955718) (lf 13429788191944845393964) (lf 13429788191944845393964))) (node (node (lf 963857191877664914) (lf 3449251) (lf 9224263840848648126502) (lf 963857191877664914)) (node (lf 16980091067) (lf 8043618172535514284062) (lf 16980091067) (lf 16980091067)) (node (lf 103367511432038939215052822) (lf 9298239996915272777818) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 1684415537923153974) (lf 9002686724887965515788) (lf 1684415537923153974) (lf 1684415537923153974))) (node (node (lf 52231030431771) (lf 7527055287578597376016) (lf 1062964968163213394) (lf 52231030431771)) (node (lf 954875284611965122) (lf 9372026945722454507560) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 138003676356763) (lf 2105364) (lf 138003676356763) (lf 138003676356763)) (node (lf 114852675792889672658419772) (lf 107761669537806) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 15637749925) (lf 7896026202248525037592) (lf 15637749925) (lf 15637749925)) (node (lf 59928820162635) (lf 9371900848231422787630) (lf 59928820162635) (lf 59928820162635)) (node (lf 1810641) (lf 17248337958) (lf 1810641) (lf 1810641)) (node (lf 3293461) (lf 1107993268392067092) (lf 3293461) (lf 3293461))))) (node (node (node (node (lf 303117) (lf 3522845) (lf 84672461881366) (lf 303117)) (node (lf 61026049777679) (lf 6346391615862070296604) (lf 61026049777679) (lf 61026049777679)) (node (lf 114912724033677) (lf 8855419039062914973748) (lf 114912724033677) (lf 114912724033677)) (node (lf 1108013067185733798) (lf 13288874054) (lf 1108013067185733798) (lf 1108013067185733798))) (node (node (lf 44531361898509) (lf 3490133) (lf 108862657576996) (lf 44531361898509)) (node (lf 135802505322663) (lf 8855401011470265925660) (lf 135802505322663) (lf 135802505322663)) (node (lf 120410819158163) (lf 9298086866831360507980) (lf 120410819158163) (lf 120410819158163)) (node (lf 61030076637231) (lf 1157562557281550418) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 87421711769747) (lf 3506559) (lf 134153707094086) (lf 87421711769747)) (node (lf 12819325103) (lf 8043735266125826129950) (lf 12819325103) (lf 12819325103)) (node (lf 9076798002144061472918) (lf 10805673996) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 66528306077785) (lf 115458116829196) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 270361) (lf 9298122862643030704144) (lf 270361) (lf 270361)) (node (lf 1646665) (lf 7896161321232462676012) (lf 1646665) (lf 1646665)) (node (lf 16980353243) (lf 17248206870) (lf 16980353243) (lf 16980353243)) (node (lf 115457138711704186634747966) (lf 1125982378402168852) (lf 115457138711704186634747966) (lf 115457138711704186634747966)))) (node (node (node (lf 13624254603) (lf 3506473) (lf 9224119716864478986262) (lf 13624254603)) (node (lf 7583703085) (lf 7600815248872875294748) (lf 7583703085) (lf 7583703085)) (node (lf 61029271330891) (lf 8855419040162426601526) (lf 61029271330891) (lf 61029271330891)) (node (lf 136905372803273) (lf 2105454) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 14161240211) (lf 3260771) (lf 9224281854147646013476) (lf 14161240211)) (node (lf 12416622745) (lf 6862963501421172195358) (lf 12416622745) (lf 12416622745)) (node (lf 64327135043605) (lf 8855401038958056620110) (lf 64327135043605) (lf 64327135043605)) (node (lf 1153054011597586608) (lf 137449758998638) (lf 1153054011597586608) (lf 1153054011597586608))) (node (node (lf 8043618172539944263826) (lf 1144052856904466556) (lf 129757942218856) (lf 8043618172539944263826)) (node (lf 96718788214909369626001440) (lf 7822203205952626606120) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 14564384921) (lf 1157509776159227918) (lf 14564384921) (lf 14564384921)) (node (lf 9445854496202495295672) (lf 1062926485256241164) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 161631296618535) (lf 9297861658262689251352) (lf 161631296618535) (lf 161631296618535)) (node (lf 128107132035269) (lf 9371756733043346669614) (lf 128107132035269) (lf 128107132035269)) (node (lf 8523604047) (lf 10805788698) (lf 8523604047) (lf 8523604047)) (node (lf 1056881) (lf 1062939679260966932) (lf 1056881) (lf 1056881)))) (node (node (node (lf 95118293082253) (lf 3506497) (lf 9076707893861119770646) (lf 95118293082253)) (node (lf 12282405011) (lf 9297942725255005323292) (lf 12282405011) (lf 12282405011)) (node (lf 999913480378728590) (lf 8855392020763685584954) (lf 999913480378728590) (lf 999913480378728590)) (node (lf 16846266603) (lf 141300398407748) (lf 16846266603) (lf 16846266603))) (node (node (lf 1252047977422454807) (lf 3506545) (lf 11140972582) (lf 1252047977422454807)) (node (lf 4094124085) (lf 6863008537417445982238) (lf 4094124085) (lf 4094124085)) (node (lf 1098999269854716100) (lf 9371909876321398472788) (lf 1098999269854716100) (lf 1098999269854716100)) (node (lf 139104664330421) (lf 945832893064839180) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 121506572230797) (lf 9371648630159615164432) (lf 909834884250943556) (lf 121506572230797)) (node (lf 9445588753034933305504) (lf 7896134297435675148328) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 67626072629275) (lf 1157559254183215118) (lf 67626072629275) (lf 67626072629275)) (node (lf 1144052860663447738) (lf 9224047654872394416142) (lf 1144052860663447738) (lf 1144052860663447738))) (node (node (lf 97318121824421) (lf 9371702677753190219800) (lf 97318121824421) (lf 97318121824421)) (node (lf 129206509478091) (lf 8855355985369596788782) (lf 129206509478091) (lf 129206509478091)) (node (lf 761937) (lf 17248321572) (lf 761937) (lf 761937)) (node (lf 3211535) (lf 14093533204) (lf 3211535) (lf 3211535)))) (node (node (node (lf 87420906365067) (lf 3162443) (lf 137449289236506) (lf 87420906365067)) (node (lf 16443220149) (lf 9297996768450533867548) (lf 16443220149) (lf 16443220149)) (node (lf 14027448465) (lf 9150539933640156676168) (lf 14027448465) (lf 14027448465)) (node (lf 130307900154029) (lf 1157540566511796298) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 1253401) (lf 3187075) (lf 9224317884044176670758) (lf 1253401)) (node (lf 12684992669) (lf 9371783745845017919518) (lf 12684992669) (lf 12684992669)) (node (lf 135804250415303) (lf 9372063014101892137072) (lf 135804250415303) (lf 135804250415303)) (node (lf 140204444672215) (lf 7231862344203410636812) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 86440483642843358226989070) (lf 8855220860888101011472) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 1630279) (lf 8855220876281263800364) (lf 1630279) (lf 1630279)) (node (lf 138003407790235) (lf 141300532297748) (lf 138003407790235) (lf 138003407790235)) (node (lf 139105067245805) (lf 127552879132686) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 11068316686594672459788) (lf 8043618169236979400728) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 59928551710733) (lf 9371909855430677545006) (lf 59928551710733) (lf 59928551710733)) (node (lf 2105561) (lf 945847192018108454) (lf 2105561) (lf 2105561)) (node (lf 3293463) (lf 108859033698324) (lf 3293463) (lf 3293463))))) (node (node (node (node (lf 565285) (lf 3490079) (lf 9076491721079005593622) (lf 565285)) (node (lf 105015105872015) (lf 6862900449926877265948) (lf 105015105872015) (lf 105015105872015)) (node (lf 130305886822541) (lf 9371846809433940754486) (lf 130305886822541) (lf 130305886822541)) (node (lf 62129453998121) (lf 17248632906) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 10035389090458612408332) (lf 3211609) (lf 129753378816036) (lf 10035389090458612408332)) (node (lf 3825655833) (lf 9150566931048665137180) (lf 3825655833) (lf 3825655833)) (node (lf 981902380672499858) (lf 9298122895628379537484) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 13503584176538449985582) (lf 1157560359734657128) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 102814874558603) (lf 981891931620196380) (lf 127556905664586) (lf 102814874558603)) (node (lf 12819292319) (lf 9371909846634584522782) (lf 12819292319) (lf 12819292319)) (node (lf 8120901719) (lf 891801246301208588) (lf 8120901719) (lf 8120901719)) (node (lf 113643749955258445950943288) (lf 134149814779916) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 1319065) (lf 9298275985030361579536) (lf 1319065) (lf 1319065)) (node (lf 57729796874311) (lf 8855419034664868462636) (lf 57729796874311) (lf 57729796874311)) (node (lf 14832803997) (lf 1157552657650221078) (lf 14832803997) (lf 14832803997)) (node (lf 140204578889951) (lf 882790193923571732) (lf 140204578889951) (lf 140204578889951)))) (node (node (node (lf 909811796654784651) (lf 3506477) (lf 115458787917846) (lf 909811796654784651)) (node (lf 11879702701) (lf 6862963500321660567580) (lf 11879702701) (lf 11879702701)) (node (lf 61028197523471) (lf 9372062982216054931510) (lf 61028197523471) (lf 61028197523471)) (node (lf 1117024664621465800) (lf 16509747233) (lf 1117024664621465800) (lf 1117024664621465800))) (node (node (lf 46731190542357) (lf 3211625) (lf 1062939679395774500) (lf 46731190542357)) (node (lf 16711622809) (lf 9371720695450234617886) (lf 16711622809) (lf 16711622809)) (node (lf 119311307530437) (lf 8855419053356566134862) (lf 119311307530437) (lf 119311307530437)) (node (lf 2007157) (lf 1157562559697469558) (lf 2007157) (lf 2007157))) (node (node (lf 1286173) (lf 6715299469142098378768) (lf 137454523727976) (lf 1286173)) (node (lf 1564833) (lf 9371729708147047514152) (lf 1564833) (lf 1564833)) (node (lf 16711885001) (lf 9529729038) (lf 16711885001) (lf 16711885001)) (node (lf 69827377979451) (lf 738668406630416398) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 127005338443943) (lf 6862900447727854010392) (lf 127005338443943) (lf 127005338443943)) (node (lf 15638012101) (lf 9150404811357684154414) (lf 15638012101) (lf 15638012101)) (node (lf 14967070927) (lf 1157536165243994138) (lf 14967070927) (lf 14967070927)) (node (lf 2105585) (lf 11140382740) (lf 2105585) (lf 2105585)))) (node (node (node (lf 774704907479523466) (lf 3293509) (lf 7231862351899992031258) (lf 774704907479523466)) (node (lf 12215287954) (lf 6863008536317934354460) (lf 12215287954) (lf 12215287954)) (node (lf 5436465225) (lf 9150566947541339553850) (lf 5436465225) (lf 5436465225)) (node (lf 1941613) (lf 909835987185123398) (lf 1941613) (lf 1941613))) (node (node (lf 100615582834835) (lf 3309941) (lf 7305793449980110340134) (lf 100615582834835)) (node (lf 4094074909) (lf 8043600158137004769310) (lf 4094074909) (lf 4094074909)) (node (lf 65427317907539) (lf 8855419057754612645974) (lf 65427317907539) (lf 65427317907539)) (node (lf 138554908508340) (lf 1098955282677137420) (lf 138554908508340) (lf 138554908508340))) (node (node (lf 8117414157133615939724) (lf 7822131135164449013776) (lf 8560199086184591867974) (lf 8117414157133615939724)) (node (lf 1728707) (lf 7896161319033439420456) (lf 1728707) (lf 1728707)) (node (lf 138003542139083) (lf 141297310679060) (lf 138003542139083) (lf 138003542139083)) (node (lf 1144052309766652090) (lf 693632415322816526) (lf 1144052309766652090) (lf 1144052309766652090))) (node (node (lf 11879653543) (lf 7600842268271616311320) (lf 11879653543) (lf 11879653543)) (node (lf 129206375243915) (lf 8043708253324154880046) (lf 129206375243915) (lf 129206375243915)) (node (lf 1056849) (lf 1157554857613033508) (lf 1056849) (lf 1056849)) (node (lf 3408145) (lf 16375513108) (lf 3408145) (lf 3408145)))) (node (node (node (lf 113810124972175) (lf 3293515) (lf 7748524308352129875994) (lf 113810124972175)) (node (lf 65424633159703) (lf 8043699236229295472668) (lf 65424633159703) (lf 65424633159703)) (node (lf 16174948553) (lf 9298122893429356281928) (lf 16174948553) (lf 16174948553)) (node (lf 139104127393965) (lf 141300801060938) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 10330573028833030774806) (lf 3277179) (lf 115461874925636) (lf 10330573028833030774806)) (node (lf 1564735) (lf 7600977379558972555294) (lf 1564735) (lf 1564735)) (node (lf 122609976631447) (lf 10805583892) (lf 122609976631447) (lf 122609976631447)) (node (lf 136905775308983) (lf 738667312084975628) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 86441664369572614550765582) (lf 9371765723749927010320) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 179225630408775) (lf 9371765739143089799212) (lf 179225630408775) (lf 179225630408775)) (node (lf 9224371956933029609626) (lf 141303082745876) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 139105067180221) (lf 135249460641806) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 130304007577765) (lf 8855364980474223640600) (lf 130304007577765) (lf 130304007577765)) (node (lf 100344827939109294114947084) (lf 9371927869829187059758) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 9445732885817342951584) (lf 1157554857747251238) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3424537) (lf 111058056986644) (lf 3424537) (lf 3424537))))) (node (node (node (node (lf 13490266265) (lf 3211559) (lf 7748371183765775745046) (lf 13490266265)) (node (lf 104465417232526) (lf 7822131141761518780444) (lf 104465417232526) (lf 104465417232526)) (node (lf 8707854109071898132620) (lf 7896134305132256542774) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1621357445551554600) (lf 15570108449) (lf 1621357445551554600) (lf 1621357445551554600))) (node (node (lf 14026940559) (lf 3440993) (lf 7305793448880598712356) (lf 14026940559)) (node (lf 3825541145) (lf 9372062967922403770396) (lf 3825541145) (lf 3825541145)) (node (lf 51132995624981) (lf 9150666036628746534988) (lf 51132995624981) (lf 51132995624981)) (node (lf 62129722499121) (lf 1157559260491448428) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 120407194820755) (lf 1144021519950659638) (lf 135253487173706) (lf 120407194820755)) (node (lf 17114325151) (lf 9371927861033094037534) (lf 17114325151) (lf 17114325151)) (node (lf 5973385241) (lf 1157554856002420748) (lf 5973385241) (lf 5973385241)) (node (lf 136905775554793) (lf 7748515293456293724172) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1315079681447624741) (lf 6420169582758764707864) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 114912455614661) (lf 9150666019036560490540) (lf 114912455614661) (lf 114912455614661)) (node (lf 1826911) (lf 1098966829831716886) (lf 1826911) (lf 1826911)) (node (lf 1153061709118619838) (lf 1107970178647539732) (lf 1153061709118619838) (lf 1153061709118619838)))) (node (node (node (lf 42333143965709) (lf 3359031) (lf 134150485868566) (lf 42333143965709)) (node (lf 11879686313) (lf 9297933718055750565916) (lf 11879686313) (lf 11879686313)) (node (lf 114912858267791) (lf 8855355991966666555450) (lf 114912858267791) (lf 114912858267791)) (node (lf 1117024664621220008) (lf 16778535034) (lf 1117024664621220008) (lf 1117024664621220008))) (node (node (lf 5704687637) (lf 3211631) (lf 1125990074984284196) (lf 5704687637)) (node (lf 12685107355) (lf 7600842271570151194654) (lf 12685107355) (lf 12685107355)) (node (lf 134704470319301) (lf 9150666037728258162766) (lf 134704470319301) (lf 134704470319301)) (node (lf 68727329169461) (lf 7231763265011608305676) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 33537051025421) (lf 9371630615761105649680) (lf 137454792163436) (lf 33537051025421)) (node (lf 1548449) (lf 9371765736944066543656) (lf 1548449) (lf 1548449)) (node (lf 67626206978075) (lf 909815644944941070) (lf 67626206978075) (lf 67626206978075)) (node (lf 13946297033705294348346) (lf 891790796242714638) (lf 13946297033705294348346) (lf 13946297033705294348346))) (node (node (lf 126455515512999) (lf 7895918115857467949080) (lf 126455515512999) (lf 126455515512999)) (node (lf 50033081294923) (lf 8855274920576303972398) (lf 50033081294923) (lf 50033081294923)) (node (lf 17114587351) (lf 88521021702170) (lf 17114587351) (lf 17114587351)) (node (lf 3318163) (lf 945847186716147732) (lf 3318163) (lf 3318163)))) (node (node (node (lf 918828892453732493) (lf 3260743) (lf 108861986488346) (lf 918828892453732493)) (node (lf 33538661720085) (lf 9371765730346996776988) (lf 33538661720085) (lf 33538661720085)) (node (lf 7583965261) (lf 9372026955618059157562) (lf 7583965261) (lf 7583965261)) (node (lf 68726792233005) (lf 1157554859894734918) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 118209782161559) (lf 3309943) (lf 9002893904764476096550) (lf 118209782161559)) (node (lf 8389107741) (lf 7527109338470707314718) (lf 8389107741) (lf 8389107741)) (node (lf 65426781003799) (lf 9298276023513268551766) (lf 65426781003799) (lf 65426781003799)) (node (lf 69827109511223) (lf 82472767504396) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 34636696870935) (lf 7527046280379342618640) (lf 9224281872839343685702) (lf 34636696870935)) (node (lf 5704851525) (lf 9298122875837170237480) (lf 5704851525) (lf 5704851525)) (node (lf 138003676356819) (lf 141298384551956) (lf 138003676356819) (lf 138003676356819)) (node (lf 68727732019261) (lf 7748371179367729233934) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 11879653541) (lf 9371729699350954491928) (lf 11879653541) (lf 11879653541)) (node (lf 8634004080183119200394) (lf 9371873826633658515502) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1827025) (lf 1125990077601628196) (lf 1827025) (lf 1827025)) (node (lf 3522833) (lf 1044942872669356052) (lf 3522833) (lf 3522833)))) (node (node (node (lf 113811198697611) (lf 3162451) (lf 9003056027753991962650) (lf 113811198697611)) (node (lf 12416639127) (lf 7896134290838605381660) (lf 12416639127) (lf 12416639127)) (node (lf 50033618231379) (lf 9371927884122838220872) (lf 50033618231379) (lf 50033618231379)) (node (lf 1135037413930401964) (lf 1157560357721391178) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 1269787) (lf 3441021) (lf 134153572876356) (lf 1269787)) (node (lf 8523341883) (lf 9371864810638310735902) (lf 8523341883) (lf 8523341883)) (node (lf 135804653068487) (lf 141302814277665) (lf 135804653068487) (lf 135804653068487)) (node (lf 135805189939383) (lf 7231871351402665394188) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 7010483411371519295630) (lf 7600977371862391160848) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 127007486189767) (lf 9371846803936382615596) (lf 127007486189767) (lf 127007486189767)) (node (lf 6241869853) (lf 141303753916436) (lf 6241869853) (lf 6241869853)) (node (lf 9445872513900345000124) (lf 9076680867865308987406) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 130303739076749) (lf 9371900836136794882072) (lf 130303739076749) (lf 130303739076749)) (node (lf 114912724082829) (lf 9298276001523035996206) (lf 114912724082829) (lf 114912724082829)) (node (lf 1925315) (lf 1107976778603741222) (lf 1925315) (lf 1925315)) (node (lf 3195163) (lf 115456103563284) (lf 3195163) (lf 3195163)))))) (node (node (node (node (node (lf 1597587) (lf 3440925) (lf 1126035154961088532) (lf 1597587)) (node (lf 8707709976289488437388) (lf 9372026936926361485336) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 121509793849485) (lf 7527172400960118521908) (lf 121509793849485) (lf 121509793849485)) (node (lf 16577781959) (lf 13154656324) (lf 16577781959) (lf 16577781959))) (node (node (lf 927837191354310794) (lf 3375445) (lf 7748380198661611896868) (lf 927837191354310794)) (node (lf 12282290327) (lf 8043735265026314502172) (lf 12282290327) (lf 12282290327)) (node (lf 185823505596499) (lf 9372062992111659581512) (lf 185823505596499) (lf 185823505596499)) (node (lf 62129856700463) (lf 1157559258746617938) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 1270064574955225115) (lf 3383707) (lf 127556637229126) (lf 1270064574955225115)) (node (lf 8523341871) (lf 9150512888952648220702) (lf 8523341871) (lf 8523341871)) (node (lf 8191327264458147414166) (lf 1157509776025010188) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1144050110474928310) (lf 107761535320076) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 1318945) (lf 8855364976076177129488) (lf 1318945) (lf 1318945)) (node (lf 1035941177416278210) (lf 9371864818334892130348) (lf 1035941177416278210) (lf 1035941177416278210)) (node (lf 8389369885) (lf 1157516373765963798) (lf 8389369885) (lf 8389369885)) (node (lf 69827243728991) (lf 882787994900283412) (lf 69827243728991) (lf 69827243728991)))) (node (node (node (lf 109962438312080) (lf 3408169) (lf 7305658333195195957270) (lf 109962438312080)) (node (lf 3288719377) (lf 9297870667660967264284) (lf 3288719377) (lf 3288719377)) (node (lf 52232104534087) (lf 9371900852629469298742) (lf 52232104534087) (lf 52232104534087)) (node (lf 136904835915977) (lf 17248911468) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 1237139) (lf 3162467) (lf 9076680879959936892964) (lf 1237139)) (node (lf 12416639129) (lf 7895963155152276619294) (lf 12416639129) (lf 12416639129)) (node (lf 64327672045637) (lf 7896161339924160348238) (lf 64327672045637) (lf 64327672045637)) (node (lf 132507057856689) (lf 141303619682414) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 120409073868939) (lf 1135039060579942512) (lf 134154512400466) (lf 120409073868939)) (node (lf 499761) (lf 9372080983420424912926) (lf 499761) (lf 499761)) (node (lf 14564384981) (lf 141296773791758) (lf 14564384981) (lf 14564384981)) (node (lf 9445854497302812360888) (lf 909804097925365772) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 12081004709) (lf 7895909108658213191704) (lf 12081004709) (lf 12081004709)) (node (lf 128107668906183) (lf 9372080991117006307372) (lf 128107668906183) (lf 128107668906183)) (node (lf 6376054863) (lf 1157515274522755098) (lf 6376054863) (lf 6376054863)) (node (lf 1056895) (lf 891802890870751252) (lf 1056895) (lf 1056895)))) (node (node (node (lf 95118293049483) (lf 3408193) (lf 8560199059796312801302) (lf 95118293049483)) (node (lf 16174686353) (lf 7822203199355556839452) (lf 16174686353) (lf 16174686353)) (node (lf 999913480378728646) (lf 9298086856935755857978) (lf 999913480378728646) (lf 999913480378728646)) (node (lf 8255299691) (lf 1157552660737228868) (lf 8255299691) (lf 8255299691))) (node (node (lf 47832447000599) (lf 3441009) (lf 115459861659686) (lf 47832447000599)) (node (lf 138001528610971) (lf 9371729702649489375262) (lf 138001528610971) (lf 138001528610971)) (node (lf 1098999269854716114) (lf 8043744303011894837332) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 139104933028053) (lf 9395404812) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 85837127663781805736280076) (lf 7600761199080276983824) (lf 137455329034356) (lf 85837127663781805736280076)) (node (lf 1450145) (lf 8855355982071061905448) (lf 1450145) (lf 1450145)) (node (lf 67626072694859) (lf 88520216395790) (lf 67626072694859) (lf 67626072694859)) (node (lf 140204578660539) (lf 1125977980355641358) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 57728185999399) (lf 6715371531134182948888) (lf 57728185999399) (lf 57728185999399)) (node (lf 1486246157188956235) (lf 8855337970971087274030) (lf 1486246157188956235) (lf 1486246157188956235)) (node (lf 778333) (lf 1157516374705487908) (lf 778333) (lf 778333)) (node (lf 3514795) (lf 13153894420) (lf 3514795) (lf 3514795)))) (node (node (node (lf 43433863667727) (lf 3457353) (lf 10335666202) (lf 43433863667727)) (node (lf 12416622757) (lf 8043618171436002656284) (lf 12416622757) (lf 12416622757)) (node (lf 14027448525) (lf 9371864833728054919240) (lf 14027448525) (lf 14027448525)) (node (lf 132507057873101) (lf 1126008769299300422) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 963870386017198226) (lf 3473785) (lf 945847188595556390) (lf 963870386017198226)) (node (lf 12685058221) (lf 8855274911780210950174) (lf 12685058221) (lf 12685058221)) (node (lf 119311441748167) (lf 9372026973210245202010) (lf 119311441748167) (lf 119311441748167)) (node (lf 1684412239320891446) (lf 84671790792716) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 34636696838159) (lf 7822203192758487072784) (lf 1126029657402884204) (lf 34636696838159)) (node (lf 112163609419970) (lf 9372062974519473537064) (lf 112163609419970) (lf 112163609419970)) (node (lf 138003407855819) (lf 107762944606228) (lf 138003407855819) (lf 138003407855819)) (node (lf 114852675792889672658288700) (lf 108861181181966) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 8560118009301034123428) (lf 8855256894083166552088) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 59928551710789) (lf 8855401021365870575662) (lf 59928551710789) (lf 59928551710789)) (node (lf 2105565) (lf 1157532867514368038) (lf 2105565) (lf 2105565)) (node (lf 3162391) (lf 1126007667169984532) (lf 3162391) (lf 3162391))))) (node (node (node (node (lf 565261) (lf 3359007) (lf 7453178242589612261398) (lf 565261)) (node (lf 61027123585039) (lf 6420178592157042720796) (lf 61027123585039) (lf 61027123585039)) (node (lf 130306155323533) (lf 9372026952319524274228) (lf 130306155323533) (lf 130306155323533)) (node (lf 1908841) (lf 17248600134) (lf 1908841) (lf 1908841))) (node (node (lf 10035389081661512728588) (lf 3539285) (lf 111061680865316) (lf 10035389081661512728588)) (node (lf 135801968320663) (lf 9298122869240100470812) (lf 135801968320663) (lf 135801968320663)) (node (lf 981902380739748034) (lf 9371873843126332932172) (lf 981902380739748034) (lf 981902380739748034)) (node (lf 69826438094895) (lf 1157554862176436328) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 102815008792731) (lf 3539327) (lf 135253218738246) (lf 102815008792731)) (node (lf 12819325087) (lf 9371900839435329765406) (lf 12819325087) (lf 12819325087)) (node (lf 9076798001593970114710) (lf 17248124940) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 66528306077753) (lf 127552744914956) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 270353) (lf 9371909838938003128336) (lf 270353) (lf 270353)) (node (lf 44535120453701) (lf 9371900847131911159852) (lf 44535120453701) (lf 44535120453701)) (node (lf 14832853149) (lf 909815645481811990) (lf 14832853149) (lf 14832853149)) (node (lf 115457138711704186634616894) (lf 738675003700232212) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 10403045515) (lf 3522857) (lf 107762206408726) (lf 10403045515)) (node (lf 3288670225) (lf 7895963154052764991516) (lf 3288670225) (lf 3288670225)) (node (lf 52232104534031) (lf 9371927874227233570870) (lf 52232104534031) (lf 52232104534031)) (node (lf 136905372803241) (lf 16375513121) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 1728659) (lf 3309923) (lf 8707809048879858073636) (lf 1728659)) (node (lf 16711622837) (lf 7527046288075924013086) (lf 16711622837) (lf 16711622837)) (node (lf 102762089264516544363790356) (lf 9150548944137946316878) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 1153054011597390000) (lf 1157560360539963508) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 8043618172539944263818) (lf 5756068777307456864272) (lf 15570157672) (lf 8043618172539944263818)) (node (lf 1564861) (lf 7895990182247599030312) (lf 1564861) (lf 1564861)) (node (lf 14564368585) (lf 738678859104550926) (lf 14564368585) (lf 14564368585)) (node (lf 2056315) (lf 9224434963340837355532) (lf 2056315) (lf 2056315))) (node (node (lf 161631833489447) (lf 9371648634557661675544) (lf 161631833489447) (lf 161631833489447)) (node (lf 14027399365) (lf 7600878309163263246382) (lf 14027399365) (lf 14027399365)) (node (lf 6375989279) (lf 17248239642) (lf 6375989279) (lf 6375989279)) (node (lf 2105599) (lf 90167335747604) (lf 2105599) (lf 2105599)))) (node (node (node (lf 112710479126669) (lf 3522881) (lf 9224281846451064619030) (lf 112710479126669)) (node (lf 12550840467) (lf 9371729701549977747484) (lf 12550840467) (lf 12550840467)) (node (lf 999913480378695822) (lf 8043744288718243676218) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 15906726091) (lf 1157559257807093828) (lf 15906726091) (lf 15906726091))) (node (node (lf 1252047979033067543) (lf 3539313) (lf 134151559610406) (lf 1252047979033067543)) (node (lf 4094124077) (lf 7379517371482252951582) (lf 4094124077) (lf 4094124077)) (node (lf 1761367) (lf 9371927890719907987540) (lf 1761367) (lf 1761367)) (node (lf 138555110105300) (lf 1044912086343385100) (lf 138555110105300) (lf 138555110105300))) (node (node (lf 846764701413228684) (lf 6346391609265000529936) (lf 1107993268392411204) (lf 846764701413228684)) (node (lf 1614019) (lf 8855364989270316662824) (lf 1614019) (lf 1614019)) (node (lf 121510733439179) (lf 1107974028549603342) (lf 121510733439179) (lf 121510733439179)) (node (lf 1144052860663316666) (lf 84671925010446) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 101716168335525) (lf 7895981166252251250712) (lf 101716168335525) (lf 101716168335525)) (node (lf 113813212455051) (lf 9371864819434403758126) (lf 113813212455051) (lf 113813212455051)) (node (lf 729169) (lf 882795697723179044) (lf 729169) (lf 729169)) (node (lf 3244303) (lf 15570108436) (lf 3244303) (lf 3244303)))) (node (node (node (lf 96216999387275) (lf 3195211) (lf 8560172040397571784730) (lf 96216999387275)) (node (lf 16443154597) (lf 9371783744745506291740) (lf 16443154597) (lf 16443154597)) (node (lf 14027432137) (lf 8043744296414825070664) (lf 14027432137) (lf 14027432137)) (node (lf 139104396091597) (lf 1157552661139882058) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 48929945346069) (lf 3195259) (lf 9224480013630762303526) (lf 48929945346069)) (node (lf 16980091053) (lf 7600959365160463040542) (lf 16980091053) (lf 16980091053)) (node (lf 119311441649815) (lf 9372081028500401651824) (lf 119311441649815) (lf 119311441649815)) (node (lf 140204444672183) (lf 7453223273088327909388) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 86441664234464075638292494) (lf 9371729694952907980816) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 47834058006599) (lf 9297942734051098345516) (lf 47834058006599) (lf 47834058006599)) (node (lf 9224371956933029675210) (lf 111061479538708) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 139105067245789) (lf 129751902421006) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 11068532865974057410572) (lf 7896107267041817853976) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 44535388872717) (lf 8855419035764380090414) (lf 44535388872717) (lf 44535388872717)) (node (lf 1777825) (lf 1157540564095877158) (lf 1777825) (lf 1777825)) (node (lf 3326231) (lf 945866977925742612) (lf 3326231) (lf 3326231))))) (node (node (node (node (lf 11342651537) (lf 3522847) (lf 9224065673668950442006) (lf 11342651537)) (node (lf 855780697969049742) (lf 7379409283991684235292) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 130306960629901) (lf 9298077847537477845046) (lf 130306960629901) (lf 130306960629901)) (node (lf 66527500509225) (lf 14093533217) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 9731956877) (lf 3318163) (lf 11006754852) (lf 9731956877)) (node (lf 8120639543) (lf 9298140883638609985564) (lf 8120639543) (lf 8120639543)) (node (lf 1744981) (lf 8855419052257054507084) (lf 1744981) (lf 1744981)) (node (lf 1974385) (lf 1126027460996972648) (lf 1974385) (lf 1974385))) (node (node (lf 120407060603019) (lf 878304192522305566) (lf 129755928952906) (lf 120407060603019)) (node (lf 17114325175) (lf 8855419026968287068190) (lf 17114325175) (lf 17114325175)) (node (lf 5973401625) (lf 945844441829752844) (lf 5973401625) (lf 5973401625)) (node (lf 113643749955258445950812216) (lf 135249326424076) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 1319057) (lf 9372062961325334003728) (lf 1319057) (lf 1319057)) (node (lf 57730333745223) (lf 9150566939844758159404) (lf 57730333745223) (lf 57730333745223)) (node (lf 16980353229) (lf 1062938032812687382) (lf 16980353229) (lf 16980353229)) (node (lf 140204578889919) (lf 1044919782924828692) (lf 140204578889919) (lf 140204578889919)))) (node (node (node (lf 1155085) (lf 3359023) (lf 127553416003606) (lf 1155085)) (node (lf 11879702697) (lf 7527046286976412385308) (lf 11879702697) (lf 11879702697)) (node (lf 61029271330831) (lf 9372080996614564446262) (lf 61029271330831) (lf 61029271330831)) (node (lf 1117024664621465768) (lf 16510099574) (lf 1117024664621465768) (lf 1117024664621465768))) (node (node (lf 3556974613) (lf 3309929) (lf 9076861023945032040484) (lf 3556974613)) (node (lf 1531963) (lf 6715398556030482104350) (lf 1531963) (lf 1531963)) (node (lf 134704738771155) (lf 9150566958536455831630) (lf 134704738771155) (lf 134704738771155)) (node (lf 68727597867093) (lf 639588114242846732) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 15944730714125) (lf 7600743184681767469072) (lf 15838593132) (lf 15944730714125)) (node (lf 2105535) (lf 7822239234749645635624) (lf 2105535) (lf 2105535)) (node (lf 14564270233) (lf 10805690382) (lf 14564270233) (lf 14564270233)) (node (lf 68727731871803) (lf 747675606019375118) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 127005875314855) (lf 7379409281792660979736) (lf 127005875314855) (lf 127005875314855)) (node (lf 15638077641) (lf 9371765740242601426990) (lf 15638077641) (lf 15638077641)) (node (lf 17114587355) (lf 1157540563290570778) (lf 17114587355) (lf 17114587355)) (node (lf 3219847) (lf 882796790993436692) (lf 3219847) (lf 3219847)))) (node (node (node (lf 918820095555379338) (lf 3162439) (lf 91269800181786) (lf 918820095555379338)) (node (lf 12483723410) (lf 7896026204447548293148) (lf 12483723410) (lf 12483723410)) (node (lf 7583965263) (lf 9298140900131284402234) (lf 7583965263) (lf 7583965263)) (node (lf 68727060930637) (lf 1157536168196784198) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 118207768879251) (lf 3211639) (lf 7453367402570055188518) (lf 118207768879251)) (node (lf 8389107765) (lf 9297978755151535980574) (lf 8389107765) (lf 8389107765)) (node (lf 52232641470487) (lf 9150666042126304673878) (lf 52232641470487) (lf 52232641470487)) (node (lf 1135043461982617780) (lf 1107962482066096140) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 990895282853224588) (lf 8043492064049366286352) (lf 909835983762571334) (lf 990895282853224588)) (node (lf 1613893) (lf 9371900844932887904296) (lf 1613893) (lf 1613893)) (node (lf 121510733373595) (lf 88521021014036) (lf 121510733373595) (lf 121510733373595)) (node (lf 2072701) (lf 90169483231246) (lf 2072701) (lf 2072701))) (node (node (lf 128104984289447) (lf 7822203197156533583896) (lf 128104984289447) (lf 128104984289447)) (node (lf 120410416439435) (lf 8855364992568851546158) (lf 120410416439435) (lf 120410416439435)) (node (lf 106390194915959185433296928) (lf 141298250924068) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3440913) (lf 16509747220) (lf 3440913) (lf 3440913)))) (node (node (node (lf 113811198713999) (lf 3391821) (lf 8560181047596826542106) (lf 113811198713999)) (node (lf 11437260579666835849238) (lf 8855355975473992138780) (lf 11437260579666835849238) (lf 11437260579666835849238)) (node (lf 14027399313) (lf 9371909869724328706120) (lf 14027399313) (lf 14027399313)) (node (lf 1135039063399416012) (lf 1098989370558283850) (lf 1135039063399416012) (lf 1135039063399416012))) (node (node (lf 10330573028833030774804) (lf 3375485) (lf 127556503011396) (lf 10330573028833030774804)) (node (lf 4228341815) (lf 8043699237328807100446) (lf 4228341815) (lf 4228341815)) (node (lf 135804116164807) (lf 2105377) (lf 135804116164807) (lf 135804116164807)) (node (lf 140204310323415) (lf 9076536751577721241612) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 87421577519247) (lf 8043618164838932889616) (lf 87421577519247) (lf 87421577519247)) (node (lf 179226167279687) (lf 7527109346167288709164) (lf 179226167279687) (lf 179226167279687)) (node (lf 6241869909) (lf 10805428244) (lf 6241869909) (lf 6241869909)) (node (lf 139104664527037) (lf 137448483930126) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 130304007577741) (lf 9298086838244058185752) (lf 130304007577741) (lf 130304007577741)) (node (lf 100344827939109294114897932) (lf 9150666020136072118318) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 2900074) (lf 141298385141798) (lf 2900074) (lf 2900074)) (node (lf 3473689) (lf 1098989367538040852) (lf 3473689) (lf 3473689))))) (node (node (node (node (lf 11275534480) (lf 3227943) (lf 738672809643114518) (lf 11275534480)) (node (lf 855780697969049742) (lf 7895918118056491204636) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 8707854109071898083468) (lf 9150512902146787754038) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1621361843598065704) (lf 15570575464) (lf 1621361843598065704) (lf 1621361843598065704))) (node (node (lf 11879456909) (lf 3473761) (lf 7453367401470543560740) (lf 11879456909)) (node (lf 8120639529) (lf 9372080982320913285148) (lf 8120639529) (lf 8120639529)) (node (lf 64327135158341) (lf 9298239989218691383372) (lf 64327135158341) (lf 64327135158341)) (node (lf 111225898279995991998988336) (lf 1157560360003092588) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 102815008776331) (lf 981891933633462330) (lf 137452510462026) (lf 102815008776331)) (node (lf 9371806279240076607646) (lf 9150666011339979096094) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 8120901705) (lf 141296640311308) (lf 8120901705) (lf 8120901705)) (node (lf 136905775554777) (lf 8707745985290935238668) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 99517413531813) (lf 6715317487938654404632) (lf 99517413531813) (lf 99517413531813)) (node (lf 119310502125765) (lf 9298239971626505338924) (lf 119310502125765) (lf 119310502125765)) (node (lf 6376087639) (lf 1157559254720086038) (lf 6376087639) (lf 6376087639)) (node (lf 9445881521099733975230) (lf 1125984577425457172) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 42334217707533) (lf 3424567) (lf 135249997512726) (lf 42334217707533)) (node (lf 11879686289) (lf 9371720694350722990108) (lf 11879686289) (lf 11879686289)) (node (lf 122609439695047) (lf 9298077849736501100602) (lf 122609439695047) (lf 122609439695047)) (node (lf 1925227) (lf 17249026170) (lf 1925227) (lf 1925227))) (node (node (lf 10182981059645553180693) (lf 3244399) (lf 9076897052742051069988) (lf 10182981059645553180693)) (node (lf 16845873339) (lf 7822203200455068467230) (lf 16845873339) (lf 16845873339)) (node (lf 134704738771141) (lf 9298239990318203011150) (lf 134704738771141) (lf 134704738771141)) (node (lf 1675407239156768852) (lf 8559928838321111941132) (lf 1675407239156768852) (lf 1675407239156768852))) (node (node (lf 51129237069837) (lf 5829873768000938803216) (lf 16375513198) (lf 51129237069837)) (node (lf 2105533) (lf 8043618178033072422952) (lf 2105533) (lf 2105533)) (node (lf 52232909905995) (lf 1157536164438687758) (lf 52232909905995) (lf 52232909905995)) (node (lf 13946306040904549089338) (lf 909805195020632078) (lf 13946306040904549089338) (lf 13946306040904549089338))) (node (node (lf 126456052383911) (lf 8043492068447412797464) (lf 126456052383911) (lf 126456052383911)) (node (lf 58829979623499) (lf 9297996778346138517550) (lf 58829979623499) (lf 58829979623499)) (node (lf 14967038111) (lf 141297579835418) (lf 14967038111) (lf 14967038111)) (node (lf 3350935) (lf 91266847391764) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1171471) (lf 3293511) (lf 111061009776666) (lf 1171471)) (node (lf 64324987297813) (lf 7379535384781250838556) (lf 64324987297813) (lf 64324987297813)) (node (lf 5436448785) (lf 9372080998813587701818) (lf 5436448785) (lf 5436448785)) (node (lf 13429788193594314408012) (lf 108862456578118) (lf 13429788193594314408012) (lf 13429788193594314408012))) (node (node (lf 118208171532435) (lf 3375481) (lf 9224254833649393369126) (lf 118208171532435)) (node (lf 12685107381) (lf 7600896314765679738910) (lf 12685107381) (lf 12685107381)) (node (lf 65427317907527) (lf 9372062999808240975958) (lf 65427317907527) (lf 65427317907527)) (node (lf 66528440148023) (lf 7231799293808627335180) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 52228882915351) (lf 7600833256674315042832) (lf 9224317901636362715206) (lf 52228882915351)) (node (lf 5704884293) (lf 9371909852132142661672) (lf 5704884293) (lf 5704884293)) (node (lf 122610245066907) (lf 270356) (lf 122610245066907) (lf 122610245066907)) (node (lf 68727329366109) (lf 738668411596603406) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 128104984289445) (lf 7379517368183718068248) (lf 128104984289445) (lf 128104984289445)) (node (lf 8634058123378647646346) (lf 7896161322331974303790) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 2105567) (lf 1157562554194542628) (lf 2105567) (lf 2105567)) (node (lf 3178773) (lf 1062957271447273492) (lf 3178773) (lf 3178773)))) (node (node (node (lf 783713206245908618) (lf 3195219) (lf 91270471270436) (lf 783713206245908618)) (node (lf 16577405111) (lf 8043708243428550230044) (lf 16577405111) (lf 16577405111)) (node (lf 1522266157846528083) (lf 9150666034429723279432) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 1135039063399170220) (lf 1157562556744679498) (lf 1135039063399170220) (lf 1135039063399170220))) (node (node (lf 32437673631771) (lf 3473789) (lf 135253084520516) (lf 32437673631771)) (node (lf 4228309039) (lf 7822347315643144585246) (lf 4228309039) (lf 4228309039)) (node (lf 122609976533143) (lf 134151224172660) (lf 122609976533143) (lf 122609976533143)) (node (lf 1144050661371723990) (lf 7305658327697637818380) (lf 1144050661371723990) (lf 1144050661371723990))) (node (node (lf 8191075032088930599054) (lf 9371864802941729341456) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 127008023060679) (lf 7600977387255553949740) (lf 127008023060679) (lf 127008023060679)) (node (lf 8389369941) (lf 137449758998548) (lf 8389369941) (lf 8389369941)) (node (lf 9445872513899808129212) (lf 693636807732150292) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 130304812884109) (lf 8855401009271242670104) (lf 130304812884109) (lf 130304812884109)) (node (lf 121509793849541) (lf 9372062977818008420398) (lf 121509793849541) (lf 121509793849541)) (node (lf 15705358530) (lf 1157560355305472038) (lf 15705358530) (lf 15705358530)) (node (lf 3244315) (lf 1126015363751493652) (lf 3244315) (lf 3244315)))))) (node (node (node (node (node (lf 13020315786) (lf 3473693) (lf 6051225692985136201750) (lf 13020315786)) (node (lf 1433647) (lf 9372080980121890029592) (lf 1433647) (lf 1433647)) (node (lf 130305886871693) (lf 9371864822732938641460) (lf 130305886871693) (lf 130305886871693)) (node (lf 16577781927) (lf 17248583748) (lf 16577781927) (lf 16577781927))) (node (node (lf 1187857) (lf 3391829) (lf 9224119724561060380708) (lf 1187857)) (node (lf 16577388711) (lf 9371900838335818137628) (lf 16577388711) (lf 16577388711)) (node (lf 120410953392339) (lf 9372081006510169096264) (lf 120410953392339) (lf 120410953392339)) (node (lf 69826438324303) (lf 1108000967859552338) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 1270064576834273307) (lf 3408255) (lf 129755660517446) (lf 1270064576834273307)) (node (lf 8523341855) (lf 9371873817837565493278) (lf 8523341855) (lf 8523341855)) (node (lf 9076798002144061571222) (lf 1157516373094875148) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2039929) (lf 108861046964236) (lf 2039929) (lf 2039929))) (node (node (lf 270367) (lf 9371873810140984098832) (lf 270367) (lf 270367)) (node (lf 1035945575462789314) (lf 8855364991469339918380) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 14832853205) (lf 10066599958) (lf 14832853205) (lf 14832853205)) (node (lf 69827243728959) (lf 82470754238484) (lf 69827243728959) (lf 69827243728959)))) (node (node (node (lf 9597722763) (lf 3424553) (lf 7748380190965030502422) (lf 9597722763)) (node (lf 7583703087) (lf 9371657643955939688476) (lf 7583703087) (lf 7583703087)) (node (lf 61028197556295) (lf 8855401025763917086774) (lf 61028197556295) (lf 61028197556295)) (node (lf 136904835915945) (lf 901153) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 14161207443) (lf 3195235) (lf 9224254832549881741348) (lf 14161207443)) (node (lf 16711622839) (lf 8043537107742221467678) (lf 16711622839) (lf 16711622839)) (node (lf 51132995510293) (lf 8855392031758801862734) (lf 51132995510293) (lf 51132995510293)) (node (lf 132507057660081) (lf 135250735710318) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 6862900449933387776138) (lf 1144046259834699888) (lf 135254024044626) (lf 6862900449933387776138)) (node (lf 466993) (lf 8855211866882985787432) (lf 466993) (lf 466993)) (node (lf 14564384969) (lf 725162012908371982) (lf 14564384969) (lf 14564384969)) (node (lf 9445854497302812229816) (lf 9076707888363561631756) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 1368103) (lf 8043483061248158040088) (lf 1368103) (lf 1368103)) (node (lf 14564270279) (lf 7600869301964008489006) (lf 14564270279) (lf 14564270279)) (node (lf 8523604055) (lf 1157516374034399258) (lf 8523604055) (lf 8523604055)) (node (lf 1056893) (lf 909817289648668692) (lf 1056893) (lf 1056893)))) (node (node (node (lf 112710479093899) (lf 3440961) (lf 909809595483504662) (lf 112710479093899)) (node (lf 8855234388183685070992) (lf 7895990175650529263644) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 8191291231262545068174) (lf 9371873833230728282170) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 7449960523) (lf 1157554859760517188) (lf 7449960523) (lf 7449960523))) (node (node (lf 47832447049751) (lf 3457393) (lf 127554489745446) (lf 47832447049751)) (node (lf 16845856923) (lf 6862999530218191224862) (lf 16845856923) (lf 16845856923)) (node (lf 1098997070630109380) (lf 9150548947436481200212) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 139104933028021) (lf 891789696731086860) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 85837127663781805736230924) (lf 7822122127965194256400) (lf 137455463252086) (lf 85837127663781805736230924)) (node (lf 2105521) (lf 9371864816135868874792) (lf 2105521) (lf 2105521)) (node (lf 50033349713947) (lf 141296774529038) (lf 50033349713947) (lf 50033349713947)) (node (lf 138004481663163) (lf 82472901722126) (lf 138004481663163) (lf 138004481663163))) (node (node (lf 10920940896786848227366) (lf 7895963151853741735960) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 1486246157188972619) (lf 9371846805035894243374) (lf 1486246157188972619) (lf 1486246157188972619)) (node (lf 778329) (lf 11006148641) (lf 778329) (lf 778329)) (node (lf 3547567) (lf 13288128532) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1216014782356914191) (lf 3490121) (lf 134150754304026) (lf 1216014782356914191)) (node (lf 16443187381) (lf 8855274910680699322396) (lf 16443187381) (lf 16443187381)) (node (lf 14027448521) (lf 8855365006862502707272) (lf 14027448521) (lf 14027448521)) (node (lf 132507057873069) (lf 1157562556476244038) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 963870386419859607) (lf 3506553) (lf 9002956955159259398182) (lf 963870386419859607)) (node (lf 12685058205) (lf 9150422816960100646942) (lf 12685058205) (lf 12685058205)) (node (lf 135804250415315) (lf 9372081016405773746266) (lf 135804250415315) (lf 135804250415315)) (node (lf 1684415537855774774) (lf 6125057699778824273932) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 52228882882575) (lf 7895990169053459496976) (lf 1126035154961088622) (lf 52228882882575)) (node (lf 116561655931074) (lf 9372080988917983051816) (lf 116561655931074) (lf 116561655931074)) (node (lf 120410684874907) (lf 141300398063636) (lf 120410684874907) (lf 120410684874907)) (node (lf 114852675792889672121417788) (lf 111060204470286) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1417261) (lf 9297978751853001097240) (lf 1417261) (lf 1417261)) (node (lf 42336231399437) (lf 9150548926545760272430) (lf 42336231399437) (lf 42336231399437)) (node (lf 1810593) (lf 1157533967026012198) (lf 1810593) (lf 1810593)) (node (lf 3211543) (lf 909835981346619412) (lf 3211543) (lf 3211543))))) (node (node (node (node (lf 303125) (lf 3408159) (lf 8559982887014198624278) (lf 303125)) (node (lf 91277957943850287122137102) (lf 6641539521041959993372) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 130306960629957) (lf 9372080995515052818484) (lf 130306960629957) (lf 130306960629957)) (node (lf 66528037642313) (lf 13556596769) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 82209907429036952849072140) (lf 3359063) (lf 115459727441956) (lf 82209907429036952849072140)) (node (lf 9076653869361651826838) (lf 9371909845535072895004) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 963886882651390098) (lf 9371900864724097204300) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 13503584177088541573198) (lf 141302814326888) (lf 13503584177088541573198) (lf 13503584177088541573198))) (node (node (lf 102814874558611) (lf 878288799225069596) (lf 137452242026566) (lf 102814874558611)) (node (lf 17114325179) (lf 8043744273325080887326) (lf 17114325179) (lf 17114325179)) (node (lf 1777753) (lf 882794047046451212) (lf 1777753) (lf 1777753)) (node (lf 66528305946681) (lf 129751768203276) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 1319071) (lf 9150666003643397701648) (lf 1319071) (lf 1319071)) (node (lf 48933166964805) (lf 9298122878036193493036) (lf 48933166964805) (lf 48933166964805)) (node (lf 14832804045) (lf 1157540563022135318) (lf 14832804045) (lf 14832804045)) (node (lf 115457138711704186097745982) (lf 747682203089190932) (lf 115457138711704186097745982) (lf 115457138711704186097745982)))) (node (node (node (lf 13624270987) (lf 3391789) (lf 108861718052886) (lf 13624270987)) (node (lf 7583703081) (lf 8043537106642709839900) (lf 7583703081) (lf 7583703081)) (node (lf 61028197556239) (lf 9150666024534118629430) (lf 61028197556239) (lf 61028197556239)) (node (lf 132506789159081) (lf 16375881844) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 1946361877) (lf 3342691) (lf 945846089083928612) (lf 1946361877)) (node (lf 12416524441) (lf 8043555122140730982430) (lf 12416524441) (lf 12416524441)) (node (lf 102762974726248130400632852) (lf 9298122896727891165262) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1153054011328954544) (lf 1157562559563251828) (lf 1153054011328954544) (lf 1153054011328954544))) (node (node (lf 8043618171440365453450) (lf 5829855753602429288464) (lf 134155988795496) (lf 8043618171440365453450)) (node (lf 1564857) (lf 9150368779262130241576) (lf 1564857) (lf 1564857)) (node (lf 16711885013) (lf 1157515273717448718) (lf 16711885013) (lf 16711885013)) (node (lf 69827377979499) (lf 675618010907705358) (lf 69827377979499) (lf 69827377979499))) (node (node (lf 161631833538599) (lf 6198817661073102192664) (lf 161631833538599) (lf 161631833538599)) (node (lf 128107668906181) (lf 7822239238048180518958) (lf 128107668906181) (lf 128107668906181)) (node (lf 8523603999) (lf 1157532866709061658) (lf 8523603999) (lf 8523603999)) (node (lf 2105597) (lf 1107975676205760532) (lf 2105597) (lf 2105597)))) (node (node (node (lf 112711552868493) (lf 3547567) (lf 1125982378402889750) (lf 112711552868493)) (node (lf 12550856851) (lf 6862999529118679597084) (lf 12550856851) (lf 12550856851)) (node (lf 999912930287337614) (lf 8855401027962940342330) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16846250187) (lf 1157560357318737988) (lf 16846250187) (lf 16846250187))) (node (node (lf 1252047979033116695) (lf 3178869) (lf 135251071254566) (lf 1252047979033116695)) (node (lf 4094124061) (lf 7600878300367170224158) (lf 4094124061) (lf 4094124061)) (node (lf 48934106587159) (lf 9372026969911710318676) (lf 48934106587159) (lf 48934106587159)) (node (lf 138555110105268) (lf 1062926485121302540) (lf 138555110105268) (lf 138555110105268))) (node (node (lf 990879889489084556) (lf 6862900443329807499280) (lf 1126007667170328644) (lf 990879889489084556)) (node (lf 1630403) (lf 9298086847040151207976) (lf 1630403) (lf 1630403)) (node (lf 138003542139091) (lf 1157560353694859278) (lf 138003542139091) (lf 138003542139091)) (node (lf 9372081034554964132026) (lf 7305604285601620901902) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 11342766245) (lf 8855211858086892765208) (lf 11342766245) (lf 11342766245)) (node (lf 129207314784459) (lf 7822347324439237607470) (lf 129207314784459) (lf 129207314784459)) (node (lf 1056857) (lf 1157533966891794468) (lf 1056857) (lf 1056857)) (node (lf 3293455) (lf 15838576660) (lf 3293455) (lf 3293455)))) (node (node (node (lf 113809185431691) (lf 3244363) (lf 882790196742488090) (lf 113809185431691)) (node (lf 1098981675520925860) (lf 8043681221830785957916) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 16174948557) (lf 8855401035659521736776) (lf 16174948557) (lf 16174948557)) (node (lf 139104396091565) (lf 1157554860163170378) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 10330428900450345598996) (lf 3219847) (lf 108864805060676) (lf 10330428900450345598996)) (node (lf 16980091037) (lf 8043681222930297585694) (lf 16980091037) (lf 16980091037)) (node (lf 122609976631495) (lf 9372081032898448162936) (lf 122609976631495) (lf 122609976631495)) (node (lf 136905775440087) (lf 7748371178268217606156) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 86441664369572614550798358) (lf 7822239221555506102288) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 1468220762757857351) (lf 9371729710346070769708) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 8191345281055680184474) (lf 141301337702420) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 139105067245757) (lf 9530359822) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 90673421238059478307602444) (lf 9371864807339775852568) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 59928551661581) (lf 9150566940944269787182) (lf 59928551661581) (lf 59928551661581)) (node (lf 2105553) (lf 1044926383820439590) (lf 2105553) (lf 2105553)) (node (lf 3375385) (lf 1044946171204288532) (lf 3375385) (lf 3375385))))) (node (node (node (node (lf 13490135185) (lf 3178789) (lf 90170020102166) (lf 13490135185)) (node (lf 104465417232550) (lf 7526983236581629083676) (lf 104465417232550) (lf 104465417232550)) (node (lf 8707854109071898132676) (lf 9371864823832450269238) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1621361844068098120) (lf 14094180434) (lf 1621361844068098120) (lf 1621361844068098120))) (node (node (lf 97316511015053) (lf 3375457) (lf 135250937036836) (lf 97316511015053)) (node (lf 3825639449) (lf 9371927859933582409756) (lf 3825639449) (lf 3825639449)) (node (lf 48933972369477) (lf 9298140910026889052236) (lf 48933972369477) (lf 48933972369477)) (node (lf 62129856946281) (lf 1157562558757945448) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 120409073885339) (lf 981891931754414110) (lf 13556891722) (lf 120409073885339)) (node (lf 12819226783) (lf 9150566932148176764958) (lf 12819226783) (lf 12819226783)) (node (lf 5973385289) (lf 1157540562351046668) (lf 5973385289) (lf 5973385289)) (node (lf 113643749955258445145505848) (lf 137448349712396) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 1351717) (lf 9372080975723843518480) (lf 1351717) (lf 1351717)) (node (lf 12101532535098593321030) (lf 9298140892434703007788) (lf 12101532535098593321030) (lf 12101532535098593321030)) (node (lf 14832738461) (lf 88520753266710) (lf 14832738461) (lf 14832738461)) (node (lf 140204578693311) (lf 84669777526804) (lf 140204578693311) (lf 140204578693311)))) (node (node (node (lf 3020038157) (lf 3522863) (lf 129752439291926) (lf 3020038157)) (node (lf 11879702673) (lf 7895981168451274506268) (lf 11879702673) (lf 11879702673)) (node (lf 114912858300615) (lf 8043681238323460374586) (lf 114912858300615) (lf 114912858300615)) (node (lf 1080992019110232232) (lf 17248993398) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 46732801155093) (lf 3178861) (lf 9224434976534976888868) (lf 46732801155093)) (node (lf 67624059232283) (lf 6862972508620426952734) (lf 67624059232283) (lf 67624059232283)) (node (lf 121510330785989) (lf 9298140911126400680014) (lf 121510330785989) (lf 121510330785989)) (node (lf 68727597867061) (lf 6051171644292049518604) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 33537051025429) (lf 7822104113566684741648) (lf 134156257230956) (lf 33537051025429)) (node (lf 1548473) (lf 7896026211044618059816) (lf 1548473) (lf 1548473)) (node (lf 16711884953) (lf 17248141326) (lf 16711884953) (lf 16711884953)) (node (lf 69827243499579) (lf 9529622542) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 127005875364007) (lf 7600770210677578252312) (lf 127005875364007) (lf 127005875364007)) (node (lf 8560262142083443769540) (lf 7600896323561772761134) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 14967070879) (lf 1157552657918656538) (lf 14967070879) (lf 14967070879)) (node (lf 3252619) (lf 891803990382395412) (lf 3252619) (lf 3252619)))) (node (node (node (lf 918828891648401546) (lf 3211591) (lf 7231871359099246788634) (lf 918828891648401546)) (node (lf 12483739794) (lf 8043600157037493141532) (lf 12483739794) (lf 12483739794)) (node (lf 5436465169) (lf 9371927876426256826426) (lf 5436465169) (lf 5436465169)) (node (lf 68727060930605) (lf 1157552660871446598) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 100615985504407) (lf 3252619) (lf 7748515307749944885286) (lf 100615985504407)) (node (lf 4094009373) (lf 9371765731446508404766) (lf 4094009373) (lf 4094009373)) (node (lf 65426781003847) (lf 9298239994716249522262) (lf 65426781003847) (lf 65426781003847)) (node (lf 2023543) (lf 1125976880844013580) (lf 2023543) (lf 2023543))) (node (node (lf 1302559) (lf 9371657637358869921808) (lf 9002920943954426413126) (lf 1302559)) (node (lf 46734412161093) (lf 8855401018067335692328) (lf 46734412161093) (lf 46734412161093)) (node (lf 138003542139035) (lf 141297579147284) (lf 138003542139035) (lf 138003542139035)) (node (lf 68727732084845) (lf 7231862345302922264590) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 12416524455) (lf 7895990173451506008088) (lf 12416524455) (lf 12416524455)) (node (lf 8634058124478226456770) (lf 9150512897748741242926) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 1827037) (lf 1157559255659610148) (lf 1827037) (lf 1827037)) (node (lf 3457297) (lf 16778215444) (lf 3457297) (lf 3457297)))) (node (node (node (lf 96217938911371) (lf 3457357) (lf 9076689881661633511450) (lf 96217938911371)) (node (lf 93696104730989123407757334) (lf 9298077833243826683932) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 16174948497) (lf 9150566955237920948296) (lf 16174948497) (lf 16174948497)) (node (lf 1135039063399415980) (lf 1157559258209747018) (lf 1135039063399415980) (lf 1135039063399415980))) (node (node (lf 14563877015) (lf 3391869) (lf 129755526299716) (lf 14563877015)) (node (lf 4228341807) (lf 8855355976573503766558) (lf 4228341807) (lf 4228341807)) (node (lf 118211661586583) (lf 141300398063649) (lf 118211661586583) (lf 118211661586583)) (node (lf 140204310323383) (lf 9224110704167666089996) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 122606218043535) (lf 7600959357463881646096) (lf 122606218043535) (lf 122606218043535)) (node (lf 179226167328839) (lf 8043618180232095678508) (lf 179226167328839) (lf 179226167328839)) (node (lf 6241869901) (lf 17247879188) (lf 6241869901) (lf 6241869901)) (node (lf 9445872513900345131228) (lf 7305793436785970806798) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 103915460010125) (lf 9371873814539030609944) (lf 103915460010125) (lf 103915460010125)) (node (lf 114912724082885) (lf 9298239972726016966702) (lf 114912724082885) (lf 114912724082885)) (node (lf 1925351) (lf 1098969579348983846) (lf 1925351) (lf 1925351)) (node (lf 3490073) (lf 1107996566926999572) (lf 3490073) (lf 3490073))))) (node (node (node (node (lf 13423018128) (lf 3260711) (lf 9076536757075279380502) (lf 13423018128)) (node (lf 104465350049934) (lf 8043492070646436053020) (lf 104465350049934) (lf 104465350049934)) (node (lf 1695823) (lf 9298086854736732602422) (lf 1695823) (lf 1695823)) (node (lf 136905372803303) (lf 17248878696) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 14026940557) (lf 3490145) (lf 7748515306650433257508) (lf 14026940557)) (node (lf 8120639513) (lf 6715371534432717832222) (lf 8120639513) (lf 8120639513)) (node (lf 46734814781461) (lf 9372026965513663807564) (lf 46734814781461) (lf 46734814781461)) (node (lf 111225898279995991730552880) (lf 1126029660020228204) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 120407194820747) (lf 1144026468625399884) (lf 127557442535506) (lf 120407194820747)) (node (lf 516153) (lf 9298239963929923944478) (lf 516153) (lf 516153)) (node (lf 5973286937) (lf 1157559254048997388) (lf 5973286937) (lf 5973286937)) (node (lf 136905775456473) (lf 9076680866765797359628) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 98967590600869) (lf 6862891440528599253016) (lf 98967590600869) (lf 98967590600869)) (node (lf 128106595147973) (lf 9372026947921477763116) (lf 128106595147973) (lf 128106595147973)) (node (lf 6376087631) (lf 1157560354231730198) (lf 6376087631) (lf 6376087631)) (node (lf 1153061709118423230) (lf 747687700647411732) (lf 1153061709118423230) (lf 1153061709118423230)))) (node (node (node (lf 42334217805837) (lf 3522871) (lf 137449020801046) (lf 42334217805837)) (node (lf 16174686381) (lf 6862972507520915324956) (lf 16174686381) (lf 16174686381)) (node (lf 113813078204559) (lf 9371864826031473524794) (lf 113813078204559) (lf 113813078204559)) (node (lf 7449976939) (lf 1157533969039278148) (lf 7449976939) (lf 7449976939))) (node (node (lf 1237015) (lf 3285391) (lf 107763280150566) (lf 1237015)) (node (lf 138001394393243) (lf 7895990176750040891422) (lf 138001394393243) (lf 138001394393243)) (node (lf 134705007206597) (lf 9372026966613175435342) (lf 134705007206597) (lf 134705007206597)) (node (lf 1675407239156768820) (lf 9076437672385918910476) (lf 1675407239156768820) (lf 1675407239156768820))) (node (node (lf 51129237020685) (lf 6420169578360718196752) (lf 16509747310) (lf 51129237020685)) (node (lf 1515697) (lf 7527172394363048755240) (lf 1515697) (lf 1515697)) (node (lf 52232909905947) (lf 945844441963970574) (lf 52232909905947) (lf 52232909905947)) (node (lf 140204713140459) (lf 1044913185855012878) (lf 140204713140459) (lf 140204713140459))) (node (node (lf 126456052433063) (lf 8855148807692109463576) (lf 126456052433063) (lf 126456052433063)) (node (lf 12175328519692063703115) (lf 9371783754641110941742) (lf 12175328519692063703115) (lf 12175328519692063703115)) (node (lf 17114587343) (lf 1157559254988521498) (lf 17114587343) (lf 17114587343)) (node (lf 3416479) (lf 1098969576328445972) (lf 3416479) (lf 3416479)))) (node (node (node (lf 25840603766799) (lf 3342663) (lf 115459056353306) (lf 25840603766799)) (node (lf 11363716799950966136868) (lf 7527109337371195686940) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 7583965257) (lf 8855355999663247949896) (lf 7583965257) (lf 7583965257)) (node (lf 13429788193594314407980) (lf 141300532625478) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 118209782210711) (lf 3408249) (lf 7748524314949199642662) (lf 118209782210711)) (node (lf 12685107373) (lf 7822257243650597011486) (lf 12685107373) (lf 12685107373)) (node (lf 65427317907479) (lf 9372081014206750490710) (lf 65427317907479) (lf 65427317907479)) (node (lf 69826975031351) (lf 8559964867118130970636) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 34636696870927) (lf 9371720687753653223440) (lf 1062960570116702282) (lf 34636696870927)) (node (lf 1459212463857270853) (lf 9150666016837537234984) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 138003676356811) (lf 1318932) (lf 138003676356811) (lf 138003676356811)) (node (lf 68727329366077) (lf 9076536752677232869390) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 12416524453) (lf 7600878297068635340824) (lf 12416524453) (lf 12416524453)) (node (lf 8634058124478159274122) (lf 8855392014166615818286) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1826977) (lf 11140382753) (lf 1826977) (lf 1826977)) (node (lf 3195157) (lf 107759522054164) (lf 3195157) (lf 3195157)))) (node (node (node (lf 927828394321764490) (lf 3227987) (lf 7231871364596804927524) (lf 927828394321764490)) (node (lf 12819292327) (lf 9298086840443081441308) (lf 12819292327) (lf 12819292327)) (node (lf 1522266157846528083) (lf 9298239987019668127816) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 69826572574827) (lf 1157552661676752978) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 50029859676187) (lf 3506557) (lf 137452107808836) (lf 50029859676187)) (node (lf 4228309023) (lf 7896134291938117009438) (lf 4228309023) (lf 4228309023)) (node (lf 135804653068439) (lf 141303753916449) (lf 135804653068439) (lf 135804653068439)) (node (lf 1144050661371723958) (lf 7748380185467472363532) (lf 1144050661371723958) (lf 1144050661371723958))) (node (node (lf 8191210140627843104918) (lf 7822347307946563190800) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 127008023109831) (lf 8043699245025388494892) (lf 127008023109831) (lf 127008023109831)) (node (lf 6241820701) (lf 141304022384660) (lf 6241820701) (lf 6241820701)) (node (lf 9445872510601273245884) (lf 738672804676943892) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 846773498580074636) (lf 9298122867041077215256) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 130305886871749) (lf 9372080992216517935150) (lf 130305886871749) (lf 130305886871749)) (node (lf 16577798375) (lf 1125991177113255974) (lf 16577798375) (lf 16577798375)) (node (lf 3277083) (lf 129749754937364) (lf 3277083) (lf 3277083)))))))
set_option maxRecDepth 524288 in
private def p38767 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4ae096800102552bb61a684670b66497457685f3079214b41b44d0f9a1e34441a5525f86c2163c20c46b18f661ac292ec5870b120da292dc9b700be274a92cc8450655495e34b8690a4a7031c4ef4aed88ce494c2f94ab995da018c0308ab895db2bb402f8bc0a4ab0d341b3523fa47e0caa929c39d088d49461a78006a49f19442fe524d8052014a925c7c7114549263e088e0895b15d4256524791f220ba256c59d095949160c8859700a2054a256c51108f617542568899248723e4443489f8f8a227c2ea524185b2160432d81ef07ea20cc43cc8a110f148fe4218903920a240a91ec3c90add1fee3fd87e791de1f9a91dc8f910711ff646b87fca4730b0c13f8250a46f192c33d5235858609fc12b52338c621caa918c64b0cf148be11d82e5033a07fa916c64f082d376e6ed8ddd069548ae172823b069548a632585fc9ab71f144254d599ab2356c1a552278b2a1dfa912cde11bc60d2a8ead1d50fcd488e3239094a443190c7e7521f9abe358c1a5521d8c1217f20bdc18f061a05ea3e5c7cb11de21b290dc34d0bf948668ea881aa42f1fac43f47cd8f9a21628ecc4d923b20dd290ac069103a1f3646b87cc89ab135426785d4a42702b47d44381869e0e023c8c7a50f2148463d385850656051c422920f91f2200a906c32b118e2324424520b82121ffc3dc8871078d1fa63f487b9103e06b2904c8f91185481e46b88f0911f241444747bb8906220c36187bb11a522de47588b6a40b47040d548a7914e17d2901c8bf0fd148063d987af0f5a330c3418cbca3ff082c69b51fd8bca17741a48335023615c4053817ea3f71ecc3d787ad17fe2fe432a8bcca3f317942ee80ad015215c28fbc347066a085a8fac54923b947ce0568006a3cb47941b9485d912a217240bc817103131ae3d885eb0bca1acc26584ab18d547c63d987af078e0f0432183e10cea38928efc7b30f62477a8f7d19906e51ef63de8822a3db208c1bb91eb8f7a217a8f4c8ef0f95474e21491d2a3cf1ecc3d886330c6a0e2c0e083730356479642e88951041478e1c5839106ca393a8f0d1d706ed477e309861519a9477626b91db86ee476624291d790ae4756477887ca3a7190c8d047eb91ae21ba3dbc7af0f5a1fac3db8748a3a313146124bdf8d2e2f7a440c0131b951ede3db88811c3122ae1a8840106d122063f585e50bba1edc2b791751c5638c429c91d122e217d445587b91102120c2508d62a3a31ecc3d791cf8cea101c1ff8e07001a34323eec8eb0fb9041e09a8106a39b133424251cb912a220a8e3d1c70be947262fa8483238f22ac8e2c8bf1101470e1cf8632a38317d440d88ef114d46fe10581ae8f6f1fac2b287b6a37b3aa42138e62a377122c00351b987d62d7a8dbc4270d2e32228dac3eb236146ce45585f4902f23ac40b51b18c862d7a8d7d17d10dd1ede3db8e2aa35b02548d5c027010146761f08b5e8f6f14e43d987af0f6e19d48ce86471c2546761f08539233946a63088e6ca34f1b7c5fe519d9cc246728d2c6dd1981467643783c51c251ede056835322e2467445487b710de384c71283c5078e0fac2178d0d175234da8d1c7b10f5e09b436751a1a30e0f1a617c5f5084e22b443983c696db1ecc3d78c2f16d921ce44a8872a33f0f941e2519da2e217d25afd18707892cbe3d987b10f5a2d945af8683165d461e730886e8fd71ebc3d6864b0c9e1fac3a68e251c2617942ee856f0c7a17ec2fb918711521edc43785391c560f141e383e107ca107c2138e071c1a0da42438388a3370ddc8ccd18b10d9465e3d887ad09ea1bf28cac0ad04ad46461b08416985f1ecc3d786590cb62fda5b6cb6d0caa2daa3f5c64f0c961d1c70987eb1b5a45d461751878c7a17d2617c5f70f5a1ec437f81a7066a0d1c10b863d1c6238dc7158e250bea229c45487b50f6e206c4378c2f232234341f583c50786461c21380ad1c1a46146c5919384e606b28c8c5f70f5a1ec437f8e370bf64642617c7b30f62070431a8e1f0d2e1c2461781a917e9464671581ab035a082c1398d371b164626013917b814a001a8bac7b10f5e1b3c1368dcb001e358a8b9c5fb1753009c00347eb8c7a17ec2fb8249175236b40d38343066a02fc14782710f5a1ec437e84cd1c261fac27a8e190a8e45d23f5c7b30f621fac3dd8821035a070431a81a322e52ea6124824f0c7a17ec5d48d8b2312124c8c284cd1c5638348bd918f8bea0ddc8c6c8a7231723bc42b51899b5a384c8c3c5471c3145ee8bd8e0c9cc31edc5f7c8a90be92e9e3d887af174e2f5c35b8bd897531ebc3d886cf034e0cd41a382170bde17745f78445230e2ea45e98e611cee109c75251878bba17bc2228e2b0f661eb47068e13084e32e43418cb2a3031bf4144850497df18f42fd85f7034e0d0c19a8bef051e46048c2c5fb230713dc2495181a2ea384a8bfc6590cb6338a8bac5f5115222ac3db87b910de22041e39175083e13341c44ba98f621ebc5d4517d91ae22a25f7c2891b152ea65f78bf10d6e2ea23f5ce0d10ba1fac3d987b10bde17941bb8375071618cc8bd8d991ce63a3c2148391019a351c72580eb06ca007c04a841aa2f7109c709517991de206a8bbc42706ed45d62428e18a2e7387c0e18dcaa2e318fc712516f8f621ebc3d6870122db0924367516b88be08bc309869ea2d317bc2f58379076d) (ReplayFast.packedGroup 6 0x25422651d1845e08c459d801912e53a1602287ad0f6630c43d78c3506c2305c32a83b31d19376e07d80450f5a1ec461987b318621ebc61a87a30bde17ac2f28349067a132c0a886b314b61c6440b813511c2195c32a87c116e6305c3ea841d009e25cc418c2310337118c0494045808a1eb43d88c330f661ebc2f585e50cea066c41885190a3a30946098361098537662a58e6a91db08c423186a090a70b543b4483183361ecc3d780450cea19dc3d685e506920cf4429883114b601440aa48319062194c3d687b118661ecc61887af186a1e8c2c282db0ed2205c47b8327053a0a7c3df8b3b13d2230c350801b08be304a429c7ad0f6230cc3d78c350bd6179435986b523a1205e16d85850e321da43dac8df041323e447b419b8f661ebc02286750cee20c432987ad0f6230cc6188c350f4617941a4833d03362cec14e822f0f6a082438c88df11c21efc3e088f7118a1a842e584630ed225cc16d804f251d082610481970f661ebc02286750cee1eb43d88c33123617bc2f583490686144c28c851d0a4230a46128c1313d212241b080f909ee001c1db8049252d08263da87ad0f6630c40cd8b3b045e1ec4619829d1062194c3d182090e32173435088c50f82209c0e447b5833601143d987af0cea20c43d687b1186630d42f585e50d661ad461284cb06c218ec70f42098f5a1ecc618822f0f6230cc14e883111ca1f0c41481c883371ecc3d780450cee079c41887ad12361ec41a38343067a0cd40e082090d9e17f412c819d015a095c15a88530c0617fc3da800f1ab2066c40b81ac8f6b0d1c1a1833d066a37146ec8dd523d61ed46ed48539ba2003c6b8481b912a214a104c7ad1d0a1ecc3d780450cee0d0c19e82090f734aac60047b5835a191440d881f0f6a1ee447688d90e7a1b9c29c84cd092508263d687b11866304c28e87b31862117c3d788310ca630d43d18347066a1adc14c8e910e3218cc30188e11bf23a943e088c50d42082410b8bb49d0b01143d6891b1d0a18a631485fc9d0b1eb448d80450f661ebc33b8675254e20c43d88c33186a3a4435b8c01015a3a12953c7b10f5e17bc2f586cd0bfa0d8431492a6a55f1adc718483190621eb43d98c310f6230cc3088b3b008a246c05682531d0b1ecc3d786770cea001c024922e90631eb43d98c310f6230cc3078c13008a1ebc41886770cea3a14209836125271ebc3d68c350f6230cc61286b525253a163d687b318621ec4619861116760d0c19e8e852557067413752a98f8e1fe2742c7ad0f6230cc3d78c3518021adc74285eb0bca13047268c25093e35e2418c7ad0f6630c43d88c330c1e304c3088b3b0c1a011448d87af0bde17ac33b8831254f0edc94ec7b10f5e0d1c1a185fd0d9e182494ac19d03c920c63d987af008a19d43d68c310f6230cc3078c1306c21b32022d29510621ec43d7864b253a1b3435987ad0ca61ecc2f585e5254e130c209867d008a305a953c7ad12360cf419a80ad04ae0b2494fc029000d4a563d887af0c9620c494e86cd0c9a1eb461987b3186217bc2f285dd068e0cf40ff92970cfa106492f84bb182615b43078c2d1d2e39b42a28e7e90631eb43d8864b0c9a30cc3d78c35123617ac2f2833d066a4aa441886b30d6a4a7c61284c5015a095c16492ab254e3a3c93e9294a54f1eb43d78c350f6230cc41886b5184a1acc94f92a90c9a1ecc61885ef0c22183c59d92a718254ab66bd87091ae14aae32685f70f661ec43d785ef0c6a18cc953c19d24be19f2418d2a72552065c32686530f5a1ecc61887af186a1e8c2f2803503f62dcc11582d903de20bc41887bf0f86230c47e87690b9616142bc869d14b630b494a926922e54a9e954864d0bee194c3d687b118661ecc61887af186a1e8c2f785e506920cf40aa8a5b0b0a0b6c3b488f70f7e230c94986cd254e497c33e8c17033a116c59d822f0c221a82954c7ad0f6230cc3d78c3518021b3c35b929f25254a9e3d687b118661ecc6188c130c664a963078e1ea5470404950c7351b854a7e32580350ca61eb43d88c330f6630c43d78c350f4617ac2f2929d032e07ec5b9867d04560b640f784131062132c3e18c2511fa1ad42be8768a53b0d0c19e833504de094c128929981520b22022c7ad0f6630c422d87af186a00d43d8891b0bca0d2419e86cd2532296c0228151253702a400352998b021e8c2f585e5067a0cd40c482db0ed223f447f87c30f8a21dc40483f5028a0d5407d84c305924652428c5f510a223ac45252978f5a1ec461987af186a1ecc2f785e5068e0cf40ff86770cfa17dc326863308320d843668c250d6a38c294ac7ad0f6630c42f785dd068e0cd410d844b176a1a1461052939af2002468f52918bca0d2419e8154a51f055452d528d858e02a412b528b8c8e17d2944c02d02614a1e09281238246001a942c2c7024d4a0e8e081aea3d71ebc3d687490ad21eda411c82323d60dd2940c4f7071149fe055927d805a001a93dc7ad0b7e17ca08ec30d023a060293cc62d0e5528ee93c82d1059a28ea93cca3305b229aa93bc7a90a2616742ea4389869e0e2293ac3350bba0602939c113021e001a938c2e724df06440a8526b8baa49ac3c6526d8baa1e44935c903112d49a61739267832204440a8526583620872931c19105c20c241a5526180c601844d84d118466080a096c52d0989)) (q (ReplayFast.packedGroup 6 0x27bc41485210f86239438c51af83c6376a742c7b30f62180c0e886349bb734640048d70914b22942fa4dd78a261c62646c5f5235e0f0a5e6c7b10f5a32843d98c9f0f5e19f45e68c8d0cea17dc9178635168e184470f4c8d8f5e1eb43d88ca11946301c9578c338f621ebc3674bcd806a1ebc3d9867d03f6375c32987ad193e1e8c2f785e50bba0d241a3833d066a19d4325864d186629e4025897d02a2063411884630152024c8b987d90436112c3e28bcd191a232c342869c9baf1ec43d68ca10f5e328c1a1833d0d661adc1378c069933200c47c87f098671eb43d78ca30f4617942ee833d066a06242c282db0ed223fc3e28809028a03ec1648573187e040464c4c2d8f86231a609c343067a3006359826e96e70d0c19e826e96770d1c19e820092e704cc0f386570072016c68d47b98f661ec47488dd703c618ea215c719073223944648864808b1ecc3d887af0f5a1e8c2f585e5186a30c4619842b1826117c28e860f0f7230b40228b730456195c35088c50f82218c48dc91b0731066e0cb826e808b1eb461687b318621ec4619842b1826183c02287af186a0d0c19e8ddb0d6e30040cd8c170caa3a3413787b30f62067431d491b86aa132a0cdc7ad0f6230cc48d89e9053e062c2158c130a3a1ecc618845f167600d4028804f14b625cc118819b0fa61f543eb87bf0f821f0c40187f31092227474280f296771eb43d88c330f5e30d46ed86b71802246c4f4829f0f6630c42158c130c1e147422f80450bde17941a3833d083a08141aa8197033a0e6459d8869045e072495cc7c71059376e3d687b11866246c4f4829f185a1ecc618842b1826183c28e845f008a1ebc61a87a30bde179474d87190caa239460b87c310ca0e646ed83550839246e95c8c2d0f7210ac02287ad123617ac2f28347067a132c95a83650092080a95ccc2d0f5a1ecc61887b1186610ac609860f008a1ebc61a8343067a2dcc32b8e8d1d361adc600826f252f078c0d04c2d8f5a1ecc61887b1186610ac609860f08be1ebc61a891b0f4617941a4833d0d661b3c94b8b730456195c16c86a111861efc47b87690b0a15e452d8c2d02a249a408a8006a52f4a5c3d887af0f6610ac367863b008a0d1c19e92b7833a08026edc0350f5a1ecc61887b1186610ac609860f0a3a117c3d1829f0e3223843e08ddb03161f5452d804b12e608c40494ddb806a1eb43d98c310f6230cc2158c130c1e14743d78c350f46205c6ed865512e6013c60b52b58bd60d241a192b4a52f1eb43d98c310f5e30d402287b1186610ac609860f1d1a195460b865716e61acc28e891b0bd60d241a19297006a013c028804912e6296c6ed829f256a27a294bc7ad0f6630c43d88c330856304c30787af186a0114746865716e63a761a3833d04051ee63d6842b12360d9c3d787ad186a1ec46198c250d6a1ecc618842b1826183c02285ef0bca0d0c19e9297182e107401a92a71d36195c5b9804f00a225cc52d8e9d053a0a643dc8b3aa56b001c05280f8a54f1ec43d786cca52f19541ab8e46a527127c6b9528f8146001a8e8c3610995376e3d787ad186a0b6c2c287b31862118c118818d0f6230cc3d183491bb53a763d787ad186a0b6c2c287b31862118c118818d0f6230cc3d183490d6a14646edc71911be23843df87c110061f5444d8145011e175407d816100ba49d456b4c298d2e3a92215c7ad0f6630c43d88c331bb6184459d860d008a1ebc61a87a323a24a9c00d801913d225cc0c5852108c64a3c60b85810caa4a4c01a80930fa61f543eb87d90f7e1f043e187c510ea1fcc44e88cb07ea0fcc07985d50d3a0d542158c2122d230a438084df1d394a4e3d687b318621ebc61a8655008a346c01d92b4a51f1eb43d98c310f6230cc6ed8611167600644b9801b13d24a9c8e880450bde1794947841d06c24a5c9498b7300724ad69488a5aa56700c400352938f5a1ecc61887b11866184459d80450f5e0d1c19e82052526067436a52978f5e1eb461a87b11866309435a80450f6630c41a3833d1a36347c32b86d516e60674102528f8f5a1ecc61884630f6230cc290818b0f5e30d401a80930fa61f543eb87bf0f821f0c401882f0fe6212444e80f31d0a296c0288b730cae0b640f64e85817e1ebc3d68c350f4617741a483350b0a0b6c2ea8145065605a407d817f15ad376e02287ad0f6230cc3d98c310f5e30d448d85ef0bd6179494786570caa2dcc60b92b3252e3a1420b841d005600d4027805112e6296c0c682310b0a0b6c0cd87d30f7e200c0a281471bb6130c2898c290912001a959c7ad0f624a9c61952b18092001a94bc7ad0f6230cc61285190f5e30d435a87a30e3223943e1882911c21f043ea87b318624a3c32a8c170cae2dcc02285ef0bca0d1c19e91d10336107410283b3032e3a440e486d5033a2cea0cdc035009e25cc0c6819aa51f01143d687b118661ecc61887af186a1e8c74683a90766474494788c50f8223849539297184a1ad428c8718a52f1eb43d88c33008a4a9c74683a907661ecc61891d1251e23143e088271c8e4a5c29089e900362cec00981c8a54f0a7414f8b3b003627a294bc0451d1a0ea41d987ad0f6630c48e8928f118a1f0447087b118661e8c2f585e50e321acc265528f808a1eb43d98c310f4617bc2f285dd0d42116c22a8463182e30844b9841d23d7) (q (ReplayFast.packedGroup 6 0x4ba63d887ad0c0e0a1c37f52e793de4b2a414c8c91051376e0c58ddaa5cb1ec43d686fe987f1eb43d887b319d617ac2ee8d9f0a0e30fa971c7b10f5e12ec36652e181464a7a423c32b01e6211c3f9c8e30fe54b7e65087ad0f66249c96ec00725b717741a48335014a02a40bf4c99953216140588c8f193203c296cc847065532861a4802719414b3e2f28349067a042c0a852cb8f661eb449392cb22f61ecc3d787ad06920d1c19a802700524b3c10a927517f22c8402f89910086010496ac20d0cfa2cec71252cb8f5a1ecc4008a051b164b2c9678927000e1ebc67687b119d617941a4833d25a6303435b92d51af202c405492d782a22a6296ac8011b161eb43d98a0525964b3c493800718664b4e3d987ad0bba0d2419a824b015201140bf80c116414b460608044a59f1ebc3d687b319da17942ee833d066a009c014802b1a621edc16485731aa24b3662d873519c94b2e6c587ad0f66200450289270bba0d2419a805d03062c840608159008a4b2c00380291b594b2e3d987ad0bca0d2419e824b015230340a88d5701622a62964c3a90c654b1e0c580f50126222e3f988e30fa920fe3e2888a90034b140528800904b1f1c41f4801a58a02fc01a87b30f5a249c3d887af0692001c01380290056209493a8a99164234ac6d88275008a036c66c85a9100203f48b68c5a90031ebc3d687b319da0b6c2c281890f460cf419a8145100220243e487c5101a23fc0b7876505f21cb41648c5a84eb1ebc3d687b319da0b6c2c281890f4617942ee82ff04ea051440088090f921f1440688ff02de1d942d1872d0ae6339213ac2ff0f5a1ec43d98ceb052a1ebc67682db0b0a1e8c2f285dd01fe33942b9872d0f6e1d9413a88f51077241441d4db18f5e1eb43d98ced05b616141a49275164202fc3d88ceb0f4617942ee8dbf1a9603fc0af8ce50ae61cb43db87651bf223d414287c9008a20ec14a82749a571eb43d9834924ea2c843d78ced124e1ec467585eb0bca177435986b50d6e333c60684c51a5603a42498285049215cc62d87b701fa369a695c7ad0f660d2493a8b210bde177424384f719ca111c07f8cbf1a5636cc2148db0904b17941a4833d10494b161a483430bd603e2961c7b30f5a17bc2f28349068e0cf420c83d1005e00c41e68ce50142054c93a8cbf13222a64590806101fe34aa960c8e7257f22843fb52bd9c0e38341c88e1ea57700bc00352af9cae39b42138e8e991f0b6c0a344518f661eb422d8451197d214e35b885296871ecc3d68b430c1e323a5a1c7b30f5a2d0c64052099d0a225a8fdc5d5235f1fcc471889a8f871f0c3eb4e85920a20326edc0f51932051a46ac8ef11a9374e0e781a2993f1ec43d68c9e994300a493a4c9f8a021bf25c2c041000d2cee3d987af0f5a2cec5c28cec991f18545b14c659c9e0f9473d4b438c222d0a61fc6dd19b1301e3d887af0f5a33bc36e8cde979b1ebc3d685dd066a0d240c18b250f6233bc3d185ef0bd60edc6a08e451cae364c6438167071e175438c924911352e1632c8ba4968f1ecc3d78347067a07fc33e4b3b8f661eb432a865b173d2bee06086dd1b3d08361068bcd0f5a1ecc64f87af19462bec32b8b3b17092bee5e6820d1ba6003c6b94a7987660d924f7c7b30f62180c0ec863492fb08345e687b30f5a327c3d78ca3067a0d1c1028b850cae38924b9c7c70fb5247e0ac8d40841b468c106436f86de098e8c685f4841b1ec43d68ca10f66327c1068b470c22387c3d687b119421ebc6518e310d6a323c3d987b1041a18ec2f585e51d0908361068035032e1eb43d88ca10f5e328c3d98c9f0f46098c632851d08be183c4b98b85033a301c35b82d505321c6448f88de92e708ac32b82d903de1a84904882e84c7083401a81970f5a1ebc65187b3193e00644be818d0462118c04987d30f7e20bc1318c07033a2e1432b82d903dd098e3d6801b13de00644be87b119421ebc65186b704c52096014815084c71ec43d68ca105321ebc65182d5041a065c2f28349067a098c0588a7902a200a4412891f8f7e20e412f48258f621eb465082990f5e328c16a87b3193e08c40c6891f0f4621141959273000e30fc08582f915f5098e3d887ad1942148414c87af19460b543d98c9f08c608c40c6820d006a065c3d185dd06920cd413188390f7e1f4c3f88845011e03c4195805d017e05940c18afa841b065c3d887ad19421ebc65187b3193e17941a4833d041a183c3088c65168e00644be8973031a20940ce8c0705aa055453c8299003627bc29080b101ea098c91d87f0904b1eb43d88ca10f66327c106860f18ca18445a3801912fa2f343d78ca30bca0d2419e8b850cae346c01c882492e71eb43d88ca10f66327c106860f18ca18445a3801912fa2f343d78ca30bca0d2419e86b7180e06745c28973104908368d7820c904b055453c420d904a376c3d687b119421ebc65187b30bd6179431d820d0d6a323c742c3b3099508366ed87b30f621eb46508b47053a18ec7428197041920966ed8e850f5a065c3d88ca10f661acc8d78b470c760a74106c7ad0f5e328c19e85e50692055453c82db0b0a0624957897d0f661eb464f8463045e1ebc65187a3068e0cd40e48825104e1efc3e088f70faa211c462876901220cac34f805d041a08748fd52af8f661eb464f822f0f6232843d180170392) (ReplayFast.packedGroup 6 0x1ebc96a408b867a0cd432782c880ef1ebc3d687b319da0b6c2c287b119d61e8c1a1833d00ee1efc47b808b023e194c42987691802303208fc2751a1a047c3d687b304ea0cf41a3808b040a2e7c0f48dca823f1eb43d9808b00ee1efc47b87af19da0b6c2c287b119d61e8c429876918263032045c0770f7e23dc43a87af0f5a1ecc67682db0b0a09d449387b119d61e8c2f785eb0bca17741a483470116047c32987690ece1acc35a872d199e05ac10686750c9a132c26283550742111465f845107e20fd41dd803b19ca26442b9927f014105ae3d987ad0f5e33b43d88ceb05b601dc3df88f70b0a1e8c08f86530ed21ad466786b3011617ac2f291d0823f022c03b87bf110e1ebc3d687b319da161413a87b119d617bc2f28347067a047c20e835506c2333c35a8519096202cc502801b0406068208fc20d04ea0d1c19e816b023e346a0b5c2750f661eb41a3833d007e05aa08fc2031675022e03b87bf11ee221c3d787ad0f6633b416d858504ea249c3d88ceb0f4617bc2f28c810a3a022c66786b50ed2194c1b3841d041a0d5c59d8e4d09621b540ce811e811b194c2f785e5068e0cf4018820308362cec106408b832e01dc3df88390f5e1eb43d98ced05b61ec4675808b023e023460686b70532097a0b5c203173d047e13a87b30f5a249c3d88ceb0bde0d241a38b430c76364c68c8135004236dc050811d805a4a3a046c19700ee1efc47b882f0f5a1ecc0ce8b9f023a468c3d987ad124e17ac2f284cb098a0d94056808d000d04763d787ad0f6633b416d82750bde0d241a380a1132200e411481ea811b1ebc3d687b319da0b6c2c282750f4617bc2f285dd067a0cd4016802f0836194c33b87670c9615cc16492cc81170d1c1a1833d066a487a044c19d004101de3d687b303121ec467587f100ee2814290829f01e501de2f58349068603e446f82750f5a1ec43d98ceb0f46023466c851300ee26440b68015002e2d8c31d829d1a3235c438b8135011501de3d687b10f6633ac0468cd9011230343e48077053a047c5b140778f5a1ecc0448c0d011a336442281890f5e1eb43d98ced05b61e8c3e4832b1132047c04387ad0f66249c01092b50f5a1ec43d98ceb0a261ebc6768585031209d43d185ef0bba01dc59085a9060617545fc845d08ae25f465f92c300f60f341d0844680ef1ecc3d685dd0692035c02282f505fa316c5fc80770239047e1a487ad0f621ecc675851311321f4c3d78ced0b0a062449387a30036320423085d524ee02442d48ce500ba2c840689275023e001a046c7ad0f6621143d78ced05b606243d88ceb0f46036406d8b21008a0a5417f832b0f5a1ecc0448c0d101e062413a87b119d617bc1a48347011a1f244c88015014205b431d805d1ae2346409a816a8f9309d43d987ad045a08a45b1922f173d02363d987ad002e006c4c8822d16c50226422880f0fe21ebc3d687b319da0b6c0c482750f6233ac3d185ef06920d1c14c87c9140a02242e385130a3a336464092c501b2036c590804505fe0cac0b9805d014226443d987ad045a006c5b140898f5a1ecc3d88ceb0fe21f2450282990f5e33b435b825911be1f4c0c489270f4617ac1a483430e2a1c6457d80b901f2333c4008007011205b44c88c33011a024a619c2750f661eb422e846112fa32041b092c2811b09d43d987ad068e0cf419a822d045208945b18b9f17f2006c64081ff08c2374c046805d042905b600a8017168502261a483430f5a1ecc3d88ceb0fe21f2450285eb15f603e414c87af19da1adc3d188df0e2a211440782db031209d42f78347026a022c66c80d901b62c8402282ff02d60cac02e80891865022e44c880f0f5e1eb43d98ced0b0a062413a87b119d61e8c2f78349068e1b7402280d7164216a42ea816d00ba022c619c0a1132120063d687b10f6620046754afb8f5a1ec43d98ceb0f5e33b435b8259186635e2400c0d501a6336436e80448f930a640c48521016203c213ac7af0f5a1ecc67687b119d600d44008a050316148414f8275181a2bec64c8afb0f5a1ecc96f8b21100228140c589270bca0d2419e815101f600a49398d2b000e316c47a811105f21f24672880d0b4605ba695c7af0f5a1ecc67687b119d609d460686b705aa249c3d1802924e6001c62d811119ca15e439a8764987f062c2c280b1191d2bee3d987ad1002281496f8b210186336405f8275181a4b2c49385eb0bca17741a4833d25d2141c0568007004e00a496b80b11aae056469242758f5a1ecc96f8b2125961ec46758801140a0a7c29080350f5e33b449385eb0bca17741a4833d25d230fc003802902a22a642c282db1bb602cc6678275017e030c0608cd9008a141c243824919ca1d3462d80ff254109d63d687b3067a17941a489271002281496592e915f630fc003802902a22a6401586b325be2c8401a8275008a0a141248d8101fa316a61fc0a5015a092c9698c3f00892bee3d687b325be2c844008a05124e2bec6958007014a092c9688d9c9a571eb43d992df164217941a4833d004e00a40158d4b02a236fc0ac8a991b62367257dd2cb25d24b9c3d687b325be2c844008a050f5e33b449387b119d617ac2f28349067a1ad466784c5015a001c5d480290056054454c8d2b1b8203f407f8c5b19ca0924243804515f633626e0cdb70e123702956d2ad1af1)))) (q (q (ReplayFast.packedGroup 6 0x35c473f8719016623844738cd111c622841b0889b0fee328c079845b0b0602fc26a850519bd1c4e1d092e303121acc3d787ad0f6233bc03b87a3002e006c4cb8b670462118c3088e7f1cae237c38988e10d9a238c1b087d5194600ec04948df8f5e1eb42f585dd0dae135c2818cde8857117c307851d0855230e6b88e45093e39fa1f6c3ed1869221e2ff85fc901f17bc2ee844a8f93161464787c90ed108ae27b80e282871ecc3d78143041902261a78089253608aa404c34f07420d921f6c7af0f5a301c1f68cde8f9323fc3e3c8a110111efe3d987b10c0218d23dac3a100450fb60628d9e84570cf419a87c705920d3c03b85ef0bca1edc11587b507da17f4327864b08350fb63d987af0bee1824300867707d91ed63db834f1d3a192c2fe86090c0237c430680770f6e3a7432587b1110e179419e834902a60d3c3d6834706860cd4304929d1a0e356409a87c887db37d46f886971be508ae39686b30456468c3da422b80ee083422d85e5067a0d240a987b30f621ebc3d687a30cfa2cec4078d1b15362a7451e83ed0b021d84115894b11ee1efc46186a10c22183c518801914e1221e68291a3110d1f063e08a9714da040c5134887801636923e0c7c115d603fc62b48459a3236dc09a8d708f8f1f1c2f28089069e1ec43d787ad0bba20e43a5864f0d9a46ec2b74839a3f2001a3e3c5e5067a0d240a98089069e1eb441c8dad0f8e315c53680ff25ba2baa3e3c33d0bca0d240a98089069e1eb43e38a9725ba1f023e3c7af0f5a04043e38a9c90731ebc3d6874c902b0d8420e4803869e029c8c147c78e6a38f2044c347067a144c044416b8f5e1eb40b546d58f5e1eb42f285dd0ae6192c3a5425f8f8e2052044c3d3005e01742f2833d069202240a986b3069e1ecc3d887af0bde177419a86d50bee1b3441c86530cfa192c92f857305920e141c3806f00f201ec22888031a1a062403b82270f621ebc3d687a30bd60d241a1801f01f2036c022884508c600e40488ba517461f6416d8d5b04bd211603b87b10f5e1eb43d18995132e25e414a860f0a3a205a41cc02f069e17bc2f2841b041a0fc459d806f1cde346c1c283e70742391a36ac02f0bca0cf41a481530f5a17bc36a841b041a0fc459d880f00de01b452680770f5a3a643428a808dab1ecc3d7867687a7179419e83490112054c3d987af0bde0d1c19a80a10daa00cc1f883d1079a0f4c10d882f0cee3892417c5e5067a0d240a980770f5e1eb44178a9d0cae28f2417c34924ea17bc1a380a100ee1ebc3d6882f0cae265c5ff8cc30072018c681482f80ee1eb45c48b6f15662e6434280ff1b790fc63d987af041a19f459d83f0901f36e468d81351ae5200e03b87b10f5e1eb43d18a9b153a252c51e8a6d144e28ec0c684630462195c17c88031462203c47b87bf108a230c19586a1053e183c4d6801b14e1203e3d787ad153a1e8c2f285dd0ed21d8c2bc872d0ae62a5a401c611053a200690686a08f932a6c3088a308f8b0e8401047c1820203f458d47b5868e0cf45a382048e9f073c0dd46d5867a0d1c289d1a303fd11463d68a4d0f5e1eb45ff8bf325462efa044c5ef0bca0d241a3833d011a00b40508155011208341f891a3168d0fc63d68347067a346c10183ed129600fc4af43ed807600f451e40898bca0d2401885ef068e00b405087b30f621ebc20d83ed24be0fc433b80890d9d0fc61a785ef0bba17dc225838481130d1c19e808903fd0fb62f285ef083209d61a783a106cd01de3d987ad0bca0d2419e827500ee055454c42fd8742007a0b5c64b0e9d050e33e8b3b1a3501de3d687b30286333c2288a050f5e33b42c282db00ee1ec46758521053e02bc0b5408b9b660fac6824077811601dc05f87b30f5a17ac2f285dd06920d0c19a80fb02fe2c8407e80ff18b633942b9874707e1050e0458077017e1ebc3d687b319da0b6c2c287b119d61e8c2f585e50bba0d241a183350d6a14640a180fb02fe2c8407f8ce50ae615bc39684790eca23ec3e08889095e02cc1f641438f5a1ec43d98ceb0f5e33b403b80bf05b616142f5834906860fb428c8189053e02cc0a1408b811602a417e43f583fe19da17ec08b00621ecc3d68927000d097e14a82fd0655022e03b80bf0f661ebc3d685dd06920cd40bf8b210116339407f8451140a0304022825f016230341fa8dc30c9e1d221fac7af0f5a1ecc67687350492316a12fc7ad0f621ecc675829f0a421ebc67682db0b0a05ae0c481438286200c3df87f101e9022e03b80bf0f5a1ecc2f5834906860fb40b587ad0f660cd42ee8077017e0d240bf8b210f5e17940618cd901160fd466784870ae2193c3a5408b8f5a1ecc0b5808b04be333c1fac0b31aad05ae3d687b3066a177403b80bf069205fc590833d02ba03f462d83f5199e114450280b302d61cb4164445180ee02fc96243f58f5a1ecc19a85dd00ee02fc1a4817f164203f462d808b0bd60d0c1f8c25f07db03e4502425f8f5a1ecc19a85dd00ee02fc1a4817f1642249c2f580c30182336402284870a0e07ae37d85fc82db0b6c2c287650f6a1c520b5c7af0f5a1ecc67682db0b0a062413a87b119d61e8c35a85190eca23dc47d88ff0f7e1f043e287f11132222440485d50962323c1f6897d079232fc22b84531322320400c801716c6281414e80f4823f0cf41a381ff0f66) (ReplayFast.packedGroup 6 0x18ec0ec8015132e10ae2f785dd068e0cd428940dd885602fc3d787ad0f6233bc643851d00ee117c3d987a303160a7c07987f70ff2228442788e710d21c641cc835501ba18ec0f18431823e1ebc3d687b119de17ac2f28343067a09bc2658c0f0d72334206ec7af0f5a1ec467787a3053e321c28e842b017e062c07987f71142239c38b86d700ee117c3fc884f10d20e5c451892b069217bc2ee83351a8212942ea84a9086213745928cc319be03740c092b3088d12a66a087af0f5a17bc2f585dd0b5a16a42d181611986337c6738db7088e159c28144a580ee1ebc3d68c8708be1ec4677851d017e062c14f80f30ff2213c434839906aa1e8c3fb88a111ce1c6408f85eb0bca1294389442b8f5e1eb4643811f0692177419a8183164a4b14503842b1d2235042548d9288571eb43d792c5140e321c3d987b10c76078c43287af0f5a1ec4677829f023e01dc3d185eb0bca0d0c19e826f181e20d42158d7906aa02dc38948658f5a1ebc9628a070bba0cd41a48183164a321c08f87b91b0612a469748358f5e1eb42ee83350692060c592825d1aa63494254c167095120c62268cc28953061c3d787ad0f6233bc28e80770c1e117c08f87a30bd617942ee829f0186337c28586d70e2e238447288e711c62324450889b10ca1fdc2ea839901ea12a41aa871389963342289c44d043a1ebc3d68cc300ee2ffc34287af0f5a330c5ff80631a8d1356465848b91421f621f6c23108c6023a09fc18302ce2c9208fc13f0c1a1acc3d787ad0f6233bc3d987a3069217ac2f285dd06860cf419a89ef023e0ea426a8155153a06242898a07053e148438c88e111ce238c45087d5118a1fdc07980bf0916006431a85ff0a160a3c1f6448b8312183403b87af0f5a1e8c1a3833d132e0074118846311da078c24580928a271ebc3d6833d0bca0d2426a8155153a062409f811f076618343d88cef068e005c00d899716ce0a7438980390a262e92389c07708c608c43d185ef0bca0d1c19e80930fb2228441588cb039223b40cb8653040a10740a144d5827e047c1d989ef0c1a1ebc3d687b119de24ac03b87a3069217ac2f2834706860cd401a84d5140e03e400b801b132e2d9c366818d0462118c14e84c30126029c3ec80071142009c41588cb042a071c34f91ff17fd135601a813f0c1a1acc3d787ad0f6233bc03b87a303160a7c290871911c2238c3ea84d51062265a26ac7af0f5a1ec46778521053e062c359813f0c1a1e8c38c88e711421fdc07980bf023e0ea43d983490bd6177419a80950032060c31a8b250bfe030c269c50b19bd047e09f89ef0c1a1acc3d787ad0f6233bc03b87b30f4617bc2ee8347066a321c31d863308be1474300811f09a6281c00f829f012a1c64226821d11c2330c5ff88e30d0a089c462869e89a71ebc3d6892b00ee17bc2ee8347066a4ad400a802b1942009c4cb8445042a2c946618bff00be1a146a3411f867a04fc3d987b10c76078c3d787ad069217941a38155153a047c5038015132e07fc3d787ad174a00e4686411f827e1ecc3d8863b03c61ebc95387ad190e1acc677892b00ee1e8c1a485ef0bd617941a380eb053e007c21580a106aa130c0568007005e106408f448b8072194c1028ba4871b1eb43d78a0712560d242f585e5067a4b840a88a9d0166334426180a709ee001c65080e2827f0cf42f28349027e05540a880290f5e1eb4495929a827f134c3d687af153a062435987b119de24ac03b87a30bde17ac2f28343066a1c4c14f8521027e183c3088c8716ce0edc00c8089132e00d41188463258e024c05987d10fb21f5c668890511422324261883511ce1fd438a80f30dae02fc056800719422c9406180c119be30d48b4828f0362330c0d38bff00c20c0c342820e827f1ebc3d687b119de1c4c290829f09a62a740c486b312561e8c1a485dd066a35c426a87190166239c66888a10fee03cc05f813f071a001c055848b02fe36dc67380ff16490e363d787ad194200a40138b25123e36da09fc7af0f5a1ec467787130a420a7c54e81890d661e8c38c88e711421fdc07980bf09a613547228d71125617bc2f58089108a34641db8e57015604fc643838d24fa2f32430c3ef083a328a389c4d30f5e1eb454e81890d661ec467780770f460d242f785eb0686281c07c8713076e005c00d8089132e2d9c01a823108c6184414e809309aa1f6427b88a119be239c6eb47138f5a1ebc26987b119de01dc643860f0e2335c40088e4489ab1ebc3d685eb0bca130c4618cd089a71eb43d78a9d03121acc3d88cef00ee1e8c1a485eb06860d5497184d5190e117c307851d1ae239fc2158399063e0c9c14a829d053e21844338863186a2d9c50389051142238c00a80f9101a239c3ea8997017e036c06b87110126337c592813509a605ba26ac7ad0f5e2a743d787ad0f6233bc26a84df853a0a7c5b3801b140d13561d092e30d661ebc3d687b119de01dc3d185eb0bba1c4c503852109aa18445b38019132e08c423188f70e2a1b5c2818cdf09be328c1b08cd1016635bc46f8d6a89bf06242c1803b01261f6c3eb884f1192228c3fa85d509be03ca47bc07708c608c43d787ad0f6233bc290818911c2239c47188a10faa1fdc04980f5007602cc651836119a113563d787ad0f6233bc3898a070a420e8497181890d6601dc3d185eb0bba)) (q (ReplayFast.packedGroup 6 0x281a0a1c7af0f5a047c2f5816b0bca132c6688d791ace12740568d6e80371ebc3d68347067a328c00d8203174a050c01f92911539006e03b87ad0f5e328c22d87b119de1ecc1a3833d0ca619f40ff86750bee193400d8997045e00640f192a5190d08be0b587af0f5a1ec467780770f662d9c31a8611045d006e043805d0f5e1eb43d88cef00ee1e8c1a485e5067a063411880910fb21f5c45088c911961fd4476860f0c22321c5b3801b245e281c607829f0a4203d40588155153908be7368e4507ce34620b5c0870f5e1eb449587b30f6217bc2f28347067a05ac1178027005e0ecc31d83650c66078c20d85f707e908be3d787ad125608bc003425d904606b2117c16b0766047c3d787ad125617ac2f2825d06cd05ae043805d0f5e1eb43d88cef125601dc1a485e5067a05ac14e8cd10a320e343078611190e2d9c00c801b045e001c4cb8a07031a118c048829f0fae23243fa80f501662a740548150871b35c43d687af053a334408f8e9102d624ac25091f31cfd0a760b587af0f5a24ac003811f0bd6179412ec0ad098905ae043805d0f5e1eb43d88cef00ee0d242f2833d004e00b40a98a9d031205ac3078611190e2d9c00c822f0036265c5038463053e148404887d711921fd407a80b3016210c46688c0f06c206741f8416b8f5e1eb42f28087004e0cf41a4802d02a6211454e413f8daa05aa06ec7b30f6218048e140b983fe106433e408781ba02e41d480b9010e037408f87af0f5a1ec467780770bd617941a38343067a09bc09f8c0f0c222d9c0f283a10036117c2658a07016e334205cc0870f5e1eb43d88cef00ee321c30780b9027f047c7488dd10f5e1eb41a1833d04b902e63d880dd0f6604fa046c29d0391021e0cb80dd023e1ebc3d687b119de24ac03b87b3069217bc2f585e5068e021c4cb80a1011a321c30787b9017212a409fc6010c6502e61b38365098a010c8f9408d823e1ebc3d687b119de01dc1d083a9003212a45b386111d21021e06e811f0f5e1eb43d88cef00ee0d242f585e5067a04fc0aa8a9d010e0e841d484cb095233447488d791a3e02e43088039181e2d9c0ce8ba4810f1ebc3d6833d0bca0d2409f8155153a01dc231808701ba0dac3d88cef12561e8c2f58343190e007c010860f0a3a03e40f18845072e028c43380071142023446588ec827f01dc2318231031a03741b587af0f5a1ec4677803501261f6c3eb884f1192228c43487f5027e321c307851d072d04fe06e811f0f5e1eb43d88cef00ee1e8c1a485eb0bca177419a83a10752132c6688519094a12a46a58e911c9a18442538b670baa006c503838d053e04fc07944a98f5e1eb43d88cef023e17ac2f284cb19a2129425084a91c8639143848e4f09bf18148cb44a59af2359c956849d0c0a465c6b7442b880200ac02a41418a42118c118818d0c1e024c1cc87db109e21a206ec7af0f5a1ec4677892b00ee0d242f785eb0bca177419e833501ba18343078611190e2d9c11783b700360064503899703160a7c29084630856024c96387d90fb61f5c450884f1192212c45187f501e602fc0c18b250186337c2828141094a054426ec0ab253d129608f87af0f5a0d0c19e8a9d016602c46688c0f06c209bc0ce805a82831ebc3d685dd066a0d2405f8183164a1e8c2f2833d1a0605540b28167153a0cac0a085d488571eb43d780770f6233bc06e860f190e18445b38019132e12940e7842a894b00d403b87ad0f5e1ec467780dd0c1e321c3088b670036281c306834706860794218845f823e1ebc3d687b119de4ba49564431823e1ebc3d683490bca0d0c19e815504de2a740588c0e81bb1ebc3d687b119de037426f80dd045e117c1d984a50f5a1ebc2898997031a1fdc45087d90122024c26e88cd109e20b446388c911ca1ec467787a30ff22d9c00d81e3140e1484218871889bb00d403b87af0f5a1e8c2f785e50d3e1a8426e865310c238fa3fcc1c7034e10aa3fbc7ad0f5e144c4cb80dd08be08bc3d88cef105610ac0d381d916ce0a740e3451381ba117c1d9822f023e1ebc3d687b119de0d242f783470142006400b803516ce281c14e818b0a42144c3fc8cd110622e940258a9d0166134c07a82d30fee303c4508b731056065c0e448318f5a1ebc651811f00ee1ecc0f386590cfa3a6c72384a91ae51fe608f87138bd6179426545138f5e1eb43d88cef0a4200d408f85eb0bca013c0268ba5153a0b5c38984d3816615fc6ed44a5823e1ebc3d687b119de01dc1a485ef0bd617941a385cd0b96118c22d89971946028400c8017009e013401a8b67140e2e9454e829d05ae376c059871288bf037411780770f5e1eb43d183490bde17ac2ee83471a820edc72b84dd08be1a7c231845508b6265c6618ca301421004223445f81ba047c748822f0f5e1eb43d88cef06860cf446388cd1192213c416845f140e006c5b3829d0392065c12ecd7104de0974607445f8fea239467d8e570f5e1eb43d88cef0f4617ac2ee829f0a421c5c07986d709c202fc269422f80ee1ebc3d6822f04622d9c00c899681bb047c3d787ad0f6233bc03b87a3190e117c28e80dd140e12947488d411cae35c4254839910ce228446584dd0d3e45ac1188b67002a265a26ec7af0f5a17bc2ee8433106112a608f87af0f5a17ac2f2835509561c4a252c7ad0f5e037450387b10f66) (q (ReplayFast.packedGroup 6 0x95c4b482c8965b01dc5f586e70d0a236c581c85d06ed25e65ab91df18dd184e3d887ad00ee2d0c4bc861319092bee6c284d91bd92a663d987b115312b0e4be85049573028c0ba80e895371ec43d6807719ba18445ae4a9997ce2cb43088be494db18143d887ad0bd617743808a6d04ad2a0608385f90bee10fc1ef808523fa001a536c0a5015a141241cc1070bf217dc41c83de932b01dc00d85f70f661ebc33a820d0caa38924c8d1c7090926168e081ac92fb041c2fc917a90d325a4434497b97761ccc5fb49798f621eb45a18b6492ef1e0c349469f8f621eb434f496b8f661ec45eb8bd50c1e2f024b4c0a911ed1b76658868319551a7e34f86dd0db61b645d846dd8f5a1ec434f80450dba2faa4b1c175010925464368693117723bc45d492ba3da06ba493c60f16b1247e7568e8925c6393a457c8af0be924163d987b10f5e196c32c8ce916c2185463f48f7820e17e400348a98e6e1cd400d48698bca17741a3833d066a0b242b988a91c7a384c6d6854b1c5623dc3048605042e21a471b48f79c56384c3d787ad0bde17747068445084e23964638cb90e6632da470ce99084e396a434c78310d122a62fb8e3d1c2636b42a58e2b0ff247c4437c86f11ae22a4715928b1c25237e2fc8364918f1ebc3d68c41188e1cc462248c587ca36ba434c7ad00362fcc39a8bbe90af1a044b58061158520c62f785dd0c121112417c3e119191ffe5bb8733172d1fe6346868500ed11464b1897b00ca25421e9c54b23a50f361e6895500ca25a21e6c06100c62b0209fc7b30f5a2c1c58186831575041e2fb87b30f5e0f4c1e68e250cea0ffc1f08e131c56191c0838d37085e3232083c7b30f5e17dc1e68e250cea0f4c1ff8e131c56191c3fc8347067a0f8468687ad0bde17741a18335005a36b42288de30c12181c70684451c6e109c1e18871117e1ffc417813f0e920ad429c8107243d20be6d68e130f5a17942ee8e3d0ae6152c3c18cb888a3179419e83490ff200b40a98dad0f661ebc2fb83cd1c4a19d41e983ff1c2638ac32383e10f6217bc2ee8347066a069c3db82171c7a0b242b9854b078a21b4477885708a21e0c71b85ff0c0a387c7068445084e0dcc659860f1969114601687ad00ee11443e0868500f232e2416c54b0c922d7a411cc97192a195c5bf43f18bea46341b943cd868e1fe419e865304060f4c2fb87af0f5a0d242f28343066a38ac416802f006234dc10d8dad02a60f341f883d10e9220bc71e87831c6e181c30292251c1a10cc41143f19a6e0d1c1a485ef01420cf432982030f660fc44048e0d086621945b68683106248021e6c02f0bf217bc2ee83cd089a0dec1b2482d9c560d1c19e8653040634342fc85ef0bca1774709841b07d60d94416886506f61112432c20d0f661ebc4068c88905b38ac41684271c3e0374706480d8d022df432b8c8a8ff30f4c2f785dd068e0d0c19e83350056009c7098d371c56112c10d842f0ff2389443086971c3e180c2ff880c90c332843d987af17aa2c0c65e805f130a010c0208c891063196c5c347f98bee1ecc3d784130ce90f4e1e980271a6e00ac70987f91c3e381c3d987ad0bde17ac2ee8347066a38ac225821b085e20c470683b7072221165e08c690d06319a418c347004e0cd410d8343067a1824302880da44a203471b43d38ff2387c70385f70f661ebc2f785e5068e0d0c19e83351a1a0f4c709841907ce19d41068e25040620c430486051c56489410b8e370d2e2f2c3c191ff1c7a00b43db48319c3e381c3d987af0bde17ac70683b70722318c5bc865718bd20b63d987af0bee19d4712820d068e0cd47158697084e1a347068bcb0c12085a1e9c7f91c3e1ec43d683490bde17941a38343067a0cd40178031014234dc0a98831105a38ac10d84331c1a182430292251c6e47fc3db8e3d0f062ff41e988358e1238c2418c5e5067a0d240188153068e17bc01780a10bee1ecc3d787ad079a0f5433a8749040638f41f885ef0bba38ac22687830c0a38da416cdad1a6e0d2493a8e1f1c0e17bc2f58347066a38ac10d88231bc6182470683b707222ae44bb4823869249d419e833523fe1edc55d8a43059203f45db47f99c0e1eb42f785dd068e0d0c19e83350c02180c2ff82171c5638349128e37101a34344118e13005e00c469b844d23fe1edc21987f890471ecc2f785e50bba0ee421383e7088a1064644820d0d062f22406ce2b0f5a17bc2ee802b004e00a4709844b1a6e47fc3db842f0ff32f6c3c18e3c8fef0624059829b01e91f6e11e80a08fb3191c34883c310e623023ebc5b50f411ee62dd85028d3f2ecc8d38be68a2711b42c485f289531eac34f44a788ea0282252c6cb0b221dea22fc7af055a1b1c39341558322055222dc23d040510c61a5826503fd0fd60568492872f0b6c3b3438d8bfe48a214ec0db054a0442117c5270b72119c2f941718baa48240b9416b831a00ec2c1814682a3062416b8039028d050e14f8521023f17548d780f0822314ac07c40878132076c010401b8036021c013805d0f5e1eb449580770692179419e8095000e265c08f818d0462118c0488a9d0fa2054493992cf0222241407d8c5d164a339c40682f90b4605c200dc5e50bde05ac00d8419010e00bc3d787ad1256001c9488a9d023f05ac08f87af0f5a24ac2f585e5099633440a180b3256a) (ReplayFast.packedGroup 6 0x1e6a3ccc7ad0f311df63d7877c8ef71ebc3bd47798f5e1de23bbc7af0eed29e61a68a78853b064c14e4c07820e4b92600c58d24d12f9e175924497cb0e2c30b482791c6209a426c32b0baa492c4264bd58a8e0f1a421c84306552f0e195884f10992eee013809500ad2e9e051817525112d2e32486412229258e31f913a917b00b44b1444f89ae2d2a224c5f522fa22f210fc44f0bb6112210cc2190662087a5b2c3e5236125de32289768dbf1b7c3fc869e96c31914219918e969715148ed4b3b89b2463a479c1070f621eb42f585dd11e52b0e0058dd48dbf1b7c3d887ad15852bee3d887ad00ee33043078c68957f220c2138d3c953346641e34a818c8a2a645408376953319141314a818ff24a0a472c6450c9239ca463c8c711522392536c0770f661ebc53648e58f5e1eb44724a6d98861ccc65e49878f0601da4bec39106bd25a66e780131c7d259e08391e6924f041c3d887ad0dfe1bf413884cd12551f3e44a87ce91ef13841bb48f3a3021bfa46cc5490909203e583805f130d1b7e3d887ad0dbe469402246df8db21b7c60e46138f621ebc641873118ed15ae38486e4820f25a4083447d917e23621a4c0131bc9048e45f88f2820f048c02e8347066a11f43048605043a041c2668bcd157e11f4302860906860cd44be828e820f048c02e847d0c0a041c2fc85eb0bba001c1a4856b12fa141a2b5c1230c122f3402e8335068e0874300856b12cd0d261a485dd066a060405181828ad7048c02e8609066a0d1c10e87ad179a2fac3d88be70f662f9430286010bee1ebc407837b1786183c6f88e8f1d261e0c74b87490ad61eda23ec47d0c0e25e41a3847d066a048c02e821b0bd6177430385030bde113430988f7036a38ac3fc84330d3e398a47bc5dd0bca17dc2fc85ef0246017423e844d020e17ac3038503068e0cd410d861311060f7c3d687af11ee1d2c2b883db0c062bec3d88a99124e1fe41db83611d52001c36680a3150123de091847d0bba17bc02e844d0bd6181c2818347066a086c30986030f621ebc59d81b511ee4b6c052824d12ce1b3c3fc8a8114d92cee08385f9000e093c0dc46138c0e180c3d987b10f5a32ac6588cad0c263aa474786db0c22306c0da8b4a92db25b40308ac495f7395c2198e8e95872cec6584abf8d3e38da4bccb411c6d11f62f585dd1586048c23e8bcd00ba0cd41a3821d0bba17bc22685ff0bee1ec43d787ad06921c0413882890306259c4bc8afb0e962afc3d987b10f5e1eb45ea8bdb17ae2f645db87331cce3a5c3078b6495f7048c2ff85dd0bde01742268349066a1eb43d887010512060c4b3916f049238c45d38abf9c1a10cc5b0497995f6379a4b3c7b30f621eb45e88be517d62f9c55f868100c23a3c4b38a990c1e00645e1488392f22eec72f447d9c6e17ac2ee8503024601741a38335042a2f345a0869f04e217742f7812300ba113408385f90bee1ecc3d887af0f5a2f445f28beb17d22f9c3408df51cbe3a0c0d78429104239cc44a83df110614e423e84950d6a1b347524bcd9bc6082c7154b419c32135c70649278f62249c5a04bcb84e6362a5e0c757003525e621784331ca9249e3d8897923be249a5ddc4291ce52ece3238c2e968325e4638861116812ec65d88dd91b692ec62a485451b652e962f285dd0ae602ac2b64b9f8f661ebc03b8ce30e6631425bec63f23652dce29c8484908b1ecc3d6884496df1ebc3d68caf19621cc46544b6d8f5e1eb463a8c6d0e6231ca5b2d1e5035d2d8674184d91b3120c6418885896b3235c45e4b578c8a1e0c54d4b478f061cf25a1cdb71cda2cb6324854b078d2a6e39e88f19cc223c24cac549132120c646b88bd0d251b766608bd70d0632ea309c7b30f5a1b745e841238bee1ec43d787ad0bd61794309874b0e9234dc09186030c12181c70f8e2b1c1a38dc418896911ee093c12692db014a1b3c26289949063048c3038e370c12383471586031c3e1eb42fb87af0e921d2c08385eb0bba15ac090856910623864281808509ae06dc54d41238f5a17dc3d787490e96041c2fc834706860cf419a922502461eda4cac6090bd6177428185e50ade180c29c85f90bee1ecc3d785ef132a2a6c20f83c90cea0da41db8b43165a1a5c8ee8e8096871ec43d6807719ba183c63a4a9b820e1ec404281b315362cb43408b3b98361b6c6564b2d8f661ec466a86db184d2a062f585e5098a1ec47478e5f1d0635dc752899509421c246634a6d8bd617942628349068603e42ee85031cc63a246bd8d9f1d5a128426c8b09184603044fc499589ae13846c749798f6625e2434c4c30d9920e614280e88c270d1c19a88691a6e184c30482171501184e71e87b10f5e1eb42f585e51c1a184c41c87010512362c4b48e1909b223dc12580a923f2358c3678dad1c6213142a484a1198925a608385f923e520e608385f9067a0cd437d8a6d25360b22309ce0d1c5638f42fb87b30f621ebc3d685ef0bd60d1c19e8e370f0601dc41c86031c3e1a5c71286750cee0ffc2038e07076e07fc1c88613033a32143678834907338ac71e8e370f0638343d6834706860cf419a8217244a2cec4b48271051e02944ca88391c32135c59648398bf2124c1e4883892d301141398d8b014a25a259dc1070bd6177426685030a1602b44b4827101be1b9c04288db083e2c0a4b4c33d066a))))) (q (q (q (ReplayFast.packedGroup 6 0x39b472a83911c81211692e85eb0bde0edc2ee91cf088a211274bce671ca20e4474b525d9c9635de0088d7681731ecc3d785ef0bca0d1c19e80b8978b1934015840707b5211695e87b30f5a21143fc8bc50d022f1a8e7c7b30f5e19348e7525b8c9a0f6a925c2a70e5149160508241004548fe2c3857295f30bac1014a7795f203f453b52338432086c11a81bc870314b42928380a4571a5c6dc8660a44f15a40558490a4231c2430c520d8c023a72904c24b033d48060528254a3fb109c1e151f189ae0dda8f3c0111f0147962df84449b27364c6c8834aa3bf1d948eec20924b1474e26d8480a3a31a5c30b86d90d1d46be7308315235e1dfa8ddc4cd092a123a8d7c5d70f41469e1b484950d8546962b480ab0925467e11d820289bb0d4c26e519b86a649fa8cbc2e504660d2a721c7550d7d345e3a9874b0b16390a68acd171a2a0d2a8c7c49d0d851afe38486be9f7f12747df518d84d232a28c2c53101f1460e11f86aca3032fbc2fa87eb10ba37928bec1e3034541be23e881e9a5f135c69750578c0641ba7c7d05700223e3a8b7c75f0af221328b5c1e703413de67bc80111e813dde2a3919e9e773ddc0088f3a9ae3136c6b8516989ae0dd2837c1d103753f6691f878e9f3f09b41294c9f8a8e2fbc2fa87eb2396327a7cbc4cd07113a760f183a90c6d3a6e1c584cd070d310e5f785f50fd6310a748c42711ed3a3e29c8493099a45da621c85d18850e9627b9281070e119c1c38493074a3702730c7510e960c543eb4e578ea61d24171877e9c9f07640114e4385d21dfa71fc2a70e4d37c605682549bcf00447d44de58852310a6f1c0131bb3003c7ec4dd787c20d8a621cc4306e5375625b83689ba312dc6514dcf816203d26e1c2b10e4d37062a7855b0be530d61c28bef083e30d26dfc39f06c936f63a8877f065a1e826dcc8b7114936de5f78c358fd630d26dac5910ea136c625d83689b5f10a45814da5884e32326cfc46f0d5936761e38d99a42e120a6c7c7810dcd361634b861a9b07180c0ec81ba83ab07540dd4d81825206440a585f29af712842404c978a8e325a6bcc3b324a935ce1d483869ae309cc0674d6f801e3ed26b5c39b0709359e300839f070930d661a83c29ac7098c8bb4d3d8c0234f26adc42706e135661f088089aaf0e841c34d5380223e7a0d7c273035d3506409832a917f11f445f4c47988e236a69ec39f070d34be1318ca11a57495424a8cd89a4b098c1ba4d1f87ca3232683d25506ca14942c785f29a0b14a43934d03892a495267dc39106e933be2418ceb87c2339e24a836899cb41bc0088f9699c70e841c24cdd8e121b0266ccc470be9331e214919b078533161b283690716330624a837523ae120265fc1e71973073c0d04cb7805a05d403e4ca9857a095215fc2bf195132d620f8c8c99530b141a54ca388220da2650c38b06e9327e46883c7099a107c1c44c998a8e0e141c3841f099a325e1e3921711a1323e11392d89917107c1c2476d8eda1d42643c285037d3206052828504ad31fe142928c98ef00a463ac34d000d31c63848c6f914e23543724c6d85be080a62dc75518b6198a634c89f121531761368c5698b7079c0d24c57858e02a412a4c47a3961202622d1990785310e1e1838b186b0f841b24c33a42e0f1247cc34f25c123be1f583c291d70b1c9468271117d238e052825691af003c7db48d18a8e1212467c42906ed23266168898917f1b9c24287810a721d4a218c2e50861215e346885682db1e9c0b641438316050a3e4c1890f91205e3d388169173062490844d38a36134a459d26124b51fde28d87f6872f1e9c1cb48538f52214a450c189191d22563d8927890cf0aa4915484f8f6248ca38cc7a90e311c5e3d48716828b06240a241478312051a3c6c7a50f191e3e3d2878e8f171e943c547158f521c523b1c7a70ec5024e0c68092811f063404746a18f561a8207ac18b01e903c60c580f081df062c07740f3831603ca3b2c7a70ec91da63d387688ec31e9c3b047678f4e1d9a34ec7ab0d3920de42788369017213c40548419142219a409c8a110251fb642087ec8fc722543f14877919221da448c8e311212226471888890c7238c431483d91c620f243ac8f910e922c645f88d0915b235c45c452391de148a451c8ef1165227647588ce913723ac45845f5915a17d22eac8a30ba9226644e85d4912f226c2ea489391321752425c8970ba9148e44985228657212c195484990920caa617c34d175105be0c3816e812306340484173830e05ca4b1c64512c51f5e3d687d6894b1ebc25247db832a1f6a253c195094d0fd61a983f48223064c0884c2785be34421f6c18d07d923b63d588ec983b041c64f4c1b869a4972609c7af244d303e3fc920086cb0d341b240a1832a02820a7c191029d05360c8814c82a706440a943db86a20f6a0c1c18f030505fe0c7817e8d5f1ecc35746ad8f661ab2355c7b30d551aa63d986a886d30d341b4448f86a6123a246c35309190d8e1a68362870f0d3c1c34383869e0e0a1c2c34f070912461a9849089270d4c24943d786a20f5a1efc35107bd03e60c980f887b30d441ec43dd86a20f723bfc7af0efd1cae3d8872a8f431eb43d047298f621ca2393c7b10e4d1c963d88724981b029c8c2417d831e05f20c0c18f03011e7e3d6879e8f3b1eb43ce479b8f5a) (ReplayFast.packedGroup 6 0x1b8e138825904a5184e3848e76817347dc022408981721cb430691cf008a081c0838347066a384c71b86490c2638c410d8e2b157e1b8c1a78089004e001c4b58389083e25b6224897692d717ac2ee80ad014a141a472c33d066a4a62371c72d0bde17ac2f285dd076e383422292e3084e15b42818b4116dd184e8e78e130c9225b438480452366229c23e88a30dc6187413881c1020e0d1c19a81bd042d02e647291cf017225ac0838387070a107c39687b10f5e1eb42f285dd1c2638dc324870917de320c64287eb0c261cc41df856d090e375a05cce3112d60d3c8e78045020e1ec43d78347066a0e1c4bd92e30d9a12242fe821b234645cc05c4a6d957e38aa4bdc10712d601141a783870e5a473c2f585e50bba0d1c19e83350ada141c597897b14da0b22597d1cf008a0d1c19a8bb114db047410d497b8f5e1eb461b8c7b0e6631e24b5c8e50f621eb44b58e370e1232144b6c7831c5525ae8e7872d0bd617942ee8e3125c615b4281897916d923964728bf51c0d239671b8709068e0d0c19e83351c0e31ac90f48c787220fc2454c7090dc1211642e83728dbf4ba46f64045808a193436f480f893a33623fcc20b03551c4e24e847e8dbf211436ac34f0d3f041c2fe4045908a01141a78107165d011671586d5008a1cb4422834f0bde177434f844b0dbe1fe44b546df908a01142f785dd0daa1a7c22586df0152203c3c1872d0f661ebc2f287130d022fdc3988bed0ada048426f88571a9d1c4e42285ef0bba1b5434f844b0e5a0d3c5db46df8f061cb42f285dd0dbe1c4c34088c71c6e137c2b647138f661ebc4bd46df8ff21a0c53646d5808a1cb43d987af067a0cd416486d50dbe22a43988c590d062ef236fc7af173e1a0c5e38bb88d3f211406dc34f1bb901163968845067a0cd438982c901b6466c26f872d066a0cf416480a911ca041c2f785dd08964a040c1869f049206fc022880f0dbe34c46a782731a51203e1a785ef068e4a7c050469f8bba0cd40c181070686094c138828f03760e141c484cd0d3e006436fc7ad0dbe25b45ed46df8f5a1fe4407469f986a353a06dc72d066a0cf438982c90dbe09242f285dd0ada02a4422834f24fa02a400d869f108a194c08387ad0bde17ac2f285dd08961b741c480db0a0e0a1c72f8e0117e62eac5ed841901121adc10683bb1ced036e36e801b00ee1eb43d1828501b6037c72f89db158a2fcc5d58bdb031614842d6857910a611543dfc20911251b7e2f2872d0bba15b419a833d0e260b2405480770d3e21141a781070f621eb42f785eb037e1bfc12986df0a0e04742258e5f17ae2fcc5ed8e0108322f2c10687bf16660eec8d446df8e5a0cd419e8713059202a43d881070f5a1bfc42281bf069e49f436f4e01869e4a7a36fc5e50e5a17742b687ad0bde112c72f86df17e639ec2a28e889bbb02a493e4bcb8f661ebc2f785e5083248bc33e471391ca211408387b10f5a384c38984df0dfa386426692788e27041c1a38343067a0cd471b8713037e095c0229225014a2f2a389c69f1c0e1c4c5face311103468c4404bf18c66387a389c2711c6e1a7c7038e1311ca1cb43598bf104961c4c6ee8e190a8a2fd26eec48f099a30d65fe86e697eb1acc70387ad0bd617942ee856d1c32130424e8ccc97e31cb43d685eb0bca09546f880a923f213045d891ff19992f1e3418bf0965f17f43258e3c9653037470f469f908a037470f810722ea1ec43d686ff1c6e38ac422810722ea06fc1a785fd0c9603741a383430d3e2fd45e387831d5e38048d18ddd03ca070c59786db16512fd68ba8e2b0d3e1ec408387ad0dfe21140df834f0bfa192c1a38343067a0cd472f8abf008a48941398d8b1c62029461780888d3f1ec408387ad0dfe21140df834f0bfa192c31e870924ee49a445386dd17ea041c45d8e9b0d3e25dc1bc8c351cf93a6e46a88a3020e2afc0d486e11d36187236ecbf50f661ec43d686dc97af2fd43d885ef0bba112c72f8bd6a2eb21141a781070bfa192c31e87b10f5a45d426f86fd099a384c71e91b3238a38642a28484a4f315144c851759c5609c493b91751c6149de42280dd1c3e21141a781070bfa192c31e8e3d24e638da93ac68117ed49ce384878324c31b8c5fec47d23652f1e3d887ad17fa01dc30783a1178d2fc63998bf0a3ff38c424e8e189cbf0d1c1a1833d066a47fc9124abf9c7a1e0c71b49698c8e323233fc67f0be9259e45388a30c3921163d887b3020e211431991cf157e25a48e788451cbe49846fa88831a8e17bc2ee84452359220e4418966a3df109c32383f0979b47bc1e14969908a1ecc08387b10c66473c4b48abf87662afa4b3cbcd12cd2afe3d887b3020e18d40f180b892d31ec43d98107108a18d431991cf0bde177422281e3235a0ecc93991ff157e25a2939d26124d30d1c1a1833d066a4892930c9ef10892afe4b391ad157d49763d887b3020e078c31a4845a39e384c71588451967109c7064845908a191c1f88e0c92d7303c3d9833d066a1a0c3988a6d12d632ca5dbc7af17b21eb45ed833d066a1ccc3988bb717a625ae1648ba5024b04940034845a39e17bc2ee844507163834213884512d6387a422ce1f0bde17748e78445181e3834213838b0c8e211457d925d1c7a497e39891a0a4bb0d34083922897eb1fe43d987b10f5a2fd43408bfc9cdb)) (q (ReplayFast.packedGroup 6 0x1f1222cc045068e0cf44b58249000e069401382028727184c1c5860f06ae0d3c083838707260e140b7851d021a17bc2ee8785003e116404a844a88b30cf41a38045040201dc2d087b30f5e1e8c2f785e508361c4c0508b9d16d6273c5c0806f0af20c140c58459000e227c4b5890b0f0f1b5c3c647858c260e2c1ab8107070a17bc2ee801f00ea112a309c38b06ae0d3c0838387070a184c0df92e912d601ec00347139c4a372c0f48d0c8c270e2c1ab8107053a0e1a2d5c8351c6d054e2f2833d004e00b40a9407b8bde177403d844a8727041c30981cf053a06f21abc16f0a72041c3d887af0f5a0e4c389874d0dfe45b4306838b0bd617941ab92bd098a49521abc7b1020e1eb41c987130dfe1bf43d7816f0a721d2431e83571c6216ac3adc0ad092116ae1c981070f5a1ec437e84891c1a17bc2ee87130f5a1ebc0b7853907261d2422281070f621bf4266863d0c2a183c1c583911c2601143d987af068e0cf43ad85ab077632f45a686b70cb6302495b8b868b571ecc64483650b551d6e02285ef0bca0f8420d8417198e36943accc2f1a8d1c4e1c9860d021a0e2c02281070f621eb42f785e51d4239f474b8e67052a0d3492a849506ca0f8420d87130bfa1bf42668489198e45cc6a847139cce3a2c8d98c8d238a0db424043938c1e01dc086838b0c1a01141c98ea11d2e3acc14a92550e121b6424a91b31d5e471497184811d150e4e3d7816f0a721eb43a48e0d0c1e01dc2fd83930db21c242f785dd088a18343d985eb257a384c7158e31084e4b8c2818caa8dab0e2c1b28e6c872717bc2ee84450c1e01dc0b785a10a3a04343d987af0f4633fc73d8e631d5246f41c991e3197a0f842bc87d9113e0c14485878c8c27073c0114357899a0114737838b0bde179472d88e107c2106c6638d43012a0a7400f416f9252183c1c5829502de229445b83570cb905be14a838b02de0d5e1f0836506ad16ae2138e4a87df39f41f28e5086af384c14cc3e51c0d0a56321863f1ce505be5af810d1cfa183c1c580450bde17940b7841724aa125414a8e7725c646cc5978e6a852b125408387b10f5a1c2435b8e7b0dfe1bf426682951cd6471c23f42958f661ebc3d6848715f61d320b7c60f0716183408387b30f621ebc64a91b306ca47147368e41070e13340b78e6b09be121c36686131cf505be3d887af08fe1c4c24a8356821b0e2c3d887af0e5a1b5403b89290c8224943988757021a05bc14a829916be0d5e3668e7685331ecc2f785e5008a105c64a8077020e1ec43d688510dfa324436c8b5f1cf50a5692a8299052a46cc8e2849506aa4b8c1ab84cd08fe2d7c735435780ee041c3d987b10f5a334c36c86fd0906247a14cc72d0bca17742b692e3052b2d7c73b416f808a1ecc3d885ef0bca17746708c9b174a15cc20d8c77082d043649489250eae1b541c587b30f620f8432d810d17360d940228347067a08048d18ac2821b249436a80770e621cb42f285dd067a0cd408680fb0ae60b245cf410d87161b541f0892512520d943208077021a16ac0b7807724be39020b7c9290c1a0e2c36a83e1124a0d9403b810d0f0a31943ab87b10f5e17ac2f283e51cda39dc26f8868821b24a41c583e1124a0d9414a82990a3a11643ac87a311260434907816e853333dc1f28cf8852b23146d9416f8e5a0e2c36a892900ee249439887590eb605bc3ab860d020e1ec43d7829507ca39b473b86cd10a20e1a14ac077020e1ecc3d887af0f5a390472683eb0d9a051442886fd15161b64632416f87c21ecc5488365028a0fbc1f58e40821b24a449287590a3a1e8c22c884b1d0a227c1f087570daa01dc398872d07161ecc2f585e50bba0a5414c856d173e0d940868c65162a1e1c36c816f19a602fc283429986a602ac14c8113000d0a661f08929124a1d5c36a80770e621ccc396838b0f661ec43d78b9f06ca319436c8c4f10a21b3462583571c990a56473872d008a041c2f285dd0dae1c5414a829916de15b41a9924e96df1ecc5cf8c2b15f709246054ac39cee0f9472649258f5e1ecc36a892516dd24a60228e248dab2b0c1c5892917061b52470c38b008a0e445d546d5808a192439685ef0bba194436a88e1088a497c57d4b838c1e1a5c32b87570caa2e8c3988ea50e5a01143d885ef0bca17741a3833d234608045ca8b83082e4b8c2b64ba3808a1ec43d68347067a2e8c10091a31d491b863c186e0976f041c6454bb18a8a3a0a494c60f12512eae1b28e4692531ec43d7892916df1cb40228107249d198e6dc8662968322744524ac3808a39bc34b8e72808b473c0228e12817337e43db8eae8113070c0d540458172041c044838b008a0e1c5a08ac30bde473c2ee844b00ea01ec1a7800701aa007a5a0c0b9008a02241c58ac30bde473c2ee844b00ea17ac1a180f9003d2b0e044838b12d3041c1c240b99c1a02e45a080890716473c4b492af084e0e44725834d06ca104c68e869f0cd632e45614969968202241c592bd06ca0f844b48e2a96db041c67140898112387c5a0c045068e0cd44f7821696671ec43d9810725912cbe8e28482957f06c410b497b883e24aa044c089008a0d1c19a92e9042d21462f285dd090e15b2044d1cf0f5e1eb42f285dd12f611e4044864b0e961d24163856e86bf21441af4089811238f24bdc0891c7a386432583530d3d) (q (ReplayFast.packedGroup 6 0x15bc462816d0d6a220c70985ef0bca0114494820d082e190c0b781070f5a32642a38361199923167098929017e190c0b781070bd6177436b85070712107c44188c389b6325a0b6c5e501f617742b7801b0332384c3d6816d0a8e220a0b6ca9714060a7c290816c910705bc2f785e5008a24a4106841701ba01dc4418e7e9047070430e420d8ff6083226ac7b30f5e13545bf8b970caa2e4a26ac1e70f661ebc8bf8822833305bc599819886931cc460a4199808a38940b784d509be0d2405c84791c2619243d887af0332230c48f8ead07ca25a436648c38692230c34b89869187066426a83490172384c32487b10f5e3a9497186cd1c9612541afc3e506bd1c46008921e833305bc26a84df069202e470986490eae38dc38488a72366228c458861d0d7e070412c81a3008a1ec43d78347067a08046e581991741135626a8e7f1c2615143248e7f02de384c08383bf23920f8424a83691185135602287111d321c4446243bf97de1fac8d991c509aa0efa462c8c51d06384c324816f020e46cc5f791c9238a1fac24a8485099a0e2420f83bf07c20f941b48e4a918b2ec470947119c261c442a28e188e23386447285e50e5a17742b688c50d2e1c445cf48c59c2619240b78e13020e46cc5f791c9238a1fac24284cd0712107c1df83e1092a01141b488c491cb384c32488e512b6384c02285ef0bca106c5af83e719ce47224adc649008a0d1c1a1833d066a3a048dc8d1491cb01142f785e50836384c3d987af068e0d0c19e83350a8a39fc7408d1507d608343988c9d11071a5c741471182de0d3c19e833511c9135620f91cd07110d261a4841f0e222db40b74349808a3a34709864906920f0c1e38b4307d6151468c84dd1cfd0d263f58e130c922fba0b7c16f1c3e220c92e833d068e0114100816f1c26041c3d987b10bde179402e8349164e18cc4f783b3082e2eec1f3871316d2256c1068b81044e1a0c23184a909aa02421a4c349034e47da4f7c1070f661ec431a80190c65220e1a481a7164e220c706434982de387c4f787b10f66041c31a81e30f66041c3d886331b8a0ecc1a44b2f89c209cc12e4883910634da593c16f1c3d1126224925691e3315407e8a948e771d5c478873a91cb0b24472929e95f703fc55648238f661ebc4114aeb916e21aa1f3c34706860cf419a83e707d6343c1f283e7808a391c1f38d1a95870a140704a8b8d0232324e7c547090525e692488968dc32ff43704969892a0d7a492d267000d241600d87b30f5e49d45ec48f382ae081c04247fb80ee195400d410982b204243fd80ce91c347048df48c5a526391a434c4db13211f3e3e7806890cb00c42b383dc90a31cc457548358056001a3e2ce3d14da2f047184785805610041ed47598cb2195c61e470d8402014a28ec3e10c8632321f8c0450bde17941a3833d0406106c68683eb10ca38aa1c9c42f1c550dbe75484df1d050a6621483f082df0a644948e13017201142f785e50bba11140b7841b1c1a0d1c19e8045040638ac213839310c905be2f785dd088a0a640b78e13125202e41b7851d1c19186e9678c2e8a3b0f841c9851d0852351c013809500fe015496787588a3b190c1f8439387d20f8c32180450f661ec43d787a3068e0cf434b842700ee32ec65e870d0e16196c35b875f170e30245f788a7040206745ac918b169a495c6ad8223060a169c67a884c86df1ecc1b78e0d236e38aa1b7ce0d0f661ec43d78e2b0d2e109c65d8cbd18ce1ad41b08ca686af190c6d2429986de38c20b7ce1312520dbc05c860d008a1ecc2f785eb0bca105c1db816f1c9a0f946148c5e82df17bc2f28045082e17ac30683b7053201143d987b10f5e0d1c19e8c5f18c631841ab86b70c222de40b78c0486df01147128e130172183402287b30f621ebc2f785eb0bca0d1c19e836f0726105c70383b707ca317c6308b790c22080459f819d0d9d0e4e70687b10f5e4b8c70c88f30d9a25e4660436f8c1a1ec43d785ef0bd617741b783b725c61b341b088f30a0625e41c986570cb2324a1c9c1070f661ec43d787ad0dfa25e466b865b19210dbe7098643017201142f785e506de0d341b2841b0726070428e861b0dab228c453451d8d2e38aa1c9c0210046010c95a436f808a17bc2f284171c0e0f941abc7b30f5e317c32b8c62852b135c66c416fa56e2cfa086c6d906dd02e60868347066a02e42f785dd088a38ac36e821b008a45c41c5860d0f661ec42f2816f1cde39b472a869724aa32ec24a86d523660db420d91c50902335461784891cd505be65980450f661ec465d86971c490436715892901720e2c34b8295021a229c4518619038217ac1a18e370046307407c410d820e0d1c1a1833d066a1a5c5db8bef114e2d6445188d5070e495c30c84cd040e070437281bb0352489205cc10d008a1ebc3d6816f0a720e4c05c8ea11be61d3416387b6817314741c9835702de04341c58295017239f408383ef196a0e1205cc5390f5e1eb43a68e130172137c16387b71b4e151c6f640b98f0a1edc6fe91a30e1202e23c2c1070bde17ac2ee878512d2112c1c3919b0a0d1e161a781070bde17741c2811d08950fbe1f0880907dd184e10592048a3b0d5c1c58107070a183c1c9860d068e0d0c0f286150f660cf40228201164e1c4c1ab838b0bde17942ee844b1c4a24145a28417012a) (ReplayFast.packedGroup 6 0x24a406e810702de011c1a780450f661ec43d78347067a33a42fe865b173602b48b982028333133406e83e1125205bc0cc84cf049e137c4048c64849f093c7444199833213341f8816f020e0e2449480dd0ff6169c70983e907d60f8c02387b10f5e1e8c2f785dd113e226448587c30f1a0c8418383050896017404784d50caa2fec03a899289ab1ecc3d88b1d00e6263a1f8ccff049f041c3d887ad0df9037606e8e131252190c1f8886f078501ee08387b10f5e1eb42f585e50bba01ec2b785070e9a093c37f407b800201ea244c0470bde17741a383350896086c36e4459885e14721f8c5ef0bca011420b816f07422eda06ec16f1012011c3d987b1193624a41068e130c8603745458e4a81bb24a402387b30f62326c1068e131aee190c3408d1e808f011c09980ad015203720b6c8a711463612087ca1d01822692084ca110186267206ec0bf021e011c0b6816702de011408387b10f5e1eb42f785eb0bca17742b7874d049e093460386cf0a0e38641f88389021206fc03a8055082e03742d58e1e87e305bc08380bf0bba17ac2838389083e384c49486430f6e369c6f688c31bf90e4e5398af501fa30e20b6c047026601ec0548347067a011408ac2030bde179420d89291c2617742b7816d09a901ee0b7834f23e5011e0238141021e04540b3807b005a022e2f785dd089634dc4948e1307260fc203dc347067a011410185ef0bca106c49487af0f5a01ec3a685390116186c1f7c7b30f5e0fbc22c8759187511663d987af14ee195c57b80fd14e90fbe5ba8a3501fa2ab2045c9291c26022c8d8407b80661edc1a3833d008a080c2f785e508360004494816f069e041c2fe874709aa0fbc22c807b1b5a0d1c19e8045040617bc2f2841b0d36186c244469b868e0cf402282030bde179420d89291c261ecc3d78e2b0d36196c32c83bb19791a6e3d987af101a2bdc07f8a7488b30d1c19e8045040624a42f785e5083613540b78e131b5a11642a384df0dbd11661a3833d008a080c49485ef0bca106c26a816f069e384c0838343066a343491283eb037e122422c87128c3701142f785e5083605bc70983e790120f9a244cafb14690fbe1a3833d008a080c49485ef0bca106c26a8e13092605b670c85471b5904fe5058aaf02022aaa08ac1151c5504260b387b702de041c2f785dd08960e2426680bf1c261ec43d787ad0bd6179423c856f0a0e1d3437f82b504e24ba46d38d310a8e042208ac027068e0cd410d85ef0bba112c0148141022604fc69b81591b59044e709842f1a6d043e2f2833d02da043c089811524dd044e3d787ad0bca0cf43a6811324dd043e0b6816f069e1ebc3d683ef0e9a001c2f2833d021e49ba1f7c16f069e179419e892482db17ac1a180bf01f206646bf929102de01142f785e502da105c02682fc86df24a40cc83ef02dd05b60cc816f002220247284167833238f20b2c095003d012602285ef0bca012420d414589b633620a0c0bf0bba0cd40bf8183005a05bc1a7929a826749440b74119812a0152024cc2f082d011e05f85dd066a006c9628047030605fc02482db0265012602285ef0bca24a4106841b00ba105c1aa803500ee006c32b819902de0d3c70987af0f5a1e8c0a28051135a0124462818b0a42046c08c80ab08c605041f68a970e9a20144b98e8b0a7a17520a2c7ad0c3628f2099c0450bde1794494820d083603ec02e8035003601dc0cc816f020e04cc2c28145100e1f1c3e188ff07da1d9435986b502ca013c0398f9706dd05963d685eb0bca262426e84c480934ac451e4047808a17bc2f28929041a106c01a80770036195c0cc87ad0f4605b40238049138626b44e8818705b616140a2804f100e1f1c907893b0f8623fc118846307da1d940b2816706561c3c4494049808e05b402285ef0bca24a4106841b006a105c03b801b0cae06643d687a303160a7c2908049091205940b38883118a0b6c2c281450f8e483c195869b1125231651e804f1295220e0b38521031617bc2f280451252083420b8355083600d400d80770f5a1e8c11884630282201444c87c3012520162c2857d14e20d84543448986aa00d45598a27009e0b6c2c28957028a05043e38af111fe0d843b286b516190126023816d008a17bc2f28929041a106c01a80770036195c3d680491566289c02782db0b0a255c0a283ed02d31f0c40340498a420a7c0c585ef0bca0114494820d083600d403b801b1c26190c3d180c101860dbc024804f091208c423183ed0faa1f0c9248169186a1c520b4c75f0eba21240b488988913148414f85ef0bca0114494820d083600d400d8e130c8605bc1a787ad131a252c16d8585000e05144b588050dae137c924871511061ad466c436f8bde17940228929041a106c01a80770036195c0cc816f069e1eb42f58a3d17220b6c2c28145100e1f1c3e188ff07da1d944af86b30d6a010c5c6800709121312023c5ef0bca0114494820d082e0d5420d803500ee006c32b816f0f621ebc3d6804700a2013455989d112be030c0a08b9116f60de41b086cd171201fc5c680610d6a352a0b6c5e5067a03ec93785ef0bca0114494820d082e01dc0b692e306de23143848c28918b05bc2f785e5008a24a41068b29082d0dbe0b784df08f217bc2f280451252083420b80dd00ee3a4c34b836e82db03ec00d85e50bba)))) (q (q (ReplayFast.packedGroup 6 0x9a46f84ba188d21aba5cfc5c30f39256e2c4925508da256a5cec26d0da52e6e055856709252e6612a82a104ad2e5e20083d8972b193c72b47ad861206943d681a29727109c8bb91991659179623282bf092617942484b91896649525c6c49f09052e2631f88a4970f0b0c141919497070e942d983dc970317fc90d4b7f8c020e7c31b4b7b81524a125bcc6450be92dd6322920496df09b40d14b6d8c7e48aa5b5c18f032626dc0628afe969b0e2c0e08638968b06540c7843f00fd2d0e1c5801e8457063c0c980a70455198e3ab8662967f1fcc96c4b3385b61d92594c5ed0bbe181c304850a964f06540c981c100491d0e3a1879e96470af43a5407588d601d258ec2a9054206f2586c1fb03492bee0168175174e028c57bc1270b1a0552578c3a907092bb600e802308ea1f6a561cde904e63632559c2a103452abe011801d0a4e11d40854aad88660e441b94aab8c8e47f254bc23108c612a2445c34f06a211a4222450d853e1484079888b0121142628685d90a112a2e29385029503017c181817294ef0a7c38a4a758b86060a538c0ad14ea095c0bd830d030213cc5384a75815a0c4c3d1818114e316dc2494a6d8a92120a46fc40111bd28f62968525070d28d62eb85e3089507e60fc81f3008d07c60f881f7008d280e18a85bb0df21e824f7c2e909492746017843f07b50d9e1a7837912ae0d942c78366933b220c35784770041264e30385fc93231364240498f847a0682460c1cf0c06415c0d18cb9037a0c44150801a8f9f1f3c460498d8ef21dfc2eb858b0f421d4a4c3c58b0ef925ae0e882ad034501d611b8075014125a62da87450f39257e299852f06cd256e2d8810b0a4e14941b3495782a616e41b38525021524ee1b483dd06ca14b42d9858708ce042a494c38507121f2e2d887ca8cc31a5c33049278a8a3672492c7bf0ec9247e2a28482920b165c0aa48f98b260552472c1df034101de03b8cdc918b077c0d148c38a4a142a441c4730d5d2206174865890df073c433c1a105ca068a430c1d10341217e37f87050a521caa427c5bf0f3d20360eb81b8900b18240df47b78a8a1eda3fdc2ed008d1fb62b284928f97149c0b347c5885e0f1a3dbc3c70f67485c24247b18b1210623d7c2e1022e49ba3d6c2a30eb11e8e18980df0b7a060a034c3c70f9601a23acc23b05be011a389c1d10c0618e236fc19503261b7a387c18f03262b0a36fc1cf00391b7626c91da8d3f11a411c86ae8d3718241c2465b8bb6178c8ca928d0add19662fb867b0cee11bc357461b88e61aa22f9c5bd02f917be06783770fda217a2f5c5f70742202492a8387070a104423285e58a4a17762dc810a8ba315941ee45ab861a16dc090817e8a3b09b41284513804e02545dd805509bf0bac93744d59c7e1bc491444898de638fa22cc5290e5110c62e485cf0ba21ccc17d91de87e3029c27c848e87df0ac442743e7a48e07b21e7c5bb062a1be43ce43a587fe496a1a5c2ed0ce61df21a3c26b04a10d0e29b80f8867b0cf42fe86210d5d0cf633386ac866b104c1b242bf8b12163c248401b8036465a127c01b074908be00d8d06841b006c6c04199803637020b7c01b057d059e00d851282a7006c1174141803610c2099c01b15d9045600d88668227006c931410b803617ca023c34b0037011c00d864f06a21a7a083c8f11631011607f8a6a8037011400d8e2481bb2ef45df8731177101de8e588d2803738ac71e80dd00361d5c3988077041a1a5c08387b30f621ebc7188e1f0d9a18cc1b088811c0d006e71e8047020e1ec43d6834706860cf419a801b14da1bf437f84cd04e2042c60792e9244a397c21f8a811c19042e00d8a6d020e1ecc3d887af068e0cd408a821702162fdc20f869702262fc208ac01b25d229b2089c1070f5a1ec437e834706860cf419a8217244a042c49383791c19042e607890481bb011c1a881070bfa01143d68347067a042c3e28a6d234601dc00d820d0402195c06e410b820e38f432087b10f5a0d1c1a1833d066a1bf437f92e9099a09c49128e3d1502383426f89911c3103761e78b988173073c0de408b880229e2024c43f07bd011e0b38049017205bc1a78e13000e022c01383e702de0d3c08380b9000e022c01685fd068e0cf402280270406054c4948049008e03749408c0d00f21d1c1f78dac81bb05bc05c834f000e022c0168347067a01140138114811702e40b7834f000e01240238929020e17bc2ee8347066a112c10d808b0f6e0374085820d0d061a045e486551209022e0b788f9011503760838047068e0cd410d87b701ba042e6438df481bb00cc19a85dd068e086c2f7844b1252044c4308d36809302e40248d371c2624a422c8e2a81730294023407b89424722023cd8b0f621ebc05f80470332093c05c8cdb01ba04cc054807a81bb011c05c87b10f5e05045918347067a011449480dd0f6633a432c8ba104060cd401380410912086c4c98d4700be2fea05cc24f0332384c49480dd07ca0f8402380bf02de0d3c02281070f661ec41a3833d0caa196c66a8b9b040608042fe8e9d1012391472580b9091231f4013809522e60de402a807b021601fa1b7c5af060e49aa127c36f01b906660cc84db1c3224a406e816f020e13341c48047008a1ec43d785ef0bba0d1c19e844b049e195432c8ba1040602b40138132849f) (ReplayFast.packedGroup 6 0x66a414c29b045a063c0c8833b068a00d401c8135027e03d410287f5032e20a40464a6f853608b41958a93091629ba632c7ff053606540c780fd12aa08b416781850be20d143d282fb15260cac09a848b0126118c634475d831e146407e819512aa1ffc06e818503220cec2f3875d18ca0c7c149829f052e2b4c58b8ac9186a2c542318c7d0f821e2436b86f3161e169c3c6890b113e25e454bc6c70efd1e260c7819101fa31f43e0819512aa118c16785ed0682061422f87291c7e25e458c874d0c1a1acc758876511fa23fc616889f0f122a5a63ec5df066631ee37687a098cb146407e818f18ca0bdc17a8ac115a606c463cc3450666085a632c51901fa06540c789550be20d14632823118d31ab458a4c658a3203f43ae8195031e255416787ff01ba17b40c28bc325b20cac48087f309162cfc5778c691592319458b83ef0d661b1c4bc8c6b8eca2c62632c51901fa063c6348ac90ffe06544aa81850eba0b3c96c87f30656122c59f8aef189a2c545e189010676179c632877f0d96319c5854c69830a146407e875d059e4b643f98dcf0ffd319e05980f498cb146416780fd01ba063c0c8833b068a25e458c83970eca1adc32b8ac9256e04fa626c5f1068a18bc3584b3f88c22a5607a8a6f826a024a3aec18f0f561ea458a8c35162d14663ff8195031e06140c8833b0bce287c4a482f90a322a543bf875d0d8e1b145288a8505960a5c05b851b19e62a4c5178c35152208c45374a93845a29be59f80f48f3b00d4049475d83220d142f88519152a1ffc549829f0a421d743588a910f1738a470e86971c451d760c88a930f52179c19d877d0efe1acc0c78a1f05f206544a48913030a17c41a2860d0e321ab44748a9104622f0c16682cb1472294438b87530bee4adc31a47178bbe0ccc39f88870f4114660c78191143e0be40ca89490ffe17c41688c4d15260a7c29085190eba18343c587550e9a148414f87a70bbe06141998bc311d21c5a3aec755053e148428c874d0f4e06440ca89490bbe06142f8834506661ac4548823117860cac474848b257e1d7438bc79d0e2d1d764808191068a17c43588a910eaa1d3406e818f0bce183c537875d0ec61d9c35a8581150a0e4c1b0922d0ea11d760c883450be21ac454888e9032a25242318521053e1e9c0c78a1f030a1d742ea816102ba0fb400480f08ebb14842ef83330eba29dc3cec6d70f4114663d38191032a25240c78a1f01ba177c0c285f1068a0ccc74f85190f3a1f042d78c650c1a1ac454882310d2e3f62632c18f0322287c2d787a7032a25240c28c63152208c42318bc3109a23a43ae871898c717c41a286ac8a331e9c0c88195129206142f886d70a32183438b88e917861e2e11482311472460c54845198dae037474f87a7032206544a485ed031e06142f885e7068a1ac474a8a910d2e08c43078655178629bc1c9890d11d21e2c38a85190f821acc54283610982318605682570df20fd2626c2d10f4e1d540c78191143e0be40ca89490ffe03742f68341030a17c41a28c4d0e9a1f0474f8c590d621ca43958e9515221b5c359869704621e2c483890d04122f0c3b282970afa294462fc6c9150931660ca8193189e18c400e4c4f832a064c00f4c4d8bbe0ccc3d0818f0322287c3ff81930dda1bac52b80e7189703046c440dd8bbe0ccc396879f01b931160ca818f129e08c45724c3d831e064457380ff14d101160c781910089267e0c781910326267c07f89b298770fb409a80f0937b2a4c07e8b1692f303f42c28b188fff063c0c88193137a03f44d3472f8f520a7c29089790e2d03762f3833b0e5a1df40ca818f032217c43e08c1d182a25d406e872f045208c43ff918318a11cbe0c88a650bce0cec396877d18aa161416d818f15c616bc183819313d606544ba87a5030a17c41a28c3b06562f0c48688e90f221b5c61e8c510d6218343978c530c5630dc230851f10991cbe0c88a650bce0cec396877d18aa1614397818f15c616bc0c989eb032a25d43d281850db21484626889f0e32118422b8757186e043462083791cb130f60c28bc3119a064c4f5819512ea17b41a08463152e213430685210e52314a61dc18f15c616bc183819313d606544ba87a50bda0d040c2829b05260a7c14b8b3d1822314c6018c3518a2118c61d8729178e1b5c3798c490f2231342888c689877183431884a9186e232c28f889e986b17c41a2862d0d6103762f3833b0e5a1df40c781910f82307460a8a6518aa0b6c57185af060e06544ba87a50be20d143568c510d0608c423180dd032627ac0ca8975031e2b8c0c283450666085c10d805d185230440d88b3d053630ae04887c3109130a606082931a8205ca60ec18f03221cdc3998106982b063c0c88731008b01145744c0f88021e141ee89d102660d92605c25704aa0c54604c2a1051d301e26b8d7a980b109c92a836907160f846228d5a8e1b0d1419d8191032a1c3210ec319043a2ff630387a08edb16243b64bfb8b1a49ba5fbc58d09bd2fd605482bb04a92fce2fc927c97e316c42824bed8ffa04125ebc3911a49146628c86b50e292f2e06f85bd02fd2f260288904978f0ab4364872a978312f425f810a977f0ffc1ee4069885e082c0344bbd870e119c1c44bb785da08cc0ff4bb18c961d4a5d5c3dd08ca0f7a5d2c64b0ed61d425d1c77b05c6)) (q (ReplayFast.packedGroup 6 0x2340e381030322063c080890f0bbe0ccc2ce85a10a8214fc2cf8a1d0f82081450c41c7832a063c2f883450642253c0e384630d5a2b920e3c5f1068a1ab4046899f038e30f42908185031e06441908a130af60b5428c87c10b421ac228cc08d133e071c61e8521053e0b540c781910642284c2bd8195129e06142f883450a32175435686948d63175414f8195129e1a566228657a55225cc54a4519811a063c190859d0a8214fc2cf8ae115ba063c48a85df066608163d0879f0dea0814254c64f0bf908162ef85f1088a13d473441c785aa063c190808d0322195c0e382050b3a168457088290f810b560c78321122a03740c885f1068a1eac3d287a71a022b943e08ae90e2e1ac20e3c18f06420644509808d133e17b41a0851b0a2a147c56f8ae115b220a43e08519188a1a540e387290e562f1c37986c5158e2b2c02282d501620a5c18088b8838f1464622818f15ca195c0ca894f068a0ccc306863115420a6c04987d50916209c46581c70952069c3418217156d1a560c78195129e064450985f10bce00d401d881515b514662f883450a31195e0c78195129e17c41a2846308c22b9456c85198c561ac2102c08d031e06441908a130af606544a7899f030a17c41a2889f1126175447f882b241e25cc954820515ca1ac461a862b15422b64116829b167d0816046818f03220c84509857b032a253c4cf80dd0bda0d0419d85f10bce1a5411885190d661dfc3958727008a18342ff83970caa195c56d813f0d762b7c1028ac7052e30fc59f8035102a2b62102c18f032a253c3ce833b0be2179c1a28205083a06741b086368d77063c0c88a1306760d1405986bb11422b1c01a8205032e0674550829b039114660c7819114260cec2f38b3315d21dfc36286c715be2b1c14b8c66864302344cf8195031e06140c8833b0bce03fc2d189410a321f043d28c6314ce118c190877d0efe1d4c359864f0e2a30f436286c714c2293c2ba851b016e224c6b692430a8e12ba38ac191011a03fc6318a670b46063c28c87c10f4a179c19d83210efe1acc3be87530c9e267c14f85210bee1e2c3838195032225045338463030a17c42f3860d0c661c64473889f0aee15d452f919114c10c860ca8191011a03fc4a08c6314ce118c118818f0a321f043d283210b46267c06e8185008a1d342bc8e9f1d561a5c74a8c59187a0a7c290884d113e1d7c47387188a33064404680ff0be20d1428c86ad14cd146604680ff03221cbc51f8321032a25042d1899f0bbe0cec2f383330f421e7c48886d7187a148438a857914d61dfc39f86b30a3229dc37a86f711ba298c5298e85018e2a02397c321011a168c07f899f0bbe064419d85e7068a0ccc3d0879f0dae244461e85210e2a15e4535877f0e7e1acc28c8a770dea087437b88dd14c601745298e85018e05ca38ac08d133e148414f8195032203fc4a0846304621eac19085a3030a0cec2f383450e5e213444f861111ce28a438a86b30efe011451d82d5256e293a488c5df06661e840ca819101fe250423182310f56168c4cf8341031e061419d85e7068a064c63e882914a6039c53180c10526365428a8d970d2e364c38d877f1b3645bc0224519832224442fe4321832a064404680ff1282267c0c78321060e057c0ad82ff0f82294c6318c7d14ce30f4231850c811b02342f88345162e064c04689eb0a32314c290829f18d20644532819512ea063c57181850462118c4928163026e04ec9634925832627ac0ca8975031e2b8c478c15f02b614320b1c16308c608c4426832b027204f424592bf07da056407841638462058a0a1c2310a420a7c16d814302c7058c0b0815d0656122c95f8c3a82870b6c2c284630462148414f884d0baa057c0ad897307da04d40a1451998d202340c989eb032229940ca8975031e2b8c06e85ed0682061419d85e7152e146414d8293052e2cf46088c03186a31f462887c108c616bc492877f0e4e0fbc47886d7186e161428f836e924b064c4f5819114ca063c57181850d661b243638c4911e215fc28d892498d302342f883450f562c5e3568c508a3302346358a970a32064c4f5819114ca06544ba818f15c603742f68341030a0cec2f383450656496496c848b257e31341048827186e31a459e87f718922c5c3bf872b11e218343158585072e0724628819708c6195c0498b77006a0812634c08d18d62a5c28c819512ea037461a8c6908c63142635c18f15c6064418382ff0f8231f46084a9783220234532818f15c60cec2f382d305b6300c54b88f098d3064c4f5819114ca06544ba818f15c617b40c2832b24b24afc1048c4d186e0fbc58b8c490afe146c059884d02ba03c2626d2bf0916147c59f4b178d661b1447885850ec914660ca8975045a08c459e8c3518a1023606e8195031e06140c887ff0a3203f41678955011a171c2e785c90a36145428f852116162c3c5778b170eba20a43e08a9318ca2f0c1168231154e313458a4c658bda063c14d8297154e2b2436483ee952717b41a0818f121a24043c686d70e4e1acc3628c6a9053177c19986eb0f411d760c7819105ea0bec569819b98fa1f02046c18f0a3203f40ca8955059e1ffc1a0818503220cec3ae8aa7045a0a6c63287c118c62c543d5846314de0bd45698c7d162e184441492c7012602c43ea8ac92492209c38c808d0d66) (q (ReplayFast.packedGroup 6 0x5ae0ca8975032627ac09d8b77007204dc6ed414782d61d7c35a8c490d6e300c0c989eb053e051c0ca897502762ddc01c82290d6604dc06e808d0ca617b41a0833b0bce09bc265819706c207bc61b8c4d106505ae359819512ea04ec5bb8229028631443d38137032627ac06e85ed068206143958c6b112a18ac59e8c370536313419541478d6606544ba813b16ee08a40a18c510bda0d0461c81470ebe1cac44a862b164e2cf20a3c19512ea117409d8b77007208a435985ed06820cec2f386b70d6a300c624826f0996065c1aa924082771acc0ca89750bda0d0419d8147020e04ec1168231167a314444a875f0d6e4aac601413b828e041c2c2819512ea063c571808d0ca6177c2f8814318a219c461c845d007605ac3e18877011e0fcc02e8061027505ae0ca8975011a051c083814318a219c461c8137032627ac48e85ed0be2179c1a2880702d602cc62484cb067a0d920a1c5850f4e04dc0ca8975032627ac0c78ae301ba023432985ed068206140c8814308c61d7c3958c6b0c1a23b446588cd185a122c5e1881505262cf439f83ef18fa30dc3e0851f0b5e22620a3c137032a25d40c989eb011a0cec2f3866f0cd219cc3bd8c51187208c4231803b0b060b4c4038147016631242f385ed098a06544ba819313d61d4c2448655015a3184331875f181602fc28642d3832a25d42318231011a194c2ef85f10f8621dc61683ed07e61a7402e842f02770ee42258c40826f03740468323064a0b5c09d82d3026e0b6c5bb8c0318aa19bc628819512ea118c0c989eb011a194c2f68093258e122c28d8521119631243af86a10c1a2f1a46ec76908ba1efa400c23108c62002464c191032a252453280dd011a08a41188a390cde214245cc66d1829228623188c911d921d622e803b112621d41f9479d831e03740468ba5112e02dc07f857b133e1acc36286c715be2b1c28d80b3052e228205bc0dd112e267c0468ba50d66194c0c781910a321f043ce86c50d8e298452785750a360a5c05b88a19afa1524257888d255203d23cec18f0322284c18385a3032a25042f683410326011460a85790ec223d447e8903185a1e3436b87290c1a23b43ce8a66912f02345d286b301ba194c2f68341032a063c0c881930202040c49e85190f821cdc2d082fb112e2894168876311ea23f44818c2d0f1a1b5c394860d11da1e745104897831e064c0c889990d8a1b1c50d8a0f016e35f2130c18f032203740468ba50a321f0450f82f90ffe1acc0c282b7183a1b143638a8514a20a5c05b925924760982428c18f03222a4407e8b149057063c0c88a2f01fa2a9a413c7650f65205614d809302762f0a3d9c5ed06821ca40ca81930f3b18b43c5c62b00491d962f883450e361aba3afc0dd0ebe314a244c5ed07ea12248ca410781ba063c0c881068ebf063c0c889bc8e7f03740c7819118222b2c07f8a528e6b11341eb46c3914a2274361472f80560f7238bc4d719891c56046864b0ea6177c1998bfd24511aee322896c8cff19fc34846b1832a063c580898300be2f4a34ac4f50925198e0c78ae3068a0ccc02e805f04362ee232ac353015a46542fe8493050a2ca22cfc7830dcd1506326802b080e0f72252c0ad1be2129424845198bbe0ccc3cf416982d2024a218c71b0c65105e6d1800f1aa90f2e3d983c4864315145af42d58c82198a102c79f038f071c39a87331635071e4288ae281bb063c0c8812b1b5502360c78191025636ac0c78191011a071c081810118c6288448781931332177c19982d50bee03743d086f5110e1bdc0738a1d142203146cb8d950d2e364206ec3210d660b542fb8205032202340e38103032a063c080893d18c6288423182310f56064c4cc80dd030a0cec2f387c10ea60bec3be8e9f1d56289434b857905a21d9474a88ff1202180c300889f178637fc73285150a3e0a6c149825c86430b542fb8205032202340e38103032a063c080893d18c6288423182310f56064c4cc80dd0bda0d0419d85e70efe0c8451287510f8215e41688e9f1d560bec34b84311d2a14842ff872714450b561028191011a071c0818195031e040449e8c631442118c11887ab121e064c4cc80dd067617c42f382d50efe28942bc82d106421f043a682fb1d3e3aac32a8681142e2864218851b0a3e286c50a8361082e0f2c2fe4431831e064c0c889990bda0614425884d12060a4c14f878d1422288c36b8e3e8643064404681c70206063c08085e706761dfc51282d10af208140ca893d18c6288423182310f5603742ef81850be20ccc3cf83210ea2224c44c864f04121f0c3b38655142e1e7420d43218322063c0c989990a2a148450e882914450b561028191011a071c0818195031e040449e8c631442118c11887ab0326266406e81850d660b54512857905a21d9447f889f0a3614542908a1b143a288c3648829141e1f0414b843085ab1acc1028191011a071c0818195031e040449e8c631442118c3d581931332061416a86c70d96288c50d829f0a4215d444b92490e3218343c542d58bce0cec3be8205032202340e38103032a063c080893d18c6288411887ab0326266406e81850be20d141998a0f05960a5c16a87c10ea60bec327832b1786122c486878f0d06283410d805d07da00d420d8203142e00f409f42d58322063c2f3833b0efa243c39f85fc840b) (ReplayFast.packedGroup 6 0xb3e290829f108d0a5e3f980f282c7051c09c8191011e299406e818f143e0be40c989a7032a25240c2833b0bce0a5c39682b70ef614643e087a504c2058a14bc147027206440478a65031e287c17c8195129202342f68341030a02442458297059e1d7c39381c708be2e945288d0105960caa167c191032a023c4a481390122122c0a38a65031e287c17c8193134e02342f685df0682061419987a9053e143419580bf0182030c1668a57151228e414785070cd2195214bc191032a023c4a4813901221f44481848b14ca063c50f82f90326269c06e86d7052e1d7c28680c10186057452b8a890f1a1be43e04297828e06440478a65031e287c17c8913011a06140e3829706560b341658a3914a219a40f6813c852f0644047891301ba02340c787a51a021f04102c64b03db1ba42fe41c78326064404789a705260a5c52b8a5118fa04f20a3c1390322023c53280dd031e287c17c81951292051c2e28137038e1f040f680910fa208144818786840b04dc0c8808f14ca041c16887a7031e287c17c8193134e023432985ed068206143e9848b04120cac3b1829f0d661c9c3af41ed838e1d340c7819101ba051c09b808f020e15f454285810726287c0ca8949011a17b42ef85f10bce01740ac80611b4229f4226844b04560ffc26141c78322063c0478a1f032a252448985df0666071c02f8a4918f21c543cf41c7811e06440838147031e171453282d10f4e04e450f82f90326269c0ca8949030a30a452b8c7d02c71d7c14f8c2a828f041c0a381378e5a177c199818f03220374083808f026e29920a3c191011e299416887a70272063c50f82f90326269c06e808d0ca617b41a081850ece23d447f890112062f0c149829f052e295c3af8a5118fa1f042d7878d113e1b5c28d8c5f0e4d04e60c8808f14ca063c50f82f90326269c0ca894901ba02343298185068a174c2e5845d08c6115c1c9885114fa19c43368107147604e43b3890117860a6c14f8a2f0ebe18b45d0413981ba177c0c7819106661cb409bc73301fb1e7c3e0408f81ba0234329818f026e1ffc07e814702c604e418f82b90eba1d7c290808f020e25e41cb88fb0fe602bc07a408f81ba04dc3ff80fd028e058c09c875d0ebe14840c7819105ee2b0417a8ad3032a2554167808d0ca6177c0c285f1038e214423181ed027e19cc57a803b0b060814465848b10f2227c04783f3085a01741dc844b160108160ca818f12aa118c1a283330d42184455f8aa683db118c01c81ed1066122c04941c7831e06544aa81910cda19bc57a805b0076342a0b1c195031e037409b80fd12aa02340c887ab0f4e214458c866d0cde2bd402d803b19e1051e0ca818f01ba04dc07e8955011a177c0c88333045208c409f88510cce19bc0a387510f3d051e0ca818f01ba04dc07e8955046221440468191045204fc33781070e9a071c71d4139831e037409b80fd059e1ffc0c281910676179c09c85c70b92145428d85210a3e2c3c585875f15de20a463287c117862a4c3968c1d0d8a1dea09cc18f01ba04dc07e87ff011a194c0c8813905260a7c14b8ad30ebe2b2463e87c1027a041c4bc8c1d072e23fc47a8903028e169c58786f30f661e244284147832a063c06e813701fa25540c2889f08c61e3442886d70f6504f6046833b0bce1b1c09dcbb10ef504e60ca818f01ba04dc07e8955059e1ffc0c2884924b20cac61692bf189a04f4537813b028e213409c80f4828f037409b80fd031e2a9c577808d0ca617c41a281470d3a214431786ae828f01740c780dd026e03f448b808d0bbe06442f88333086a2c04226837906f62c3c2d387c1028748a43cf413b830a04dc1679259027a2f0c48088490f8606540c780dd01fa255404686530bbe0644199813b011e171401c803b027e0e4c33981070ece1cb4102413d832a063c06e813701fa2554167808d0ca6064422e846307262144338813f00720f9a09dc849109a1f0c09e808e826f064c4f581470ebe14843d48143026e06544ba818f15c603740c2813b18a208c423188f102c504ee0c78ae3123a037404685df032217c41a2833302760c1c3e086af0f3e05ae1c687a08277064c4f581470ebe14840a1813b026e06544ba808d030a17c41a2816b03df1834357416b8f52194c40b871918aa23a43378bc304522dda0a3c143027604dc0ca89750326037404686530bda0d040c28c6b028e33f4395860d1002314444a878a828f03746358143027604dc0ca8975032627ac0c78ae3011a194c0c28191174a14643e087a5104e314411881631786172428d890118921da43628c54828704ec09b819512ea064c4f5818f15c603740468653030a06441948293053e0a5c39f875f180631f43e085af02861b1c36481071892161428d80b30ed21f2447f80390076227c5bb839308c619c46284143832627ac14f875f05261cfc14d8b3d064e247404685ed06820cec2f3889509aa31443bd8143020d04ee0c989eb123a02342f6833b0bce1acc0a38c550ef604ec149829f0e7e13543af413b811a0cec2f386b3028e31543bd864b032627ac48e85ed0bbe0ccc09d80b3189213140569195092617f43a986fb0f4104ee0ca897502762ddc1148137032627ac06e818502d6173c2e4852102a21d7c3e38c6b065505ae0ca897502762ddc01c8229032627ac0b585cb258d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x58432981910ce219b451d8767008902de04780dd01de03fc0c8815f145206544a0846114ba18bc05b415f811a037404780ff02c206540c889410b4602c44cf829f0a421ea42ef818f030a0ccc0af845d14be19b4022816301fb1cb439880fc82c703fc0c88195128206144cf85a302c2057c22e8a5f0cda01143388a3b045a194c09d876702b60a5c47d4161832215e42bb80450cda297a0afc22d027b04f42ea8973012104ee0ca81911282194c0c285cb08ba297c338866d147601145e189010ecd03be05880dd011e267c14f808d0bda06540c781910bce253c50980ef0f8204ec0af845d08c62b6c57286710cda04fc3a682d700723484269841309962b7a077c18f01de2a840ca894f0162023c06e808d0bbe0ccc0b0845d08c62b6c572879f0cca19b43a84161933e063c0ca894f045a0644509857b122a0a7c29087a90ca6177c0c2833b0bce0ccc32b8901119a17542a18397008a1dec0a18ae502d602da0a3c5ff0f41050e30888ec81df063c48a8195129e037404681910be20d140778c45045204fc3388adb08ba04ec0a186ae81df023c0c78191142615ec0ca894f016203744cf829f0a421ea40468653030a03bc3e085a1020e2b640a3815f02761174231845715b62b9456e86710cda1a7c09f8045156e0b5c3b3830523b904ee06e808f031e06443e0815f0b42284c2bd80b1133e14843d4808d0ca6061419d85e7113e23fc1cb813b0089057e19d85e70e5a1dec60a4147831e06544a781850c1a18bc0af410788c2041a077c08f031e0644509857b122a06544a780b101ba267c14f85210f520234329818501de051c306814302bf228457241438bbe0ccc3118142828f063c0c88a13032a253c2f88345028e1abc5724147830a04e623181078cae1752077c18f122a023c04685df0666167457087a10f3e1bd491440b78be20d1435740b1811e037404686530bda0d040ca818f030a06440c980b701fe15ec080894f13662b9c058810707de1cac44a8ad90c1a03bc5728c450a3e1eac47688cb189a227c14985a103361cfa083c0b1011e037405b80ff031e040457385f1068a041c62281378c5a1aba083c6b3016e0374047810101fe063c573879d008a0b6c2bd808d0ca61da447e8c2d11ea240c0c88ba50a321f0460a85a1016206544a785ed0682041c18f878d0dae1ca4306862d01de1a8457241078d6602dc06e808f020203fc0c78ae70f3a011416d857b011a194c3b4890103222e9428c87c10f4a02c40c28bc3020e0c0439f41078f4a063c0c2834506662f0c1828abf156d02c604780dd016e03fc0c7810115ce064c4d9857b011a194c0c88aa1020e1acc5d285190f3a1f040228c1505b61da447d87f30fee2b7c3648ac7016235f2083c0dd011e02dc080818f01fe06544a7822d15ce245404686530bda0d040c887270e5617fc0778107012600e401d813f15b619ac2fe4107831e06544a783410bda1cac077860d032626cc11685e70faa122c3f9886311961fdc3508adf15ca18ac56c851f123503be231846115ca18ac56c40b7811e037404686530bda0d040ca8191026e02dc39581070272267c4a080ef028e118c2308a670c5629720a3c19503222504514822d028e0242077c19503222504514822d0536063c50983410bda1cac3068653030a0cec0ac815f02c2299c3d588ed1002232c46692bf257203bc0e4819704b609bc5274161832a064c3c54147832a06444a08a29045a0d042f6872b0c1a064c24588cb0d421e2c5334139868217b404780b70e56183406e8195031e06440c98103141204e43c58a208273063c0c9819101ba023c0818999032a24f4116829b011a194c23188ed1196233424592b90126002c0e4410781ba023c09b83410bda02dc395860d011a194c08383ef028e06540c8899f1282299c09c8a5c828f0d042f6808f016e1cac30680dd011a194c0ca818f0322064c081893d1332288450a81398462118c476851f1196122c4208093001a0e6209bc18f032230f40818a22820f023c2f683410322041c53480b71129041e04780dd0bda0d040c781910206288c44b8894811f03742f68341032a06440478a65129204e41168231145e2144083875f112a18b43b28728820f0234047813901ba06445328195129208c442882291472199c1168a2f044a2924193818f143e064c4d3891306820ccc290810701e602fc06080c314ae2a240d881eb051d041e04781391192041c0c88195129208a451c808d01ba299411888510ce229cc2c083250ca61fc410481370ecd04f60ac816123f603ca09cc18f0322023c50f8193134e06544a48a6512260374046814702c601740ac805f149208740e383230596294409e875f0a4203cc0468191011e244c0a3816300ba063c50f81951292017c524821d14ca071c1658a51027a1d7c06e82cd147219bc42887c104c2058409c82f90ca61fbc3fa8903185a0adc35086111055071e0c7819101ba02340478913028e058c02e8a1f032a252402f8a49043a1f043d2826102c2056453282f90326269c2f68341030a0b3c3af81c710864b6448187f30f1a03cc36b851b0e4e1b14542421d8bbe0d14199821d02850ade0c8834506661e3436d926514ad09860c8808f031e287c0b180dd02b2051c53282f90326269c0c2833b0bce1cb415b877b0a321f043d282610ebe) (ReplayFast.packedGroup 6 0xc643cf44c98b161dda263c4470b6616e41fa41fd83fa07d402344a5815a12921e2c54707891296143825289174b0407a4489850a040a231c0ad04a5117e2c3858f07b9117613981ad20de15aa224c0a71e5d10d6274848e8863107c5b983de885b159416983f38bca0f7a1f7d21909010fb626485e1098d0f9e2a2864923910ef68eb83728777101408541438026050a1ccc02b07310ebe7ba86411ed90e662b282d30a8210145ca43978bb215c21c9c64718090e3631f844886df191437040b58a3602d2034c64700d10d2e0c3836e82db18fc0b643438c86347a127c601049d0836014820c867b00ac607432b869a256a194c34d12ad0c9e49d83da864b0b6c3e4410d88ca0432191c2a315650c7e1ff8b8285f717fc21842f98c9a2efa17bc3af17210bd60158b9685a7193c2e842d1814a1c3a167c585072d03be05280ee811b0c3c04642cd86262f2a165c2eb17910ade2978bc6852f00bc5a242618c120e2212dc5bf111508c63008af0845b0c6c5cf4225863629d210ec609070d07be36f88c083d70d344af41c9815a123a0e3c2b30685066e187896882d716541a541638a7213342494161800e007c051815f855e03e20a3c46b0141050e0088f32827f0bb42c8877c827b0d3c90e413b87fe202209cc2dd04dd04362338364820f10cc105892a82070294129410189c20dd207fcb59103903f6303828d037d03be144825281bb162c3bd40b78486188c5d040b183f60682048c1a901e609dc41d87ee811f17dc1fb836508ce0f6a046c7450b6a1e7a022c5df0666051a01bc18f0322037402287c1011e00dc0818101011a02c4048859d143a02dc48792290a3102de2ef83330dea1e82058c72d0a31024604680dd011e00dc0808103031e064404880450f820bd4508818f0322243c2ef83330f3e1e8437b92288123063c0c880dd008a1f04058808f006e04040c9810313320a7c2908195127a243c3d4808d0ca617b42ef81850be20ccc05b80ef027e0b3404885790aee15d45128a17143619b451088010c1a183c50a879f0f420d849148605076d02464808653031e06140c885d50ece024451240ef832206540c7893d030a03bc2ea845d08c6285c3388a2081df063c0c880fc816f02c406e808f006e04040c781930322040c4cc829f032a24f43d4808d030a03bc09f80b701fb15e42bb8a250ce6285a05bc0dd0322063c04780370206061405887a90202065449e819313320a7c077813f008a1f04290890f011a194c2ef8341068a0ccc05b8a250122226461686690cde288411888a1028621343068a0905961e84507819d0bfa181c0f240ef859a08a45e140b78162037404780370202063c0c981910206266414f8521032a24f43d4808d0ca606141688767178623fc1188229113e288409f845d0ce2285a022c0b101ba023c01b8101031e064c0c8810313320a7c2908195127a1ea40468653030a1cdc2d082fb008a28942bc82d10ece23fc480889f178611742318229142e2884338813e808b00dc17d808f0b421cdc05880dd0202063c0c981910206266414f8195127a1ea404686530bda06142f880450aee15d450b8a1b0cda19cc510813f04620b344008bc30c1a183c4868a150f1e1e341b086810db20edc50c83791439011604680dd011e00dc080810301220bec2d087370f0202c40c781930322266414f85210f52061419d884b0baa240c954878d0dae1b6450e8045031e064c0c889990bda177c28380bf01e502460c88195031e24f422e8463142e19b451040459762129201bc0b10f52023c06e808d0ca606540c781850322267c290829f006e1acc5d2809101fe15ec4a785190f8216840778461020e02dc44f8325045223fc3b4813f0cde0112077c08f031e064406e808d006e2e9404880ff122a14643e085a1032a253c2bd86b30162267c29087a90ca6061456c80ef07c2117401d8875113e152c1dd83bd11ce23fc6908add14ee1d8402d810d008a19a42fe837b1cc903be04780dd012203fc0c78191011a00dc5d285190f8216842bd86b30162267c14f85210f52194c2f8834515b602dc336804503de205a05bc18f032a253c0c28ae5188a04e205ac0b301ea12c492187f08123063c0c880dd011a00dc5d285190f82023c50985a3032a250435980b1133e0a7c29087a90ca6061404880b514ce02dc1928229146619c43378a5f11ba011205bc191030a267c0ca8941031e284c2d180b514ce0c1c09e845d027622e452f40b58462118c09e4091832203740468037174a023c4cf85790aea14ec0228a610d96293c05a8d7c806f02c406e808f133e0a7c29087a9011a06540c2819101de168c07f8941016e299c1188463006e28cc09e85790aee01143398a5e806f023406e808f01fa03bc07f81910aee297c2ba8a61032a250405b8a6708c608c4058899f053e1484329809102b203cc3fa87c3006e024a048c1950322250423182310bda179c048848b119623b430784cb06c2297207ec1950322023c06e80ef01fe250405b8a6708c608c42d180b1133e0a7c29087a9030a04f205bc191011e037407780ff0b4602c44cf85210f5202342ef818f030a0ccc0b0815f145202dc2ea889f12e623fc0cd8a3302d6297c336816301fa01120cdc1610322194c1a0833b0cde011442992ab149d05ae0ca8191128208a401e809282c7)) (q (ReplayFast.packedGroup 6 0x13642a2842723b50d762a3835d23912a0626b8427192d29f6213844e94ef15241ad91d894a31dac33a4969a1561914854435d86ba2d7a492c26d16de06940ef81f105860a0c28e45d392f229444b480110c0a17dc1df8fcf1fa23f544928fc9001a004c7628fa1178a101c2e949258c8e2492528c01114a20efc0028fcf1f9219342fe4a51802225a45288fd094eb09b40d245958a82101c0fd8595161929ce2dd8798942f193450b4a6fa3aa1202535c0111f0529a63b58ba50e961964533c3310fad29968e38b8c94c709b45864a618c9240fa509c76b1425297e323912294bb0c6c3d04a138da61b3c22f8a1294af09040f24a538c8a2d1a4d9c645136529463238c9e92231dac4888ba4949f0e9c1c14a498ed61b4a14fc29f01e928fe0088fc89477191c7e849258a8e21a22e9c1fb016202dc33c40d5924a35cc0f180d50ba528e6304891c9467434432290ca945f44a4322912294534444324912894474474322911694432884324864722c928868b0864522bd287e2a38d990789286e50d8ff90c8e400a50dc6450c923fca50bc437087a042c201855507b9285650a86490c8a411a50ad04d0c8e413a509c52f098528463d08748941f02a480443bf80260efa4b6c5bb0f3d2556052896c922f02a4798484f909e1bf21dfc0111f4200441df86050c12245c7e88fb312b618fc4aa81451fa9255631f88a722f212747ea8273035a07044aa4a09814a3e024f5c0a51f0d03d607a92a9121926f605480a5202526ce8d9847d0b3d267e0529016931b193c1ef45718bc6176c236857107b1260e0088fb2923b1b7c48e425f8f2205cc12f890c92e702944b949798022256e0528f82877f245c46683bf12b625d60088fd092b725a4008863f12ea17d48e58bef115a3f5c53684950eca0d744ad4975800a12a24b9c0a9202925b6054900a91d3029447443bf877e25a6008895692bf02a47ce495781523e421dfc917077e255a4adc26d18b62e724abc0111fe618fc0088bef0fd63ddc7e4495596de3f4a1dfc64307ca0efa492c1e3075224942e9494f83a206f412581a292831c6c49dc1a512571b4409f86ce92530eec085855507b124960e38638923b21bc3a781cf197206f40d1823306222c74023491b963a006a48bc011015a3f2a48ac00d1dfd244e0ac920a92231d24487c30f0f4123c6054905e88b30ab422c45d58c9e1752476c1cf16dd239e05288e691d302a480648e78152401a46ec0111f8d23360088fa09197003476248c9801a3bba460c159085e17720a6c2e1029922e60088fca8c1f103430740898c7e0222450c4ab1f952266323913c904f190c41348978216066425c848c912b13d41c44443888610ec085488b8b7a01fa0b0c161004121e6323842f234121de323913490eb15248e448638152416a3ecc00d1d69177610585dc8f9f10bc3ec45dd8c7e1f3a2eac5d50abe154c2ee47cf8f9e495a429c0a91f190efe2a383be909b136c623856a8bab0f7c2ea83dc89d713ac1d38386852f274421f82971099213e3818315109d21462758386909b24a41ef484b814a3e12403c643100d1f5605687d49057003c41548498942120a423c0110f91186e355861b048a090c010480787ca201a421c2a70e5521060078f848d032a64340483388522a6446740898d2e0222415cf83014e3f2a414cf8301463e42413c63f222d05ee0be817b044a1d4a40bc429192d20561c88656900f151c61987fe900310a41a147ff893a273a3fbc013001a3bb23fac85d0cad1fc6008800d1d911f56052901a819f056406747d3814a40ca3e8c5c102fd1f263d98eea8f8f003c76247b380161eca335c0130cd51a4e34987048f83195c8eb89908f6700247d147a9801a00247e2479d8f3a00340048f848f3b3b740088ec08f171e2c00680091fb91e2e78e878980223b3a3c3c787001a00247f247879e42004476b477d9dd200247d0473b8c821cea3b4c01d094e008a3b2c49f0ec91d9e25089908ecb12747e9475d815a1d723b1d053001e3e4a0b2c52d0a620592067c4e1019d1d7e0098d528ebb376484f473f8026379a39bc4b509191876383861c8e2b19042fa46f98df243da387c00f21111be631f90f88deb3f7c31f8fdc8d271e0434940b9850e02e2379c5f510ba2ab2370c5490c824722363c6c70c7e191485b46c7a166190485d46c5851a06f235bc09502ca057e0af80208d23175c2f1844481ff188c00e40898d2203fc04446b598261d42350c237008d1a7614387028d0313641bb466f89b247844c8466d8022484a18bc31702fd19ae0088f7e8cd3151c03d4665931a3982331c4a119b1195e26c83748cab050c7ab862d801e3ce2311c0f90a6a0082308c5d70bc214122cbc05300ae165c937460f882a042a2f2cb1d04dd177601583bb021610dc1ed45d5887a0eea2e9c3a900451746156872a8b9f191c6b145cb8322065402945c98a4a132a2e3c7570c821b0a2e2cf670c863db22d1c1c31e7d168618891948b3b0a249464595980201622c1c4fb089516062f4850a87f70c2402343bb87f60eea2bdc3a3003d15e6170926e8aef1d04171877a8aeb0f7c5d585dc8a87175c2ec84ca8a77178c2f484ca8a43075c0de417d8b6e05f228fcf511ea6109c7a742a5854a03e228cc05505d6015a26ac48f09aa124a286c63f0be913562c384ca89a7) (q (ReplayFast.packedGroup 6 0x263e0ed898f00492b9e056830d15cd2e7e59980f8972f068c3ac81a4972316d41fa4b8d87ea1d6c29285b90a152e0e3038287168d1de63bc877f0a9e16443ad4b778a1613525b9c02f01092d1e0de8235037d2d160e9821103752cfe3d087d70b760fd259ec2ab08c52cce2958531091d2cbe29882a495f30da41db4aef833a1b4a315c62b11052b86292859102152ade188830b04ad26ae57780e502fd137e2c984de935326a48ae854b20e526a62a3854520f1234e1a892b28fd317dc33a46a186221a823f1c47108311eb611e81fe89830c24147422d88ee2b820c2c1db0341045e68480091ab9032606481171b0e061405287251b8e037e13687ac81af08ec57c40c99c5a032470a80d70942357206bce2d022e361c0648e15051238cc06b822d04b235740c58189017a1f8c3ee88d310f633742408c071c3613345098e0881af045c6c380c9031206340c380df01ae03dc49e82eb12a5037e08b8d87051238cc0648e15031606240c68187003e24b449789370a5a037c2c984c112720bf426b8e08845b045c6c382891c6608b43f2c7251b8d1cc65f6887e8e4b003c6ae42eb8b261312116c0a5050209ec1448185024a011c8c682eb045a00540d1422d831606240c3899901be08b44d289ad03461b640f1872513510bae17581a4824b08f4120819e822f032470a82711aba2adc901885b0fca1f740c581890022003c7018dc7022e096405e849524aa0e2c1d086571c11045e6e981a31bbe07043f48ab681933574138811704b204943ef87e70e620f3c1a9818b030e4b840648d86934f0b9c47c47319aba045c12c81250fc21ff40c58189030e36a4082853907ea1d6c166829d133215e61738ae4824b02b40c58189030a02f400884951c06123c195875a822f37c408b81250af216344d341259aba045c0568353024a29c45d483cf80123422092cd5d031606240c68187133224f400a800f0346371a08bcdf1015a0d4c62b8e39022e04940c58189030a06340c383f50eb60f3c14e8525125a266439887a30b7a164404d810a822f37c45fa81170eb6164c26e8154934f164c3ad44b989721242398c18b0312269c4d5873113590fee15083fa964f1dac3258ba50e9616d42c3856e963718042fe4b19815a124c2e4875a962f09fc0dc43c98b120f242b94b1584ca09f42314b0f84da067a578c0ad09f20a24074410384f2029457881029073029441c4b0ba32a30246f84b0190da22ec4bb43978b0e0e5c2624af595ea435c86d84a11f692bd657a8fbf1f752bd6255849f21cd2bc613d82ab01c12bbe05480a502fd2ba6054812715cf0c4c12b47d180fa1f44040490d88ee1aba412c82512192b962c9926e95c70a140dc4837906e2432570c24501411eb63d6825495bf1b4c3668533055a1ca256ec66703412b6e33c867505db0bb43bdc5910ef50fce2fb83f307b92b662c385250b62042a569d22f0c6d1f2e3e59254959711cc33a4ac9975649ec1ef47cb86d21f2c2484ac78b66042a560c00f1f652a5e07280e90a6217040854a9588020d92450d0f9041642fa24ec49d11412a468c18636925300a4494457188ce15c250bc031142d02d62bf80b486971e941a54a8190ee445206ac60101a9253e301894e8173181c05c442d8c9e10b2195c32b06d10c963d383248517181c14548778c8621da275c60509d51ece00687b2863f193418f4a138c0235ca507c00d1e1925e61a78ba891b7004c46648b580223b0a40ac351000d12a61a884a88f1f08ec17682028e3317642b746e58ed61d22370c63f1ed91a2e23991828c3b0d4430184a8871f180c1c74297805e0a5a2e9c3512575165621f83888a7f003475b44978ed648da245c0a5141d0d76000859481eb03d44bc435b8c9e284a14fc76b0ced07163238a8082b7056c7f9415d9fa218fc7e740f5802203d44ab415b8c7e3fc207ac15b152e03d20adc0110dc203d4327863d0ba60d747f340f582ba125c24e849f15221b8439680130c3a1a2c14f835b152a29dc8ec882111b6151c7d38ff71fde03d47dc88ed1fe903d632b885b2406476429f84d904e62cbc0d78d710dce03340e2815b0d1203d43c7429f8d1618740ae8497093a127c54884d90c1a0a7c54a835b11b6476432b854710b63fdc7dc920304e62cbc37280cd0536122c38c468b8c3a004c0ae849d093e1a2c7d088ed1fa51a2e00286e10ba61a2c30584a88d17001437084a9093e12547d0876516de09b431386d08c3b057424f849d00261254548835b152a22d47e98005110e3f344668b6f04da070430e86d0871f07640de415d9522264443e918b102a00440ae8fcd053f001430185fc82bb2a4456080111522264443e88d522f21f9c370872d0cde1f0453b838f1faa3ecc26c82731ae206bc37386e5019a05740ad868b053d2b06008899110fa462c40a8005110e3f3214fc29f0f1d2afe2fa885d09ae0dd41ad8cd885170a2c10981be956f061c0c580c8954311bc5504ab38716195a553c6391543090c3564a978c7a29da54ac85d2396195c1ad899095271c6c36646818a8e109c34046e18022255c00886e11f923f5c324835c8dc30044370895694ef136466c88a723160d6c32b46e18dc22a444bc801114ee3f5a465c1e301611b864bc8a910cde107c0088fd70dc23f3c5e288ca952300442e98fc69513443c3249100950b) (ReplayFast.packedGroup 6 0x177c0c785f1068a0ccc0c981a7042a0f0c225822b07a22ad455d89d3148605640578d5487a31c4430284f51aad0f0e1a28333103e1c440c88195085606d42e58027034e08540d081c10a06104c1f082d1006e177c1a085f1051e112c11581ab07a2208413988731cf23a9c21783c284bb1c440c88195103e10ac0da85cb04ba179c2f6826d098a49542b5838b0a06104c1f0859f1c160dcc42c885b0fd647141e18d6d1cd21d9c73a43c390ee0f0a2cfc7110322065440f842b036a172c013825d0bce17b413684c524aa15ac1688ab51a7234fc69d8d4509b20e4a2b5c3a10e211176270845c8a0706540c88b6a898f19243db44518c9a19ea1bcc643143d0b4601b8d8884bb06440ca842b0e8d01160ca81930766007a01fc64311dd00f6217803b8c8e2f5201bc959007a06d40d280a5007600dc0c781930492038201ec03b006e0ccc19d803f00620b24327804507ae107c0c78193014a0384015827101c6133401e82d106a217b42ef81950be2313c00e838b06f218a428183b70eb612ec12e88951ad1097612e83731bf637bc6fb83d590b611f42b54045807600dc199833b007e00c4164818f0326029401580e3007a0d442f685df0be2011462783d50a060edc1b0875a87ab06542f885e70326215c17e922908390f065988b4f00ca2aa2115c6b11c51011632783510bda177c2f385fd0c020114281875b04562e541ff84ca8457177c2f885e7122212ec20e403f814a205201dc195031e0d1419982d1078200ec017821700f900ee22883d500760f041158565014a159c199833b0592095c138803f1c1511461688de087ab063c052819312b900ee052818f0326258401d43d1832a063c2cf403b87820d4401d802b22f500ee01d83c106760d14101864d014a17b42ef818f0326038c2818bed10ae313a01dc0a5068a0ccc168821507820d4400383d107aa34d46858195031e064401d8451098e2da401c8a40898f017c0318af28783177c0c781910bce0f042b7856d16f600a440f43c19c2208ac0da80a505a214e40c785f1068a0ccc0c98e0b10aa131c10a8d35174225741e04ba1832a06441f0803b00b6342a42ac33306820cec1688345244a08ac70580a5031e064c07180e1099a09c442a8027103d21560ca818f00fa215403f4b6b836a016a4acc959001e37225a1cd23001e34b21e0c429119e46641e04ac387fe0d92505c4cd1941257626680e28e231c44702495986820cec1a28333243d25361cf92548e8f06d40d246678e8e17f201fc1950326097400e403d831e064c4b0403b832a063c333803b007a00fc4a6806512b100f60ca818f032224fc032893c8077063c0c8803d00c200ec505466792ba00ec333495d832a06444ae803f1289260626c84e11d0d0f362ef85f1088e06540c783450666086c55a8aff1302017c5e841b5836a1b7c1e6497b843606fa3b3c001031e064c60387671cf236344b0c28901c109760ca819303822d0c12e43cd879a25ec4b04ab5956a394c6008e5c956b10a42198e7092f70d1419982170bbe17c42228191032638447148e0b1abe10a43588a43015e274a4b0c195031e177c2f88445068a0ccc10b80831a6922560048d1290ab081c4bd4667831e0644521805f14310f361e68195032635d400882fd1c91167e5d6896100c22ad21e6c34f0bbe0cec2f383450666167c1e68027005a080c33385fd0c960b242b980368ccf0f340ca818f068a0ccc10b80830326199a40fcd5f0012342a333c37b003d0f361e68d348b3f0f341a28333042e06540c7807d1a690f361a28333042e177c2f8805d0896167c333881f10aa00dc1e682c7174121562ef85e70ade2b0c62b481f8c0a2252333c59f0c0a177c2f8805d0896225419985df0be201742258345042e179c2b683cd1c22385c2a28e3a8b3f17c41a783450b3e215435791830c02199c2fe459f8bbe17c402e844b068a0ccc10b818f032608ac05280e104e22b0c07184cd04aa2dac1e68ba1058e167c8df8de91bd615146ff459f903e11f471a859f1c752e867088e170a8e36aa5b5c5df0bce15bc163856c958706d40ca8193033a007242ac3330bbe1e8435885f100ba112c1a282170682063c0c9828f10aa274c55d8c4b17591ac61a0833b068a0ccc3584857831e064c1be80a501c506d619d8345040207fc60181b5179521561a08333051e06540c7842f10ae39e45618bb48d63082c912420d82b2063c5b58ace836b06540c88055004e0d34014820d0c961ac42fe8369092a0cd41c585ed0682063c2f8834503260e841d9801d03ca181c0da87290d5e03843f4876b1c3a181c2ef85f1088e063c42a8e711a8a39747538d971b763a8c214870902b22c1242acb290c0e301442a84331802394a42ac85506e6382a42ac855113a181c5d082591c5e337471a4c058bbe17c42238d3b1a7235346938d4918021c242708cac8d6306540c8800100a90f360ca818f079a1ac2600c427085e34e25e5cbcb180108362ef85e70ae60832601c711068a0cec10081ff082630066e6800f1ac92ff6219837697db0d442fe4bd38c0a17f2388c34106760d141998710841b00dc2f685df031e0cec2f88333059202a41064bcb80263722088c2af02212f262c784c4978f073413281a28ff7068c0d281cb0ff52efe2dc8506977307ac3944ba1836a094a368c26d0da1)))) (q (q (ReplayFast.packedGroup 6 0x18243039107226a44e426c8991052a19bc43e868711aa22a219dc33321920cec7e7448183de424c0078fce866702b489080f521ee2d0c241912b0666133426c8d3d220d0cce0569121092a1204241912b066644e42ff8005238e18f42fe4333815a44845a1849504e6136c199848110fa471446a86e723661a2489a4483827e44dc056912116861254241913904e62132241c0a920c63f3c09f9137015a44842cc807b0a72151c2a491152276193c2414599800204fc05691211f9e03d487b863d16522a02241c0ad22422d0c0028001092a0f7c20f85fd0cde1814883413f827e448425d8fcf002243da09fc13f0152418a19dc91d166104fe07a90f71f9e12f424a833b220e120c5988599097a09b45b781a5027e1b3c15887290a2718141b3c3a106cd120e0008483222a111c580448381ea43dc2a38877090621fc3f58d5907890cee5a180bf01ea43dc07d8fcf097e12f424a833b22762d2c88a866f001210a47878f6d0d6e0d842894b4b9f9e00045a584a886771364240887d22f203ec19d91151f9e003c00490931e1e09b45b784010a26374c0e091351eda1fe4864433b89b203ec7e7866f0676002421483e11e1e144c7b64b2988be04b45944b4b811e2cbc59444df89be2a5400c842a9687029481b4b37880220221b3c385070e04341b34b31801e424a597c64f082e0d842af83dc96532a54580c0091e1d034e30181bb069a0ecc6bc8a7901a60084238800700da010c55a4af3842206e2578cb9f0a620a9459e4ae1882629e2564c56708020fdc1fe80310966042c5648ad98b7a2e6a564c13102520b844824ac788d6042a55dc541178a16cc2038ac3021a0da42968c1b0215259e38489669443092473048378046461492a41bd8c1206f210ec69b043a11941b348058252288409747918c9245121a4c349182d1b065a086c08d1b159424845af850a20120c0c3db07ae00c40c0416982a200e40b44137848604da2a9c64f0aa509de14881a904ed047e0c5857f0166047a12fc5af00ca1a3412f420f8f2220dc10745ad85861d4c18a825685ff0bfc2d68172956b08dc0504aaf8b66112a552c675176e19e254fc527021500de01b8f9e8f7f0ac40234585831216143df82ce8c5f090c3178882952f1c8c08541818b6e0602520d201051d05c62d6817094430c340c149c58a6e0acc39349af935e28844e380c71389288606080c3166d26be55289af018a2a7a50bc7ab191d2606845910703d23c1a4bdd105220e1a5c884496186021e324aec4f1092525661058f748c530b741858046862318240dd81bd03460684188862892530e9417c813315852496259810a923704cc1ee48f38a6623be233810a91c30cfc3574897867e0cbc10b4895a04a40a426b902690ab215480f4857801e3f5242ac0132085209e0098fc48aa7154c1ee449d893a43cc2508fc48ecb1d9487d42618c1209845de85b30215207e0d7815924291fee57884f904ba04841fa47cb8b6e16f41fa47b78c8a23821e3c645085e2c041e345999ace34f44a687670b72105a0ebc1d303ae011a177c59905de49ba3b3c4650eb30eac1b24747897619c2388c35324511c361a7929703c603545c283a98752008236fc54523411ac65a58a210c864472350c64f052d19c6338848e81bf0b740234037806e037a338c0370f9518a601b891a8c1f00dc35045f1806e1fea2f6c03715c117ae01b8ac88aeb00dc2ba43f3806e0fca2f3c03715b10fee01b83fa8bbf00dc5cb45d5806e2a5a2e5c0371249171601b860e8b3f00dc50b456b806e24a2281c037112d110e01b8442888f00dc2ea442d806e10b21ddc037077507f601b81fc882f00dc5e0433d806e0cf20f8c03703e107e601b81f887df00dc557432b806e0caa1b3c03706cd0f4601b8758879b00dc2f54329806e0ca2193c037064d006e01b801a849f00dc127422f806e08ba0ccc037033105be01b816e82cf00dc0b34153806e054a0a0c037028104ce01b8132879700dc93d4115806e0452085c0370215011e01b804687870e6c1fb8364871f00dc017838315b20f7a1bdc3ff06d10d1633d8341847e220a19dc6490a8a0f2a199c3ef035d0c7e6b888f3035d034e1c78e4f01a62cba168d28d058e09c46c7875284bb0a2412b422b8342068c1b292550ce218dc31d85ff0a5e1b241568726842b07cc12181a0841b00bc18f41b5806e029c1d084f707060e1c0c9925510060afc23284b3158d0656325899283270dec1b24191821e29520c7c827150102be2138b2c808b0ffc3268674806f0114057881f0e2206440ca842b0a06104c16880370bda177c0c9870d0002009c0c7828716860bf400f850b06c2123c1e689811c15063e40f80af0e2206440ca842b0a06104c3868001042a009c0da82d1006e17b42ef85f10326063c5a182fd003e111c1b084910a0a2ad41064215815e207c3888191032a10ac281841300521c320dac045103e1c440c881950856140c1a680370bda177c2f383450666064c2b780ad05fa2ea400f8361091e142c594828712f5063e0578416808b02bc3888341032a0d140c9801d008a0792057c81f0e2206440ca842b0a06104c1f08193036a172c01380af1a76171417e801f1a720e2c5e684271a8902be05786df06820cec1a28333244902be388825d103e06540c8842b036a172c926802705a2) (ReplayFast.packedGroup 6 0x1ba439485d91221005e6398b8f13fe49bc00b8a8d02d2262a3f0c2910fc1261e2bf857d1519066e325819b14d1254e325876b12a616d44b7c2490e95254e1248ba48cc318fc33044a587624954298801e811b02b4144825d09f202344a943cf894a0a1c30383ce92db109c54c917692a7118c1fa81c90b4e1c142ff82b68ae716c428585e10ae51d0e1a7828904ba18143a185fc84cf099c135804692a315a49138c57058e4a34365874d062a318459f494d8b6e26aa40fc20b103d2526327856507ad251e1ff8ac30a5a0da2479c4f5087a1814479838692870fac5b64579866a104c58681fb01620eb41d88af9003215e402d493794f235e41d9929722fa078c0278025125b0aac8c2435d80560d74003490d808e07c40ed819e91cb479c811475f8ebe35bc83f4561804e02543e8447588ea0d9221bc56105e908ae0f183b304550e7e2b3803107b210f421b849109262014292859302150d06300839f0c6614bc4a6410789c209cc08343178ed60d9424b83410ce9020603f831701012386000874690f727a406389c290b3030c0628ad0831b06340c489468ffb1e4c47087288ff3091448647e58f4a49b2181c30304bd1f863d28fd88fbf090c35742b38a6e0acc39447dd9312254c49b896f060a030412f476584860914012449d893a1d9489240f1816603c2107c1a9041d1f363a08986860f0c1c3c6473188ee09143564725815200da372c0a7050a1b7e1e782528d33176c2f485048cbb054c1b246578c9e0f5a21dc43b07360e0a2eac3f70215119e3278785152a22ac2338b2e8b8314bc15b924b04a5169e8ca808d0e010e36105838c8a7b192c37244fd886619ba216c463079f0ddc8ca43a589761242106c20d005e105c21c83a4879b18fc8e843798e061bfc187896c86ef2d1c0df8b1d0c510dce017842c86db13bc19ec4b7021508a65a08cdc82d308a40b4405780aa2fdc02b4329850e4a32170cb3f0e910b2e233847500fd06ae92a82fb08de105a0c9c50d08662c0a0aac53d0b4e121208bc6430d320f8c32e410584e62612065c43907b502f61c38bbf070901ae170815480cf062c0338d87017a061c0358e0901961f9c43e920310b6254470180d18cae0e2c681899080cf01ac70480bd12a2380c03380a3198a35746d487311c1e10041e7406792a2380c1a68007017a019c6d4873101a2383a033c0bd00d638244a88e03069a04744698d3300ce383a068c02b022d019e214818d030e019c3e683768193192436f40bd817a01ac70484d71c6613646c386070d8a357400781cf1b8d02f63f281051bbe01ac70484d91b0e13344a88e03031606240c6925506ca357405e82cb0326068c064836d128600544d040c981920b2c2c7818b031206340c381ab125a24f44a280d108ca17520d5c0c90596062c0c48015009e11c407389a300e61f6a0c9c19d0042013c1e740bd899a03240358e0909b2361c6ae849509ae38cc0c58189252e06840d288e51c360adc0e081db04b21c0405e87810fbe1f740d591e9117621ec1b681931b5229b471c87030f2a389c4268e210d2e18fc3474193831a061c55c80671a6504166ef838b12a2380c1d683b30762064c3fe8d5d00d6382426c8d87069a06240c380091a124b846d481050a7215242a38e391c1e193c015840107b906ae0358e090fbe462c8bc81ab06e5064e6ae806b1c1221643f08373032620740d5c3cf0356081c20f91ad1a661fe471341939aba386c4a88e03031606240c681870382070c6e381a30342096405e8009092a11ec68483691946013c165810b127a16dc4a4406b92a2380c1d0806b1b0e254470181870e4a371c92a8365147212542c78ddf01b238cc3028d57070a043419440d989b629bc6b8406b92a2380c1d0806b014636a46ae80091a120f3419a925506ca388419e849507c20de4707406b81b201ac06480e480d703644a88e03069a133406483a101c20bf4003819300d636a43988e0f00560d94238924483270bf41d0817518ee49140a7c47110110366540819301b213f44a88e03031206340c383a1101209d4117858f081611c40a7893c8327254470180c9074203dc6ab80e9070617040c9810d04ea163c08547318312061c2a3873111a12a064a88e0318ee045a53ac64908521b7a4a8c0111ab91e7e43382028f37152c5b2469d815a00da11ac04703e2085e0ee81a083670a3c0e58046836325440d881b3034106c64a88319178e06c43cf896d0f36176434e886114ea1caa0d8c1b10632085c4a8823483630c645e38951036209a40238235846a0682509c42f071906c6128825503624822403d1072202440c82d910b100e43ba4a8c319178e08cc02381f903e2309c00d82510362219a10bc2bd008e2f1c10b48d584ca006a454c64712a21f12417c429105e0da2440c85d10e63792069c1d901a51f1632387c4809300bc024487f8c0a13d443bc493091e0e245de85b30b0e28f408547438c0a0e2438285bf061e1d0a29ac4f509a90a4e29a85310bd2178492a841881e30a4c06280f0909b011c0fc88810349111e015844687f70b741fd46898b66119408546878a661c9a2ccca131af2202411885250b1e16e43b3810a89070e7c30084f5070d12061a78b1a867700ac2164333861206940d182a307a104fe24a8b43027e44dc056912106664324240912b0676)) (q (ReplayFast.packedGroup 6 0x31206fc89304121d82062c76b152600143258e6104ad014628880f0809b1dac52486cd055a005c1a683510bf2192c33a804d15de07e4058863708da10642c4876d061e14f2026c76b0c9619d43668a93069a0d442fc801714920ab40268637076a01440fe84190127175c2c4891080a31dac366864b0cea0d4c1a78a49055a005c39185f9009a18dc1da80c5000a0b9419881ff082a013c2e2801d01261e5c3a583fb0609013600b876b0c9619d4366872306a600141a78a49055a18c411d922f082a103402785c5018a007c04989530609000e524801705ca1dac36682ad0c96013433a80df026e000c1728115033a0142093c3190035000e3b586cd14920ab400b82e50c96013433a80df026e000c1a6835100a207f420c82c70ed9000e002800303f202c4482830f0636049a028c00500060cc4187831b03fe01440934137869a0d44325876b0e9614f4162858903fa106206fc76b0c961b3452482ad002e0b9402680df058e1d2a06fc64b0cea11b420685e90bf20ab406f81150c6e1ca4376928c81bf0ab43ca8ad30e510136325876b047e05bc02387510e961e5c3ca8557009a17a43518728809b2a5c35740178ed61b3432584970cee11bc00b835106a6013406f85c3063604dc3a8876d02161c743eb4137809a125c00b835106a6037c18d864b0ed619dc366846f069e0d3452482ad05ba011c3528243048a043c01040df8c961dac3a5853d0b1216dc090856e809b1dac36684970c9619dc2378017069e0d4c06280051492037c02682490ea21d2c2da831518f5037e325876b01d225bc18a86ed12a61e82062c529010a14f437587b8810b16242d8810a809b29243b586cd055a125c3258677002e013406f80c4809b0d3c1a8846f0c961dac09b804d0e9602142d98444810b000c042807f046e18a2026c46f06a20d342c4841906a60014001825b0b6a1d1403f856f009a049a09bc0030a7a2e9412d82dd061e021403f8237008d037e1a9834f0a1214a45f886eb0a79031624b864b0ed619dc23786cd018a037c54987231222162408540df826e1dac36684970c9619dc2378017069e0d3408780de826f125c325876b0cee11bc3ef410f8a660eda06fc021004608b429b85c4818b005c2fc84970c961dac33b846f0d9a292415680c50d4a024c2da874b0586099a062c5d902d21c1439440938a7a2e943cb80de802f192c3b586770d9a005c30f9228802f125c087853d0b1229243b5864b0e960b74049867708de1b3415686530d661cb4914819b0e521a2408586d70d5e04dc30286f10dde166c2b185b7044208e41228083173a09343d7830501d2005c0628f47021205440c58499093602cc0d487a70ec223d447d88ff12061fcc44f818d127a0c1c4a5418d88ae03cc14d8a2a82a305440c68afd00be2f3a0c6c06100c62af20a8c97f0fba2592084c8b3126a24bc0328930818b063424c849b007202cc0848a0113fe27c449c87a50189042643d87a50212031c1a5893308ae277a084c92f138226dc062c4570b0900e60c88109018e03144cc401788de042c2cd82ad0e521b5c3968f83031a005c0c884d9099e3e940098150802f0ab439486d708de1cb42bf81ed0b9a144428b851b002e273449c8039064907b6085859b03da0d540a8418d831a21644dc80c713c107b61db8024835329fc54e8a2514962964180825e82a305444c3857f0afa28940638a5882a312c4442888d107e240c40588ff0ec206a40f682d902a22a744b08a5885b3265c4b0897083db2dc40638ab083532e3c4c581511519066e3b586cd0a6614dc087864b0e9619dc52482c30eca099a087c4970c961dac33b846f0d9a29240cd85890b6a042c391871d021d066e24b864b0ed619dc23782ad174a0b7418780470d4a05a40f689108127192c04985fc82d317643fe410f94ce1aba049c64b0ed619dc366861f01261d443a586e90335024e52482dd0ed61b3432586770c3e024c266849708de0ab4329872d02d216243a287af0392092412682c70586011c1218239048a0c144a680e708920b6481984cd135e043c06380c50e5226c44c981a885b313344a681c90ed61b34329872d05b20424087810b0b363f2c229887b13c224cc4ef89e70f4a115c288858488a702cc42c410f8a1e14cc08744498b1216cc91e43058a6e071c07485b702150b660e4894d01ce40ca16bcf4900221122087c2d7018e03144db89b51332043c4e042d782120b5c2d480c310f627744ef89e70f4a114c2c242d7959e2b3456a810f8b4a114c3d385848127125c325876b0cee11bc3668a49055a194c0b4858901261a240cc810b0b6a16dc2d8874b0f5e48a430f87290dae264c35781370de2088411c82450e5a093407480f9031a3f2c16b80b3151e291c53d8a55143a0c14087825e85af275c4f189c7035306a4862409394921dac366864b0cee05a42fe876b0d9a1c7429485330a6e1c8c28784970b12192c33b846f0ca61acc396819b0e961ebc3578221048608e4122818d130e024c5c789ff16b6262c546829b00720b5c0598dda81271e9c3b088fb11fa240444487c3095e024c4d28a37145a291c0c582d905362f0c1828a8e812702cc4f689cd127200e42308092831b33240c68ccb17162d4c5ee89f915061e9c16c829b060a47741674169855a192c29e8ba5061e0b7402386a50bfa) (q (ReplayFast.packedGroup 6 0x3cda049c10b0a56028412083ee81230eb41b24063912a018c87084d921d1018e26d84e121bd018682d84d720bd01761d6840906c900e60cc8492802f158c0854003802e00e411f876b0d9a01740018477022a187c357405d802e1dac3668039047e18aa001c76b0c96292400b86cd055a00e411f8061000601744c9929500410186524801705ca1dac36682ad007208fc023800300c20c3c29e861f0ccd0186325876b0e961e5402e861f0bf9017635785e90e51013618c830b0e9500e63b58a490c961b3415680391526000c2fe8675009a1c8c031874b002e0b94028812700c20172032c5bb121d018e3b5864b0cea1b3401c872300062a4c026805114920ab400b82e5003601842fe805d8c4a0174010406188e208f402780a10216011c6bc841902f22dca02fc7510b6a1d2a02ec627245101462328689079614f2026c64b0125006e185801a807329243b586cd055a013401c87290bb2243c3b5864b0cea005c5248b9d0d9a00e422c82ad0e5217642f08adf05660b943a88051080e48bc3d6802480a30724325856f14424a32026c76b0d9a005c01c8adf05660134524876b0d9a0ab400b864b0e960b941618046809b08ec11e802480731dac32586750006292400b82e50d9a0ab44c9871d00c6013402387950e9614f41628589252a00e42b7816702160fc423881c7004900e6524876b0d9a0ab400b80030c96264c33a871d00c6013494a82e5008e1e543a582c517ce14f42c48689061a18a41fd82f30dae194c359872d0b3616c401c805d00c20244028805f0a2206a40c4857f016602d45928bff19da01943d5845502e102d63d2878d1212242c4488813113e138c211845502e62c7a059cc1f19862f643c6882504ed014628880f111ea240c742883b111e1e340598051030e031c0b980df09c609dc2118bda80a31e9c5138b2100a22c1a059c7a71842296c0288c3081230b94156804705e61acc0e380bf012203c447a89031d0a1e346588b1317d601940b9409197d22c4466f8303195d018617282ad008e0bcc02f8061052202443c68a8717c6334466782db04ee20f40c48a168123241c4848209107a09dc52282cf17c101866128ad1175e0c0c60c405f817e071a02ec05d16a62cd455180c700bd017602e878d120e242c104881301e22d6c59c8aa907822d3c06382fe80bb2d745b38b5116c628c428887a700a311542c2403994921dac366801705ca0ab432586750e3a018c02680470f2a14f43a582c50b62166c0018993252a2f9c2c48689061a18a41fd82f30dae194c359872d0072017402f80510f1a2d744e58b6716a22d8c28a818b01690146483890904121fcc0788b5b035227240288b3880bf2d545518b2b06062d2202ec6d70e5a017414d805f00c203cc3f789030f1a2b5c0488ac480c3145428d8b0880bf0a6c02f8061060e24243f980f30a2a146c6524061853632c45ed8c210a2a024202fc29b00be0184032817310221fcc41e80f304ee145428d8c2280c329345ff8be317f21e9c28d8455023d017e183830312121fcc07985150a362f7202ec05d1332266c4d1830313590176059805d13aa27ec18189b880bb06242bf805d00c2017c2888a010606275a059c18913ea27dc4e989df13e60b6c34182230fc1018622a8a050606276202fc0df0696281a02ec0e7137500e6524876b0d9a005c17282ad0c9619d438e8063009a011c3ca853d0ab61d2c16285b102de18142cd85db0c522f9c2c48689061a0fec179800313261b5c32986b30e5a00e40c4805f009e0284917841900ba26bc1aa80610166031406080e7938226fc4db845502d1031650089fd13c6275c4f882270d0a083a060c0c70a22277c4f389e5016b115406f40b393c227e406389b880c30a6c05a885916120304611405f802e2924172876b0d9a0ab4023864b0e960b145f3830d07f600e429e85890d1218a4359805f01662bbc05889af08320d5403040b383fe0794209810f0049017e524876b0d9a0ab4325874b0c52005c1728047061a0b145f383fb0106039c062805f1e6d018e1fc84030216157c3c9853c809b005c119823d047607cc0fa876b0d9a1c74001864b13261b5c33a8a490d6601341aa840f0812042c3c9874b0a7a158c34480850b6e2f9c0418249049a17f407483050c0a017c7c189af0072018479a85a31e6501860848151053602d202fc083026a3d1c084815100be02cc0318060826b020c01c819b0322147c09a8eb88337066c4f89253136d066e22980b31949017e0848151016628644a2805f148501865068061127d064608480b302a1018e084815100ca018c059893c809b1dac366864b00060134102874a82d3144406f404d800648a43b586cd0c9619d4377804c822b000c914404d858e0132078c57d0ec1037e3d3857d01bd013600b81f500061dac366864b039217f407886e90a79000e00b876b0d9a192c1a8834f069a0d4c001804d021e04540b4418d8bc217a420c416f855a011c1fd830f0a7a1c1439485e10e3105a632587510e9616d42b785e30b1219d409bc23f0d5d043e087846d15950456026876b14921b3415680170006192c062922f022a19d411f899c822b0ab4062922f06a60d341a882e501e214f418781f90f5a0082078c5890ade176c20c40c5858607f2026c76b14921b34156801705ca013411f80470586) (ReplayFast.packedGroup 6 0x1de12c80768d57029414286ab190115ee04f857a8e1b1c348e447198a8a0f9c386c495233a0da2382c42701911c0e13889848dff109c59d4699871634aa27cc71f0a2103de1d980f686f30de412b4289823e0a241bc408d89f20232342c46707e906760ce8ceb07cd0d065bf91c30682370a33ac67520a114361a692288a030b74164832f04dd13ee29c84fa870f1a141c344fb899a0fd2276c0111f35114e24a8002843b08741b24115978e07e458740fd8c0e1bfc381811509a603f434c8453045d08de91a823688371fd428643a9850e038216ac2d50eae0f848d340f7804603dc28843098c0a0e1c10284fb045d062e280818a846317a420d4079874209d4404851109da129429883830086263c0718079028d08b60f182310e1a48341d4806f045905461368f9f1be2096c18481510e821dd4164408d811a0fd237ecbc70de3073c65c801b03711bbe137832f067e2034359821a86eb462c8bc8375169a06b2375c35323e516d61a988e123e504d62da8db106ba04d41c446858d0a0e12373c543247d0cce23183331be11b4e8bb842710610d0e21783428d9b082c5ba46c38c8646ca2bec3b10af90246048833c8d6730bc22a81d7000e011c0dc82ab00d91abe1c581008d570ddc12945eb8a6214b400f44bb883a106c25d84b30c9e17ac5ca46a5813a074c00e415f82be007a351c5b1153d1a4e7ea8011229903e62f480f88d132bdc098468589ca110a341c00f1fad19d60078f908be747b40d6417d82fa17cc249465d9f9618ce007908e8c630e8c08544a7894e051c1c144c98eee132425b875a8c5f1bf442187048b43168446a462b8b6e10fc017848707b10d161a287e88c5311cc5614475805612dc31586290b8611d402b4629896e18a2315c5670c530fd432e82f48873193456d439d88720e72313c3b5185d189656186aa83cb00c42b3886507b230340f24221815a088230fc52d0a4e0722309c02b125118462eb85d909890f7625b825d02160f742bf8001092516de2db89d08bcf412c82287092091175655788028b9b0fd40e4855d1249170e259825c8b7b01242dbc5f70b2916d625d848c8b531814479884e867b149419e457589de13942ba85a907360d922d4c4ef09ca15d41b683688b4b08ec63643f381560fca0f2c43f03c90c061d6809b003d044627284f709de0e84180810b013e044417e45a388160d92180c4b70601167e1568d048b37395c0328dbc8b1b15d425b894911de0d922bac3fd0ba9100e2f68750810b00c4042864d0062167c1ed40858c9a100c1fc80850ae916261528b3d01f1161627a80648aff16c42dc83d6819700bc065407780ee474a2bec3ad0215103e2078dd48af310243ac457789561b0a2b7c10b033213cc2494563955646648bb45618a1a10cc42242218c12123c110849287e700c42b383f28657179c19545578b1e130a16ec25705ba094a29bc013119114ce8948757224909762ac825c8a5f100c1fc810a835f09cc0d7906f0dcd14a6085841d0b620f5a28fc0091fc5030606087b31d89146e39f90f28a2f3b140088f04842f085c02342f983960734023420d805e0ffc4a382f906d2306c10684c48a2b1dbc3674511a4aa2f241b2450f84761efa1b9c0ad06e5141626b88ce89c70cfc13744cf8a5e07221eac27309c20f5467d441988ca1062258c5590a9a24940e444af801e3b1a23bcb3309a908de13383f080db008c00e806d046e129a236c6491e11119e12b8a030e99118619682bd167e1d3222fc0ad0ef20ba4654445789ae265222ac1d315e504be3ad80ab1be2269c097444f8852113a1afc64306bd08ce12c8e43144103861198252802b005407042a385460aa423144538a4e1412211c35110691046384926087f710cc47b43f19952094c13c80468793095c3a8825505d20a8402343c1919a42242fb8001011e1df454a84010f0a0ed448d40d982b203621dbc0091ddd0ed600088ab152a1e141cfc45f0a5a0e76220810a871f00447d7436381ea42221aec39d09ca0e1a1a5c00f10510c960078fca8643003c4ab431b801e3ee2186c39d10a10c1e0e18612860b003c7fe4303801e3fda180c41106c50bfe16f812a85f7002477d42e380163aea16dc54710910b66052902c859f46fc10582710d250b160078fe280fb000404a8561061a01f214dc3e1143d0a460078fe484ef003c7e2408180020e24445808084c318e4550863284bf22847b1425d8a9a042a12dc6cf0da614bc925424f917243ca121c20b0f9d08ce1bb8256844f16343d74223851a03a2110c587147a0982107c2550666094a104c60906cd08160868d6a83eb0e444be91bb06e907ce593800283db00ac23341e581560e7a0e3c64712d906ce570857883570a8c0d941a9885e22a20cec6490641066e21f838e832319244934109821206920c5c0a50e8506260558ac8830f0b04574417986a20d720b9c0a50ff505c600285fc82df16cc1e44169814e093a0a8c2e30f9904d62c48688824f162c2bb411f814a097208dc5c314b9019e0338e14822b1c0c2dd86fe821f0cd420981fb01622c343179231021306841b4836513de18bc33e40f38b5a2842078c3650bfe06ac17d871b0bb62a9a073c6990bcd037e38286ff0c221a642de85290215031e08d82f4818b03d47ef40c1801e211a049c093003d02d67aa80b3801e))))) (q (q (q (ReplayFast.packedGroup 6 0x117c26445a18b4237c21a0c60106810db6259836c8c4b220c31243f1a46a0fc22d3c5a707e91b160568af08bbb02a42ee43a98c0e0ea2228c3ff08a11ade1a985fc861b1814186429f8c960a7a073c48701cd19be303873e8cdb181c362403d832e00f218bc64b062d162e2c585ed0eb512e605585510971052e01480ab0bae052c2a888048c1b17ac0378382871b00f484740d981b200f4086908c863f10bc1c640d9901a00f406c88e70faa03d43bf870c81b3203401e882701ea03644298fa30ec23eb206cc80d104e19bc00480f5000200f42a380d90c8e01ec336860d09b60c7c14d8c97085e3d5a306c0bf0c1a00f48528ef5217a09d41d087790d6e42d44608f5e8cdb03d401e85132111036607a80bf0cda428c13a85130742125485c86b701b23d72413c0bf101a00f490980a90012004433a90af1dde427c13a83a1066a1adc85688c11eb5203601e899f0cba2034413866f815219d21c9c393092a19ba413c03d0a8e13640e39094901b00f4845477f814a40743b0c64705351c360529018887725e476a403d901a00f4056865c86973c2c61790f286432ea478240c59006153c27b843b0ec100f64068321007a0d2c413877e807b0d2c3bf880d007a0c8400781c310761c340628feb0a26400241dc4db23264864468470d8a8e03d4323870d1f8912ee5d981a886971dfc406834b001e151c07a8fc514761c3201ec03d09751a662a3870c8837136434c841a8ef3192c3bc4835812a03fa415c02d18e91ade0b286b68ff7191c87c403d807a20343fd882b017e02b441a800b001e3b2c04a8d79076617ac35b4835901a140c3fdc77f101a1fec41a8321104f136441348358ff61dfc406834b0a8e003c5d989ea8ff71fec418880c863f136c4688c9710fa107c3f39179063d20c607a8276904f151c0e381a8904b3fa44bc8eca903f0b1c62b802d02ea2bec1738b7a80cb1d240328750902b2d9488348139da230bc7ef481181320072406c03d0026002c00787f490172ea476d47f59f8a30bc76240f1876603c201ec03d0cea02a43fa459b8026166a3fec00b1e111fee00785991f8d1fd601e8675001e002c3dc8c771d891fce3b5877304dd14f61a6928e8a0b2e94032853c84c7098c28245dda34a15a44a88c57251a0b1c23382a104de1dcc22f403d8bba02b401e47ef8a8e2eca3f0c0a51e8d00ee213803a8fbb0174207876f8ce21d86259856e8be7003c79e45dd801e3cdc3b7803d021a004c005800f0fba3f242148fc51d8a3f342da81c31fa61d847c181590be63f543f08fcf0bba3f423f0c40f00ba0cd430f87df8afa06644ae4761885202347ea87df24421d844b347df881e017419a861f0add1f76007800b00263f247e28ec514f20bdc57083e10816488466384cd00711dbe246803d0fae069c3b787b88faf16643dc47cf885e207a3e6c6430e1900f6059865d007a1dfa3e3c00f1f911dfe007810d1f9119fe21486dc8c4f1d2c2c5877e891b003c7e343fd802643e201ec03d0353003c7e8403d8a8e00f4105842f0c8e21b443981a9117619fa1efc09d0b2d0a6e404829b04e90f0600990f0874b345c12a429b892a0a6a1cfc6050a190436086839f0c4e0cec1e084a885a71594327800105a60f7c1d283fd091a054c92a430f895200ac1da843d061d16fe22685bf17291f0e35a877c8f7f003c7c145ef89b217ba3c2c3511bb90e9e01880a91029059e1d381668aa73bc40048faa8a7f1dc409645378a7e3d5a1dac60509510e7e29b839f021a189c2a985e90c9e1e141da90888f0b30bc844466d9de600247d64537873e04341a887850a6e19b45d445378a6e1e1607a85d3073f189c3c2810d0c9e0e7c8444785821a23321cfc39f0951177621985dc8c4f04343be45f384e613842f945538056193c2a983db07be157c1dd4553805611041ce83bb0aa5161632784010e5e157c01585530b09043635a864f0f721e1408686270d6a193c09987b9801e209a3aec433071912ee0078fcc874b0fdc2c783ff0aca1d7400084ba85c3193c2b280ad0f5e0e94170475d8aca0e943f6833d0b7716ec5ca473784e6033a170c45f0b5a0b8235ac00b0f8d032e20080cb076916162be8a94826710043c2872f02660d92257c00b095d14be5458024811f023c1cfc8df08021e14099872e811f00ac46f88ab0f0a023c1cf450380261d721ccc7ed0b0a13bc272852e861f159432784470732150439785d9061d10f62b286b50c9e0f7c5d5837f087a140a35ac4e50e6d0c3e3d0832d061e1ad23d7c56507ea1d6c292864f07fe15fc2c6459b80163c6a2c2c68d0fda1594327869509de166c2c887510b0a1d223d5c00b1e211e9e3818256878f082c1e347a58c8e34ba3cbc3e115551e4e07a90588f1b0d940f383e116d91de620983168eef191c37f47758bee471445f476f815a06d413a83a109662bc40af87b50546295a3acc6470eb115be053856e8edb082c4bb4765884e191c6214761871636da3acc4270bea468442e8e8e8e8707243a1875a879718bc51a83ca855b1c9c71f82ad04a51d1626c92788e87133429c81c68e7f02941d4472d9b5e17d2088c6e502211b7e250822886bb161c3a64111815a1b7c110835d069a0e848f982a50d36007c011824100de04440a347299f363e546388f9883ab08440ea45cf89ae173a38fc42f0191) (ReplayFast.packedGroup 6 0x174c87840c3877209740d38033015a02148cd869d010e1184266902d069e2ea442c81a7033e0c82043c0330dd61a7405680c3066609945cf80870392026e26a861f0c19021e19982650bee02b48c6803309ca0df4043801f008e026c14bc1990b59030e01980ad069e463434e8877018648a4272854f08be162423382c3101a094c132804703b6204212ec085147200cc056834f17520bea116cedf18e23b8a0f2c2731365060e2368f16822300cc017864d02210216056808482cf211c4b44111806610fc088415190a6444a09ac791223104461ed804907f209742728a4e8187030c43b40fb8c9a0a5a071d19b0065030e27784e5006618c41c340ab8c8e288a042c03312f20302019c111006602b425881830606021427b80ab01c5021606180fb006612c40428ce4818703ec0428f4d026a021407d900b03ca0c0c07d803309ba060c25880ad11a6108c3c38f8f018613b41e540fb860600cc0c184b1015a044407d822d09ee038e0b3880301c607240a8854d05f908b601984b1060608b4110430383ca00cc25880ad0222181427a869503921a742a685a9070108b61168033096202b42118536845b044406a8033026a079408884b1015a108c056869d0f0e191407d822d04e2094c16e825704b209941648b9f06621da40e086cd218e42fc86790cd0fba3eca116c7b70c8a431c867927321990796056803309520ed4116830282cf035408840d7870615640b340ab8ace200a042c033173600cc01880ab03ca159c08884e509de02141dd88050922269c06b43038aca1fb41cc837f0cad08b60198565061e193c088834f0bfa10f400087ed0d1a141403286cb03461e3c0d24033822200cc0da80ad066619c44968042806700cc51f90f0829f08b42fb8826826b28e4088c277096200cc08885f31eb1044613b84b1022200cc846411184ee12c413b8111026a00cc181411184ee16640198277022206d401e814f208e411450a8306829f00f488b814f2239044613b803309620c6c0889082863709dc18d84b1878615d425883f4863700cc18d827702231824088451f841209da280c2d30fd906be78480091f91030e32280c2830729c45738ad90ace200c0c140c384e602fc0d380ad04161e0c8df81af103a133490383f5039214e439e82b504aa24b410c89db01862b1226eca7317221e62235ce0101e5112e34386348737108c060429180260a420a7c2730f6d03ce3fb8f1900164272019c03301e6053a0cfc009001a3f6c7da83cb04e620f2019c0ad073600dc1dc8033033e0fd40e484d50aba14ec30f834988960e0a0cfc0f307720e6c26e8865147200cc3c380ad006e17543ce84e509de29cc2c4819f0216162c15f85510eb612542c983ef056a0b0415d880d04a6099402381db003a2bb4011838b048a19f43c5846b06921cec5b290fa88d711ac139835f079511ae1af82fa86930d241f283eb1e090fbe2358256833f0ee4056839b006e03cc26e85d509ca1624277834f00661e1c3248a390a6e178c29d83ef0eb6070429c92870f4e067a26ec39b01e602b48c68033244e15a48d282c7251a23e4235c7a3025500ce1dc80f300661baa1cdc0f301810a762d1810a848f140412941698736168a034c1590a9601a2079c0ad01e606d413a86c5008503ce26e8a71015a03cc23b803704ed03ce07984dd015a21fc13b80d5006e05a41dc8461099a091c14e446187ea1b9c0e4429d91ca3d1c81680110a6a3e22123c247053a00447b1429d9e8621141398f34848f21441238f8f20b200447cd82730e51091e14e854b054a091c802801122a10a967e1801121b90a760ac819f048e01a434942478f9e08864ba90f8833f21e47de801121b105a60568609044203845e381cf0e9e09fc14e81f1033e0074134860e81e71374056887f054a09dc0b4918d006e035410c84610eb60fd42e4853b0a86162c07984670c960b0c19986a904ca011c0f881db013a091a230c3b908c217a4272861f155e0e0a230c58908d50a96056887f0c12088407086ab246a139413c82a50d4a0fc402382e908c211ae2bd819880af11ac02b414f836a0e8413a84b302be053c0da848381420cfc12091850f690f2e28f8f1e85f70bec7da438f8cd60f2a162c2c500260e3a13bc8db04ed0f2e420901884ef09dc8444389a0fe002c77d430d8c8643da09ac4f50c0a120c09a830d177a0f2c1c445378a6e1f6675d80091e7114de00887d885c714dc00982e290db42fc35dc00d1169132e85380111f610b1616290a482d305a453880ad09ee06d440180e30392153c0a882fd9666132a021c34f0742202417e800708e2010c92245d5815a13dc0e484d50a7614b42ea83828a6b3e1c35d8f8a87030e0429a40d78346035c0d24865815a21fa42cc64921fd214e324913290a3191c324914088ef02b427b847701c5213e3249146908f191c32490ba8d7710bc10586ba908b3d144d98f40908709e413f83f1008e0ba4510483f81622c3413482f8907b3f846388fe2846709541198256904f15a48d282c7251a280c3a947d5815a1f542ee422d815a17748d2922904592036191828e8fbb12ac11447d5a34a08b662e8569058e117c23340d581aa0d3c116800682a302b40a8458d896616321eec4b307b91dfe1ff8438879316b41e4458b8bae162a39fc0a70fb9140e0cb85028993)) (q (ReplayFast.packedGroup 6 0x14b4200820d0002098406382eb098a016402a85e30aaa08f42b5820100e60bfa063c261152a22ac2968001097e105c1ce80c70595088e005800f1dad082e35a819a840b40c4434911a81b72144511406b80d6036c1028fa906d6002c41242058c66036e03586090ba6036c33a820b040a3f22105c00f03a9036e06d806a840b214464f41d580a24252035c06b02eb1234845406b8ba605d40358675028628a4182800f1fda3fec8c380ae82eb01ac2e98675028605d42a484bb0f8d06d65d98fd082eb44743f7914080ff003c0058ed480d7050c016806b18ea378a035c5d3028600b40da806b18ea0f04009800b001e0e3c4098a851fc901ae145802d02ea0a34336822303ae005427f807f088a1a44232856d0a3201aa0dac5d3028600b463a83c10026002c00782c5102629f47f2412989b246cc59d91c50861044e30181d4817b02f489a40d9889618da05ec6412281024e0988113025101ae0ba802d174e01ac094406995ca1d6a028c44104ee066c05e81b5040a0e842cc809300d241f47aa908d2122082c06c8a132126192c92a836500a2010c298851080a30e840284205874218146ab82050b060e120dac09300d20e3405e819b069e377433a8761211902f60868068812708240cd4069a11e066c04981b5017a42647aa907d20a21524034908d053609da034c069078e405c0c5909685372cdc3be40bd836a02f484c871f1ea902f6054819b017a11ac054839a817b02a40da819b069e02f47d38009253e3bb205ec0bd033506d6171819b086a110c33a8fa121320a6c0da9088888710d4171819b1f42426484690510a92057c532908881270b8c0cd809308da110c05483a908ce42647aa9097202e10bc26d84c688db024c171819b086a110e0428674886b036c0cd4093a11a066c04982090869024e0cd844308ce0ea41cd8609166e024a233c609050a16bc55b92328887066c22180f508ce082484e446782be10d20dec43f0d360a1c00c81bc8887174c8464077894201da220c03303350c5e1ff8316848304b41b4419b8286422a0afc3a106ce09d41e1819a817b00c41a883c30a7a0e8459b925506ca057c05e80a10a22090429887b4833717dc0cd443d899a2e4a21dc4e10325079627081e4877b0da41b2849507160ef448f44378bfe18da1c6c38d210906460c88495105d071e2a381c6886b422407a908e8287050c13b442d89c22d8220fc6030dc910561a992ba87f312d421a43cb8c061c421ddc64b0926124428280650b2217221dbc75b11860fd21dac27108590e8e1a9811c84cf099c129414382864252183c4d9102d050e0a18306873313c42e643938b6a0d34244828505ba1bba1c3c4f102150df63019228860f1d94846428989b20e4a123c24704ad050e0a180d3212a050c183863f21262aec3be414386fa0ee41a6836b02860a241d3837d1f42414484b908f021a135c84c88d910fa462c00491691dd20e2c54a42898bfe17f432680f084c3110421b40f18bfe0ecc53c80f109f2098209cc5ff051203bc08f87210e3604e21bfc4330ed90df617e877c861f10cc8f84307861e0c1c1be8d2f06fd0e06000820d12510dfe8588fa90c9e12a404783b686fb0c1c1d3830f211e115c8284307861e425c30383a902e21934847830721290c6e395885f0bb2134a187c2fd06360f3c170830e8637097418d436d87fe36c218dc553079e02b484a9091212e1a5c3c18bef16b21a3c2198f55185e1df20a1c14321190c0e25980388287050c08682e3a132191484a41f58bea217440d81f48287050c846424388662cea0a1d091212a422c83e814304860c0c18d82e306a217d41b680f50ba50db68e590531f46236400484d91dd61c345d442e386360db41be88c7083e10cc5e282e286fb414c7ab854908661b7438684230f910db62fa885d06da03d4556842305c50db67ab875d21410c6e08684ca860711e418185d3041a0c1a187cfb100123bda183c99f0836424a181c30300561df20a1d07d21224254845878502861e1401883039eaa1d7449490928487090c84642fd880211d445542438486423a12ec64d07fe01741ee8368848702b4211877c82c3182c2fe4143a1121bcc0a1405180ba01420afc5eb02c102f61d084bd02be11c42414093874200cc6ab83850b7202f42f48092845b07ec05881db0cb106d624f83e68223245486b40938a56178404940518b1e12f4028876b082e0e0c2d8806481c7424c01e913a80a7000404a81fb161a2eec029841524e1035e0048f02818b1a5c12140878c8e190c8b140858c12327a019c0d7010a13dc1fa81c9010e00cc05381b512f2038c91f8177018a11da06bc08509ee00cc21f85bd01ae16da062c69d0181030e51c90be8137004c0068ee6810f021c0198085014e13dc24780c5069e026c00340878066021405384f7091e124c2a784b50ade110c1d18382810b2194019808504ea0e8425b84b30d8a110c180836d0705021601980ad069e2ea404283cb0022003421d408584ba069c0618033015a0d3c0428ba901aa021c8cd869d0ba6044426687f1006602b41a78ba910a20bf40068edf1d823b8c11684ab0dc608a217ec273001a00447668c711da509760618085147200cc056834f17521aea061c08501aa030a088c03307ea0724230854d0c5614ec088841c8187030c019819f815a) (q (ReplayFast.packedGroup 6 0x334064843b222d033632980bf00ae03340648057015a108c270822316c21eaa066c0ad00661594346833b0c9e1fb417083b7171a14942eb85db0a51032e01990ee8193032c02b40818b22122436585c880ff02b41c9406d8052315c0a482e916f608945914057802601fc6f1807f0c5a01b402b807f0302003c04083c110b2032442583a8819310a426c8307098e257c1d44081801e181c1948675075205c47ef884b078218f4340406d80fe01b402b8181019243c2036c05700fe0604040810300da033463f8675102e0f02066c10310aa098c820406d830201fc040836b00ae087c00580bf0a12038433a80a9251a0b1c62b923504e209e407984290cfe233c2f7853910b6055c095920302620b9c0668029008e03ac78f81d300da0a32079d14b01e610cc490929e81c3040c18390f080af01fc02b85030846166a02bc07f0caa01fc0c0805701fa19bc07040fd8c0e12a2070c0b721f2090c816405780fe060402b800f058a3f7c7f28433074e47d43b1405780fe06041d3800f06d603041628fdf061e015c8c586f5114d02de87c864521fd020626b90fc80ff06040408325001e01fc05b866f07523cbc79e891709b2071c7a040b79e7a3d043d28f4280ff0e14069834d06d601fc3038287170606541488521037e03f410d831b061609443648369105e104c3fe407f80fe034c1c2805d06d6143432580b70ef20cd420983b115f20d142c884c4816f002c1b183168103003c7e58181001e002c04080b70c263ad205bc0e10cde02dc14540e181c20ebc6978f4281c3193c14d81331a5e3afa040c181001e002c1d3830507fe2b0c1b4838b092a1f0424a861307020ffc069804505fe020407042ff85fe3b82182c3050cde057409f8f82860b0e9c1e38305061a108c052813f1a5e3e22182c63d02660c121e3c64f02660bac6978f1481c30a1405280e10912095c16e89ef05921fa41988882878b460488843bd80f63cda1cec84f22350e3e7e786411fad0e3681f8641206d0a4606d850d031d02de1a6863d13250206142861307fe193428692351902094c040874115c60f5c05b922f0cf1060628f848c810304cc1ff8aa50c521a7c1eb8ac30302306c3518838808b01143148080832310a40c8420b8a96244a064c42901920a4203fc38d00fe28a48c0407f871a10a403f820b08260cd41de8717071647bc8b3420b801e082a03fc38d0446113c03f438d801e002c105838d071e3c8a1c6c41307190e3e7948f251e4e1914697438da2361c5c8884385801e3f240c7918086c73c243238f108417082c0add22102b5082e2fa918110ba082a18bc5f5110234bc793430d9e163c5478b84571dc90c1678786411e2d015e0158541080e2f142af805708990bfe78584fd1db50bae788863f1e1d082e1058fec810f021c88842d1861a43c2105c20b1fed0b2e25b85650a0216ec2c6429b8dc23dba145c13f1e5d098602e8ac3128e0ffc04083170a7e2be20b1c4290e5a058c8d0423388663fca047c5f7011d04a631f812884170c3c7f9420196f243fa0dec03302ef3c1c0048fc6827b21cc05781a8819700cc24640bd8c061ada035c35317521ff202cc963017900ee02c806b0c9604f401d406b819605dc0de806b0a060ea20dec0cb037a20c40658363037b0ea40bbc1770196146a0bbc03b019605dc02c86090d42063c0de80f505b243f443480a90a8e19d20dec1d50076032c02c86090d42063c3558b45046e127400990fd028a40b20bbc1d500b200ec30486a101960f02072c0970b2d032e104803b8076197204ace6104a100ee01d817480e3151c3e6403b807602a4052819b012a032c33a820100e1032e1c08276812b00ec05480a50336025433a818f00e303d403885f5239621cc09f81bd2061025602c864f01ea000406582d90df204a2038d0f905b21bfc878403b8752016401d913f00e240f43bb85d3223500ee02c803b033603942e9801300160254081834d185e202c78487771e21040e3fd90f0812b135c145864b0bea46cc04a91cb08fa23ac33a409589ae192c10583a9246a17d48d991cb116223448899119012a31c411990f104e20af41a686b304a5039602c8071a46a320424482bd050a0ea422a81d7008e06e4155810301ca05dc038852e80770ea402c85d3031e098489f911b0bea1bfc439903d007631fc33a426180b2066c2e9818f09ae17d48d991cb08fa004c00584850a72098433a88d121e230bc784428d8eea06ea145c64b04160ea411b80030ed617043678a2108a909866ee85fb05a1082e1d486030226210c0704201801e28ec7e440cb8c9e032c35a41bd878a151c677413f89b217d466c885d040104de3308aeb155503ee213803e812b135c14a880f08a64462042d037007e3b6a040c451026e0112035c051215d016632e806b01ea016409f820b010219d406d808521e10206105813f00b21824035800101f610fc2ca869b0a4e15c40528081037a141c2eb85b10129082e054806a812b0f6404a841c827f082402cc059027e20c4035413f80b201ac07a81432135016609f805903361f1c06d8718840312545599254827f1a0c0cd40c7895e066a039c00b1e5901660cd806b1062082c0cd806b041a032c45580590c7a125409f868300e621d482d40738c7a01cc43a906480e7106c8e4800f0a9220a202cca951156) (ReplayFast.packedGroup 6 0xb1c9138569234a192c29d85430805005600a833304ca09a4056867109661a740198353175206cc1ca8a71099201cc025819905861a12039c0ad050203a4279839a8097005417e803303661ac4199826904ca0e5405683531752096433884950d3a24dc039804b221604f4886404b8d62012c0c38357114e1f9c8c5827309c2261463781010e6e18547b54187a236451c89c83d31ee504f6114910480973d340b1905c802b012c34e813d011a061c0588b0d03f6077c134839500d2089c00a418786a604f401980ad1752069c0c382bb046a440482d910f0f36441a15dc08d015a463411383d707ba101a11ac0ad06a62ea415d4187806643bc87882d106bd04f634e8033030e02c40e081e3027a08b418388dc845b43bc87e902d21f6117487a413d961a09a405881df03b6011c0f1869d170e11841d2813d0459061e056835317521a740198187076e0ec411a853901920f1c40a9100878f00cc1d8853901920c1e0088306860b444c1829118860f3f547e98f8307aa3f32064d0ef21fa43c4168902d01923d8a0c3c0ad06a62ea401a8033078e061c46e82bb8d6200447e481631e6d061e3588186844f02b414082c304ad061e019835321de43c40b18306829707c41ef8046809702b42114025805245f40f1929704ca00940f8804b030d027634e835325c202b45d4814b16322c5402d81f1013a37c41348394813b0aec1138047013a493202dc0ad05060e4a00ac0ad06a62ea45388461076e13cc2748281002a171402d4407a32a2c2c13d839487bb09ec124890c87af02b48c6825304ca0e5211ac69d08be02b48c681e3252e08d416191951cc20a042fb83b10ab60ebc2f4861f15210f1e58a80ad231a2e1c1ca42358666099411a413d827a2e8a034cbfb00d10ede1d880330ae611821d8c75b0a8605621d7c03316ed0e9623080ad00660cbc1d785730506139c1d243af865e02b43ad85430a4a0ebc0ac41618ca20582072c02703e2039402343af85060e963958378833337442ad81990afa168a039c28300e613c41cdc09108160cf21cac04703e206121c9c2c104ad0e367e5838980123c2a1c3c1e30f3e4a5a1c2c00906c50a262a58bb31e2106d62a581b482573f44213828923023cdc34c812a86f71ea428b42d384560b4a1acc1e3252e45f4433835908b60aac311436d816e03d4517436b88b603fa169c1e3252e0ecc433845b004103c611580f085970b4c3a387af05a60b2c346412b86d63e0a08dc753023604aa193c64d07fe0c9a1b5c11d1f2106360c6855685ff058c17f435f82c63d8a1acc1a110ce116c00e4357a062058c7a3434590b243c219ac38d14c205e4818432986a6221a192c429085e452218fd03f14da402a083cf71227a450c083903a8637086418e4317870e00e2186c23b0c9e0d442fe82030f1e169428a86e90e950c1e1908f62860b40c41ea911a85ff3db47b583e503e90ba63238da4853310a4646835905310b9e0f881a085c318fc5c48697056f226c45b82b685ab0e2c2b0429b8722190c14d8bd6858b07e40d042b78cbe18643aa87070d9d0a6e1af847b16c904a687c90f321ee04a481642919e0e0034877428da1ea3d8c87b875d21f10a2e3138752810b021481842879e12190c7874263a20e44247b2831f2209021681c842701090956772906301f64192121c3eb06ad085e0fc8216844b18e44e280248447460409f8f4a841746047b4420184a6130412a41d3827e40c20dfc1e3076620da0cad11d0d3241aa07bc1e301ed0646885910903032df436688b1038205f60d181a104b2079c16a40fd815203f20b8c6470da501ce039846282b300cc1db4119804e04620abc64b14a1026e04d8388829f00cc5c640a3814610520a4c353029d04f62f1858a826700ec8424057832e015a01dc03b010104861a686b281db0e5425184d10e1603b429140fd858e0e92079c37b07fe1dfc6df8625008a0ce43bd40eb8c920642070c429234102ee38486bf01761af2066c6490e89032627088328157151403d408180ae4254028805780ae02ca03fc429041501ce0e482b70b4d015e02b80c900e601fc2ee80ab0102036c07084cd0e5a0332070c285232a0fd409088388157159c1f983f50dca40e42668bfd10ba04ca03fc057015a0ea403f408180e61efa03fc05714e201cc06480ad01d619d404080ab01e620e4266807f0026452c8a7864901c103ce8238a1502c502ae0098057019201cc53880eb0cea0204055807f107243fc21e90f0815702ac818903f027a17d2040c01301fa004c3df86e5107217dc03f90f10e860204243806481d7004c039805714e203ac2668839205a0bf435a40eb80ae01cc079801301d504ce5bc903e81d701cc02b80eb01fb43e403f903881d703245fe885d0402015c07580590be903ce05685650d1a0cec32787ed05c20194040879c81c3152c419407380ae0f3c0398856819f3c540048fd480e7032402b84e100e60ee421488cf10b6480c06784e110a21cb2067c033043e138405f80ad06a6177491a817d0cea2cfc0ac80cf160e2bfc13886db08c6465458284590b3e1b2430186670eb501ce0098072819b445c5b0911c80e703343e380c900ae038403990ff085a43e2039c4e105fa03ac0398b6105fa3cac0048ffe81d70db432683ff06d210e431483dc81c302b4170839a819b)))) (q (q (ReplayFast.packedGroup 6 0x23c0bc8059002a12748e480c901e603d492888dc81e743fc2a480e70845032603e8119011e00c40bc802b06a245ec00a849d00b2472429c8cd901d217d48e5899114d6046400a808f093a016466c84cd17de2d6445787bd21f204d47b1828d086617fc167408f80fa023c018c01500fa03241bd80f3006103a626685d30b7a03d416c84d921dd0326064837a81cf02a43c940c980b2046400a807d019202ec8878fc7220e06440738f650a92218c2e940c9825a03a409e8059025a17d48e58119027e12845368955019104b602c811900fa0d447e98fd71f9e3f440c0813f1e6e03ac7c140c9841e096400480c8823301f4066817900fa033400a9123225244841278015224a22ac2008a95030204b47b48593023100c619380310089054600890ee826b02dc14a90fc825f0044879412b99b20a4426b80091e29033600a838c811f023c1b380cc82130934125831c808b0ffc022836905da0422092c24106c9045e0f585d081db137c45540eb805e45ea066c01511562a54308812d0bc6306c2c982f523d610aa05dc3c30742057c13a8511094a14c44c780a0806300c432683ff0af208341b48611072e1cd203ec0cd147e033403e80bb01d501f603e8015093a03ac07683e71fad03b600880cc81d7005445c80cd802a019c03e90f321fe3f141a290f10a8a0334136837b14c600dc5b78725034a43dc49582d9038241640f381f71076143c87e82f312820a0c87a851d056a0b841f3882d0bea2a6c24d849907c6472c0aa87e4819b0054879849d07ce43c205dc0f5006d02be13288c4815709940f081a280fb005403e80ab0e4a01fc8819101135205dc08787cd220d01fe5b7826d00fe0692055c07d002a02ac88080bb035e02ae00a834d019a02ac1d0880904ea14441f0849510a217a425285310a4a287c057898f094e37740858f908157033403e8a890155039e03d910a81573f1c88780ab2215033603e834d002a28a48949103224a035428983a1101209d488f91270a220f8424a82290bd21294292882d04b202bc09284a71bba417a03fc07f0d9e05ac40440bb82d202be1d082750a2218440b28525069101fe158859907420c245dc407d819a043c358807f015e00dc05281d316de09b408781a512560ac40fb850f006e029439281e317720a0c28e830b00fa04fc81f80eb0fc102be03f80cd021e1ac4057911d1f92446488a84a10cc601ec2e384d90a920964474820e815f01fc066810f0d620d3405d80e723124b84057819481cf02ec07385450e8a01ec81d40bb869a04aa057c54501d601ec7b8407f819a043c3588015222202bc01b8b6f04da02940d2892b056201fc49b8bb880ff2dbc136810f034a24ac0fb850f225200dc47887d3014a1c94141851d056a0c2c03e807f1ed102be066810f002a448488891291f96019c358803506aa0d348928533078a1c543618f6910e62fbc45388b1024646244569033069624dc478911f0a9620b459680af01da02ec08b873b0e720fa421282b90fc9039e1a68699027e088c4b98ba8819b06bc00a80e7006e0e34052812f00123f5c066895a825f3c5c0668eda81cf039c0d7411d80123c22073c01501ce0e3408e8f9114361a6208ec10b0012060a085c0091e2619a477240e7815220ac085811d01ce3f5a08ec0091e2e03ac75c410b9452082a073ca751e6d012e0d285a5034500e647c890506d1005600a80390262012c02dc0ad058e489c2b491a5025e23e409a404b807202b40258671096e016c2b3803103120fd41b2815307b1016e025833304ca00e40988015015a19c447c84b700b601742e6810b023a039a02dc04b007200540198353034e016c169816081930324789411d85820092085c353023a0ccc13280ad0ce212cc25b848709e60fbc08582c1081207e4084405b815a19c40b986c502620ccc132805b008e02b433884b7131e0eb41cc857c81cf02b401980e7025e04d601683ee826309a45fa40c99e2e171c7874039807200540de4039802a00e477280091f2101ce830822920d100e634e80c9009601cc01981a70072143404e860b018b0ccc1328269015a19c425984b7170e011c0fc82152462102418b409d8c960ccc1328269015a19c42598579052e085a01cc015009601cc165833304ca096405686710966125404e815b02623b147e48fcf1fa23f341f582290ac603147ea84cd1e6e023401c8b9f060104c600a82d30095027600a82cb066609941348259015a19c425984b7092a002404e82871e1a08a478a8b87011a011c5cf898f075a1f7a04ec01505a501ce039869d1fa601cc34e801501d101ce02580ad0ce21a7403981350262027209ec0091e2d04d61a9864d0efe2b0c2fe82150c42220a098c04b015a19c424a833304b2171c7e780ad0ce2125419982590b8e005458040e980123c4a064c0c900123f4a064c0150d3a3c4a039c073013b02740048fd6813b005478b407380e600247e48073001206d2039c0151e120054144404b802a0dea012c04703f2061200ac0ad002a00a401286711ba20ccc259826904ca0e5457382c1026215742be829c804b1a7400a804b015a00cc1a98ba925c202741d885390ace15741d7861f1666009403980b1161a07040ef8269045a0e54160919504e2261419a8a89026a0e741ea815080e700cc06486b111ba0bfc182404b8faa) (q (ReplayFast.packedGroup 6 0x94161803f009e014c07a80e721e2040c067405384b20f2412b853914421d54029403f805602a401f405d803e0dea029c49d009e1eec8e488992231012605780a5019a4634012403f815e2c341348025019a192c015879500a608640bd8108805b02a4016401f806200643258015003e0ffc1c081250092306c3b885ad03f2114200fc031003214341a6864b002a069c01f822b015e0174087860b101209d41d084950c222f242988023003e08bc1c1898f03820284037884d1bba31d416184490ea219cc0d28259009e06bc070800906c6042a027d111224e449488f8a5f045100b6163918d15f600b404f404b815e00940fc82bd04d21dcc178404984ca0c8c129403f806200641a6864b110e02bc02e802b007e09a408b824b049a00943ca8bb106561c0201fc1a500e607e2015c0af231a013c01240198062006400a802b007e024c024803716de070402580f50df203ca025d121077e43ca024c019006200ac136864f06a217f40d3804922fa182a024c031003200ac068803f84da193c0f681a50346012c3c7830d012900ae00c806700fe00ac7e280f5001a108c762402b80620064327802b090201fc00a849d07da019c04281a7239214e4024861b0432004411090f704be2f7c87a402b80fe005424e8067007e00ac0ae8fd5052a3f1a015c07f002a1274018801900ce00fc015808580221be2015c64f2392336429c80e9025600ac397898d175610142df4067803200547e58067025d01fe01f8019006200540d3858509520b4c05d860a807f00c400c864f06a20054443807f010a00fc7e58fd11f8a3f3c7e68fc701ea1d742e98f36810b13ac223837a807f005403f80190062193c1bd803f02a200ac008812880ff00641a880310c9e221c00a8585017601fc7e5815d1fa23f3c7e68fc70eba04fc79b895b0ba501fe01880190b0a01fc00482ea80ff00c400c83510c9e221c2c28015017601fc0428351001205dc7868f0f1e26198c26c875d1db603ac75c408580123c4203fc01900cf00c400a8585071900fe01583a7014a03bc066918d04ca052a00cc019010a00fa02ad1112246449c8818e910fa500fe00c8031002a063c06f803f015612742fa91cb01aa45f4057806704d217dc03f880700aa0a544e7911a8157006400a80618156032202ad06920ce3e440308662807f006406f818f002a3f2c88891212246449c5f785f50fd6217400890f30156015488191811d22109c7b487d3007e30bc78540df803217fc0188015034e02ac06a929701e20dec0f882c305061e5406680df0636078c41a8358819303dc0df409fa31a4a3462b82c70d120994189828e810f199412b40558c0236fc1a080551b3d0216136917c80cf4a5c0f1805501b20e1c8c1868b013e089202ac1dd034208fc06c404f85860a0c12b40198062069c0338c5d04da021c0c780af006e2dbc0d28001014a070404280c903e20b0c28e825b05de03cc5dc86d1230a00640278361003d006602a801906c903ce07a82d9020a43f2042c06716de076c0e08037014a09b40d280af0062021c00a80730b96024c1e880470f1e144c28e8515173a09c43768495035a1d340bb88210a7221cc8e5808509b211fa070cf911faa20ec4ad40878062019c1368015010e448488f91230d2e00dc5b781a50fa607040f380e1224e464c15b881881c3172c1c640d1802a024e13680730b9602bc5b781a50f1e0f445ce86cf0a3a1c74376835d098501fe94682c7235e03f2033c031034e019c04980af034a068c0c781c1019207c4161807e8193467c2d2832d14820942049c03100ce063c03980af034a068c0e083d100ff1c0c128407385860a0c12840678062096413482650192019c1ca807f031e03340398fc92232446c2fa91cb09421b048e985e680e700c4134826500ce0e540c7809300fe032412c8015019e01ca066c2c30502238a049c03104ca09a4033839500fe0cc406480a9251a00a41408313062a494404980fd0a7218f48b9820504c6041c07083bc80cf032412c8015031e019c0668073035e033e2fa91cb0d3212744e7407380e63e42066c067031e03241328269006201fc02381db030a079c22d80d1035e03342fa88732396033c34c82db0ffe3f12067c25520b50336789913d226e44bc885807d87d604da033c18f019209941348259006203340338fc92232444c36f911a80cf063c064803104d2099406685f510e64a34138801500ce0964067807d1d8a3f4c6b08fcf1f9a3f44006803f236a08a46388421095901f6079807d06f503ce2fa91cb00123c4c6038f0681a3062c07f40cda51a1674141804703b60dac0c240c984ca09a412c8031002a021c066839500fe449c8929121223e448c34b87090452229c24a849d11462f9492a407f85860a0c3ca885f0bee345a039d067094201ca03ec3a1101209d4288858f046100c6018807d002a01fc0bc80c880ff00c401b801500fe03d445c407f806209b40d281e716de07048be81190062034413681a50e4a2dbc03e807f01da05da068c03104da06940f38b6f03821c948be807d002a03cc0688119a1ee43d417090f881a300c45b781db038200dc052826d034a1c9403e80ed04061e3c2d28347173a09c424a81ad104221748e580d1063d03ce0d28fcb21e603b41c440c986f6023e1c080368063046403e80310056) (ReplayFast.packedGroup 6 0x315c94682a103fa192c018802900760e9c054802d008e041c036402d833600f4150864b067209bc3b58497053e1d2c0a6840d047209148f285fd2356045a014c029015200ac054918d18ae4a34150802d246a00be0fc8062805b010c62e80150c9600c462b8259074e0b1c946802521864334017802d0a7248a47b0814d0eaa044402d87c50071016e4358871113a4714424918f1f69010e325803118ba00541d38c7f103e009486190cd1ec214e443c80399f7a01ec8724029814e0124058802918ba02a48c68015251a06ac91a802f24524944465860a804b192c62b928d05420b1c0548ba50ea216b43b9802504dd00c616380a912a215a40188750802f02a400b85dd231a043c02d401798ae4a34150864b058e14340a6876b0ee6019c1d380a904de043c0928039005a102408d80170526010c030860a80cf0e7c033850d058e4a3437b8bb10a720e9c861876b0c9604bc092414d94421bdc3a54125824a0da42c38db4815f0b0c02580af057a0e540a6416782be430a0b2c96b0c69058e8c580f0825f0f840974161801a108c77c40179836005a02ec15f1ec10006000805c82bf00048c0415d8002058a0adc00103e905560008a7682a7000434c4151800215da0a5c0010451051600088c6827f0004208413d800231c209dc00112cd04de0008d2a80f7000403d413580023362097c00116bd04b600091b2825700045f741298002197a08cc0010d1d025624a92550716096435c80948213000409f40d181a235ea053c1090506029a085c0010289007e199801f0ce1041e5d4810b002a0d4c083834d01a9045e0ea801304320d3c1a8821f1ec20d3486a825f064a2462017c353069a0d3c017411580022612085c10b06a60d34127410b869e042c0cd8115069a0d3c01e801321de43fc38290f882170d44085908c822b0d4c083834d0ebd0436000829882170d341a883c0821302bc0988394820f17e401f410580022afa081c0f9178e2ee449d86cf247217c207fc5e90e4e1c4a07ecbc7014a0a1424486f104ad03e64a7803681ef3e7c0e7827f022903ce00086d5242103c600088a681df000469740eb8002229206dc0010be9034600091c6817f34142678726816b02fc7b08015016902fe040833304d22f1c05f828504fe0be41738044817f020419986fd232902de0008f391e7e017479e401b86662f1c0228cb9039e2b8c00d85a0808b2f1c0e780451971029e054839280cb000415a8df1232a096413886bf0e661042027c0331eca02dc0538f6f009e1d94032404f816e02040f78f79000217d442e8065084e013c46380111e7d013e7bd8e91009d01960328f66814f02e404040658066019403a8f3a80cb01d403280a706761f6405b861d00ca029c19d87ed099a02fc0068ebc817f00045eb40a780ea029c16b4065816e034405680b7010202fc019864f0aca01d419d868d0fda1494032850b0b22176c2bf841d0ce632e2068c64f0c0e1ada05bc0511ec101365e3837d009a0b12043c0a70edd01de15582af034501d62c282ca80c70be40d04059802a0432018c0310a761242018c4910926150c2f6402f87da142457a806312450006000802f002a043401e908d000200bc00a803d244500be0178001002a01d2017c001005e00c450d402f800200bc00a80590d8e003c1c74059802a2aec3e14031802a003c0b3402f9f8a00543874005814e0fe2000c03100b2034401780810062001431e81cf06a22f1c05c8b6f00ee000491a918d010e068c12486f080ef073c5b7800710de068c125824d037206c4145402f806200141a880d1005e0dcc01d81cf178e174c8bd88670342068c12588351a2206e2018c00501a200c401d808106e6001406880310076097405b807580260b8a022c0ff15da03e43ed4031800a03445e3803100ea07bc0748b6f034609fc02286f104ae46541b64075839e0342018c63d000a00c4068404d839607e417c87730cb100c65e38179039e32e40748049162e48d402680ff000219cc03a83da800b034431e8005031e01dc0e78bc7017203a4058827f162e0c6418580db0062084c3a980ff0cb62ad203bc03b015a0d4c0408ba90c8e01da073c0091fa101de1c28fd0800b063c06880e7000a4404019806b8c1200fe48e803a800b446c06d8031206201ac00280ad1f920df401d9111007e444c0e781a300ee4462035c0db246a01ac074cbc703f232e2035c03b010201ac0a140318092033435582851902029401d80810bf2180c22a82dd04ce1cfc5d481ff00620eea073c607123a181c31e86b700750386181848e81bf035c7e140d5930642fa068d0cb1466191c31f90c32192260c85f813b0f5e0ffc53c826080a3005401e9095002a0142067c03d00e5032677e80091f6d02ee78080091f8102ae0048ef881433be404fc0091f65025641181a280fb07a403e4093801e3f0a047c01504ed021600a87c280ff00540ea4073802a050a037c2a90c75019e01e80150335007e12c801e80bb0e4446391ef08523d02029c4cd06e9013e7a480a70eb100c60938658803f12542e3401986a624dc94b8a79014e4ac200ac0150062006400f803f84da00fc047835b000200da01fc26d0ed61b3c62e81f30586068c15885de803f006400f817900b9007e00f80310032192c00a81a7015e127402e8b0d0162096413481db03c6))) (q (ReplayFast.packedGroup 6 0x4c45e3802e804f00cc8ab91550006456c0f7810b22a6456409687091162048c1b7806509f6294a00bc0331f6e11e400b800f0051005e0198fb70192043c00880ca800700ac0ea80270a1a16d4015804d0096000c02a833f020200f402780dd002d015601380330056066c01e850d0b6a0134025800305420a8c02a81b915810156013802b0a1a16d4026804b00060a8419f821b020e225a027c03d00a9012e32582bd0ee6040c02f874b0dee1e82001c0270b6a00ac02680030a1a09bc0238df108c6013c37d82cd0096020424481b700d216e404c808280d300cc034833d01bd01a62ed8580809f009c28685b507ea038409384090d4e1fa2025c0270b6a00ac137804d008e103c32580bf0062021c20486a70cf208ec02583ab0c75012e0258026809b0cb419780a7019a2e1c024c26f006100ae015809d004d00ae02480270056012e28680330c15012606280268057009c28683530099009e0018027015201a404b864b002a00cc015869d009202bc02583330762029405382590aca0c5486690c30e961d54006809b00e2013c056813b1f6d02b63258027000602a4034804b014e005404b833304b21a7486680af014a0c543a5875502a1026e0a88ec2812f025c3258353004e17f4026c0a70099025e0138015217d009e3d981d5007a009c46d8efb01ea430c01990d3013604ec0274027879e029c04083cb02220ce404b81d7004d025e1b987f9047a025c91880ad0fc5009e00180a7010204441088ae302520dcc01987d1004e020c0a786910b66111423484190bd2055c0ad41118e2202041e5864b022204bc0819195026a049c32c807103fd03760cb800b0136016c77c407780e21f0a00ec1cf06a6001c65c8041003a01dc06e416d8422084c02340c9806603220b5c13b218505a6861837300b9052e24a814a800b12e400288bd196e2b1c279855d07e9059601987230d9207243ad855d0a15047e08f8f4682531f2c0bf411b8066031a049c757025101be049811b00dd045e2ff827d0e42045a05bc27f014900061aa8001046602da07fc4730d5901fe03f81d10c06036434580ff230501fe03f896b0d161c4a04dc0710135058e0388f60806300c410041618062058200fc031003d03de01880f682bb00c412340e180620382015c0310055056e01883ae829b00c45f9414180621d6209dc03102b904de018815a826b00c41dd4133806220aa097c031108504960188320824300c43fa411f8062202a08dc0310559045e0188378822300c411b410b80620ea2083c0310241040e01882dc820300c41f840f580620cea076c031253d00de018803681bf00c433840dd80622e7a06bc031175103460188978817700c42e940ad80620afa054c0312319029e0189234800f00c400340a58062095a049c03104a501fe0e6860302c9017603f90c3054a024c02e908680ff3f0c06b80798062108a038c031020d011607e8044802f1ebc00b406d80a22562035c5b50991019e00a90c280c700c45cc405d80620d3402e90e30066001c13a851321d600dc24a90ed00f2042c815405d8062057c7b0810701bd016e0188c2e807300e485f40558066235a021c175002a430201cc5b5219900c605680310076374c02a8043015a00c401d81ef00720294054825904da01747be900f00b6404202ec0ad006200ec136805500862f1c0f7803901ea029405484db00ba41b483d8f951af621f48c58a39039e20dc357907480bb02b4018803b04da096402a8043007202a48338f9100b712840a54055808600c4056803b017200e407a80a920e226f40848a3920ed010e01880ad007602e401c80f5014a010c87e902d09b6015424e813480ab02b401888ed0075010e0568039014a016c0218055070204248184055815a00c401d80b90072029402a81091f0640f481d84d701a1015613681028087016c0218031015a00ec05c81ef178e2ee401c8055221a3f1c26d80d1026a442c24a86d080ab00c4056806a808700c4056803b03de029481a902f20620c4410e8381207207041c5816d206d00c601c8031014a02a402a902120aa430426c80432186071c86540438062010c02a90c10072029481084d901523ecc06890cd001e002483e8ef904da2dbc07681a480ab0174018803901ea015417d406182a6430a02ec0550062029402e8ed90012282202ec055007200c42898275092a042c05d40558062015402188090826432202dc1530071015601c80f50062029402a902309162cdc03890c280ab00e401880430a260e8486784db026d010e01c80f5006242fa01cc031015a43143e98fcb007607bc88f80392222010c47691250172449c02a838b152a0e2202ac03b027603c40e0918b062204048814043815a093a01cc0ad077200c4862803b007202e40b18054807302b4018806b218900c601880ad002a1972018c0150f8601fc01e808f001e255c7eb895b0a9200c47e48a95166e0e2c8ec8fc6806301fc01e800f1fae0674047402d93de03743ad4029826600cc8404025a336020200bc05100ba430a001c0a900060d342868017246a0524026803a8007192c0188c57251a0a841d382c7005200943f9874b062a00b401c82e5028208fc1378157031a000a01cc67b0cee11bc3d8402da51a192c1638c57054200a43f9874b062a2884325802d069e2f4a016c2c7023e) (q (ReplayFast.packedGroup 6 0x5c02e800710da16d4866801f0039005e07a807510d9004600190c9217e21b44008162800b005c13b82710002000c2da8027000a023413d80bf022a07041d980210e6218ea002c003000e005c0a18001004e00f400283290ca20bf43e140058b6a001c00b8143002200a4013803d04e22c2c147802f067e0a8c15388970036036c078885d005a00ac09d8005016900b6000800707e6014c5cd402ba236447481881e5222d00a6196832f05020a0c02440058002004400182f701be12dc01483ab0ece001439880828053001c00080030d5a1734505863a804f00440038017003b2b040a14017803a00041698016803b000400c80178022005406a40118002000c1e780110102044c00b8101003a02f200bc3cf04f209fc00080110102044c023826b079e09e405f80010022020408986030006076400b401d8176194200bc0d901fe18e2008c0010006074407c807f0341001e0198007000207bc845801301a643ba003c0330085000600180330002001c4bd9109220a010c2da80332216000c88383cf221a1c245c480f31136070430b838b0022020400b8f071302250c05d910080231e340d0400b802a05d2003c00100660d4c00380d70521001e0008033221200040198f6521de000c8838343220201e41484001803a050c00a8003004e001c00083cf2191001e36b800a8003001c00e8143004e037c25985b502562d6400a80110d2e00040af84330ac2064c08c838b099a1e041b283f50c5e181c86183f70b85000600e8143000e009c06d8873002a000405c80391ec2007c199826504d201740b48149170e03ec0728ef8804f000c00380db10e600740a1801106a6009c014913f1ee644e406b80bb1e2a03ec88d4029802200740a180070006009c01491351eda02ec3b291148053004400e8143000e009c000835300523dbc06b80e71e2100a60958b5901d6226c06d885d0b6a1a5c014802d0c2e00ac3848427223202ec7b8402d87160d941f08cbf16d900ae1e6837080531a5c075889d1136036c439801500723d8438480f30c2e07041c5817d06ca1e5c0b44027802a000c01390c92196008c867402782be03ac44e85b50006009c8a19139223601d48a381cf02f9009e06d885d0006009c89a83fb01fa40da013c15f01d6227444d85b5004644f488b870900ea45043ab86bf012a1af2011c12b16b203ac44d84330ac2064c34b811907161b641b2861907c207048b58b6c800f00740a1801500220004001835321ee43e485f8697004e3d8c21983cf21fa04ac2b08193039e001c5ac838b0c36008c0d0811900420acc36c8041047a051c65d4027a1f2036c1a980d71e0a000c87b887301f602ec878401d802200040018353032e007404083cf004e00a487b90f921fa00ac87f812506e601f487840298002004400e80290352036c42e8197000601ac00b83cf010200b41b980a7167e00c4026807d17663c5429c804a809b0dcc3e3404b87ea1d2426685f7076a04f2018c003227244545d98e9105d214e481b83e10eb60fd42798090805b03ac44e8003005a44e489d870900ca0dbc27d8b56805b04ac5ac80eb116e1a5c05d802d1e2e3c2478a8783084e0462016c69700fa07a4049911c8053065c0408027000644f489b90fb002e3c4c03e80bb2231009e00183530b6a43dc87c812500fa067a00ec1a9004e2b040e1802900a23dd4036801d08660222014c6cd0165009e03886b48023000487a912d0022000c895805b01763c3412191128023000487a912d1ed6000c895856102be0e2c8898a951f9a0024786400180020044013802900f2444a014c35301ae20047b54011941e00060008391004e00347888561026e3ae41f280bb1e110006038807900220002013c00d0052000c1a98027016a035c3c44027804e000c795813b00f2457a014c0032255009e2198144800300040a2401d802a000c071401b865e0cdc1648062802f016c04040038006005c04080fd003a006a00bc02700e2006c060400b8052432a001c0030016260a001c0270016005c0018353217e43fc1e790fd21f21e0c016841f0c06360c81685fd040e1384326817121e100b6013800b217e0f3c87e800321fe43e4015869d04ed00ae87a878321f604fc384827106de118c266825902960722013c017004e00ac0a1810f003703a400d81cf04262c5a015c02700163ecc83e810f0155009e0cb825d00ee009a014c3cf227d009e005801700ae05ac05a400b802e023c1aa8027001e002c090825d016a04ec7e4402780e6005a002c63b086e0a9c71f800502ca00c2012c14121e1005e0198fc70066005c00a800f2115005e00b8025004e01c404040278052009400b80f702f2009a014c017004a0f3c00183b9005203dc41f810f03f62c34196802b10c200b4027804d0dc900a61a98017004a035c0404025802e00a4012811b1be2000c231827f05920b7c0d24029802e0f3c1a980290c0617f408d8bc701ee074456e80d8805300cc0148269018d00a600b8033005216d41484029804a0f3c001802d009648bc02a80810f5a07fc0148211066208fc57181290fd2020c0b7814e80ab2f1c0fc827f0de202da025ccb90095013e00183b6809b17dc32c82150ced012e2f28003005a138c32c4029810206ec58e816c804b00a4012402f8f9616ac0ac4029805200ae16080b68053) (ReplayFast.packedGroup 5 0xe002c03880150002000c0048005020a05540068f61021a0584033400d80e200240028001000607bc0e7807901620034336911b22620a6c89c400d801200140019031206e20047a3400b802a00040018009000a04140068ef91e2a073c33681551db500260038a39000e005400186bb0006001c00a8037219a036c8e5834f000203b403c90550ffe430a003c00703a9000600088b900070004001838d0002000c003908f002a4314879891d0c0e449c89181ef223e0824002810f00b644840118f688007000c0039089002a42fc48e860721fa43e4004800501e2173c8c590f1061e02ec7b140098006001c84480150185000e00880050026005400180091ec2059c00880050026002400a8f61014200540878a95001e4322004c011000a004c084812d238a00dc08580fd0015000e00980150006002400b814d20a9005e009801501760182004c34d0006004400280d71bba02ec3038017023a0044002834d1bba02ec303801701ae00640048ee480330044002834d1bba02ec303801700321fbc89f40198a8e01ec0098011000a071401b913c802f3e447e88fc9038a3f52001c0030026005405d81332186054c82a40138022001c0cd4011800e075400a834d147200440768ef9002a027a008ca39002a41540508015166e0182007c2d52195002e81e903b180e3e0a003c001032e001c01d80851581001e00081970cba00443dc8007001600140af800f01163f22008c7b90016001400380ef0212004402d8f72802300040cb803b15821ee41a68035007a04e408f4007801e00040cb803b15821ee41aa8035007a3f5c7e681c3000e048479b400b8002065c01d8ac1007a03443eb800f1fae3f3479b81c3000f1b347e84005800a440446e90ef02ee00041a6910302a603b482d40058772002c8808001218200ec05d80790089000e01f8001800200148ca84630006180c1bb4003800e005c00180cf218605040038003019e432a001c003002e1944002810308c6000400885b5170229e41d982f7002609bc00c82d280270cfc6cf806e8023005c00990c30022001a009c017000e00540a1801b00260094003401b802a001c1fe8142802f005c00a801b0b6a09da00dc007002e00540a180590d06016400a80050206118c000801f0036001c02c801d002a00148a180f103ca22ec81d837f016a0e8c0ae401b800e016400e8003002a001400d80f11176008489c81e506fe40dc05a80a302b90086002810308c6000400fc11704dd00760019135228244f400dc00508c609648ca82b50b8e1cec24a85390eb5005e03c80032192)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38767 : (runProg 6 (evenMask 217) (s38767,get4 s38767 0) p38767).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1.H3 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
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
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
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
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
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
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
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
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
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
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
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
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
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
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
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
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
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
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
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
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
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
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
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
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3107 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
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
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3224 := (m.upC 62 0 [60, 58, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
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
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3867 := (m.bitC 60 1 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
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
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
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
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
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
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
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
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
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
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5906 := (m.poolC false [20] [15, 63] 0 1 (by decide))
  have Z5914 := (m.poolC false [33] [15, 63] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [15, 63] 0 1 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5946 := (m.poolC false [58] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 20] [15] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6121 := (m.poolC false [6, 20] [15] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6185 := (m.poolC false [9, 20] [15] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6187 := (m.poolC false [9, 20] [63] 0 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [15] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6245 := (m.poolC false [10, 20] [15] 0 0 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6301 := (m.poolC false [12, 20] [15] 0 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 20] [15] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6401 := (m.poolC false [18, 20] [15] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6453 := (m.poolC false [20, 33] [15] 0 0 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6457 := (m.poolC false [20, 34] [15] 0 0 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6461 := (m.poolC false [20, 36] [15] 0 0 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6465 := (m.poolC false [20, 40] [15] 0 0 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6469 := (m.poolC false [20, 51] [15] 0 0 (by decide))
  have Z6470 := (m.poolC false [20, 51] [15] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6473 := (m.poolC false [20, 53] [15] 0 0 (by decide))
  have Z6474 := (m.poolC false [20, 53] [15] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6477 := (m.poolC false [20, 54] [15] 0 0 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6481 := (m.poolC false [20, 57] [15] 0 0 (by decide))
  have Z6482 := (m.poolC false [20, 57] [15] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6485 := (m.poolC false [20, 58] [15] 0 0 (by decide))
  have Z6486 := (m.poolC false [20, 58] [15] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6489 := (m.poolC false [20, 60] [15] 0 0 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [15] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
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
  have Z6690 := (m.poolC false [54, 57] [15] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [15] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h2 h3 h9 h21 h50 h51 h57 h67 h68 h74 h85 h89 h114 h119 h121
  have u2 := posOk (f:=f) (i:=2) ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mpr h2)
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u121 := negOk (f:=f) (i:=121) (fun eq => h121 ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u5 := (R u2 (R u1 Z4 1) 2)
  have u17 := (R u2 (R u1 Z6 1) 2)
  have u33 := (R u2 (R u1 Z7 1) 2)
  have u66 := (R u2 Z35 2)
  have u4 := (R u68 Z141 68)
  have u25 := (R u89 Z1254 89)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u81 := (R u113 (R u89 (R u65 Z876 65) 89) 113)
  have good : Claims4 f s38767 := ⟨⟨⟨⟨⟨⟨(R u65 Z28 65),Z3451,(R (R Z7288 u74 74) u119 119),(R u65 Z28 65)⟩,⟨(R Z1143 u85 85),Z5046,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨Z1957,Z5597,Z1957,Z1957⟩,⟨(R u113 Z2604 113),Z6448,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R Z349 u67 67),Z3703,Z7492,(R Z349 u67 67)⟩,⟨(R u89 Z1398 89),Z5171,(R u89 Z1398 89),(R u89 Z1398 89)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z5785,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨Z2795,Z6636,Z2795,Z2795⟩⟩,⟨⟨Z628,Z3879,(R (R Z7652 u21 21) u85 85),Z628⟩,⟨(R u32 Z1579 32),Z5287,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z2235,Z5951,Z2235,Z2235⟩,⟨(R Z3048 u121 121),Z6969,(R Z3048 u121 121),(R Z3048 u121 121)⟩⟩,⟨⟨Z774,Z4877,Z774,Z774⟩,⟨Z1812,Z5477,Z1812,Z1812⟩,⟨(R u48 Z2362 48),Z6236,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3211,(R Z7175 u74 74),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u68 (R (R Z190 u66 66) u67 67) 68),Z3505,(R (R Z7320 u21 21) u85 85),(R u68 (R (R Z190 u66 66) u67 67) 68)⟩,⟨Z1201,Z5069,Z1201,Z1201⟩,⟨Z1980,Z5686,Z1980,Z1980⟩,⟨Z2660,(R (R Z6473 u21 21) u85 85),Z2660,Z2660⟩⟩,⟨⟨Z403,Z3763,Z7526,Z403⟩,⟨(R u96 Z1440 96),Z5197,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2146,Z5815,Z2146,Z2146⟩,⟨Z2866,Z6688,Z2866,Z2866⟩⟩,⟨⟨Z660,Z4628,(R (R Z7668 u21 21) u85 85),Z660⟩,⟨(R u32 Z1629 32),Z5309,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2261 48),Z6098,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3087,Z7000,Z3087,Z3087⟩⟩,⟨⟨(R (R (R Z932 u66 66) u81 81) u114 114),Z4911,(R (R (R Z932 u66 66) u81 81) u114 114),(R (R (R Z932 u66 66) u81 81) u114 114)⟩,⟨(R u68 Z1848 68),Z5506,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u48 Z2404 48),Z6290,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨(R Z3262 u119 119),(R (R (R Z7203 u21 21) u74 74) u85 85),(R Z3262 u119 119),(R Z3262 u119 119)⟩⟩⟩,⟨⟨⟨Z276,Z3613,Z7354,Z276⟩,⟨(R u96 Z1244 96),Z5106,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2018,Z5727,Z2018,Z2018⟩,⟨(R u49 Z2686 49),Z6540,(R u49 Z2686 49),(R u49 Z2686 49)⟩⟩,⟨⟨Z518,Z3824,(R (R Z7569 u21 21) u85 85),Z518⟩,⟨(R u89 Z1504 89),Z5230,(R u89 Z1504 89),(R u89 Z1504 89)⟩,⟨Z2183,Z5836,Z2183,Z2183⟩,⟨(R (R Z2970 u50 50) u57 57),(R Z6901 u74 74),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨Z690,Z4757,(R (R (R Z7684 u21 21) u85 85) u119 119),Z690⟩,⟨(R u96 Z1653 96),Z5376,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨Z2310,Z6148,Z2310,Z2310⟩,⟨Z3141,(R (R Z7049 u74 74) u119 119),Z3141,Z3141⟩⟩,⟨⟨Z989,Z4935,Z989,Z989⟩,⟨(R (R Z1893 u5 5) u33 33),Z5543,(R (R Z1893 u5 5) u33 33),(R (R Z1893 u5 5) u33 33)⟩,⟨(R u112 Z2436 112),Z6344,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3333,(R Z7225 u74 74),Z3333,Z3333⟩⟩⟩,⟨⟨⟨Z309,Z3652,(R (R Z7428 u21 21) u85 85),Z309⟩,⟨(R Z1330 u25 25),Z5141,(R Z1330 u25 25),(R Z1330 u25 25)⟩,⟨(R u48 Z2048 48),Z5758,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R Z2757 u50 50),Z6592,(R Z2757 u50 50),(R Z2757 u50 50)⟩⟩,⟨⟨(R Z559 u67 67),Z3860,Z7603,(R Z559 u67 67)⟩,⟨(R u96 Z1548 96),Z5262,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2209,Z5863,Z2209,Z2209⟩,⟨(R (R Z3020 u51 51) u57 57),(R Z6928 u119 119),(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩⟩,⟨⟨Z739,Z4814,Z7811,Z739⟩,⟨Z1749,Z5413,Z1749,Z1749⟩,⟨Z2336,(R (R (R Z6187 u21 21) u74 74) u85 85),Z2336,Z2336⟩,⟨Z3179,(R (R Z7095 u21 21) u85 85),Z3179,Z3179⟩⟩,⟨⟨Z1030,Z4995,Z1030,Z1030⟩,⟨Z1924,Z5570,Z1924,Z1924⟩,⟨(R u112 Z2477 112),(R (R Z6402 u21 21) u85 85),(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3415,(R Z7254 u74 74),Z3415,Z3415⟩⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z40 1) 2),Z3456,Z7294,(R u2 (R u1 Z40 1) 2)⟩,⟨Z1155,Z5057,Z1155,Z1155⟩,⟨Z1962,Z5628,Z1962,Z1962⟩,⟨(R u113 Z2617 113),(R (R Z6457 u21 21) u85 85),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z356,Z3710,(R (R Z7502 u21 21) u85 85),Z356⟩,⟨(R u89 Z1402 89),Z5178,(R u89 Z1402 89),(R u89 Z1402 89)⟩,⟨Z2113,Z5792,Z2113,Z2113⟩,⟨Z2802,Z6648,Z2802,Z2802⟩⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z3883,(R (R (R Z7656 u21 21) u85 85) u119 119),(R (R Z644 u5 5) u9 9)⟩,⟨(R u96 Z1599 96),Z5292,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2239,(R (R Z6053 u21 21) u85 85),Z2239,Z2239⟩,⟨Z3054,(R (R Z6974 u21 21) u85 85),Z3054,Z3054⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4888,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R Z1817 u67 67),Z5487,(R Z1817 u67 67),(R Z1817 u67 67)⟩,⟨(R u112 Z2376 112),(R (R Z6246 u21 21) u85 85),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3228,(R Z7186 u74 74),Z3228,Z3228⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3512,Z7330,(R u65 Z225 65)⟩,⟨(R u32 Z1215 32),Z5077,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z1990,Z5697,Z1990,Z1990⟩,⟨Z2664,(R (R (R Z6478 u21 21) u85 85) u119 119),Z2664,Z2664⟩⟩,⟨⟨(R u89 (R u65 Z449 65) 89),Z3769,(R Z7542 u119 119),(R u89 (R u65 Z449 65) 89)⟩,⟨(R u96 Z1450 96),Z5206,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2155,Z5823,Z2155,Z2155⟩,⟨(R Z2887 u119 119),(R Z6696 u119 119),(R Z2887 u119 119),(R Z2887 u119 119)⟩⟩,⟨⟨Z666,Z4724,(R (R Z7672 u21 21) u85 85),Z666⟩,⟨(R u32 Z1638 32),Z5328,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u112 Z2274 112),Z6108,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3103,Z7015,Z3103,Z3103⟩⟩,⟨⟨Z941,Z4918,Z941,Z941⟩,⟨(R u68 Z1854 68),Z5516,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u48 Z2408 48),(R (R Z6301 u21 21) u85 85),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z7208 u74 74),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩⟩,⟨⟨⟨Z283,Z3617,Z7374,Z283⟩,⟨(R u89 Z1281 89),Z5110,(R u89 Z1281 89),(R u89 Z1281 89)⟩,⟨(R Z2026 u119 119),Z5733,(R Z2026 u119 119),(R Z2026 u119 119)⟩,⟨(R u49 Z2698 49),(R Z6554 u119 119),(R u49 Z2698 49),(R u49 Z2698 49)⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z3830,(R (R Z7573 u21 21) u85 85),(R (R Z533 u3 3) u9 9)⟩,⟨(R Z1516 u85 85),Z5242,(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨(R Z2187 u74 74),Z5841,(R Z2187 u74 74),(R Z2187 u74 74)⟩,⟨Z2988,(R Z6909 u74 74),Z2988,Z2988⟩⟩,⟨⟨Z705,Z4763,(R Z7737 u119 119),Z705⟩,⟨(R u96 Z1657 96),Z5390,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨Z2314,Z6158,Z2314,Z2314⟩,⟨(R Z3152 u121 121),Z7058,(R Z3152 u121 121),(R Z3152 u121 121)⟩⟩,⟨⟨(R Z1015 u4 4),Z4950,(R Z1015 u4 4),(R Z1015 u4 4)⟩,⟨Z1899,Z5551,Z1899,Z1899⟩,⟨(R u48 Z2461 48),(R (R Z6354 u21 21) u85 85),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3341,(R (R (R Z7230 u21 21) u74 74) u85 85),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u5 5),Z3660,(R (R Z7432 u21 21) u85 85),(R (R Z326 u3 3) u5 5)⟩,⟨(R u89 Z1338 89),Z5145,(R u89 Z1338 89),(R u89 Z1338 89)⟩,⟨(R u112 Z2064 112),Z5767,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2769,Z6602,Z2769,Z2769⟩⟩,⟨⟨(R Z564 u67 67),Z3864,Z7616,(R Z564 u67 67)⟩,⟨(R u96 Z1558 96),Z5266,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2219,Z5869,Z2219,Z2219⟩,⟨Z3030,(R (R Z6947 u21 21) u85 85),Z3030,Z3030⟩⟩,⟨⟨Z743,Z4821,Z743,Z743⟩,⟨(R (R Z1763 u66 66) u114 114),Z5422,(R (R Z1763 u66 66) u114 114),(R (R Z1763 u66 66) u114 114)⟩,⟨Z2340,(R Z6198 u74 74),Z2340,Z2340⟩,⟨Z3184,(R (R Z7111 u21 21) u85 85),Z3184,Z3184⟩⟩,⟨⟨Z1114,Z5001,Z1114,Z1114⟩,⟨Z1932,Z5575,Z1932,Z1932⟩,⟨(R u112 Z2481 112),Z6418,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3427,(R Z7258 u74 74),Z3427,Z3427⟩⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z44 1) 2),Z3463,Z7304,(R u2 (R u1 Z44 1) 2)⟩,⟨Z1180,Z5061,Z1180,Z1180⟩,⟨Z1968,Z5658,Z1968,Z1968⟩,⟨Z2646,(R (R Z6462 u21 21) u85 85),Z2646,Z2646⟩⟩,⟨⟨(R Z378 u4 4),Z3719,(R (R Z7506 u21 21) u85 85),(R Z378 u4 4)⟩,⟨(R u32 Z1418 32),Z5183,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R Z2134 u121 121),Z5803,(R Z2134 u121 121),(R Z2134 u121 121)⟩,⟨(R Z2810 u51 51),Z6664,(R Z2810 u51 51),(R Z2810 u51 51)⟩⟩,⟨⟨Z651,Z4148,(R (R Z7660 u21 21) u85 85),Z651⟩,⟨(R u96 Z1603 96),Z5301,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2243 48),Z6064,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3073,(R (R (R Z6978 u21 21) u85 85) u119 119),Z3073,Z3073⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4900,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1821,Z5498,Z1821,Z1821⟩,⟨(R u112 Z2386 112),Z6270,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3236,(R (R (R Z7190 u21 21) u74 74) u85 85),Z3236,Z3236⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3531,(R (R Z7335 u21 21) u85 85),(R u65 Z238 65)⟩,⟨(R u32 Z1221 32),Z5087,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z1995,Z5704,Z1995,Z1995⟩,⟨Z2674,(R (R Z6484 u21 21) u85 85),Z2674,Z2674⟩⟩,⟨⟨Z471,Z3793,Z7551,Z471⟩,⟨(R u96 Z1457 96),Z5220,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2162,Z5827,Z2162,Z2162⟩,⟨Z2892,Z6710,Z2892,Z2892⟩⟩,⟨⟨Z670,Z4737,(R (R Z7676 u21 21) u85 85),Z670⟩,⟨(R u96 Z1645 96),Z5338,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2281 112),Z6120,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3108,(R Z7038 u74 74),Z3108,Z3108⟩⟩,⟨⟨Z967,Z4923,Z967,Z967⟩,⟨(R u68 Z1859 68),Z5526,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u112 Z2428 112),Z6316,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z7214 u74 74),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩⟩,⟨⟨⟨Z293,Z3632,(R (R Z7399 u21 21) u85 85),Z293⟩,⟨(R (R u89 (R Z1302 u81 81) 89) u121 121),Z5122,(R (R u89 (R Z1302 u81 81) 89) u121 121),(R (R u89 (R Z1302 u81 81) 89) u121 121)⟩,⟨(R u48 Z2032 48),Z5743,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R (R Z2731 u85 85) u119 119),Z6568,(R (R Z2731 u85 85) u119 119),(R (R Z2731 u85 85) u119 119)⟩⟩,⟨⟨Z539,Z3847,(R (R Z7577 u21 21) u85 85),Z539⟩,⟨(R u32 Z1523 32),Z5251,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2198,Z5852,Z2198,Z2198⟩,⟨(R (R Z2996 u114 114) u121 121),(R (R Z6913 u74 74) u119 119),(R (R Z2996 u114 114) u121 121),(R (R Z2996 u114 114) u121 121)⟩⟩,⟨⟨(R Z720 u74 74),Z4775,Z7768,(R Z720 u74 74)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5396,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2328,Z6168,Z2328,Z2328⟩,⟨(R Z3156 u121 121),Z7074,(R Z3156 u121 121),(R Z3156 u121 121)⟩⟩,⟨⟨Z1019,Z4965,Z1019,Z1019⟩,⟨Z1906,Z5560,Z1906,Z1906⟩,⟨(R u48 Z2467 48),Z6380,(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3392,(R (R (R (R Z7234 u21 21) u74 74) u85 85) u119 119),Z3392,Z3392⟩⟩⟩,⟨⟨⟨Z334,Z3666,Z7451,Z334⟩,⟨Z1360,Z5156,Z1360,Z1360⟩,⟨(R u112 Z2071 112),Z5776,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2776,(R Z6614 u119 119),Z2776,Z2776⟩⟩,⟨⟨Z588,Z3869,(R (R Z7644 u21 21) u85 85),Z588⟩,⟨Z1570,Z5276,Z1570,Z1570⟩,⟨Z2227,Z5879,Z2227,Z2227⟩,⟨Z3034,Z6954,Z3034,Z3034⟩⟩,⟨⟨Z748,Z4847,Z748,Z748⟩,⟨(R (R Z1787 u3 3) u33 33),Z5452,(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨Z2344,(R Z6212 u74 74),Z2344,Z2344⟩,⟨Z3192,(R (R Z7115 u21 21) u85 85),Z3192,Z3192⟩⟩,⟨⟨Z1133,Z5030,Z1133,Z1133⟩,⟨Z1945,Z5579,Z1945,Z1945⟩,⟨(R u112 Z2485 112),Z6428,(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3433,(R Z7267 u74 74),Z3433,Z3433⟩⟩⟩⟩,⟨⟨⟨⟨(R u68 Z186 68),Z3498,Z7310,(R u68 Z186 68)⟩,⟨(R (R Z1197 u85 85) u119 119),Z5065,(R (R Z1197 u85 85) u119 119),(R (R Z1197 u85 85) u119 119)⟩,⟨Z1972,Z5680,Z1972,Z1972⟩,⟨(R (R Z2650 u50 50) u51 51),(R (R Z6468 u21 21) u85 85),(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩⟩,⟨⟨(R u68 Z385 68),Z3759,(R (R Z7511 u21 21) u85 85),(R u68 Z385 68)⟩,⟨(R u32 Z1426 32),Z5189,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2140,Z5810,Z2140,Z2140⟩,⟨Z2852,(R Z6676 u119 119),Z2852,Z2852⟩⟩,⟨⟨Z656,Z4392,(R (R Z7664 u21 21) u85 85),Z656⟩,⟨(R u96 Z1607 96),Z5305,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2254 48),Z6080,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3078,Z6993,Z3078,Z3078⟩⟩,⟨⟨Z894,Z4904,Z894,Z894⟩,⟨(R Z1844 u4 4),Z5502,(R Z1844 u4 4),(R Z1844 u4 4)⟩,⟨(R u112 Z2390 112),(R Z6280 u119 119),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨(R Z3258 u119 119),(R Z7199 u74 74),(R Z3258 u119 119),(R Z3258 u119 119)⟩⟩⟩,⟨⟨⟨Z261,Z3564,(R (R (R Z7339 u21 21) u85 85) u119 119),Z261⟩,⟨(R u96 Z1236 96),Z5097,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2007,Z5720,Z2007,Z2007⟩,⟨(R Z2678 u114 114),(R (R Z6489 u21 21) u85 85),(R Z2678 u114 114),(R Z2678 u114 114)⟩⟩,⟨⟨Z478,Z3813,(R Z7562 u119 119),Z478⟩,⟨Z1482,Z5225,Z1482,Z1482⟩,⟨Z2168,Z5831,Z2168,Z2168⟩,⟨Z2962,(R (R Z6889 u21 21) u85 85),Z2962,Z2962⟩⟩,⟨⟨Z678,Z4745,(R (R Z7680 u21 21) u85 85),Z678⟩,⟨(R u96 Z1649 96),Z5361,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2295,Z6134,Z2295,Z2295⟩,⟨(R Z3126 u57 57),(R Z7043 u74 74),(R Z3126 u57 57),(R Z3126 u57 57)⟩⟩,⟨⟨(R (R Z983 u67 67) u81 81),Z4930,(R (R Z983 u67 67) u81 81),(R (R Z983 u67 67) u81 81)⟩,⟨Z1871,Z5537,Z1871,Z1871⟩,⟨(R u112 Z2432 112),Z6332,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3324,(R Z7219 u74 74),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R Z298 u66 66),Z3645,(R (R Z7424 u21 21) u85 85),(R Z298 u66 66)⟩,⟨Z1307,Z5136,Z1307,Z1307⟩,⟨(R u48 Z2041 48),Z5748,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2750,Z6582,Z2750,Z2750⟩⟩,⟨⟨Z545,Z3855,(R Z7593 u119 119),Z545⟩,⟨(R u32 Z1534 32),Z5258,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2204,Z5859,Z2204,Z2204⟩,⟨Z3005,Z6919,Z3005,Z3005⟩⟩,⟨⟨Z735,Z4799,Z7774,Z735⟩,⟨(R u2 Z1725 2),Z5405,(R u2 Z1725 2),(R u2 Z1725 2)⟩,⟨Z2332,(R Z6182 u74 74),Z2332,Z2332⟩,⟨Z3166,Z7087,Z3166,Z3166⟩⟩,⟨⟨(R u68 Z1025 68),Z4975,(R u68 Z1025 68),(R u68 Z1025 68)⟩,⟨Z1919,Z5564,Z1919,Z1919⟩,⟨(R u112 Z2473 112),Z6396,(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3397,(R Z7250 u74 74),Z3397,Z3397⟩⟩⟩,⟨⟨⟨Z341,Z3677,Z7460,Z341⟩,⟨(R u89 Z1388 89),Z5164,(R u89 Z1388 89),(R u89 Z1388 89)⟩,⟨Z2083,Z5781,Z2083,Z2083⟩,⟨(R Z2783 u114 114),Z6622,(R Z2783 u114 114),(R Z2783 u114 114)⟩⟩,⟨⟨(R Z614 u74 74),Z3875,(R (R (R Z7648 u21 21) u85 85) u119 119),(R Z614 u74 74)⟩,⟨(R u32 Z1575 32),Z5283,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2231,Z5922,Z2231,Z2231⟩,⟨Z3044,(R (R Z6959 u21 21) u85 85),Z3044,Z3044⟩⟩,⟨⟨Z770,Z4867,Z770,Z770⟩,⟨Z1796,Z5464,Z1796,Z1796⟩,⟨(R u48 Z2351 48),(R Z6224 u74 74),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3206,(R Z7133 u119 119),Z3206,Z3206⟩⟩,⟨⟨Z1139,Z5036,Z1139,Z1139⟩,⟨Z1953,Z5583,Z1953,Z1953⟩,⟨(R u113 Z2513 113),Z6440,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3439,(R Z7271 u74 74),Z3439,Z3439⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z30 65),Z3452,(R (R Z7289 u74 74) u119 119),(R u65 Z30 65)⟩,⟨(R Z1145 u85 85),Z5050,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨Z1958,Z5603,Z1958,Z1958⟩,⟨(R u113 Z2605 113),(R (R Z6453 u21 21) u85 85),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R Z351 u67 67),Z3704,Z7493,(R Z351 u67 67)⟩,⟨(R u89 Z1399 89),Z5172,(R u89 Z1399 89),(R u89 Z1399 89)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z5786,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨Z2796,(R Z6640 u119 119),Z2796,Z2796⟩⟩,⟨⟨Z634,Z3880,(R (R Z7653 u21 21) u85 85),Z634⟩,⟨(R u32 Z1580 32),Z5288,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2236,Z6032,Z2236,Z2236⟩,⟨(R Z3049 u121 121),Z6970,(R Z3049 u121 121),(R Z3049 u121 121)⟩⟩,⟨⟨Z775,Z4878,Z775,Z775⟩,⟨(R Z1813 u67 67),Z5478,(R Z1813 u67 67),(R Z1813 u67 67)⟩,⟨(R u48 Z2363 48),Z6240,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3222,(R (R (R Z7176 u21 21) u74 74) u85 85),Z3222,Z3222⟩⟩⟩,⟨⟨⟨(R u68 (R (R Z191 u66 66) u67 67) 68),Z3506,Z7322,(R u68 (R (R Z191 u66 66) u67 67) 68)⟩,⟨(R u32 Z1206 32),Z5070,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z1984,Z5687,Z1984,Z1984⟩,⟨Z2661,(R (R Z6474 u21 21) u85 85),Z2661,Z2661⟩⟩,⟨⟨(R u65 Z443 65),Z3764,(R Z7527 u119 119),(R u65 Z443 65)⟩,⟨(R u96 Z1444 96),Z5201,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2152,Z5816,Z2152,Z2152⟩,⟨Z2878,(R Z6690 u119 119),Z2878,Z2878⟩⟩,⟨⟨Z663,Z4652,(R (R (R Z7669 u21 21) u85 85) u119 119),Z663⟩,⟨(R u32 Z1632 32),Z5310,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨Z2266,(R Z6102 u74 74),Z2266,Z2266⟩,⟨Z3092,Z7009,Z3092,Z3092⟩⟩,⟨⟨(R (R (R Z933 u66 66) u81 81) u114 114),Z4913,(R (R (R Z933 u66 66) u81 81) u114 114),(R (R (R Z933 u66 66) u81 81) u114 114)⟩,⟨(R u68 Z1851 68),Z5507,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u48 Z2405 48),Z6294,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3264,(R Z7205 u74 74),Z3264,Z3264⟩⟩⟩,⟨⟨⟨Z277,Z3614,Z7360,Z277⟩,⟨(R u96 Z1245 96),Z5107,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2021,Z5728,Z2021,Z2021⟩,⟨(R u49 Z2687 49),Z6544,(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨Z519,Z3827,(R (R Z7570 u21 21) u85 85),Z519⟩,⟨(R u89 Z1505 89),Z5231,(R u89 Z1505 89),(R u89 Z1505 89)⟩,⟨(R Z2184 u74 74),Z5837,(R Z2184 u74 74),(R Z2184 u74 74)⟩,⟨(R (R Z2971 u50 50) u57 57),(R Z6904 u74 74),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨Z694,Z4758,(R (R Z7685 u21 21) u85 85),Z694⟩,⟨(R u96 Z1654 96),Z5381,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨Z2311,Z6152,Z2311,Z2311⟩,⟨Z3146,(R Z7051 u74 74),Z3146,Z3146⟩⟩,⟨⟨Z993,Z4936,Z993,Z993⟩,⟨(R (R Z1894 u5 5) u33 33),Z5545,(R (R Z1894 u5 5) u33 33),(R (R Z1894 u5 5) u33 33)⟩,⟨(R u112 Z2437 112),Z6348,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3335,(R Z7226 u74 74),Z3335,Z3335⟩⟩⟩,⟨⟨⟨Z310,Z3654,(R (R Z7429 u21 21) u85 85),Z310⟩,⟨Z1333,Z5142,Z1333,Z1333⟩,⟨(R u48 Z2050 48),Z5759,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R Z2759 u50 50),Z6596,(R Z2759 u50 50),(R Z2759 u50 50)⟩⟩,⟨⟨(R Z560 u67 67),Z3861,Z7604,(R Z560 u67 67)⟩,⟨(R u96 Z1549 96),Z5263,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2214,Z5864,Z2214,Z2214⟩,⟨(R (R Z3021 u51 51) u57 57),Z6929,(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩⟩,⟨⟨Z740,Z4817,(R Z7823 u119 119),Z740⟩,⟨(R Z1759 u114 114),Z5414,(R Z1759 u114 114),(R Z1759 u114 114)⟩,⟨Z2337,(R (R (R Z6188 u21 21) u74 74) u85 85),Z2337,Z2337⟩,⟨Z3180,(R (R Z7108 u21 21) u85 85),Z3180,Z3180⟩⟩,⟨⟨(R u68 Z1031 68),Z4996,(R u68 Z1031 68),(R u68 Z1031 68)⟩,⟨Z1927,Z5571,Z1927,Z1927⟩,⟨(R u112 Z2478 112),(R (R Z6404 u21 21) u85 85),(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3418,(R Z7255 u74 74),Z3418,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z41 1) 2),Z3458,(R (R Z7295 u21 21) u85 85),(R u2 (R u1 Z41 1) 2)⟩,⟨Z1167,Z5058,Z1167,Z1167⟩,⟨Z1963,Z5643,Z1963,Z1963⟩,⟨(R Z2626 u119 119),(R (R Z6458 u21 21) u85 85),(R Z2626 u119 119),(R Z2626 u119 119)⟩⟩,⟨⟨Z357,Z3713,(R (R Z7503 u21 21) u85 85),Z357⟩,⟨Z1404,Z5179,Z1404,Z1404⟩,⟨Z2116,Z5794,Z2116,Z2116⟩,⟨Z2803,Z6652,Z2803,Z2803⟩⟩,⟨⟨Z645,Z3885,(R (R Z7657 u21 21) u85 85),Z645⟩,⟨(R u96 Z1600 96),Z5293,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2240,(R (R Z6054 u21 21) u85 85),Z2240,Z2240⟩,⟨Z3066,(R (R Z6975 u21 21) u85 85),Z3066,Z3066⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4892,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1818,Z5488,Z1818,Z1818⟩,⟨(R u112 Z2377 112),(R (R Z6248 u21 21) u85 85),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3233,(R Z7187 u74 74),Z3233,Z3233⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3514,Z7331,(R u65 Z227 65)⟩,⟨(R u32 Z1216 32),Z5080,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z1991,Z5698,Z1991,Z1991⟩,⟨Z2671,(R (R (R Z6480 u21 21) u85 85) u119 119),Z2671,Z2671⟩⟩,⟨⟨(R u65 Z450 65),Z3771,Z7545,(R u65 Z450 65)⟩,⟨(R u96 Z1451 96),Z5211,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2156,Z5824,Z2156,Z2156⟩,⟨(R Z2888 u119 119),(R Z6698 u119 119),(R Z2888 u119 119),(R Z2888 u119 119)⟩⟩,⟨⟨Z667,Z4732,(R (R Z7673 u21 21) u85 85),Z667⟩,⟨(R u32 Z1642 32),Z5333,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2275 112),Z6112,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3104,(R Z7027 u119 119),Z3104,Z3104⟩⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z4919,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z1856,Z5520,Z1856,Z1856⟩,⟨(R u48 Z2409 48),(R (R Z6302 u21 21) u85 85),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z7210 u74 74),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩⟩,⟨⟨⟨Z287,Z3618,Z7375,Z287⟩,⟨(R u89 Z1283 89),Z5113,(R u89 Z1283 89),(R u89 Z1283 89)⟩,⟨(R Z2027 u119 119),Z5734,(R Z2027 u119 119),(R Z2027 u119 119)⟩,⟨(R u113 Z2712 113),(R Z6556 u119 119),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z3831,(R (R (R Z7574 u21 21) u85 85) u119 119),(R (R Z534 u3 3) u9 9)⟩,⟨(R u32 Z1520 32),Z5247,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R Z2188 u74 74),Z5842,(R Z2188 u74 74),(R Z2188 u74 74)⟩,⟨Z2991,(R Z6910 u74 74),Z2991,Z2991⟩⟩,⟨⟨Z706,Z4767,(R Z7744 u119 119),Z706⟩,⟨(R u96 Z1658 96),Z5391,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨Z2315,Z6160,Z2315,Z2315⟩,⟨(R Z3153 u121 121),Z7067,(R Z3153 u121 121),(R Z3153 u121 121)⟩⟩,⟨⟨Z1016,Z4951,Z1016,Z1016⟩,⟨Z1900,Z5555,Z1900,Z1900⟩,⟨(R u48 Z2462 48),(R (R Z6356 u21 21) u85 85),(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3384,(R (R (R Z7231 u21 21) u74 74) u85 85),Z3384,Z3384⟩⟩⟩,⟨⟨⟨Z328,Z3661,(R (R Z7433 u21 21) u85 85),Z328⟩,⟨(R u89 Z1340 89),Z5146,(R u89 Z1340 89),(R u89 Z1340 89)⟩,⟨(R u112 Z2065 112),Z5771,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2770,Z6604,Z2770,Z2770⟩⟩,⟨⟨Z565,Z3866,Z7617,Z565⟩,⟨(R u96 Z1559 96),Z5267,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2223,Z5870,Z2223,Z2223⟩,⟨Z3031,Z6949,Z3031,Z3031⟩⟩,⟨⟨Z745,Z4822,Z745,Z745⟩,⟨Z1765,Z5427,Z1765,Z1765⟩,⟨Z2341,(R Z6200 u74 74),Z2341,Z2341⟩,⟨Z3189,(R (R Z7112 u21 21) u85 85),Z3189,Z3189⟩⟩,⟨⟨(R Z1116 u21 21),Z5007,(R Z1116 u21 21),(R Z1116 u21 21)⟩,⟨Z1934,Z5576,Z1934,Z1934⟩,⟨(R u112 Z2482 112),Z6422,(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3428,(R (R Z7261 u74 74) u119 119),Z3428,Z3428⟩⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z45 1) 2),Z3465,Z7305,(R u2 (R u1 Z45 1) 2)⟩,⟨Z1191,Z5062,Z1191,Z1191⟩,⟨Z1969,Z5671,Z1969,Z1969⟩,⟨Z2647,(R (R Z6464 u21 21) u85 85),Z2647,Z2647⟩⟩,⟨⟨(R Z379 u4 4),Z3726,(R (R Z7507 u21 21) u85 85),(R Z379 u4 4)⟩,⟨(R u32 Z1419 32),Z5184,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R Z2135 u121 121),Z5805,(R Z2135 u121 121),(R Z2135 u121 121)⟩,⟨(R Z2813 u51 51),Z6668,(R Z2813 u51 51),(R Z2813 u51 51)⟩⟩,⟨⟨Z652,Z4172,(R (R Z7661 u21 21) u85 85),Z652⟩,⟨(R u96 Z1604 96),Z5302,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2248 48),Z6066,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3074,(R (R Z6979 u21 21) u85 85),Z3074,Z3074⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4901,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1824,Z5499,Z1824,Z1824⟩,⟨(R u112 Z2387 112),Z6272,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3249,(R Z7192 u74 74),Z3249,Z3249⟩⟩⟩,⟨⟨⟨(R Z244 u85 85),Z3533,(R (R Z7336 u21 21) u85 85),(R Z244 u85 85)⟩,⟨(R u96 Z1229 96),Z5091,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z1996,Z5706,Z1996,Z1996⟩,⟨(R Z2675 u114 114),(R (R Z6485 u21 21) u85 85),(R Z2675 u114 114),(R Z2675 u114 114)⟩⟩,⟨⟨Z472,Z3794,(R Z7557 u119 119),Z472⟩,⟨(R u96 Z1458 96),Z5221,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2164,Z5828,Z2164,Z2164⟩,⟨Z2946,Z6712,Z2946,Z2946⟩⟩,⟨⟨Z671,Z4739,(R (R Z7677 u21 21) u85 85),Z671⟩,⟨(R u96 Z1646 96),Z5339,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2285 112),(R (R Z6121 u21 21) u85 85),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3109,(R Z7039 u74 74),Z3109,Z3109⟩⟩,⟨⟨Z969,Z4926,Z969,Z969⟩,⟨(R u68 Z1860 68),Z5529,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u112 Z2429 112),Z6320,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R (R (R Z7215 u21 21) u74 74) u85 85),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩⟩,⟨⟨⟨(R Z294 u66 66),Z3639,Z7401,(R Z294 u66 66)⟩,⟨(R (R u89 (R Z1304 u81 81) 89) u121 121),Z5127,(R (R u89 (R Z1304 u81 81) 89) u121 121),(R (R u89 (R Z1304 u81 81) 89) u121 121)⟩,⟨(R u48 Z2035 48),Z5744,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2734,Z6570,Z2734,Z2734⟩⟩,⟨⟨Z541,Z3848,Z7588,Z541⟩,⟨(R u32 Z1531 32),Z5253,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2201,Z5853,Z2201,Z2201⟩,⟨(R (R Z2997 u114 114) u121 121),(R Z6914 u74 74),(R (R Z2997 u114 114) u121 121),(R (R Z2997 u114 114) u121 121)⟩⟩,⟨⟨Z721,Z4777,Z7770,Z721⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5397,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2329,(R Z6172 u74 74),Z2329,Z2329⟩,⟨(R Z3157 u121 121),(R Z7078 u119 119),(R Z3157 u121 121),(R Z3157 u121 121)⟩⟩,⟨⟨(R u68 Z1021 68),Z4971,(R u68 Z1021 68),(R u68 Z1021 68)⟩,⟨Z1907,Z5561,Z1907,Z1907⟩,⟨(R u48 Z2468 48),Z6384,(R u48 Z2468 48),(R u48 Z2468 48)⟩,⟨Z3393,(R (R (R Z7235 u21 21) u74 74) u85 85),Z3393,Z3393⟩⟩⟩,⟨⟨⟨Z335,Z3668,Z7454,Z335⟩,⟨Z1380,Z5160,Z1380,Z1380⟩,⟨(R u112 Z2073 112),Z5777,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2780,(R Z6616 u119 119),Z2780,Z2780⟩⟩,⟨⟨(R Z590 u4 4),Z3870,(R (R Z7645 u21 21) u85 85),(R Z590 u4 4)⟩,⟨Z1572,Z5277,Z1572,Z1572⟩,⟨Z2228,(R Z5887 u74 74),Z2228,Z2228⟩,⟨Z3035,(R Z6955 u119 119),Z3035,Z3035⟩⟩,⟨⟨Z749,Z4848,Z749,Z749⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z5453,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨Z2345,(R Z6216 u74 74),Z2345,Z2345⟩,⟨Z3193,(R (R Z7116 u21 21) u85 85),Z3193,Z3193⟩⟩,⟨⟨Z1134,Z5032,Z1134,Z1134⟩,⟨Z1948,Z5580,Z1948,Z1948⟩,⟨(R u112 Z2487 112),Z6432,(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3434,(R (R Z7268 u74 74) u119 119),Z3434,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨(R u68 Z187 68),Z3500,Z7313,(R u68 Z187 68)⟩,⟨(R (R Z1198 u85 85) u119 119),Z5066,(R (R Z1198 u85 85) u119 119),(R (R Z1198 u85 85) u119 119)⟩,⟨Z1974,Z5681,Z1974,Z1974⟩,⟨(R (R Z2651 u50 50) u51 51),(R (R Z6469 u21 21) u85 85),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩⟩,⟨⟨(R u68 Z386 68),Z3760,Z7522,(R u68 Z386 68)⟩,⟨(R u32 Z1430 32),Z5191,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2143,Z5811,Z2143,Z2143⟩,⟨Z2856,Z6680,Z2856,Z2856⟩⟩,⟨⟨Z657,Z4512,(R (R Z7665 u21 21) u85 85),Z657⟩,⟨(R u96 Z1608 96),Z5306,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2255 48),Z6084,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3080,Z6994,Z3080,Z3080⟩⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z4907,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨Z1845,Z5503,Z1845,Z1845⟩,⟨Z2401,Z6282,Z2401,Z2401⟩,⟨(R Z3259 u119 119),(R Z7200 u74 74),(R Z3259 u119 119),(R Z3259 u119 119)⟩⟩⟩,⟨⟨⟨Z262,Z3572,(R (R Z7340 u21 21) u85 85),Z262⟩,⟨(R u96 Z1238 96),Z5100,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2010,Z5721,Z2010,Z2010⟩,⟨(R Z2680 u114 114),(R (R Z6490 u21 21) u85 85),(R Z2680 u114 114),(R Z2680 u114 114)⟩⟩,⟨⟨(R u2 Z479 2),Z3820,(R Z7563 u119 119),(R u2 Z479 2)⟩,⟨(R u89 Z1498 89),Z5227,(R u89 Z1498 89),(R u89 Z1498 89)⟩,⟨Z2170,Z5832,Z2170,Z2170⟩,⟨Z2965,Z6891,Z2965,Z2965⟩⟩,⟨⟨Z679,Z4750,(R (R Z7681 u21 21) u85 85),Z679⟩,⟨(R u96 Z1650 96),Z5362,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨Z2305,Z6138,Z2305,Z2305⟩,⟨(R Z3130 u57 57),(R Z7044 u74 74),(R Z3130 u57 57),(R Z3130 u57 57)⟩⟩,⟨⟨(R (R Z985 u67 67) u81 81),Z4931,(R (R Z985 u67 67) u81 81),(R (R Z985 u67 67) u81 81)⟩,⟨Z1873,Z5538,Z1873,Z1873⟩,⟨(R u112 Z2433 112),(R Z6334 u119 119),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3326,(R Z7220 u74 74),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R Z299 u66 66),Z3647,(R (R Z7425 u21 21) u85 85),(R Z299 u66 66)⟩,⟨Z1324,Z5137,Z1324,Z1324⟩,⟨(R u48 Z2044 48),Z5749,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2754,Z6584,Z2754,Z2754⟩⟩,⟨⟨Z548,Z3856,Z7594,Z548⟩,⟨(R u32 Z1535 32),Z5259,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2205,Z5860,Z2205,Z2205⟩,⟨Z3006,(R (R Z6920 u21 21) u85 85),Z3006,Z3006⟩⟩,⟨⟨Z736,Z4804,Z7775,Z736⟩,⟨(R u2 Z1727 2),Z5406,(R u2 Z1727 2),(R u2 Z1727 2)⟩,⟨Z2333,(R Z6184 u74 74),Z2333,Z2333⟩,⟨Z3167,Z7088,Z3167,Z3167⟩⟩,⟨⟨(R u68 Z1027 68),Z4978,(R u68 Z1027 68),(R u68 Z1027 68)⟩,⟨Z1920,Z5565,Z1920,Z1920⟩,⟨(R u112 Z2474 112),Z6398,(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3399,(R Z7251 u74 74),Z3399,Z3399⟩⟩⟩,⟨⟨⟨Z342,Z3697,Z7476,Z342⟩,⟨(R u89 Z1389 89),Z5166,(R u89 Z1389 89),(R u89 Z1389 89)⟩,⟨Z2084,Z5782,Z2084,Z2084⟩,⟨(R Z2785 u114 114),Z6624,(R Z2785 u114 114),(R Z2785 u114 114)⟩⟩,⟨⟨Z618,Z3876,(R (R Z7649 u21 21) u85 85),Z618⟩,⟨(R u32 Z1576 32),Z5284,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2232,Z5930,Z2232,Z2232⟩,⟨Z3045,Z6961,Z3045,Z3045⟩⟩,⟨⟨Z771,Z4868,Z771,Z771⟩,⟨Z1797,Z5472,Z1797,Z1797⟩,⟨(R u48 Z2352 48),(R Z6228 u74 74),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3207,Z7135,Z3207,Z3207⟩⟩,⟨⟨Z1140,Z5041,Z1140,Z1140⟩,⟨Z1954,Z5584,Z1954,Z1954⟩,⟨(R u113 Z2516 113),Z6442,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3443,(R (R Z7274 u74 74) u119 119),Z3443,Z3443⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z32 65),Z3454,(R Z7292 u74 74),(R u65 Z32 65)⟩,⟨Z1147,Z5053,Z1147,Z1147⟩,⟨Z1959,Z5608,Z1959,Z1959⟩,⟨(R u113 Z2615 113),(R (R Z6454 u21 21) u85 85),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R Z352 u67 67),Z3707,Z7494,(R Z352 u67 67)⟩,⟨(R u89 Z1400 89),Z5173,(R u89 Z1400 89),(R u89 Z1400 89)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z5787,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨Z2797,Z6644,Z2797,Z2797⟩⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z3881,(R (R Z7654 u21 21) u85 85),(R (R Z640 u5 5) u9 9)⟩,⟨(R u32 Z1581 32),Z5289,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2237,Z6044,Z2237,Z2237⟩,⟨(R Z3051 u121 121),(R (R Z6972 u21 21) u85 85),(R Z3051 u121 121),(R Z3051 u121 121)⟩⟩,⟨⟨Z777,Z4879,Z777,Z777⟩,⟨(R Z1814 u67 67),Z5480,(R Z1814 u67 67),(R Z1814 u67 67)⟩,⟨(R u48 Z2364 48),Z6244,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3223,(R Z7178 u74 74),Z3223,Z3223⟩⟩⟩,⟨⟨⟨(R u68 (R Z193 u66 66) 68),Z3509,Z7323,(R u68 (R Z193 u66 66) 68)⟩,⟨(R u32 Z1209 32),Z5071,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z1988,Z5692,Z1988,Z1988⟩,⟨Z2662,(R (R Z6476 u21 21) u85 85),Z2662,Z2662⟩⟩,⟨⟨(R u89 (R u65 Z446 65) 89),Z3765,Z7529,(R u89 (R u65 Z446 65) 89)⟩,⟨(R u96 Z1445 96),Z5202,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2153,Z5817,Z2153,Z2153⟩,⟨Z2879,(R Z6692 u119 119),Z2879,Z2879⟩⟩,⟨⟨Z664,Z4716,(R (R Z7670 u21 21) u85 85),Z664⟩,⟨(R u32 Z1633 32),Z5312,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u112 Z2269 112),(R Z6104 u74 74),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3100,(R Z7012 u119 119),Z3100,Z3100⟩⟩,⟨⟨(R (R (R Z934 u66 66) u81 81) u114 114),Z4915,(R (R (R Z934 u66 66) u81 81) u114 114),(R (R (R Z934 u66 66) u81 81) u114 114)⟩,⟨Z1852,Z5508,Z1852,Z1852⟩,⟨(R u48 Z2406 48),Z6296,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z7206 u74 74),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩⟩,⟨⟨⟨Z281,Z3615,Z7371,Z281⟩,⟨(R u96 Z1247 96),Z5108,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R Z2024 u119 119),Z5730,(R Z2024 u119 119),(R Z2024 u119 119)⟩,⟨(R u49 Z2692 49),Z6548,(R u49 Z2692 49),(R u49 Z2692 49)⟩⟩,⟨⟨Z522,Z3828,(R (R Z7571 u21 21) u85 85),Z522⟩,⟨Z1508,Z5234,Z1508,Z1508⟩,⟨(R Z2185 u74 74),Z5838,(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨Z2984,(R (R (R Z6905 u21 21) u74 74) u85 85),Z2984,Z2984⟩⟩,⟨⟨Z695,Z4760,(R (R Z7686 u21 21) u85 85),Z695⟩,⟨(R u96 Z1655 96),Z5386,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨Z2312,(R Z6154 u119 119),Z2312,Z2312⟩,⟨Z3147,(R Z7052 u74 74),Z3147,Z3147⟩⟩,⟨⟨Z998,Z4940,Z998,Z998⟩,⟨(R (R Z1896 u5 5) u33 33),Z5547,(R (R Z1896 u5 5) u33 33),(R (R Z1896 u5 5) u33 33)⟩,⟨(R u48 Z2456 48),Z6352,(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3337,(R (R (R Z7228 u21 21) u74 74) u85 85),Z3337,Z3337⟩⟩⟩,⟨⟨⟨Z320,Z3656,(R (R (R Z7430 u21 21) u85 85) u119 119),Z320⟩,⟨(R u89 Z1335 89),Z5143,(R u89 Z1335 89),(R u89 Z1335 89)⟩,⟨(R u112 Z2058 112),Z5760,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2763,Z6598,Z2763,Z2763⟩⟩,⟨⟨(R Z562 u67 67),Z3862,(R Z7614 u119 119),(R Z562 u67 67)⟩,⟨(R u96 Z1556 96),Z5264,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2217,Z5865,Z2217,Z2217⟩,⟨(R (R Z3023 u51 51) u57 57),(R (R Z6934 u21 21) u85 85),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨Z741,Z4819,(R Z7845 u119 119),Z741⟩,⟨(R (R Z1761 u66 66) u114 114),Z5416,(R (R Z1761 u66 66) u114 114),(R (R Z1761 u66 66) u114 114)⟩,⟨Z2338,(R Z6194 u74 74),Z2338,Z2338⟩,⟨Z3181,(R (R Z7109 u21 21) u85 85),Z3181,Z3181⟩⟩,⟨⟨Z1037,Z4998,Z1037,Z1037⟩,⟨Z1930,Z5573,Z1930,Z1930⟩,⟨(R u112 Z2479 112),Z6412,(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3422,(R Z7256 u74 74),Z3422,Z3422⟩⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z42 1) 2),Z3460,Z7299,(R u2 (R u1 Z42 1) 2)⟩,⟨Z1168,Z5059,Z1168,Z1168⟩,⟨Z1966,Z5649,Z1966,Z1966⟩,⟨Z2628,(R (R Z6460 u21 21) u85 85),Z2628,Z2628⟩⟩,⟨⟨(R Z375 u4 4),Z3715,(R (R Z7504 u21 21) u85 85),(R Z375 u4 4)⟩,⟨Z1406,Z5181,Z1406,Z1406⟩,⟨(R Z2130 u121 121),Z5795,(R Z2130 u121 121),(R Z2130 u121 121)⟩,⟨Z2807,Z6656,Z2807,Z2807⟩⟩,⟨⟨Z647,Z3886,(R (R Z7658 u21 21) u85 85),Z647⟩,⟨(R u96 Z1601 96),Z5297,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z2241,(R (R Z6056 u21 21) u85 85),Z2241,Z2241⟩,⟨Z3067,(R (R Z6976 u21 21) u85 85),Z3067,Z3067⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4893,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1819,Z5493,Z1819,Z1819⟩,⟨(R u112 Z2378 112),Z6262,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3234,(R Z7188 u74 74),Z3234,Z3234⟩⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3515,(R (R Z7333 u21 21) u85 85),(R u65 Z231 65)⟩,⟨(R u32 Z1218 32),Z5082,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z1992,Z5701,Z1992,Z1992⟩,⟨Z2672,(R (R Z6481 u21 21) u85 85),Z2672,Z2672⟩⟩,⟨⟨(R u89 (R u65 Z452 65) 89),Z3773,Z7547,(R u89 (R u65 Z452 65) 89)⟩,⟨(R u96 Z1452 96),Z5213,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2158,Z5825,Z2158,Z2158⟩,⟨(R Z2890 u119 119),Z6704,(R Z2890 u119 119),(R Z2890 u119 119)⟩⟩,⟨⟨Z668,Z4733,(R (R (R Z7674 u21 21) u85 85) u119 119),Z668⟩,⟨(R u96 Z1643 96),Z5334,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2279 112),Z6114,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3105,Z7030,Z3105,Z3105⟩⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z4920,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨(R u68 Z1857 68),Z5524,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u48 Z2410 48),(R (R Z6304 u21 21) u85 85),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R (R Z7211 u74 74) u119 119),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩⟩,⟨⟨⟨Z288,Z3619,Z7376,Z288⟩,⟨(R u89 Z1286 89),Z5114,(R u89 Z1286 89),(R u89 Z1286 89)⟩,⟨(R Z2028 u119 119),Z5738,(R Z2028 u119 119),(R Z2028 u119 119)⟩,⟨(R u113 Z2713 113),Z6560,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z3832,(R (R Z7575 u21 21) u85 85),(R (R Z536 u3 3) u9 9)⟩,⟨(R u32 Z1521 32),Z5248,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2189,Z5846,Z2189,Z2189⟩,⟨(R (R Z2993 u114 114) u121 121),(R Z6911 u74 74),(R (R Z2993 u114 114) u121 121),(R (R Z2993 u114 114) u121 121)⟩⟩,⟨⟨(R Z718 u74 74),Z4769,(R Z7764 u119 119),(R Z718 u74 74)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5393,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2326,Z6162,Z2326,Z2326⟩,⟨(R Z3154 u121 121),(R (R Z7070 u21 21) u85 85),(R Z3154 u121 121),(R Z3154 u121 121)⟩⟩,⟨⟨Z1017,Z4960,Z1017,Z1017⟩,⟨Z1901,Z5558,Z1901,Z1901⟩,⟨(R u48 Z2465 48),Z6362,(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3385,(R (R (R Z7232 u21 21) u74 74) u85 85),Z3385,Z3385⟩⟩⟩,⟨⟨⟨Z329,Z3663,Z7447,Z329⟩,⟨(R u89 Z1342 89),Z5147,(R u89 Z1342 89),(R u89 Z1342 89)⟩,⟨(R u112 Z2067 112),Z5774,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2774,Z6608,Z2774,Z2774⟩⟩,⟨⟨Z569,Z3867,Z7632,Z569⟩,⟨(R u96 Z1560 96),Z5269,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2224,Z5871,Z2224,Z2224⟩,⟨Z3032,Z6951,Z3032,Z3032⟩⟩,⟨⟨Z746,Z4825,Z746,Z746⟩,⟨Z1770,Z5429,Z1770,Z1770⟩,⟨Z2342,(R Z6202 u74 74),Z2342,Z2342⟩,⟨Z3190,(R (R Z7113 u21 21) u85 85),Z3190,Z3190⟩⟩,⟨⟨(R Z1119 u21 21),Z5015,(R Z1119 u21 21),(R Z1119 u21 21)⟩,⟨Z1937,Z5577,Z1937,Z1937⟩,⟨(R u112 Z2483 112),Z6424,(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3430,(R Z7265 u74 74),Z3430,Z3430⟩⟩⟩⟩,⟨⟨⟨⟨(R u68 Z184 68),Z3467,Z7306,(R u68 Z184 68)⟩,⟨(R Z1195 u85 85),Z5063,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z1970,Z5678,Z1970,Z1970⟩,⟨Z2648,(R (R Z6465 u21 21) u85 85),Z2648,Z2648⟩⟩,⟨⟨(R u68 Z380 68),Z3756,(R (R (R Z7508 u21 21) u85 85) u119 119),(R u68 Z380 68)⟩,⟨(R u32 Z1420 32),Z5185,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2136,Z5807,Z2136,Z2136⟩,⟨Z2840,Z6670,Z2840,Z2840⟩⟩,⟨⟨Z653,Z4212,(R (R Z7662 u21 21) u85 85),Z653⟩,⟨(R u96 Z1605 96),Z5303,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2249 48),Z6074,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3075,(R (R Z6980 u21 21) u85 85),Z3075,Z3075⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4902,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1826,Z5500,Z1826,Z1826⟩,⟨(R u112 Z2388 112),Z6274,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3250,(R Z7196 u74 74),Z3250,Z3250⟩⟩⟩,⟨⟨⟨Z247,Z3536,(R (R Z7337 u21 21) u85 85),Z247⟩,⟨(R u96 Z1232 96),Z5093,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z1997,Z5707,Z1997,Z1997⟩,⟨(R Z2676 u114 114),(R (R Z6486 u21 21) u85 85),(R Z2676 u114 114),(R Z2676 u114 114)⟩⟩,⟨⟨(R u2 Z473 2),Z3799,Z7559,(R u2 Z473 2)⟩,⟨Z1466,Z5223,Z1466,Z1466⟩,⟨Z2165,Z5829,Z2165,Z2165⟩,⟨Z2958,(R Z6884 u74 74),Z2958,Z2958⟩⟩,⟨⟨Z676,Z4743,(R (R (R Z7678 u21 21) u85 85) u119 119),Z676⟩,⟨(R u96 Z1647 96),Z5356,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2286 112),(R (R Z6122 u21 21) u85 85),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3115,(R Z7040 u74 74),Z3115,Z3115⟩⟩,⟨⟨Z971,Z4927,Z971,Z971⟩,⟨(R u68 Z1863 68),Z5531,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u112 Z2430 112),Z6324,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3320,(R Z7217 u74 74),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R Z295 u66 66),Z3642,(R (R Z7411 u21 21) u85 85),(R Z295 u66 66)⟩,⟨(R (R u89 (R Z1305 u81 81) 89) u121 121),Z5132,(R (R u89 (R Z1305 u81 81) 89) u121 121),(R (R u89 (R Z1305 u81 81) 89) u121 121)⟩,⟨(R u48 Z2038 48),Z5745,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2748,Z6572,Z2748,Z2748⟩⟩,⟨⟨Z542,Z3852,Z7589,Z542⟩,⟨(R u32 Z1532 32),Z5256,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2202,Z5857,Z2202,Z2202⟩,⟨(R Z2998 u114 114),(R Z6915 u74 74),(R Z2998 u114 114),(R Z2998 u114 114)⟩⟩,⟨⟨(R Z723 u74 74),Z4779,(R Z7772 u119 119),(R Z723 u74 74)⟩,⟨Z1712,Z5402,Z1712,Z1712⟩,⟨Z2330,(R Z6174 u74 74),Z2330,Z2330⟩,⟨Z3158,(R (R Z7083 u21 21) u85 85),Z3158,Z3158⟩⟩,⟨⟨Z1022,Z4972,Z1022,Z1022⟩,⟨Z1912,Z5562,Z1912,Z1912⟩,⟨(R u48 Z2471 48),(R Z6388 u119 119),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3394,(R (R (R Z7236 u21 21) u74 74) u85 85),Z3394,Z3394⟩⟩⟩,⟨⟨⟨Z336,Z3672,Z7455,Z336⟩,⟨(R Z1381 u25 25),Z5161,(R Z1381 u25 25),(R Z1381 u25 25)⟩,⟨(R u112 Z2074 112),Z5778,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R Z2781 u114 114),Z6618,(R Z2781 u114 114),(R Z2781 u114 114)⟩⟩,⟨⟨(R Z591 u4 4),Z3873,(R (R Z7646 u21 21) u85 85),(R Z591 u4 4)⟩,⟨(R u32 Z1573 32),Z5280,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2229,(R (R Z5906 u21 21) u85 85),Z2229,Z2229⟩,⟨Z3042,Z6957,Z3042,Z3042⟩⟩,⟨⟨Z761,Z4854,Z761,Z761⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z5455,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u48 Z2349 48),(R (R Z6218 u74 74) u119 119),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3202,(R (R Z7117 u21 21) u85 85),Z3202,Z3202⟩⟩,⟨⟨Z1137,Z5034,Z1137,Z1137⟩,⟨Z1950,Z5581,Z1950,Z1950⟩,⟨(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),(R Z6436 u119 119),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57)⟩,⟨Z3436,(R Z7269 u74 74),Z3436,Z3436⟩⟩⟩⟩,⟨⟨⟨⟨(R u68 (R (R Z188 u66 66) u67 67) 68),Z3501,(R Z7316 u119 119),(R u68 (R (R Z188 u66 66) u67 67) 68)⟩,⟨(R Z1199 u119 119),Z5067,(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨Z1976,Z5684,Z1976,Z1976⟩,⟨(R (R Z2652 u50 50) u51 51),(R (R Z6470 u21 21) u85 85),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩⟩,⟨⟨(R u68 Z391 68),Z3761,Z7523,(R u68 Z391 68)⟩,⟨(R u32 Z1431 32),Z5192,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2144,Z5812,Z2144,Z2144⟩,⟨Z2864,Z6684,Z2864,Z2864⟩⟩,⟨⟨Z658,Z4536,(R (R Z7666 u21 21) u85 85),Z658⟩,⟨Z1624,Z5307,Z1624,Z1624⟩,⟨(R u48 Z2259 48),(R Z6088 u119 119),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3081,Z6996,Z3081,Z3081⟩⟩,⟨⟨Z920,Z4909,Z920,Z920⟩,⟨Z1846,Z5504,Z1846,Z1846⟩,⟨(R u48 Z2402 48),Z6284,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3260,(R Z7201 u74 74),Z3260,Z3260⟩⟩⟩,⟨⟨⟨Z263,Z3575,(R (R Z7341 u21 21) u85 85),Z263⟩,⟨(R u96 Z1241 96),Z5101,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2014,Z5723,Z2014,Z2014⟩,⟨Z2681,(R (R Z6492 u21 21) u85 85),Z2681,Z2681⟩⟩,⟨⟨(R Z482 u9 9),Z3821,Z7564,(R Z482 u9 9)⟩,⟨(R u89 Z1499 89),Z5228,(R u89 Z1499 89),(R u89 Z1499 89)⟩,⟨Z2176,Z5833,Z2176,Z2176⟩,⟨(R (R Z2967 u50 50) u57 57),Z6895,(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩⟩,⟨⟨Z680,Z4751,(R (R (R Z7682 u21 21) u85 85) u119 119),Z680⟩,⟨(R u96 Z1651 96),Z5368,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨Z2306,Z6140,Z2306,Z2306⟩,⟨(R Z3131 u57 57),(R Z7045 u74 74),(R Z3131 u57 57),(R Z3131 u57 57)⟩⟩,⟨⟨(R (R Z986 u67 67) u81 81),Z4932,(R (R Z986 u67 67) u81 81),(R (R Z986 u67 67) u81 81)⟩,⟨Z1879,Z5540,Z1879,Z1879⟩,⟨(R u112 Z2434 112),(R Z6336 u119 119),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3328,(R (R Z7223 u74 74) u119 119),Z3328,Z3328⟩⟩⟩,⟨⟨⟨Z300,Z3649,(R (R Z7426 u21 21) u85 85),Z300⟩,⟨Z1327,Z5138,Z1327,Z1327⟩,⟨(R u48 Z2045 48),Z5752,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R Z2755 u50 50),(R Z6586 u119 119),(R Z2755 u50 50),(R Z2755 u50 50)⟩⟩,⟨⟨Z551,Z3858,Z7596,Z551⟩,⟨(R u96 Z1546 96),Z5260,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2206,Z5861,Z2206,Z2206⟩,⟨Z3009,Z6922,Z3009,Z3009⟩⟩,⟨⟨Z737,Z4805,Z7781,Z737⟩,⟨(R u2 Z1730 2),Z5407,(R u2 Z1730 2),(R u2 Z1730 2)⟩,⟨Z2334,(R (R (R Z6185 u21 21) u74 74) u85 85),Z2334,Z2334⟩,⟨Z3175,(R Z7091 u119 119),Z3175,Z3175⟩⟩,⟨⟨Z1028,Z4992,Z1028,Z1028⟩,⟨Z1922,Z5566,Z1922,Z1922⟩,⟨(R u112 Z2475 112),Z6400,(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3412,(R Z7252 u74 74),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R Z347 u67 67),Z3699,(R (R Z7489 u21 21) u85 85),(R Z347 u67 67)⟩,⟨(R u89 Z1390 89),Z5167,(R u89 Z1390 89),(R u89 Z1390 89)⟩,⟨(R (R Z2104 u33 33) u57 57),Z5783,(R (R Z2104 u33 33) u57 57),(R (R Z2104 u33 33) u57 57)⟩,⟨(R Z2786 u114 114),Z6628,(R Z2786 u114 114),(R Z2786 u114 114)⟩⟩,⟨⟨Z621,Z3877,(R (R Z7650 u21 21) u85 85),Z621⟩,⟨(R u32 Z1577 32),Z5285,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2233,Z5943,Z2233,Z2233⟩,⟨(R Z3046 u121 121),Z6962,(R Z3046 u121 121),(R Z3046 u121 121)⟩⟩,⟨⟨Z772,Z4875,Z772,Z772⟩,⟨Z1799,Z5473,Z1799,Z1799⟩,⟨(R u48 Z2360 48),(R Z6230 u74 74),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3208,(R Z7173 u74 74),Z3208,Z3208⟩⟩,⟨⟨Z1141,Z5043,Z1141,Z1141⟩,⟨Z1955,Z5585,Z1955,Z1955⟩,⟨(R (R (R u113 (R Z2521 u81 81) 113) u114 114) u121 121),Z6444,(R (R (R u113 (R Z2521 u81 81) 113) u114 114) u121 121),(R (R (R u113 (R Z2521 u81 81) 113) u114 114) u121 121)⟩,⟨Z3445,(R Z7277 u74 74),Z3445,Z3445⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u81 81),Z3455,Z7293,(R (R (R (R u65 Z34 65) u66 66) u67 67) u81 81)⟩,⟨Z1148,Z5056,Z1148,Z1148⟩,⟨Z1960,Z5624,Z1960,Z1960⟩,⟨(R u113 Z2616 113),(R (R Z6456 u21 21) u85 85),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z353,Z3708,Z7500,Z353⟩,⟨(R u89 Z1401 89),Z5177,(R u89 Z1401 89),(R u89 Z1401 89)⟩,⟨Z2110,Z5788,Z2110,Z2110⟩,⟨Z2801,Z6646,Z2801,Z2801⟩⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z3882,(R (R Z7655 u21 21) u85 85),(R (R Z643 u5 5) u9 9)⟩,⟨(R u32 Z1582 32),Z5291,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2238,Z6052,Z2238,Z2238⟩,⟨Z3052,(R (R Z6973 u21 21) u85 85),Z3052,Z3052⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4882,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R Z1815 u67 67),Z5484,(R Z1815 u67 67),(R Z1815 u67 67)⟩,⟨(R u112 Z2375 112),(R (R Z6245 u21 21) u85 85),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3224,(R (R Z7184 u74 74) u119 119),Z3224,Z3224⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3510,Z7325,(R u65 Z221 65)⟩,⟨(R u32 Z1210 32),Z5072,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z1989,Z5694,Z1989,Z1989⟩,⟨Z2663,(R (R (R Z6477 u21 21) u85 85) u119 119),Z2663,Z2663⟩⟩,⟨⟨(R u65 Z447 65),Z3767,Z7530,(R u65 Z447 65)⟩,⟨(R u96 Z1446 96),Z5203,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2154,Z5819,Z2154,Z2154⟩,⟨Z2882,(R Z6694 u119 119),Z2882,Z2882⟩⟩,⟨⟨Z665,Z4720,(R (R Z7671 u21 21) u85 85),Z665⟩,⟨(R u32 Z1636 32),Z5323,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 Z2273 112),Z6106,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3101,Z7014,Z3101,Z3101⟩⟩,⟨⟨Z936,Z4916,Z936,Z936⟩,⟨(R u68 Z1853 68),Z5513,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u48 Z2407 48),Z6300,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z7207 u74 74),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩⟩,⟨⟨⟨Z282,Z3616,(R Z7373 u119 119),Z282⟩,⟨Z1250,Z5109,Z1250,Z1250⟩,⟨Z2025,Z5731,Z2025,Z2025⟩,⟨(R u49 Z2693 49),Z6552,(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨Z531,Z3829,(R (R Z7572 u21 21) u85 85),Z531⟩,⟨(R u89 Z1511 89),Z5236,(R u89 Z1511 89),(R u89 Z1511 89)⟩,⟨(R Z2186 u74 74),Z5840,(R Z2186 u74 74),(R Z2186 u74 74)⟩,⟨Z2985,(R Z6908 u74 74),Z2985,Z2985⟩⟩,⟨⟨Z697,Z4761,(R (R Z7687 u21 21) u85 85),Z697⟩,⟨(R u96 Z1656 96),Z5389,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨Z2313,(R Z6156 u119 119),Z2313,Z2313⟩,⟨Z3151,(R (R Z7056 u21 21) u85 85),Z3151,Z3151⟩⟩,⟨⟨(R Z1014 u4 4),Z4946,(R Z1014 u4 4),(R Z1014 u4 4)⟩,⟨(R (R Z1897 u5 5) u33 33),Z5550,(R (R Z1897 u5 5) u33 33),(R (R Z1897 u5 5) u33 33)⟩,⟨(R u48 Z2457 48),(R (R Z6353 u21 21) u85 85),(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3339,(R (R (R Z7229 u21 21) u74 74) u85 85),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R (R Z322 u3 3) u5 5),Z3658,(R (R Z7431 u21 21) u85 85),(R (R Z322 u3 3) u5 5)⟩,⟨(R u89 Z1337 89),Z5144,(R u89 Z1337 89),(R u89 Z1337 89)⟩,⟨(R u112 Z2061 112),Z5764,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2764,Z6600,Z2764,Z2764⟩⟩,⟨⟨(R Z563 u67 67),Z3863,Z7615,(R Z563 u67 67)⟩,⟨(R u96 Z1557 96),Z5265,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2218,Z5868,Z2218,Z2218⟩,⟨(R (R Z3025 u51 51) u57 57),Z6946,(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨Z742,Z4820,(R Z7851 u119 119),Z742⟩,⟨(R (R Z1762 u66 66) u114 114),Z5417,(R (R Z1762 u66 66) u114 114),(R (R Z1762 u66 66) u114 114)⟩,⟨Z2339,(R Z6196 u74 74),Z2339,Z2339⟩,⟨Z3182,(R (R Z7110 u21 21) u85 85),Z3182,Z3182⟩⟩,⟨⟨Z1095,Z5000,Z1095,Z1095⟩,⟨Z1931,Z5574,Z1931,Z1931⟩,⟨(R u112 Z2480 112),Z6416,(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3424,(R Z7257 u74 74),Z3424,Z3424⟩⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z43 1) 2),Z3462,Z7301,(R u2 (R u1 Z43 1) 2)⟩,⟨Z1173,Z5060,Z1173,Z1173⟩,⟨Z1967,Z5652,Z1967,Z1967⟩,⟨Z2645,(R (R Z6461 u21 21) u85 85),Z2645,Z2645⟩⟩,⟨⟨Z377,Z3716,(R (R Z7505 u21 21) u85 85),Z377⟩,⟨Z1411,Z5182,Z1411,Z1411⟩,⟨(R Z2133 u121 121),Z5801,(R Z2133 u121 121),(R Z2133 u121 121)⟩,⟨(R Z2808 u51 51),(R Z6660 u119 119),(R Z2808 u51 51),(R Z2808 u51 51)⟩⟩,⟨⟨Z650,Z4124,(R (R Z7659 u21 21) u85 85),Z650⟩,⟨(R u96 Z1602 96),Z5298,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨Z2242,Z6062,Z2242,Z2242⟩,⟨Z3068,(R (R Z6977 u21 21) u85 85),Z3068,Z3068⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4898,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1820,Z5497,Z1820,Z1820⟩,⟨(R u112 Z2385 112),Z6268,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3235,(R Z7189 u74 74),Z3235,Z3235⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3528,(R (R Z7334 u21 21) u85 85),(R u65 Z233 65)⟩,⟨(R u32 Z1219 32),Z5083,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z1993,Z5702,Z1993,Z1993⟩,⟨Z2673,(R (R Z6482 u21 21) u85 85),Z2673,Z2673⟩⟩,⟨⟨(R u2 Z470 2),Z3774,(R Z7548 u119 119),(R u2 Z470 2)⟩,⟨(R u96 Z1456 96),Z5217,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2159,Z5826,Z2159,Z2159⟩,⟨(R Z2891 u119 119),Z6708,(R Z2891 u119 119),(R Z2891 u119 119)⟩⟩,⟨⟨Z669,Z4734,(R (R Z7675 u21 21) u85 85),Z669⟩,⟨(R u96 Z1644 96),Z5337,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2280 112),Z6116,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3107,(R Z7037 u74 74),Z3107,Z3107⟩⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z4921,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z1858,Z5525,Z1858,Z1858⟩,⟨(R u48 Z2411 48),Z6312,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R Z7213 u74 74),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩⟩,⟨⟨⟨Z289,Z3620,(R Z7394 u119 119),Z289⟩,⟨(R u89 Z1292 89),Z5116,(R u89 Z1292 89),(R u89 Z1292 89)⟩,⟨(R Z2029 u119 119),Z5739,(R Z2029 u119 119),(R Z2029 u119 119)⟩,⟨(R u113 Z2724 113),Z6564,(R u113 Z2724 113),(R u113 Z2724 113)⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z3842,(R (R Z7576 u21 21) u85 85),(R (R Z538 u3 3) u9 9)⟩,⟨(R u32 Z1522 32),Z5250,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2193,Z5849,Z2193,Z2193⟩,⟨(R (R Z2994 u114 114) u121 121),(R Z6912 u74 74),(R (R Z2994 u114 114) u121 121),(R (R Z2994 u114 114) u121 121)⟩⟩,⟨⟨(R Z719 u74 74),Z4773,(R Z7765 u119 119),(R Z719 u74 74)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5395,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2327,Z6164,Z2327,Z2327⟩,⟨Z3155,Z7073,Z3155,Z3155⟩⟩,⟨⟨(R u68 Z1018 68),Z4962,(R u68 Z1018 68),(R u68 Z1018 68)⟩,⟨Z1905,Z5559,Z1905,Z1905⟩,⟨(R u48 Z2466 48),Z6368,(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3388,(R (R (R Z7233 u21 21) u74 74) u85 85),Z3388,Z3388⟩⟩⟩,⟨⟨⟨Z330,Z3665,(R Z7449 u119 119),Z330⟩,⟨(R Z1359 u74 74),Z5152,(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨(R u112 Z2070 112),Z5775,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2775,Z6612,Z2775,Z2775⟩⟩,⟨⟨(R Z586 u4 4),Z3868,(R (R Z7643 u21 21) u85 85),(R Z586 u4 4)⟩,⟨(R u96 Z1561 96),Z5272,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2226,Z5872,Z2226,Z2226⟩,⟨Z3033,Z6952,Z3033,Z3033⟩⟩,⟨⟨Z747,Z4842,Z747,Z747⟩,⟨(R (R Z1786 u33 33) u51 51),Z5430,(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨Z2343,(R Z6208 u74 74),Z2343,Z2343⟩,⟨Z3191,(R (R (R Z7114 u21 21) u85 85) u119 119),Z3191,Z3191⟩⟩,⟨⟨Z1121,Z5028,Z1121,Z1121⟩,⟨Z1943,Z5578,Z1943,Z1943⟩,⟨(R u112 Z2484 112),Z6426,(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3432,(R Z7266 u74 74),Z3432,Z3432⟩⟩⟩⟩,⟨⟨⟨⟨(R u68 Z185 68),Z3488,(R (R Z7308 u21 21) u85 85),(R u68 Z185 68)⟩,⟨(R (R Z1196 u85 85) u119 119),Z5064,(R (R Z1196 u85 85) u119 119),(R (R Z1196 u85 85) u119 119)⟩,⟨Z1971,Z5679,Z1971,Z1971⟩,⟨(R (R Z2649 u50 50) u51 51),(R (R Z6466 u21 21) u85 85),(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩⟩,⟨⟨Z382,Z3758,(R (R Z7510 u21 21) u85 85),Z382⟩,⟨(R u32 Z1425 32),Z5186,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2138,Z5809,Z2138,Z2138⟩,⟨Z2841,Z6672,Z2841,Z2841⟩⟩,⟨⟨Z654,Z4236,(R (R (R Z7663 u21 21) u85 85) u119 119),Z654⟩,⟨(R u96 Z1606 96),Z5304,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2253 48),Z6076,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3077,(R (R Z6981 u21 21) u85 85),Z3077,Z3077⟩⟩,⟨⟨Z883,Z4903,Z883,Z883⟩,⟨(R Z1843 u4 4),Z5501,(R Z1843 u4 4),(R Z1843 u4 4)⟩,⟨(R u112 Z2389 112),(R Z6278 u119 119),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3253,(R (R Z7198 u74 74) u119 119),Z3253,Z3253⟩⟩⟩,⟨⟨⟨(R u2 Z259 2),Z3543,(R (R Z7338 u21 21) u85 85),(R u2 Z259 2)⟩,⟨(R u96 Z1235 96),Z5096,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2004,Z5712,Z2004,Z2004⟩,⟨(R Z2677 u114 114),(R (R Z6488 u21 21) u85 85),(R Z2677 u114 114),(R Z2677 u114 114)⟩⟩,⟨⟨Z475,Z3810,Z7560,Z475⟩,⟨Z1476,Z5224,Z1476,Z1476⟩,⟨Z2167,Z5830,Z2167,Z2167⟩,⟨Z2959,Z6887,Z2959,Z2959⟩⟩,⟨⟨Z677,Z4744,(R (R Z7679 u21 21) u85 85),Z677⟩,⟨(R u96 Z1648 96),Z5357,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2287 112),(R (R Z6124 u21 21) u85 85),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3121,(R (R (R Z7041 u21 21) u74 74) u85 85),Z3121,Z3121⟩⟩,⟨⟨Z980,Z4929,Z980,Z980⟩,⟨Z1865,Z5534,Z1865,Z1865⟩,⟨(R u112 Z2431 112),Z6328,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3322,(R Z7218 u74 74),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R Z296 u66 66),Z3644,Z7413,(R Z296 u66 66)⟩,⟨(R (R u89 (R Z1306 u81 81) 89) u121 121),Z5133,(R (R u89 (R Z1306 u81 81) 89) u121 121),(R (R u89 (R Z1306 u81 81) 89) u121 121)⟩,⟨(R u48 Z2039 48),Z5746,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2749,Z6580,Z2749,Z2749⟩⟩,⟨⟨Z544,Z3854,Z7590,Z544⟩,⟨(R u32 Z1533 32),Z5257,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2203,Z5858,Z2203,Z2203⟩,⟨Z2999,(R Z6916 u74 74),Z2999,Z2999⟩⟩,⟨⟨Z724,Z4783,Z7773,Z724⟩,⟨Z1723,Z5404,Z1723,Z1723⟩,⟨Z2331,(R Z6176 u74 74),Z2331,Z2331⟩,⟨Z3163,Z7085,Z3163,Z3163⟩⟩,⟨⟨(R u68 Z1023 68),Z4973,(R u68 Z1023 68),(R u68 Z1023 68)⟩,⟨Z1918,Z5563,Z1918,Z1918⟩,⟨(R u112 Z2472 112),Z6392,(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3395,(R (R (R Z7237 u21 21) u74 74) u85 85),Z3395,Z3395⟩⟩⟩,⟨⟨⟨Z340,Z3675,Z7459,Z340⟩,⟨Z1385,Z5163,Z1385,Z1385⟩,⟨(R u112 Z2076 112),Z5780,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R Z2782 u114 114),Z6620,(R Z2782 u114 114),(R Z2782 u114 114)⟩⟩,⟨⟨(R u68 Z600 68),Z3874,(R (R Z7647 u21 21) u85 85),(R u68 Z600 68)⟩,⟨(R u32 Z1574 32),Z5281,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2230,Z5914,Z2230,Z2230⟩,⟨Z3043,Z6958,Z3043,Z3043⟩⟩,⟨⟨Z768,Z4860,Z768,Z768⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z5459,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u48 Z2350 48),(R (R Z6220 u74 74) u119 119),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3205,Z7128,Z3205,Z3205⟩⟩,⟨⟨Z1138,Z5035,Z1138,Z1138⟩,⟨Z1951,Z5582,Z1951,Z1951⟩,⟨(R u113 Z2511 113),Z6438,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3437,(R Z7270 u74 74),Z3437,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨(R u68 (R (R Z189 u66 66) u67 67) 68),Z3503,Z7318,(R u68 (R (R Z189 u66 66) u67 67) 68)⟩,⟨(R (R Z1200 u85 85) u119 119),Z5068,(R (R Z1200 u85 85) u119 119),(R (R Z1200 u85 85) u119 119)⟩,⟨Z1977,Z5685,Z1977,Z1977⟩,⟨Z2659,(R (R Z6472 u21 21) u85 85),Z2659,Z2659⟩⟩,⟨⟨(R u68 Z392 68),Z3762,Z7524,(R u68 Z392 68)⟩,⟨(R u32 Z1432 32),Z5196,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2145,Z5813,Z2145,Z2145⟩,⟨Z2865,Z6686,Z2865,Z2865⟩⟩,⟨⟨Z659,Z4620,(R (R Z7667 u21 21) u85 85),Z659⟩,⟨(R u32 Z1628 32),Z5308,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2260 48),Z6092,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3086,Z6999,Z3086,Z3086⟩⟩,⟨⟨(R (R Z931 u81 81) u114 114),Z4910,(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,⟨Z1847,Z5505,Z1847,Z1847⟩,⟨(R u48 Z2403 48),Z6288,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨(R Z3261 u119 119),(R Z7202 u74 74),(R Z3261 u119 119),(R Z3261 u119 119)⟩⟩⟩,⟨⟨⟨Z267,Z3579,(R (R Z7342 u21 21) u85 85),Z267⟩,⟨(R u96 Z1242 96),Z5104,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2016,Z5724,Z2016,Z2016⟩,⟨(R u49 Z2682 49),Z6536,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z512,Z3823,(R (R Z7568 u21 21) u85 85),Z512⟩,⟨Z1502,Z5229,Z1502,Z1502⟩,⟨Z2179,Z5834,Z2179,Z2179⟩,⟨(R (R Z2968 u50 50) u57 57),Z6899,(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩⟩,⟨⟨Z689,Z4754,(R (R (R Z7683 u21 21) u85 85) u119 119),Z689⟩,⟨(R u96 Z1652 96),Z5373,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨Z2308,Z6142,Z2308,Z2308⟩,⟨Z3133,(R Z7047 u74 74),Z3133,Z3133⟩⟩,⟨⟨(R (R Z988 u67 67) u81 81),Z4933,(R (R Z988 u67 67) u81 81),(R (R Z988 u67 67) u81 81)⟩,⟨(R Z1892 u33 33),Z5541,(R Z1892 u33 33),(R Z1892 u33 33)⟩,⟨(R u112 Z2435 112),Z6340,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3331,(R Z7224 u74 74),Z3331,Z3331⟩⟩⟩,⟨⟨⟨Z308,Z3651,(R (R Z7427 u21 21) u85 85),Z308⟩,⟨(R Z1329 u25 25),Z5139,(R Z1329 u25 25),(R Z1329 u25 25)⟩,⟨(R u48 Z2047 48),Z5757,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R Z2756 u50 50),(R Z6588 u119 119),(R Z2756 u50 50),(R Z2756 u50 50)⟩⟩,⟨⟨Z557,Z3859,Z7598,Z557⟩,⟨(R u96 Z1547 96),Z5261,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2208,Z5862,Z2208,Z2208⟩,⟨Z3018,Z6926,Z3018,Z3018⟩⟩,⟨⟨Z738,Z4812,(R Z7808 u119 119),Z738⟩,⟨(R (R Z1733 u33 33) u50 50),Z5412,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨Z2335,(R (R (R Z6186 u21 21) u74 74) u85 85),Z2335,Z2335⟩,⟨Z3176,Z7093,Z3176,Z3176⟩⟩,⟨⟨(R u68 Z1029 68),Z4994,(R u68 Z1029 68),(R u68 Z1029 68)⟩,⟨Z1923,Z5568,Z1923,Z1923⟩,⟨(R u112 Z2476 112),(R (R Z6401 u21 21) u85 85),(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3413,(R (R Z7253 u74 74) u119 119),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R Z348 u67 67),Z3701,Z7491,(R Z348 u67 67)⟩,⟨(R u89 Z1397 89),Z5170,(R u89 Z1397 89),(R u89 Z1397 89)⟩,⟨(R (R Z2105 u9 9) u33 33),Z5784,(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨Z2789,Z6632,Z2789,Z2789⟩⟩,⟨⟨Z622,Z3878,(R (R Z7651 u21 21) u85 85),Z622⟩,⟨(R u32 Z1578 32),Z5286,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2234,Z5946,Z2234,Z2234⟩,⟨(R Z3047 u121 121),Z6964,(R Z3047 u121 121),(R Z3047 u121 121)⟩⟩,⟨⟨Z773,Z4876,Z773,Z773⟩,⟨Z1808,Z5476,Z1808,Z1808⟩,⟨(R u48 Z2361 48),(R Z6232 u74 74),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3210,(R Z7174 u74 74),Z3210,Z3210⟩⟩,⟨⟨(R Z1142 u85 85),Z5045,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨Z1956,Z5586,Z1956,Z1956⟩,⟨(R u113 Z2603 113),Z6446,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3446,(R (R Z7283 u74 74) u119 119),Z3446,Z3446⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38767 ok38767)
